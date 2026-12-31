module

public import Mathlib

/-!
# Erdős Problem #533: EHSSS Upper Bound $\delta_3(5) \le 1/12$

Lean 4 formalization of the Erdős–Hajnal–Simonovits–Sós–Szemerédi (1994) upper bound
$\delta_3(5) \le 1/12$ for the triangle Ramsey–Turán number of $K_5$, proving
`Erdos533.erdos_533.variants.ehsss_upper`.

*Mathematical Source:*
- P. Erdős, A. Hajnal, M. Simonovits, V. T. Sós, and E. Szemerédi,
  *Turán–Ramsey theorems and $K_p$-independence numbers*,
  Combin. Probab. Comput. **3** (1994), 297–325,
  doi:10.1017/S0963548300001218.
-/

@[expose] public section

open Filter SimpleGraph Finset

namespace Erdos533

section Helpers

/-- Mantel's theorem: a triangle-free simple graph on `V` has at most `|V|^2 / 4` edges. -/
private lemma mantel_bound {V : Type*} [Fintype V] [DecidableEq V]
    (R : SimpleGraph V) [DecidableRel R.Adj] (hfree : R.CliqueFree 3) :
    4 * R.edgeFinset.card ≤ Fintype.card V ^ 2 := by
  have hadj_deg : ∀ u v : V, R.Adj u v → R.degree u + R.degree v ≤ Fintype.card V := by
    intro u v huv
    have hdisj : Disjoint (R.neighborFinset u) (R.neighborFinset v) := by
      rw [Finset.disjoint_left]
      intro w hwu hwv
      rw [mem_neighborFinset] at hwu hwv
      have hne_uv : u ≠ v := R.ne_of_adj huv
      have hne_uw : u ≠ w := R.ne_of_adj hwu
      have hne_vw : v ≠ w := R.ne_of_adj hwv
      have hcard : ({u, v, w} : Finset V).card = 3 := by
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp [hne_vw]
        · simp [hne_uv, hne_uw]
      have hcl : R.IsClique (({u, v, w} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact hwu
        · exact huv.symm
        · exact (hab rfl).elim
        · exact hwv
        · exact hwu.symm
        · exact hwv.symm
        · exact (hab rfl).elim
      exact hfree {u, v, w} ⟨hcl, hcard⟩
    calc
      R.degree u + R.degree v
          = (R.neighborFinset u).card + (R.neighborFinset v).card := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ = (R.neighborFinset u ∪ R.neighborFinset v).card := (card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card V := card_le_univ _
  have hsum_deg : ∑ u : V, ∑ v ∈ R.neighborFinset u, (R.degree u + R.degree v)
      ≤ (∑ u : V, R.degree u) * Fintype.card V := by
    calc
      ∑ u : V, ∑ v ∈ R.neighborFinset u, (R.degree u + R.degree v)
          ≤ ∑ u : V, ∑ _v ∈ R.neighborFinset u, Fintype.card V := by
            refine sum_le_sum fun u _ => sum_le_sum fun v hv => ?_
            exact hadj_deg u v ((mem_neighborFinset R u v).1 hv)
      _ = ∑ u : V, R.degree u * Fintype.card V := by
            simp [SimpleGraph.card_neighborFinset_eq_degree]
      _ = (∑ u : V, R.degree u) * Fintype.card V := (sum_mul ..).symm
  have hsum_eq : ∑ u : V, ∑ v ∈ R.neighborFinset u, (R.degree u + R.degree v)
      = 2 * ∑ u : V, R.degree u ^ 2 := by
    have hsplit : ∑ u : V, ∑ v ∈ R.neighborFinset u, (R.degree u + R.degree v)
        = (∑ u : V, ∑ _v ∈ R.neighborFinset u, R.degree u) +
          (∑ u : V, ∑ v ∈ R.neighborFinset u, R.degree v) := by
      simp only [sum_add_distrib]
    have h1 : ∑ u : V, ∑ _v ∈ R.neighborFinset u, R.degree u = ∑ u : V, R.degree u ^ 2 := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, sq]
    have h2 : ∑ u : V, ∑ v ∈ R.neighborFinset u, R.degree v = ∑ u : V, R.degree u ^ 2 := by
      have hswap :
          ∑ u : V, ∑ v ∈ R.neighborFinset u, R.degree v
            = ∑ u : V, ∑ v : V, if R.Adj u v then R.degree v else 0 := by
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext v; simp [mem_neighborFinset]
      rw [hswap, sum_comm]
      refine sum_congr rfl fun v _ => ?_
      have hfilt : ∑ u : V, (if R.Adj u v then R.degree v else 0)
          = ∑ _u ∈ R.neighborFinset v, R.degree v := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext u; simp [mem_neighborFinset, R.adj_comm]
      rw [hfilt, sum_const, SimpleGraph.card_neighborFinset_eq_degree, smul_eq_mul, sq]
    omega
  have hcs : (∑ u : V, R.degree u) ^ 2 ≤ Fintype.card V * ∑ u : V, R.degree u ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ u : V, ∑ v : V, ((R.degree u : ℝ) - (R.degree v : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u : V, ∑ v : V, ((R.degree u : ℝ) - (R.degree v : ℝ)) ^ 2
        = 2 * (Fintype.card V : ℝ) * (∑ u : V, (R.degree u : ℝ) ^ 2) -
          2 * (∑ u : V, (R.degree u : ℝ)) ^ 2 := by
      have hsub : ∀ u v : V, ((R.degree u : ℝ) - (R.degree v : ℝ)) ^ 2
          = (R.degree u : ℝ) ^ 2 + (R.degree v : ℝ) ^ 2 - 2 * (R.degree u : ℝ) * (R.degree v : ℝ) := by
        intro u v; ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hprod : ∑ u : V, ∑ v : V, 2 * (R.degree u : ℝ) * (R.degree v : ℝ)
          = 2 * (∑ u : V, (R.degree u : ℝ)) ^ 2 := by
        calc
          ∑ u : V, ∑ v : V, 2 * (R.degree u : ℝ) * (R.degree v : ℝ)
              = 2 * ∑ u : V, ((R.degree u : ℝ) * ∑ v : V, (R.degree v : ℝ)) := by
                rw [Finset.mul_sum]
                refine sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine sum_congr rfl fun v _ => by ring
          _ = 2 * (∑ u : V, (R.degree u : ℝ)) ^ 2 := by
                rw [← Finset.sum_mul, sq]
      rw [hprod, ← Finset.mul_sum]
      ring
    have h' : ((∑ u : V, R.degree u : ℕ) : ℝ) ^ 2
        ≤ (Fintype.card V : ℝ) * ((∑ u : V, R.degree u ^ 2 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'
  have h2sum : 2 * (∑ u : V, R.degree u) ^ 2 ≤ Fintype.card V ^ 2 * (∑ u : V, R.degree u) := by
    calc
      2 * (∑ u : V, R.degree u) ^ 2
          ≤ 2 * (Fintype.card V * ∑ u : V, R.degree u ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = Fintype.card V * (2 * ∑ u : V, R.degree u ^ 2) := by ring
      _ ≤ Fintype.card V * ((∑ u : V, R.degree u) * Fintype.card V) := by
            rw [← hsum_eq]; exact Nat.mul_le_mul_left _ hsum_deg
      _ = Fintype.card V ^ 2 * (∑ u : V, R.degree u) := by ring
  have hdeg_le : 2 * ∑ u : V, R.degree u ≤ Fintype.card V ^ 2 := by
    by_cases h0 : ∑ u : V, R.degree u = 0
    · rw [h0]; simp
    · have hpos : 0 < ∑ u : V, R.degree u := Nat.pos_of_ne_zero h0
      exact Nat.le_of_mul_le_mul_right
        (by simpa [sq, mul_assoc] using h2sum) hpos
  have hhand := R.sum_degrees_eq_twice_card_edges
  omega

/-- A vertex subset exceeding the triangle-free size bound must contain a triangle. -/
private lemma exists_triangle_of_card_gt {n : ℕ} {G : SimpleGraph (Fin n)} {δ : ℝ}
    (hα3 : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n)
    {S : Finset (Fin n)} (hS : δ * n < (S.card : ℝ)) :
    ∃ x y z : Fin n, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z := by
  have hnot : ¬ G.CliqueFreeOn (S : Set (Fin n)) 3 := fun hf =>
    not_lt.mpr (hα3 S hf) hS
  unfold SimpleGraph.CliqueFreeOn at hnot
  push Not at hnot
  obtain ⟨t, htS, htcl, htcard⟩ := hnot
  rw [Finset.card_eq_three] at htcard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := htcard
  have hx : x ∈ S := htS (by simp)
  have hy : y ∈ S := htS (by simp)
  have hz : z ∈ S := htS (by simp)
  exact ⟨x, y, z, hx, hy, hz,
    htcl (by simp) (by simp) hxy,
    htcl (by simp) (by simp) hxz,
    htcl (by simp) (by simp) hyz⟩

/-- An edge in `U` completely joined to a triangle in a disjoint set `W` yields a `K_5`. -/
private lemma not_cliqueFree_five_of_edge_triangle {n : ℕ} {G : SimpleGraph (Fin n)}
    {U W : Finset (Fin n)} (hdisj : Disjoint U W)
    {x₁ x₂ y₁ y₂ y₃ : Fin n}
    (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (hy₁ : y₁ ∈ W) (hy₂ : y₂ ∈ W) (hy₃ : y₃ ∈ W)
    (hx : G.Adj x₁ x₂)
    (hy12 : G.Adj y₁ y₂) (hy13 : G.Adj y₁ y₃) (hy23 : G.Adj y₂ y₃)
    (h11 : G.Adj x₁ y₁) (h12 : G.Adj x₁ y₂) (h13 : G.Adj x₁ y₃)
    (h21 : G.Adj x₂ y₁) (h22 : G.Adj x₂ y₂) (h23 : G.Adj x₂ y₃) :
    ¬ G.CliqueFree 5 := by
  intro hfree
  have hne : ∀ u ∈ U, ∀ w ∈ W, u ≠ w := fun u hu w hw h =>
    Finset.disjoint_left.1 hdisj hu (h ▸ hw)
  have hcard : ({x₁, x₂, y₁, y₂, y₃} : Finset (Fin n)).card = 5 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_insert_of_notMem, card_singleton]
    · simp [G.ne_of_adj hy23]
    · simp [G.ne_of_adj hy12, G.ne_of_adj hy13]
    · simp [hne x₂ hx₂ y₁ hy₁, hne x₂ hx₂ y₂ hy₂, hne x₂ hx₂ y₃ hy₃]
    · simp [G.ne_of_adj hx, hne x₁ hx₁ y₁ hy₁, hne x₁ hx₁ y₂ hy₂, hne x₁ hx₁ y₃ hy₃]
  have hcl : G.IsClique (({x₁, x₂, y₁, y₂, y₃} : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact (hab rfl).elim
    · exact hx
    · exact h11
    · exact h12
    · exact h13
    · exact hx.symm
    · exact (hab rfl).elim
    · exact h21
    · exact h22
    · exact h23
    · exact h11.symm
    · exact h21.symm
    · exact (hab rfl).elim
    · exact hy12
    · exact hy13
    · exact h12.symm
    · exact h22.symm
    · exact hy12.symm
    · exact (hab rfl).elim
    · exact hy23
    · exact h13.symm
    · exact h23.symm
    · exact hy13.symm
    · exact hy23.symm
    · exact (hab rfl).elim
  exact hfree {x₁, x₂, y₁, y₂, y₃} ⟨hcl, hcard⟩

/-- Two adjacent vertices in disjoint `U, V` completely joined to a triangle in disjoint `W`
yield a `K_5`. -/
private lemma not_cliqueFree_five_of_pair_triangle {n : ℕ} {G : SimpleGraph (Fin n)}
    {U V W : Finset (Fin n)} (hUW : Disjoint U W) (hVW : Disjoint V W)
    {x y z₁ z₂ z₃ : Fin n}
    (hx : x ∈ U) (hy : y ∈ V) (hz₁ : z₁ ∈ W) (hz₂ : z₂ ∈ W) (hz₃ : z₃ ∈ W)
    (hxy : G.Adj x y)
    (hz12 : G.Adj z₁ z₂) (hz13 : G.Adj z₁ z₃) (hz23 : G.Adj z₂ z₃)
    (hx1 : G.Adj x z₁) (hx2 : G.Adj x z₂) (hx3 : G.Adj x z₃)
    (hy1 : G.Adj y z₁) (hy2 : G.Adj y z₂) (hy3 : G.Adj y z₃) :
    ¬ G.CliqueFree 5 := by
  have hdisj : Disjoint (U ∪ V) W := Finset.disjoint_union_left.2 ⟨hUW, hVW⟩
  exact not_cliqueFree_five_of_edge_triangle hdisj
    (mem_union_left V hx) (mem_union_right U hy) hz₁ hz₂ hz₃
    hxy hz12 hz13 hz23 hx1 hx2 hx3 hy1 hy2 hy3

/-- Number of interedges equals sum of restricted degrees. -/
private lemma interedges_card_eq_sum_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (A B : Finset (Fin n)) :
    (G.interedges A B).card = ∑ a ∈ A, (B.filter (fun b => G.Adj a b)).card := by
  rw [SimpleGraph.interedges, Rel.interedges]
  rw [Finset.card_filter, Finset.sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-- In an `η`-uniform pair `(U, W)` of density at least `d`, fewer than `η |U|` vertices of `U`
have fewer than `(d - η) |W|` neighbors in `W`. -/
private lemma bad_vertices_card_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U W : Finset (Fin n)} {η d : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hU : 0 < U.card) (hW : 0 < W.card)
    (hunif : G.IsUniform η U W) (hdens : d ≤ (G.edgeDensity U W : ℝ)) :
    ((U.filter (fun u => ((W.filter (fun w => G.Adj u w)).card : ℝ) < (d - η) * W.card)).card : ℝ)
      < η * U.card := by
  set B := U.filter (fun u => ((W.filter (fun w => G.Adj u w)).card : ℝ) < (d - η) * W.card)
  by_contra hge
  push Not at hge
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hge
  have hBne : B.Nonempty := Finset.card_pos.1 (by exact_mod_cast hBpos)
  have hWge : (W.card : ℝ) * η ≤ (W.card : ℝ) := by nlinarith
  have hUge : (U.card : ℝ) * η ≤ (B.card : ℝ) := by linarith
  have hdiff := hunif (Finset.filter_subset _ U) Subset.rfl hUge hWge
  have hdens_gt : d - η < (G.edgeDensity B W : ℝ) := by
    have h1 := (abs_lt.1 hdiff).1
    linarith
  have hsum_lt : ((G.interedges B W).card : ℝ) < (B.card : ℝ) * ((d - η) * (W.card : ℝ)) := by
    rw [interedges_card_eq_sum_filter, Nat.cast_sum]
    calc
      ∑ u ∈ B, ((W.filter (fun w => G.Adj u w)).card : ℝ)
          < ∑ _u ∈ B, ((d - η) * (W.card : ℝ)) := by
            refine Finset.sum_lt_sum_of_nonempty hBne fun u hu => ?_
            exact (Finset.mem_filter.1 hu).2
      _ = (B.card : ℝ) * ((d - η) * (W.card : ℝ)) := by simp
  have hdens_eq : (G.edgeDensity B W : ℝ)
      = ((G.interedges B W).card : ℝ) / ((B.card : ℝ) * (W.card : ℝ)) := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity]
    push_cast
    rfl
  have hBWpos : (0 : ℝ) < (B.card : ℝ) * (W.card : ℝ) := by positivity
  rw [hdens_eq, lt_div_iff₀ hBWpos] at hdens_gt
  linarith

/-- Three-set pigeonhole inequality in `W`:
`|N₁| + |N₂| + |N₃| ≤ |W| + |N₁ ∩ N₂| + |N₂ ∩ N₃| + |N₁ ∩ N₃|`. -/
private lemma three_subset_pigeonhole {α : Type*} [DecidableEq α]
    {W N₁ N₂ N₃ : Finset α} (h1 : N₁ ⊆ W) (h2 : N₂ ⊆ W) (h3 : N₃ ⊆ W) :
    N₁.card + N₂.card + N₃.card
      ≤ W.card + (N₁ ∩ N₂).card + (N₂ ∩ N₃).card + (N₁ ∩ N₃).card := by
  have hc : ∀ S : Finset α, S ⊆ W → S.card = ∑ w ∈ W, if w ∈ S then 1 else 0 := by
    intro S hS
    rw [← Finset.card_filter]
    congr 1
    ext w
    simp only [Finset.mem_filter]
    exact ⟨fun hw => ⟨hS hw, hw⟩, fun h => h.2⟩
  rw [hc N₁ h1, hc N₂ h2, hc N₃ h3,
      hc (N₁ ∩ N₂) (inter_subset_left.trans h1),
      hc (N₂ ∩ N₃) (inter_subset_left.trans h2),
      hc (N₁ ∩ N₃) (inter_subset_left.trans h1)]
  have hWcard : W.card = ∑ _w ∈ W, (1 : ℕ) := by simp
  rw [hWcard]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hw1 : w ∈ N₁ <;> by_cases hw2 : w ∈ N₂ <;> by_cases hw3 : w ∈ N₃ <;>
    simp [hw1, hw2, hw3]

/-- **Density Cap Lemma (EHSSS94)**: Every `η`-uniform pair `(U, W)` of disjoint large vertex sets
in a `K_5`-free graph with small triangle-free sets has density at most `1/3 + 2η`. -/
private lemma uniform_pair_density_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U W : Finset (Fin n)} {η δ : ℝ}
    (hfree : G.CliqueFree 5)
    (hα3 : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n)
    (hdisj : Disjoint U W)
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hU : 0 < U.card) (hW : 0 < W.card)
    (hδU : δ * n < (1 - η) * U.card) (hδW : δ * n < η * W.card)
    (hunif : G.IsUniform η U W) :
    (G.edgeDensity U W : ℝ) ≤ 1 / 3 + 2 * η := by
  by_contra hgt
  push Not at hgt
  set d : ℝ := 1 / 3 + 2 * η
  set B := U.filter (fun u => ((W.filter (fun w => G.Adj u w)).card : ℝ) < (d - η) * W.card)
  have hBlt : (B.card : ℝ) < η * U.card :=
    bad_vertices_card_lt G hη (by linarith) hU hW hunif hgt.le
  set T := U \ B
  have hTcard : (1 - η) * (U.card : ℝ) < (T.card : ℝ) := by
    have hsub : B ⊆ U := Finset.filter_subset _ U
    have hcs : T.card + B.card = U.card := Finset.card_sdiff_add_card_eq_card hsub
    have hcsR : (T.card : ℝ) + (B.card : ℝ) = (U.card : ℝ) := by exact_mod_cast hcs
    linarith
  obtain ⟨x₁, x₂, x₃, hx₁T, hx₂T, hx₃T, h12, h13, h23⟩ :=
    exists_triangle_of_card_gt hα3 (hδU.trans hTcard)
  have hxT_deg : ∀ x ∈ T, (1 / 3 + η) * (W.card : ℝ) ≤ ((W.filter (fun w => G.Adj x w)).card : ℝ) := by
    intro x hx
    have hxU : x ∈ U := (Finset.mem_sdiff.1 hx).1
    have hxnotB : x ∉ B := (Finset.mem_sdiff.1 hx).2
    simp only [B, Finset.mem_filter, hxU, true_and, not_lt] at hxnotB
    have : d - η = 1 / 3 + η := by ring
    rw [this] at hxnotB
    exact hxnotB
  set N₁ := W.filter (fun w => G.Adj x₁ w)
  set N₂ := W.filter (fun w => G.Adj x₂ w)
  set N₃ := W.filter (fun w => G.Adj x₃ w)
  have hN₁ : (1 / 3 + η) * (W.card : ℝ) ≤ (N₁.card : ℝ) := hxT_deg x₁ hx₁T
  have hN₂ : (1 / 3 + η) * (W.card : ℝ) ≤ (N₂.card : ℝ) := hxT_deg x₂ hx₂T
  have hN₃ : (1 / 3 + η) * (W.card : ℝ) ≤ (N₃.card : ℝ) := hxT_deg x₃ hx₃T
  have hpig : (N₁.card : ℝ) + (N₂.card : ℝ) + (N₃.card : ℝ)
      ≤ (W.card : ℝ) + ((N₁ ∩ N₂).card : ℝ) + ((N₂ ∩ N₃).card : ℝ) + ((N₁ ∩ N₃).card : ℝ) := by
    exact_mod_cast three_subset_pigeonhole
      (Finset.filter_subset _ W) (Finset.filter_subset _ W) (Finset.filter_subset _ W)
  have hsum_inter : 3 * η * (W.card : ℝ)
      ≤ ((N₁ ∩ N₂).card : ℝ) + ((N₂ ∩ N₃).card : ℝ) + ((N₁ ∩ N₃).card : ℝ) := by
    linarith
  have hx₁U : x₁ ∈ U := (Finset.mem_sdiff.1 hx₁T).1
  have hx₂U : x₂ ∈ U := (Finset.mem_sdiff.1 hx₂T).1
  have hx₃U : x₃ ∈ U := (Finset.mem_sdiff.1 hx₃T).1
  have hclose : ∀ {a b : Fin n} {Na Nb : Finset (Fin n)},
      a ∈ U → b ∈ U → G.Adj a b →
      Na = W.filter (fun w => G.Adj a w) → Nb = W.filter (fun w => G.Adj b w) →
      η * (W.card : ℝ) ≤ ((Na ∩ Nb).card : ℝ) → False := by
    intro a b Na Nb haU hbU hab hNa hNb hbig
    obtain ⟨y₁, y₂, y₃, hy₁, hy₂, hy₃, hy12, hy13, hy23⟩ :=
      exists_triangle_of_card_gt hα3 (hδW.trans_le hbig)
    subst hNa hNb
    simp only [Finset.mem_inter, Finset.mem_filter] at hy₁ hy₂ hy₃
    exact not_cliqueFree_five_of_edge_triangle hdisj haU hbU hy₁.1.1 hy₂.1.1 hy₃.1.1
      hab hy12 hy13 hy23 hy₁.1.2 hy₂.1.2 hy₃.1.2 hy₁.2.2 hy₂.2.2 hy₃.2.2 hfree
  by_cases h12' : η * (W.card : ℝ) ≤ ((N₁ ∩ N₂).card : ℝ)
  · exact hclose hx₁U hx₂U h12 rfl rfl h12'
  · by_cases h23' : η * (W.card : ℝ) ≤ ((N₂ ∩ N₃).card : ℝ)
    · exact hclose hx₂U hx₃U h23 rfl rfl h23'
    · have h13' : η * (W.card : ℝ) ≤ ((N₁ ∩ N₃).card : ℝ) := by linarith
      exact hclose hx₁U hx₃U h13 rfl rfl h13'

/-- **Reduced Graph Triangle-Freeness Lemma**: If three pairwise disjoint parts `(U, V, W)` are
pairwise `η`-uniform with density at least `γ ≥ 2η`, and `(γ - η)^2 |W| > δ n`, then `G`
contains a `K_5`, contradicting `G.CliqueFree 5`. -/
private lemma no_uniform_dense_triangle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {U V W : Finset (Fin n)} {η γ δ : ℝ}
    (hfree : G.CliqueFree 5)
    (hα3 : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n)
    (hUW : Disjoint U W) (hVW : Disjoint V W)
    (hη : 0 < η) (hηγ : 2 * η ≤ γ) (hη1 : η ≤ 1 / 4)
    (hU : 0 < U.card) (hV : 0 < V.card) (hW : 0 < W.card)
    (hδW : δ * n < (γ - η) ^ 2 * W.card)
    (huUV : G.IsUniform η U V) (huUW : G.IsUniform η U W) (huVW : G.IsUniform η V W)
    (hdUV : γ ≤ (G.edgeDensity U V : ℝ)) (hdUW : γ ≤ (G.edgeDensity U W : ℝ))
    (hdVW : γ ≤ (G.edgeDensity V W : ℝ)) :
    False := by
  set B_V := U.filter (fun u => ((V.filter (fun v => G.Adj u v)).card : ℝ) < (γ - η) * V.card)
  set B_W := U.filter (fun u => ((W.filter (fun w => G.Adj u w)).card : ℝ) < (γ - η) * W.card)
  have hBV : (B_V.card : ℝ) < η * U.card :=
    bad_vertices_card_lt G hη (by linarith) hU hV huUV hdUV
  have hBW : (B_W.card : ℝ) < η * U.card :=
    bad_vertices_card_lt G hη (by linarith) hU hW huUW hdUW
  have hgood_pos : 0 < (U \ (B_V ∪ B_W)).card := by
    have hsub : B_V ∪ B_W ⊆ U := Finset.union_subset (Finset.filter_subset _ U) (Finset.filter_subset _ U)
    have hcs : (U \ (B_V ∪ B_W)).card + (B_V ∪ B_W).card = U.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hunion : ((B_V ∪ B_W).card : ℝ) ≤ (B_V.card : ℝ) + (B_W.card : ℝ) := by
      exact_mod_cast Finset.card_union_le B_V B_W
    have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU
    have hlt : ((B_V ∪ B_W).card : ℝ) < U.card := by nlinarith
    have hcsR : ((U \ (B_V ∪ B_W)).card : ℝ) + ((B_V ∪ B_W).card : ℝ) = U.card := by
      exact_mod_cast hcs
    have : (0 : ℝ) < ((U \ (B_V ∪ B_W)).card : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hgood_pos
  have hxU : x ∈ U := (Finset.mem_sdiff.1 hx).1
  have hxnot : x ∉ B_V ∪ B_W := (Finset.mem_sdiff.1 hx).2
  have hxnotV : x ∉ B_V := fun h => hxnot (Finset.mem_union_left _ h)
  have hxnotW : x ∉ B_W := fun h => hxnot (Finset.mem_union_right _ h)
  simp only [B_V, B_W, Finset.mem_filter, hxU, true_and, not_lt] at hxnotV hxnotW
  set A := V.filter (fun v => G.Adj x v)
  set B := W.filter (fun w => G.Adj x w)
  have hAge : (V.card : ℝ) * η ≤ (A.card : ℝ) := by
    have hVpos : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    nlinarith
  have hBge : (W.card : ℝ) * η ≤ (B.card : ℝ) := by
    have hWpos : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
    nlinarith
  have hApos : (0 : ℝ) < A.card := by
    have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hV
    nlinarith
  have hBpos : (0 : ℝ) < B.card := by
    have hWpos : (0 : ℝ) < W.card := by exact_mod_cast hW
    nlinarith
  have hdiff := huVW (Finset.filter_subset _ V) (Finset.filter_subset _ W) hAge hBge
  have hdensAB : γ - η < (G.edgeDensity A B : ℝ) := by
    have h1 := (abs_lt.1 hdiff).1
    linarith
  have hdens_eq : (G.edgeDensity A B : ℝ)
      = ((G.interedges A B).card : ℝ) / ((A.card : ℝ) * (B.card : ℝ)) := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity]; push_cast; rfl
  have hABpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by positivity
  rw [hdens_eq, lt_div_iff₀ hABpos] at hdensAB
  rw [interedges_card_eq_sum_filter, Nat.cast_sum] at hdensAB
  have hex_y : ∃ y ∈ A, (γ - η) * (B.card : ℝ) < ((B.filter (fun w => G.Adj y w)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hle : ∑ y ∈ A, ((B.filter (fun w => G.Adj y w)).card : ℝ)
        ≤ ∑ _y ∈ A, ((γ - η) * (B.card : ℝ)) := Finset.sum_le_sum hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    linarith
  obtain ⟨y, hyA, hydeg⟩ := hex_y
  have hybig : δ * n < ((B.filter (fun w => G.Adj y w)).card : ℝ) := by
    have hγη_pos : 0 < γ - η := by linarith
    have hsq : (γ - η) ^ 2 * (W.card : ℝ) ≤ (γ - η) * (B.card : ℝ) := by
      nlinarith
    linarith
  obtain ⟨z₁, z₂, z₃, hz₁, hz₂, hz₃, hz12, hz13, hz23⟩ :=
    exists_triangle_of_card_gt hα3 hybig
  simp only [A, B, Finset.mem_filter] at hyA hz₁ hz₂ hz₃
  exact not_cliqueFree_five_of_pair_triangle hUW hVW
    hxU hyA.1 hz₁.1.1 hz₂.1.1 hz₃.1.1 hyA.2
    hz12 hz13 hz23 hz₁.1.2 hz₂.1.2 hz₃.1.2 hz₁.2 hz₂.2 hz₃.2 hfree

/-- Total number of interedges over all pairs of parts of a partition of `univ` equals
`2 * G.edgeFinset.card`. -/
private lemma twice_edges_eq_sum_interedges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset (Fin n))) :
    2 * G.edgeFinset.card = ∑ u ∈ P.parts, ∑ v ∈ P.parts, (G.interedges u v).card := by
  have h1 : 2 * G.edgeFinset.card = ∑ a : Fin n, G.degree a :=
    G.sum_degrees_eq_twice_card_edges.symm
  have h2 : ∑ a : Fin n, G.degree a =
      ∑ a : Fin n, ∑ b : Fin n, if G.Adj a b then 1 else 0 := by
    refine sum_congr rfl fun a _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext b
    simp [mem_neighborFinset]
  have hpart : ∀ f : Fin n → ℕ, ∑ a : Fin n, f a = ∑ u ∈ P.parts, ∑ a ∈ u, f a := by
    intro f
    have hsup : P.parts.biUnion id = Finset.univ := by
      rw [← Finset.sup_eq_biUnion]
      exact P.sup_parts
    conv_lhs => rw [← hsup]
    rw [Finset.sum_biUnion]
    · rfl
    · intro u hu v hv huv
      exact P.disjoint hu hv huv
  rw [h1, h2, hpart]
  refine sum_congr rfl fun u _ => ?_
  calc
    ∑ a ∈ u, ∑ b : Fin n, (if G.Adj a b then 1 else 0)
        = ∑ a ∈ u, ∑ v ∈ P.parts, ∑ b ∈ v, (if G.Adj a b then 1 else 0) := by
          refine sum_congr rfl fun a _ => hpart (fun b => if G.Adj a b then 1 else 0)
    _ = ∑ v ∈ P.parts, ∑ a ∈ u, ∑ b ∈ v, (if G.Adj a b then 1 else 0) := Finset.sum_comm
    _ = ∑ v ∈ P.parts, (G.interedges u v).card := by
          refine sum_congr rfl fun v _ => ?_
          rw [interedges_card_eq_sum_filter]
          refine sum_congr rfl fun a _ => ?_
          rw [Finset.card_filter]

/-- Per-pair interedge upper bound separating diagonal, non-uniform, sparse, and dense uniform pairs. -/
private lemma pair_interedges_bound {n : ℕ} {η γ δ B : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : G.CliqueFree 5)
    (hα3 : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hη : 0 < η) (hηγ : 2 * η ≤ γ) (hη1 : η ≤ 1 / 4)
    {u v : Finset (Fin n)} (hu : u ∈ P.parts) (hv : v ∈ P.parts)
    (hu_pos : 0 < u.card) (hv_pos : 0 < v.card)
    (hu_le : (u.card : ℝ) ≤ B) (hv_le : (v.card : ℝ) ≤ B)
    (hδ1 : δ * n < (1 - η) * u.card) (hδ2 : δ * n < η * v.card) :
    ((G.interedges u v).card : ℝ) ≤
      (if u = v then 1 else 0) * B ^ 2 +
      (if (u, v) ∈ P.nonUniforms G η then 1 else 0) * B ^ 2 +
      γ * ((u.card : ℝ) * (v.card : ℝ)) +
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) *
        B ^ 2 := by
  have h1nn : (0 : ℝ) ≤ u.card := Nat.cast_nonneg _
  have h2nn : (0 : ℝ) ≤ v.card := Nat.cast_nonneg _
  have huvB : (u.card : ℝ) * (v.card : ℝ) ≤ B ^ 2 := by nlinarith only [hu_le, hv_le, h1nn, h2nn]
  have htriv : ((G.interedges u v).card : ℝ) ≤ (u.card : ℝ) * (v.card : ℝ) := by
    have hsub : G.interedges u v ⊆ u ×ˢ v := Finset.filter_subset _ _
    have hc : (G.interedges u v).card ≤ u.card * v.card :=
      (Finset.card_le_card hsub).trans (by rw [Finset.card_product])
    exact_mod_cast hc
  have hdens_mul : ((G.interedges u v).card : ℝ)
      = (G.edgeDensity u v : ℝ) * ((u.card : ℝ) * (v.card : ℝ)) := by
    rw [SimpleGraph.edgeDensity, Rel.edgeDensity, SimpleGraph.interedges]
    have hup : (0 : ℝ) < u.card := by exact_mod_cast hu_pos
    have hvp : (0 : ℝ) < v.card := by exact_mod_cast hv_pos
    push_cast
    field_simp
  have hBsq : (0 : ℝ) ≤ B ^ 2 := sq_nonneg B
  have hnonneg1 : (0 : ℝ) ≤ (if u = v then (1 : ℝ) else 0) * B ^ 2 := by split_ifs <;> positivity
  have hnonneg2 : (0 : ℝ) ≤ (if (u, v) ∈ P.nonUniforms G η then (1 : ℝ) else 0) * B ^ 2 := by
    split_ifs <;> positivity
  have hnonneg3 : (0 : ℝ) ≤ γ * ((u.card : ℝ) * (v.card : ℝ)) := by
    have hγpos : 0 ≤ γ := by linarith only [hη, hηγ]
    positivity
  have hnonneg4 : (0 : ℝ) ≤
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) *
        B ^ 2 := by
    split_ifs <;> positivity
  by_cases heq : u = v
  · have hite : (if u = v then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.mpr (fun h => (h heq).elim)
    rw [hite]
    linarith only [htriv, huvB, hnonneg2, hnonneg3, hnonneg4]
  · by_cases hunif : G.IsUniform η u v
    · by_cases hdense : γ ≤ (G.edgeDensity u v : ℝ)
      · have hcap : (G.edgeDensity u v : ℝ) ≤ 1 / 3 + 2 * η :=
          uniform_pair_density_le G hfree hα3 (P.disjoint hu hv heq) hη hη1
            hu_pos hv_pos hδ1 hδ2 hunif
        have hcond : u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) :=
          ⟨heq, hunif, hdense⟩
        have hite : (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ)
            then (1 / 3 + 2 * η) else 0) = 1 / 3 + 2 * η :=
          ite_eq_left_iff.mpr (fun h => (h hcond).elim)
        rw [hite]
        have hmul : ((G.interedges u v).card : ℝ) ≤ (1 / 3 + 2 * η) * B ^ 2 := by
          rw [hdens_mul]
          have hnn : 0 ≤ (u.card : ℝ) * (v.card : ℝ) := mul_nonneg h1nn h2nn
          nlinarith only [hcap, huvB, hnn, hη]
        linarith only [hmul, hnonneg1, hnonneg2, hnonneg3]
      · push Not at hdense
        have hmul : ((G.interedges u v).card : ℝ) ≤ γ * ((u.card : ℝ) * (v.card : ℝ)) := by
          rw [hdens_mul]
          have hnn : 0 ≤ (u.card : ℝ) * (v.card : ℝ) := mul_nonneg h1nn h2nn
          nlinarith only [hdense, hnn]
        linarith only [hmul, hnonneg1, hnonneg2, hnonneg4]
    · have hmem : (u, v) ∈ P.nonUniforms G η := by
        rw [Finpartition.mk_mem_nonUniforms]
        exact ⟨hu, hv, heq, hunif⟩
      have hite : (if (u, v) ∈ P.nonUniforms G η then (1 : ℝ) else 0) = 1 :=
        ite_eq_left_iff.mpr (fun h => (h hmem).elim)
      rw [hite]
      linarith only [htriv, huvB, hnonneg1, hnonneg3, hnonneg4]

/-- Bound the sum over dense uniform pairs using Mantel's theorem on the reduced graph. -/
private lemma reduced_sum_bound {n : ℕ} {η γ B : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (R : SimpleGraph P.parts) [DecidableRel R.Adj]
    (hRadj : ∀ u v : P.parts,
      R.Adj u v ↔ u.val ≠ v.val ∧ G.IsUniform η u.val v.val ∧ γ ≤ (G.edgeDensity u.val v.val : ℝ))
    (hRmantel : 4 * R.edgeFinset.card ≤ P.parts.card ^ 2)
    (hη : 0 < η) :
    ∑ u ∈ P.parts, ∑ v ∈ P.parts,
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) * B ^ 2
      ≤ ((1 / 3 + 2 * η) * ((P.parts.card : ℝ) ^ 2 / 2)) * B ^ 2 := by
  have hcnt : ∑ u ∈ P.parts, ∑ v ∈ P.parts,
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 : ℝ) else 0)
      = (2 * R.edgeFinset.card : ℝ) := by
    have hnat : (2 * R.edgeFinset.card : ℕ) =
        ∑ u : P.parts, ∑ v : P.parts, if R.Adj u v then 1 else 0 := by
      rw [← R.sum_degrees_eq_twice_card_edges]
      refine sum_congr rfl fun u _ => ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
      congr 1; ext v; simp [mem_neighborFinset]
    have hcast : (2 * R.edgeFinset.card : ℝ) =
        ∑ u : P.parts, ∑ v : P.parts, (if R.Adj u v then (1 : ℝ) else 0) := by
      exact_mod_cast hnat
    rw [hcast, ← Finset.sum_coe_sort P.parts]
    refine sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_coe_sort P.parts]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : R.Adj u v
    · have h' := (hRadj u v).1 h
      rw [ite_eq_left_iff.mpr (fun hn => (hn h').elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    · have h' : ¬ (u.val ≠ v.val ∧ G.IsUniform η u.val v.val ∧ γ ≤ (G.edgeDensity u.val v.val : ℝ)) :=
        fun hc => h ((hRadj u v).2 hc)
      rw [ite_eq_right_iff.mpr (fun hc => (h' hc).elim),
          ite_eq_right_iff.mpr (fun hc => (h hc).elim)]
  have hfactor : ∑ u ∈ P.parts, ∑ v ∈ P.parts,
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) * B ^ 2
      = ((1 / 3 + 2 * η) * B ^ 2) *
        ∑ u ∈ P.parts, ∑ v ∈ P.parts,
          (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases h : u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ)
    · rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
      ring
    · rw [ite_eq_right_iff.mpr (fun hc => (h hc).elim),
          ite_eq_right_iff.mpr (fun hc => (h hc).elim)]
      ring
  rw [hfactor, hcnt]
  have hmR : (2 * R.edgeFinset.card : ℝ) ≤ (P.parts.card : ℝ) ^ 2 / 2 := by
    have : (4 * R.edgeFinset.card : ℝ) ≤ (P.parts.card : ℝ) ^ 2 := by exact_mod_cast hRmantel
    linarith only [this]
  have hfac_nn : 0 ≤ (1 / 3 + 2 * η) * B ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmR hfac_nn
  linarith only [hmul]

/-- Core counting estimate given an `η`-uniform equipartition `P` of `G` with `m₀ ≤ k ≤ M`. -/
private lemma edge_bound_from_partition {n m₀ M : ℕ} {η γ δ : ℝ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hfree : G.CliqueFree 5)
    (hα3 : ∀ S : Finset (Fin n), G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n)
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (hequip : P.IsEquipartition) (hm₀ : m₀ ≤ P.parts.card) (hM : P.parts.card ≤ M)
    (hPunif : P.IsUniform G η)
    (hη : 0 < η) (hηγ : 2 * η ≤ γ) (hη1 : η ≤ 1 / 4)
    (hm₀_pos : 0 < m₀)
    (hn_big : 2 * M ≤ n)
    (hδ1 : ∀ u ∈ P.parts, δ * n < (1 - η) * u.card)
    (hδ2 : ∀ u ∈ P.parts, δ * n < η * u.card)
    (hδ3 : ∀ u ∈ P.parts, δ * n < (γ - η) ^ 2 * u.card) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 12 + η + γ / 2 + 1 / (2 * (m₀ : ℝ))) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
  set k := P.parts.card
  have hk_pos : 0 < k := lt_of_lt_of_le hm₀_pos hm₀
  have hk_posR : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hu_pos : ∀ u ∈ P.parts, 0 < u.card := by
    intro u hu
    have hge : n / k ≤ u.card := by
      simpa [Finset.card_univ, k] using hequip.average_le_card_part hu
    have hdiv : 0 < n / k := Nat.div_pos (by omega) hk_pos
    omega
  have hu_le : ∀ u ∈ P.parts, (u.card : ℝ) ≤ ((n : ℝ) + (M : ℝ)) / (k : ℝ) := by
    intro u hu
    have hle : u.card ≤ n / k + 1 := by
      simpa [Finset.card_univ, k] using hequip.card_part_le_average_add_one hu
    have hdiv : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) := Nat.cast_div_le
    have hkM : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have h1 : (1 : ℝ) ≤ (M : ℝ) / (k : ℝ) := (one_le_div hk_posR).2 hkM
    have hleR : (u.card : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by exact_mod_cast hle
    calc
      (u.card : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by linarith only [hleR, hdiv]
      _ ≤ (n : ℝ) / (k : ℝ) + (M : ℝ) / (k : ℝ) := by linarith only [h1]
      _ = ((n : ℝ) + (M : ℝ)) / (k : ℝ) := (add_div ..).symm
  let R : SimpleGraph P.parts :=
    { Adj := fun u v => u ≠ v ∧ G.IsUniform η u.val v.val ∧ γ ≤ (G.edgeDensity u.val v.val : ℝ)
      symm := ⟨fun u v h => by
        refine ⟨h.1.symm, h.2.1.symm, ?_⟩
        rw [SimpleGraph.edgeDensity_comm]
        exact h.2.2⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  have hRfree : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨hcl, hcard⟩ := ht
    rw [Finset.card_eq_three] at hcard
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := hcard
    have h1 := hcl (by simp) (by simp) huv
    have h2 := hcl (by simp) (by simp) huw
    have h3 := hcl (by simp) (by simp) hvw
    exact no_uniform_dense_triangle G hfree hα3
      (P.disjoint u.2 w.2 (Subtype.coe_ne_coe.2 huw))
      (P.disjoint v.2 w.2 (Subtype.coe_ne_coe.2 hvw))
      hη hηγ hη1
      (hu_pos u.val u.2) (hu_pos v.val v.2) (hu_pos w.val w.2)
      (hδ3 w.val w.2)
      h1.2.1 h2.2.1 h3.2.1 h1.2.2 h2.2.2 h3.2.2
  have hRmantel : 4 * R.edgeFinset.card ≤ P.parts.card ^ 2 := by
    have hm := mantel_bound R hRfree
    simpa [Fintype.card_coe] using hm
  set B : ℝ := ((n : ℝ) + (M : ℝ)) / (k : ℝ)
  have hsum_all : (2 * G.edgeFinset.card : ℝ) ≤
      (∑ u ∈ P.parts, ∑ v ∈ P.parts, (if u = v then (1 : ℝ) else 0) * B ^ 2) +
      (∑ u ∈ P.parts, ∑ v ∈ P.parts, (if (u, v) ∈ P.nonUniforms G η then (1 : ℝ) else 0) * B ^ 2) +
      (∑ u ∈ P.parts, ∑ v ∈ P.parts, γ * ((u.card : ℝ) * (v.card : ℝ))) +
      (∑ u ∈ P.parts, ∑ v ∈ P.parts,
        (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) *
          B ^ 2) := by
    have h2e : (2 * G.edgeFinset.card : ℝ) =
        ∑ u ∈ P.parts, ∑ v ∈ P.parts, ((G.interedges u v).card : ℝ) := by
      exact_mod_cast twice_edges_eq_sum_interedges G P
    rw [h2e]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
      pair_interedges_bound G hfree hα3 P hη hηγ hη1 hu hv
        (hu_pos u hu) (hu_pos v hv) (hu_le u hu) (hu_le v hv) (hδ1 u hu) (hδ2 v hv)
  have hS1 : ∑ u ∈ P.parts, ∑ v ∈ P.parts, (if u = v then (1 : ℝ) else 0) * B ^ 2 = k * B ^ 2 := by
    have : ∀ u ∈ P.parts, ∑ v ∈ P.parts, (if u = v then (1 : ℝ) else 0) * B ^ 2 = B ^ 2 := by
      intro u hu
      rw [← Finset.sum_mul]
      simp [hu]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ u ∈ P.parts, ∑ v ∈ P.parts,
      (if (u, v) ∈ P.nonUniforms G η then (1 : ℝ) else 0) * B ^ 2 ≤ η * (k : ℝ) ^ 2 * B ^ 2 := by
    rw [← Finset.sum_product', ← Finset.sum_mul]
    have hcnt : ∑ p ∈ P.parts ×ˢ P.parts, (if p ∈ P.nonUniforms G η then (1 : ℝ) else 0)
        ≤ ((P.nonUniforms G η).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (P.parts ×ˢ P.parts).filter (fun p => p ∈ P.nonUniforms G η) ⊆ P.nonUniforms G η := by
        intro p hp; exact (Finset.mem_filter.1 hp).2
      exact_mod_cast Finset.card_le_card hsub
    have hnu : ((P.nonUniforms G η).card : ℝ) ≤ η * (k : ℝ) ^ 2 := by
      have h1 : ((P.nonUniforms G η).card : ℝ) ≤ ((k * (k - 1) : ℕ) : ℝ) * η := hPunif
      have h2 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
        simpa [sq] using (Nat.cast_le (α := ℝ).2 this)
      nlinarith only [h1, h2, hη]
    exact mul_le_mul_of_nonneg_right (le_trans hcnt hnu) (sq_nonneg B)
  have hS3 : ∑ u ∈ P.parts, ∑ v ∈ P.parts, γ * ((u.card : ℝ) * (v.card : ℝ)) = γ * (n : ℝ) ^ 2 := by
    have hsum_card : ∑ u ∈ P.parts, (u.card : ℝ) = (n : ℝ) := by
      have hnat : ∑ u ∈ P.parts, u.card = n := by
        simpa [Finset.card_univ] using P.sum_card_parts
      exact_mod_cast hnat
    calc
      ∑ u ∈ P.parts, ∑ v ∈ P.parts, γ * ((u.card : ℝ) * (v.card : ℝ))
          = γ * ∑ u ∈ P.parts, ((u.card : ℝ) * ∑ v ∈ P.parts, (v.card : ℝ)) := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = γ * (n : ℝ) ^ 2 := by
            rw [hsum_card, ← Finset.sum_mul, hsum_card, sq]
  have hRadj : ∀ u v : P.parts,
      R.Adj u v ↔ u.val ≠ v.val ∧ G.IsUniform η u.val v.val ∧ γ ≤ (G.edgeDensity u.val v.val : ℝ) := by
    intro u v
    change (u ≠ v ∧ _ ∧ _) ↔ (u.val ≠ v.val ∧ _ ∧ _)
    rw [Subtype.coe_ne_coe]
  have hS4 : ∑ u ∈ P.parts, ∑ v ∈ P.parts,
      (if u ≠ v ∧ G.IsUniform η u v ∧ γ ≤ (G.edgeDensity u v : ℝ) then (1 / 3 + 2 * η) else 0) * B ^ 2
      ≤ ((1 / 3 + 2 * η) * ((k : ℝ) ^ 2 / 2)) * B ^ 2 :=
    reduced_sum_bound G P R hRadj hRmantel hη
  have hkB : (k : ℝ) ^ 2 * B ^ 2 = ((n : ℝ) + (M : ℝ)) ^ 2 := by
    simp only [B]
    field_simp
  have h1k : (k : ℝ) * B ^ 2 ≤ (1 / (m₀ : ℝ)) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
    have hm₀R : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
    have hmk : (m₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm₀
    have hinv : 1 / (k : ℝ) ≤ 1 / (m₀ : ℝ) := one_div_le_one_div_of_le hm₀R hmk
    have hEq : (k : ℝ) * B ^ 2 = (1 / (k : ℝ)) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
      simp only [B]
      field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  have hnle : (n : ℝ) ^ 2 ≤ ((n : ℝ) + (M : ℝ)) ^ 2 := by
    have hMnn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have hnnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact pow_le_pow_left₀ hnnn (by linarith only [hMnn]) 2
  have hγnn : 0 ≤ γ := by linarith only [hη, hηγ]
  have hS3' : γ * (n : ℝ) ^ 2 ≤ γ * ((n : ℝ) + (M : ℝ)) ^ 2 :=
    mul_le_mul_of_nonneg_left hnle hγnn
  have hS2' : η * (k : ℝ) ^ 2 * B ^ 2 = η * ((n : ℝ) + (M : ℝ)) ^ 2 := by
    rw [mul_assoc, hkB]
  have hS4' : ((1 / 3 + 2 * η) * ((k : ℝ) ^ 2 / 2)) * B ^ 2
      = (1 / 6 + η) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
    have : ((1 / 3 + 2 * η) * ((k : ℝ) ^ 2 / 2)) * B ^ 2
        = (1 / 6 + η) * ((k : ℝ) ^ 2 * B ^ 2) := by ring
    rw [this, hkB]
  have h2le : (2 * G.edgeFinset.card : ℝ) ≤
      (1 / (m₀ : ℝ)) * ((n : ℝ) + (M : ℝ)) ^ 2 +
      η * ((n : ℝ) + (M : ℝ)) ^ 2 +
      γ * ((n : ℝ) + (M : ℝ)) ^ 2 +
      (1 / 6 + η) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
    linarith only [hsum_all, hS1, hS2, hS3, hS4, h1k, hS2', hS3', hS4']
  have hring :
      (1 / (m₀ : ℝ)) * ((n : ℝ) + (M : ℝ)) ^ 2 +
      η * ((n : ℝ) + (M : ℝ)) ^ 2 +
      γ * ((n : ℝ) + (M : ℝ)) ^ 2 +
      (1 / 6 + η) * ((n : ℝ) + (M : ℝ)) ^ 2
      = 2 * ((1 / 12 + η + γ / 2 + 1 / (2 * (m₀ : ℝ))) * ((n : ℝ) + (M : ℝ)) ^ 2) := by
    ring
  linarith only [h2le, hring]

end Helpers

open scoped Classical in
/--
The upper bound $\delta_3(5) \leq 1/12$ of Erdős, Hajnal, Simonovits, Sós, and Szemerédi
[EHSSS94]: for every $\epsilon > 0$ there is a $\delta > 0$ such that for all sufficiently
large $n$, every $K_5$-free graph $G$ on $n$ vertices in which every triangle-free vertex
set has at most $\delta n$ vertices has at most $(1/12 + \epsilon)n^2$ edges.
-/
theorem erdos_533.variants.ehsss_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 5 →
        (∀ S : Finset (Fin n),
            G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n) →
          (G.edgeFinset.card : ℝ) ≤ (1 / 12 + ε) * n ^ 2 := by
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  set γ : ℝ := ε' / 4
  set η : ℝ := ε' / 12
  have hη_pos : 0 < η := by positivity
  have hηγ : 2 * η ≤ γ := by simp only [η, γ]; linarith
  have hη1 : η ≤ 1 / 4 := by simp only [η]; linarith
  set m₀ : ℕ := Nat.ceil (4 / ε') + 4
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_ge : 4 / ε' ≤ (m₀ : ℝ) := by
    have h1 : 4 / ε' ≤ (Nat.ceil (4 / ε') : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / ε') : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (show Nat.ceil (4 / ε') ≤ m₀ by omega)
    linarith
  set M : ℕ := SzemerediRegularity.bound η m₀
  have hM_ge : m₀ ≤ M := SzemerediRegularity.le_bound η m₀
  have hM_pos : 0 < M := lt_of_lt_of_le hm₀_pos hM_ge
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  set δ : ℝ := (γ - η) ^ 2 / (4 * (M : ℝ))
  have hγη_eq : γ - η = ε' / 6 := by simp only [γ, η]; ring
  have hδ_pos : 0 < δ := by
    simp only [δ, hγη_eq]
    positivity
  -- Choose threshold N₀ so that (1/12 + ε'/3) * (n + M)^2 ≤ (1/12 + ε') * n^2 and 2 * M ≤ n
  set N₀ : ℕ := max (2 * M) (Nat.ceil (6 * (M : ℝ) / ε') + 4 * M + 1)
  refine ⟨δ, hδ_pos, Filter.eventually_atTop.2 ⟨N₀, fun n hn G hfree hα3 => ?_⟩⟩
  have hn_2M : 2 * M ≤ n := le_trans (le_max_left _ _) hn
  have hm₀_le_n : m₀ ≤ n := le_trans hM_ge (by omega)
  have hcard_fin : m₀ ≤ Fintype.card (Fin n) := by simpa using hm₀_le_n
  obtain ⟨P, hequip, hm₀_le, hM_le, hPunif⟩ := szemeredi_regularity G hη_pos hcard_fin
  have hu_ge : ∀ u ∈ P.parts, (n : ℝ) / (2 * (M : ℝ)) ≤ (u.card : ℝ) := by
    intro u hu
    have hk_pos : 0 < P.parts.card := lt_of_lt_of_le hm₀_pos hm₀_le
    have hlo : n / P.parts.card ≤ u.card := by
      simpa [Finset.card_univ] using hequip.average_le_card_part hu
    have hlo2 : n / M ≤ n / P.parts.card := Nat.div_le_div_left hM_le hk_pos
    have hloM : n / M ≤ u.card := le_trans hlo2 hlo
    have hdiv : (n : ℝ) / (M : ℝ) - 1 ≤ ((n / M : ℕ) : ℝ) := by
      have hrem : n < (n / M + 1) * M := by
        have := Nat.div_add_mod n M
        have := Nat.mod_lt n hM_pos
        nlinarith
      have hremR : (n : ℝ) < (((n / M : ℕ) : ℝ) + 1) * (M : ℝ) := by exact_mod_cast hrem
      have hdiv' : (n : ℝ) / (M : ℝ) < ((n / M : ℕ) : ℝ) + 1 := (div_lt_iff₀ hM_posR).2 hremR
      linarith
    have hnR : 2 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2M
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (2 * (M : ℝ)) := (one_le_div (by positivity)).2 hnR
    have hloMR : ((n / M : ℕ) : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast hloM
    have hhalf : (n : ℝ) / (M : ℝ) - (n : ℝ) / (2 * (M : ℝ)) = (n : ℝ) / (2 * (M : ℝ)) := by ring
    linarith
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hδ3 : ∀ u ∈ P.parts, δ * n < (γ - η) ^ 2 * u.card := by
    intro u hu
    have h1 := hu_ge u hu
    have hsq_pos : 0 < (γ - η) ^ 2 := by rw [hγη_eq]; positivity
    have hlt : δ * (n : ℝ) < (γ - η) ^ 2 * ((n : ℝ) / (2 * (M : ℝ))) := by
      simp only [δ]
      have hstep : (γ - η) ^ 2 / (4 * (M : ℝ)) * (n : ℝ)
          = (γ - η) ^ 2 * ((n : ℝ) / (4 * (M : ℝ))) := by ring
      rw [hstep]
      have hfrac : (n : ℝ) / (4 * (M : ℝ)) < (n : ℝ) / (2 * (M : ℝ)) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact mul_lt_mul_of_pos_left hfrac hsq_pos
    exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h1 hsq_pos.le)
  have hsq_le_η : (γ - η) ^ 2 ≤ η := by
    rw [hγη_eq]
    simp only [η]
    nlinarith
  have hη_le_1mη : η ≤ 1 - η := by linarith
  have hδ2 : ∀ u ∈ P.parts, δ * n < η * u.card := by
    intro u hu
    have h3 := hδ3 u hu
    have hunn : (0 : ℝ) ≤ u.card := Nat.cast_nonneg _
    nlinarith
  have hδ1 : ∀ u ∈ P.parts, δ * n < (1 - η) * u.card := by
    intro u hu
    have h2 := hδ2 u hu
    have hunn : (0 : ℝ) ≤ u.card := Nat.cast_nonneg _
    nlinarith
  have hmain := edge_bound_from_partition G hfree hα3 P hequip hm₀_le hM_le hPunif
    hη_pos hηγ hη1 hm₀_pos hn_2M hδ1 hδ2 hδ3
  have hcoef : 1 / 12 + η + γ / 2 + 1 / (2 * (m₀ : ℝ)) ≤ 1 / 12 + ε' / 3 := by
    have hm₀_inv : 1 / (2 * (m₀ : ℝ)) ≤ ε' / 8 := by
      have hm₀R : (0 : ℝ) < m₀ := by exact_mod_cast hm₀_pos
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4 : 4 ≤ (m₀ : ℝ) * ε' := (div_le_iff₀ hε'_pos).1 hm₀_ge
      linarith only [h4]
    simp only [η, γ]
    linarith only [hm₀_inv]
  have hnm : (1 / 12 + ε' / 3) * ((n : ℝ) + (M : ℝ)) ^ 2 ≤ (1 / 12 + ε') * (n : ℝ) ^ 2 := by
    have hn_ge2 : (Nat.ceil (6 * (M : ℝ) / ε') + 4 * M + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
    have hn_geM : 6 * (M : ℝ) / ε' ≤ (n : ℝ) := by
      have h1 : 6 * (M : ℝ) / ε' ≤ (Nat.ceil (6 * (M : ℝ) / ε') : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (6 * (M : ℝ) / ε') : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (6 * (M : ℝ) / ε') ≤ n by omega)
      linarith only [h1, h2]
    have h6M : 6 * (M : ℝ) ≤ (n : ℝ) * ε' := (div_le_iff₀ hε'_pos).1 hn_geM
    have h4M : 4 * (M : ℝ) ≤ (n : ℝ) := by
      have : 4 * M ≤ n := by omega
      exact_mod_cast this
    have hMle : (M : ℝ) ≤ (n : ℝ) := by linarith only [h4M, hM_posR]
    have hMsq : (M : ℝ) ^ 2 ≤ (M : ℝ) * (n : ℝ) := by nlinarith only [hMle, hM_posR]
    have h1 : (1 / 12 + ε' / 3) * (2 * (M : ℝ) * (n : ℝ) + (M : ℝ) ^ 2)
        ≤ (5 / 12 : ℝ) * (3 * (M : ℝ) * (n : ℝ)) := by
      nlinarith only [hMsq, hε'_le1, hε'_pos, hM_posR, hn_pos]
    have h2 : (5 / 12 : ℝ) * (3 * (M : ℝ) * (n : ℝ)) ≤ (2 / 3 : ℝ) * ε' * (n : ℝ) ^ 2 := by
      nlinarith only [h6M, hn_pos]
    nlinarith only [h1, h2]
  calc
    (G.edgeFinset.card : ℝ)
        ≤ (1 / 12 + η + γ / 2 + 1 / (2 * (m₀ : ℝ))) * ((n : ℝ) + (M : ℝ)) ^ 2 := hmain
    _ ≤ (1 / 12 + ε' / 3) * ((n : ℝ) + (M : ℝ)) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ ≤ (1 / 12 + ε') * (n : ℝ) ^ 2 := hnm
    _ ≤ (1 / 12 + ε) * (n : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right (by linarith only [hε'_le]) (sq_nonneg _)

end Erdos533
