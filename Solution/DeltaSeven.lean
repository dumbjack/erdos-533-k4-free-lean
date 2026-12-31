module

public import Mathlib

open Filter SimpleGraph

namespace Erdos533

section Helpers

open scoped Classical

private abbrev Triple (r : ℕ) := Fin r × Fin r × Fin r

private def tripleDistinct {r : ℕ} (t : Triple r) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

private def memTriple {r : ℕ} (u : Fin r) (t : Triple r) : Prop :=
  u = t.1 ∨ u = t.2.1 ∨ u = t.2.2

private def allIn {r : ℕ} (Q : Finset (Fin r)) (t : Triple r) : Prop :=
  t.1 ∈ Q ∧ t.2.1 ∈ Q ∧ t.2.2 ∈ Q

private def twoIn {r : ℕ} (Q : Finset (Fin r)) (t : Triple r) : Prop :=
  (t.1 ∈ Q ∧ t.2.1 ∈ Q) ∨ (t.1 ∈ Q ∧ t.2.2 ∈ Q) ∨ (t.2.1 ∈ Q ∧ t.2.2 ∈ Q)

private lemma memTriple_two_imp_twoIn {r : ℕ} {Q : Finset (Fin r)} {t : Triple r}
    {u v : Fin r} (huv : u ≠ v) (huQ : u ∈ Q) (hvQ : v ∈ Q)
    (hu : memTriple u t) (hv : memTriple v t) : twoIn Q t := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨huQ, hvQ⟩
  · exact Or.inr (Or.inl ⟨huQ, hvQ⟩)
  · exact Or.inl ⟨hvQ, huQ⟩
  · exact absurd rfl huv
  · exact Or.inr (Or.inr ⟨huQ, hvQ⟩)
  · exact Or.inr (Or.inl ⟨hvQ, huQ⟩)
  · exact Or.inr (Or.inr ⟨hvQ, huQ⟩)
  · exact absurd rfl huv

private lemma card_allIn_le {r : ℕ} (Q : Finset (Fin r)) (hQ : Q.card = 4) :
    ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card ≤ 64 := by
  classical
  have hsub : (Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t) ⊆
      Q ×ˢ (Q ×ˢ Q) := by
    intro t ht
    have h := (Finset.mem_filter.mp ht).2
    simp only [Finset.mem_product]
    exact ⟨h.1, h.2.1, h.2.2⟩
  calc ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card
      ≤ (Q ×ˢ (Q ×ˢ Q)).card := Finset.card_le_card hsub
    _ = Q.card * (Q.card * Q.card) := by simp [Finset.card_product]
    _ = 64 := by rw [hQ]

private lemma card_twoIn_le {r : ℕ} (Q : Finset (Fin r)) (hQ : Q.card = 4) :
    ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card ≤ 48 * r := by
  classical
  let A1 : Finset (Triple r) := Q ×ˢ (Q ×ˢ Finset.univ)
  let A2 : Finset (Triple r) := Q ×ˢ (Finset.univ ×ˢ Q)
  let A3 : Finset (Triple r) := Finset.univ ×ˢ (Q ×ˢ Q)
  have hsub : (Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t) ⊆
      A1 ∪ (A2 ∪ A3) := by
    intro t ht
    rcases (Finset.mem_filter.mp ht).2 with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
    · exact Finset.mem_union_left _ (by simp [A1, h1, h2])
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [A2, h1, h3]))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [A3, h2, h3]))
  have h1 : A1.card = 16 * r := by simp [A1, Finset.card_product, hQ]; ring
  have h2 : A2.card = 16 * r := by simp [A2, Finset.card_product, hQ]; ring
  have h3 : A3.card = 16 * r := by simp [A3, Finset.card_product, hQ]; ring
  calc ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card
      ≤ (A1 ∪ (A2 ∪ A3)).card := Finset.card_le_card hsub
    _ ≤ A1.card + (A2 ∪ A3).card := Finset.card_union_le _ _
    _ ≤ A1.card + (A2.card + A3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ = 48 * r := by rw [h1, h2, h3]; ring

private lemma card_goodTriples_eq {r : ℕ} (S : Finset (Fin r)) :
    ((Finset.univ : Finset (Triple r)).filter
      (fun t => tripleDistinct t ∧ allIn S t)).card =
      S.card * (S.card - 1) * (S.card - 2) := by
  classical
  let G : Finset (Triple r) :=
    (Finset.univ : Finset (Triple r)).filter (fun t => tripleDistinct t ∧ allIn S t)
  have hG_mem : ∀ t : Triple r, t ∈ G ↔ tripleDistinct t ∧ allIn S t := by
    intro t; simp [G]
  have hcard : G.card = ∑ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card := by
    have hbij : G = S.biUnion (fun a => (S.erase a).biUnion (fun b =>
        ((S.erase a).erase b).image (fun c => (a, b, c)))) := by
      ext ⟨a, b, c⟩
      rw [hG_mem]
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq,
        tripleDistinct, allIn]
      constructor
      · rintro ⟨⟨hab, hac, hbc⟩, ha, hb, hc⟩
        exact ⟨a, ha, b, ⟨hab.symm, hb⟩, c, ⟨hbc.symm, hac.symm, hc⟩, rfl, rfl, rfl⟩
      · rintro ⟨a', ha', b', ⟨hba, hb'⟩, c', ⟨hcb, hca, hc'⟩, rfl, rfl, rfl⟩
        exact ⟨⟨hba.symm, hca.symm, hcb.symm⟩, ha', hb', hc'⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ => ?_
        apply Finset.card_image_of_injective
        intro c₁ c₂ h; simpa using h
      · intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    · intro a₁ _ a₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
      rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard]
  have hinner : ∀ a ∈ S, ∀ b ∈ S.erase a, ((S.erase a).erase b).card = S.card - 2 := by
    intro a ha b hb
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    omega
  calc ∑ a ∈ S, ∑ b ∈ S.erase a, ((S.erase a).erase b).card
      = ∑ a ∈ S, ∑ _b ∈ S.erase a, (S.card - 2) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hinner a ha b hb
    _ = ∑ a ∈ S, (S.erase a).card * (S.card - 2) := by simp
    _ = ∑ _a ∈ S, (S.card - 1) * (S.card - 2) :=
        Finset.sum_congr rfl fun a ha => by rw [Finset.card_erase_of_mem ha]
    _ = S.card * (S.card - 1) * (S.card - 2) := by simp [mul_assoc]

/-- Exact count of functions `ω : Fin M → α` satisfying `P i (ω i)` for every `i`. -/
private lemma card_filter_pi_all {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : Fin M → α → Prop) [∀ i, DecidablePred (P i)] :
    ((Finset.univ : Finset (Fin M → α)).filter (fun ω => ∀ i, P i (ω i))).card =
      ∏ i : Fin M, ((Finset.univ : Finset α).filter (fun a => P i a)).card := by
  have heq : ((Finset.univ : Finset (Fin M → α)).filter (fun ω => ∀ i, P i (ω i))).card =
      Fintype.card (∀ i : Fin M, {a : α // P i a}) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ω i => ⟨ω.1 i, (Finset.mem_filter.mp ω.2).2 i⟩
        invFun := fun f => ⟨fun i => (f i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (f i).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]

/-- Upper bound on the number of `ω : Fin M → Triple r` where a subset `I` of indices
each satisfy a predicate `P i (ω i)`. -/
private lemma card_filter_pi_subset {M r : ℕ} (I : Finset (Fin M))
    (P : Fin M → Triple r → Prop) [∀ i, DecidablePred (P i)] :
    ((Finset.univ : Finset (Fin M → Triple r)).filter (fun ω => ∀ i ∈ I, P i (ω i))).card =
      (∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card) *
        (r ^ 3) ^ (M - I.card) := by
  classical
  let Q : Fin M → Triple r → Prop := fun i t => if i ∈ I then P i t else True
  have h1 : ((Finset.univ : Finset (Fin M → Triple r)).filter (fun ω => ∀ i ∈ I, P i (ω i))) =
      (Finset.univ : Finset (Fin M → Triple r)).filter (fun ω => ∀ i, Q i (ω i)) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q]
    constructor
    · intro h i; split_ifs with hi
      · exact h i hi
    · intro h i hi
      simpa [hi] using h i
  rw [h1, card_filter_pi_all Q]
  rw [← Finset.prod_mul_prod_compl I]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Q, hi]
  · calc ∏ i ∈ Iᶜ, ((Finset.univ : Finset (Triple r)).filter (fun t => Q i t)).card
        = ∏ _i ∈ Iᶜ, r ^ 3 := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hni : i ∉ I := Finset.mem_compl.mp hi
          simp [Q, hni, Triple, Fintype.card_prod, Fintype.card_fin]; ring
      _ = (r ^ 3) ^ Iᶜ.card := by simp
      _ = (r ^ 3) ^ (M - I.card) := by
          rw [Finset.card_compl, Fintype.card_fin]

/-- Graph formed by taking the union of all triangles from non-degenerate triples of `ω`. -/
private def toGraph {M r : ℕ} (ω : Fin M → Triple r) : SimpleGraph (Fin r) where
  Adj u v := u ≠ v ∧ ∃ i : Fin M, tripleDistinct (ω i) ∧ memTriple u (ω i) ∧ memTriple v (ω i)
  symm := ⟨fun _ _ ⟨hne, i, hd, hu, hv⟩ => ⟨hne.symm, i, hd, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- If a 4-set `Q` forms a `K₄` in `toGraph ω`, then one of the three minimal covering
patterns `(2,0)`, `(1,3)`, or `(0,6)` occurs among the indices of `ω`. -/
private lemma k4_pattern {M r : ℕ} (ω : Fin M → Triple r)
    (Q : Finset (Fin r)) (hQ : Q.card = 4)
    (hclique : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v) :
    (∃ i₁ i₂ : Fin M, i₁ ≠ i₂ ∧ allIn Q (ω i₁) ∧ allIn Q (ω i₂)) ∨
    (∃ i₀ j₁ j₂ j₃ : Fin M,
      [i₀, j₁, j₂, j₃].Nodup ∧
      allIn Q (ω i₀) ∧ twoIn Q (ω j₁) ∧ twoIn Q (ω j₂) ∧ twoIn Q (ω j₃)) ∨
    (∃ j : Fin 6 → Fin M, Function.Injective j ∧ ∀ k : Fin 6, twoIn Q (ω (j k))) := by
  classical
  -- Helper: given an index i with `tripleDistinct (ω i)` that is NOT `allIn Q`,
  -- it can cover at most one unordered pair of distinct vertices in Q.
  have huniq_edge : ∀ i : Fin M, tripleDistinct (ω i) → ¬ allIn Q (ω i) →
      ∀ u₁ v₁ u₂ v₂ : Fin r,
        u₁ ∈ Q → v₁ ∈ Q → u₁ ≠ v₁ → memTriple u₁ (ω i) → memTriple v₁ (ω i) →
        u₂ ∈ Q → v₂ ∈ Q → u₂ ≠ v₂ → memTriple u₂ (ω i) → memTriple v₂ (ω i) →
        ({u₁, v₁} : Finset (Fin r)) = {u₂, v₂} := by
    intro i hd hnot u₁ v₁ u₂ v₂ hu₁ hv₁ hne₁ hm₁ hn₁ hu₂ hv₂ hne₂ hm₂ hn₂
    by_contra hne_set
    have hthird : ∃ w ∈ ({u₂, v₂} : Finset (Fin r)), w ∉ ({u₁, v₁} : Finset (Fin r)) := by
      by_contra hall
      push Not at hall
      have hsub : ({u₂, v₂} : Finset (Fin r)) ⊆ {u₁, v₁} := hall
      have hc1 : ({u₁, v₁} : Finset (Fin r)).card = 2 := Finset.card_pair hne₁
      have hc2 : ({u₂, v₂} : Finset (Fin r)).card = 2 := Finset.card_pair hne₂
      exact hne_set (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨w, hw2, hw1⟩ := hthird
    have hwQ : w ∈ Q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl <;> assumption
    have hmw : memTriple w (ω i) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw1
    -- Now u₁, v₁, w are 3 distinct elements of Q all belonging to `ω i`
    apply hnot
    rcases hm₁ with rfl | rfl | rfl <;>
    rcases hn₁ with rfl | rfl | rfl <;>
    rcases hmw with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne₁
    | exact absurd rfl hw1.1
    | exact absurd rfl hw1.2
    | exact ⟨by assumption, by assumption, by assumption⟩
  -- Enumerate the 4 elements of Q
  obtain ⟨eQ⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, hQ]; simp :
    Fintype.card Q = Fintype.card (Fin 4))
  let q : Fin 4 → Fin r := fun k => (eQ.symm k).1
  have hqQ : ∀ k, q k ∈ Q := fun k => (eQ.symm k).2
  have hq_inj : Function.Injective q := fun a b h => eQ.symm.injective (Subtype.ext h)
  -- Enumerate the 6 unordered edges of Q
  let edgePairs : Fin 6 → Fin 4 × Fin 4 :=
    ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hedge_ne : ∀ k : Fin 6, q (edgePairs k).1 ≠ q (edgePairs k).2 := by
    intro k h
    have := hq_inj h
    fin_cases k <;> simp [edgePairs] at this
  have hedge_set_inj : Function.Injective (fun k : Fin 6 =>
      ({q (edgePairs k).1, q (edgePairs k).2} : Finset (Fin r))) := by
    intro k₁ k₂ h
    dsimp only at h
    have hmem : ∀ a b : Fin 4,
        q a ∈ ({q (edgePairs k₂).1, q (edgePairs k₂).2} : Finset (Fin r)) →
        a = (edgePairs k₂).1 ∨ a = (edgePairs k₂).2 := by
      intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ha | ha
      · exact Or.inl (hq_inj ha)
      · exact Or.inr (hq_inj ha)
    have h1 : (edgePairs k₁).1 = (edgePairs k₂).1 ∨ (edgePairs k₁).1 = (edgePairs k₂).2 := by
      apply hmem (edgePairs k₁).1 (edgePairs k₁).2
      rw [← h]; simp
    have h2 : (edgePairs k₁).2 = (edgePairs k₂).1 ∨ (edgePairs k₁).2 = (edgePairs k₂).2 := by
      apply hmem (edgePairs k₁).2 (edgePairs k₁).1
      rw [← h]; simp
    fin_cases k₁ <;> fin_cases k₂ <;> simp [edgePairs] at h1 h2 ⊢
  -- Choose an index covering each of the 6 edges
  have hcov : ∀ k : Fin 6, ∃ i : Fin M,
      tripleDistinct (ω i) ∧ memTriple (q (edgePairs k).1) (ω i) ∧ memTriple (q (edgePairs k).2) (ω i) :=
    fun k => (hclique _ (hqQ _) _ (hqQ _) (hedge_ne k)).2
  choose f hf_dist hf_1 hf_2 using hcov
  have hf_two : ∀ k : Fin 6, twoIn Q (ω (f k)) := fun k =>
    memTriple_two_imp_twoIn (hedge_ne k) (hqQ _) (hqQ _) (hf_1 k) (hf_2 k)
  by_cases hA : ∃ i₁ i₂ : Fin M, i₁ ≠ i₂ ∧ allIn Q (ω i₁) ∧ allIn Q (ω i₂)
  · exact Or.inl hA
  push Not at hA
  by_cases hB : ∃ i₀ : Fin M, allIn Q (ω i₀)
  · obtain ⟨i₀, hi₀⟩ := hB
    right; left
    let good : Finset (Fin 6) := Finset.univ.filter (fun k => f k ≠ i₀)
    have hnot_all : ∀ k ∈ good, ¬ allIn Q (ω (f k)) := by
      intro k hk h
      exact hA (f k) i₀ (Finset.mem_filter.mp hk).2 h hi₀
    have hf_inj_good : Set.InjOn f (good : Set (Fin 6)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      apply hedge_set_inj
      exact huniq_edge (f k₁) (hf_dist k₁) (hnot_all k₁ hk₁)
        (q (edgePairs k₁).1) (q (edgePairs k₁).2)
        (q (edgePairs k₂).1) (q (edgePairs k₂).2)
        (hqQ _) (hqQ _) (hedge_ne k₁) (hf_1 k₁) (hf_2 k₁)
        (hqQ _) (hqQ _) (hedge_ne k₂) (heq ▸ hf_1 k₂) (heq ▸ hf_2 k₂)
    -- At most 3 edges are covered by i₀
    let bad : Finset (Fin 6) := Finset.univ.filter (fun k => f k = i₀)
    have hbad_le : bad.card ≤ 3 := by
      -- Map each k ∈ bad to the pair of distinct coordinates in ω i₀; actually simpler:
      -- `i₀` has at most 3 distinct elements, so at most 3 pairs of elements of `Q` are subsets of `ω i₀`.
      let T : Finset (Fin r) := {(ω i₀).1, (ω i₀).2.1, (ω i₀).2.2}
      have hT_card : T.card ≤ 3 := by
        calc T.card ≤ ({(ω i₀).2.1, (ω i₀).2.2} : Finset (Fin r)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({(ω i₀).2.2} : Finset (Fin r)).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have hsub : bad.image (fun k => ({q (edgePairs k).1, q (edgePairs k).2} : Finset (Fin r))) ⊆
          T.powersetCard 2 := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
        have hfk : f k = i₀ := (Finset.mem_filter.mp hk).2
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (hedge_ne k)⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        have hmx : memTriple x (ω i₀) := by
          rcases hx with rfl | rfl
          · exact hfk ▸ hf_1 k
          · exact hfk ▸ hf_2 k
        simpa [T, memTriple] using hmx
      have h1 : (bad.image (fun k => ({q (edgePairs k).1, q (edgePairs k).2} : Finset (Fin r)))).card =
          bad.card := Finset.card_image_of_injective _ hedge_set_inj
      rw [← h1]
      calc (bad.image (fun k => ({q (edgePairs k).1, q (edgePairs k).2} : Finset (Fin r)))).card
          ≤ (T.powersetCard 2).card := Finset.card_le_card hsub
        _ = T.card.choose 2 := Finset.card_powersetCard 2 T
        _ ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 hT_card
        _ = 3 := by decide
    have hsum : good.card + bad.card = 6 := by
      rw [← Finset.card_union_of_disjoint]
      · have : good ∪ bad = Finset.univ := by
          ext k; simp only [good, bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
        rw [this, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro k h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hgood_ge : 3 ≤ good.card := by omega
    obtain ⟨sub, hsub_good, hsub_card⟩ := Finset.exists_subset_card_eq hgood_ge
    obtain ⟨e3⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, hsub_card]; simp :
      Fintype.card sub = Fintype.card (Fin 3))
    let k1 := (e3.symm 0).1
    let k2 := (e3.symm 1).1
    let k3 := (e3.symm 2).1
    have hk_ne : ∀ a b : Fin 3, a ≠ b → (e3.symm a).1 ≠ (e3.symm b).1 := fun a b hab h =>
      hab (e3.symm.injective (Subtype.ext h))
    have hk_mem : ∀ a : Fin 3, (e3.symm a).1 ∈ good := fun a => hsub_good (e3.symm a).2
    have hne0 : ∀ a : Fin 3, i₀ ≠ f (e3.symm a).1 := fun a h =>
      (Finset.mem_filter.mp (hk_mem a)).2 h.symm
    have hne_f : ∀ a b : Fin 3, a ≠ b → f (e3.symm a).1 ≠ f (e3.symm b).1 := fun a b hab h =>
      hk_ne a b hab (hf_inj_good (hk_mem a) (hk_mem b) h)
    refine ⟨i₀, f k1, f k2, f k3, ?_, hi₀, hf_two k1, hf_two k2, hf_two k3⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hne0 0, hne0 1, hne0 2⟩, ⟨hne_f 0 1 (by decide), hne_f 0 2 (by decide)⟩, hne_f 1 2 (by decide), fun h => h.elim⟩
  · push Not at hB
    right; right
    refine ⟨f, ?_, hf_two⟩
    intro k₁ k₂ heq
    apply hedge_set_inj
    exact huniq_edge (f k₁) (hf_dist k₁) (hB (f k₁))
      (q (edgePairs k₁).1) (q (edgePairs k₁).2)
      (q (edgePairs k₂).1) (q (edgePairs k₂).2)
      (hqQ _) (hqQ _) (hedge_ne k₁) (hf_1 k₁) (hf_2 k₁)
      (hqQ _) (hqQ _) (hedge_ne k₂) (heq ▸ hf_1 k₂) (heq ▸ hf_2 k₂)

set_option maxHeartbeats 800000 in
/-- **Key finite probabilistic lemma** (Erdős–Rogers style via i.i.d. random triples
and `K₄` vertex deletion): for every `η > 0`, there exist `r ≥ 1` and a `K₄`-free graph
`H₀` on `Fin r` in which every triangle-free vertex set has size at most `η * r`. -/
private lemma exists_K4_free_small_triFree (η : ℝ) (hη : 0 < η) :
    ∃ (r : ℕ) (_ : 1 ≤ r) (H₀ : SimpleGraph (Fin r)),
      H₀.CliqueFree 4 ∧
      ∀ S : Finset (Fin r), H₀.CliqueFreeOn (S : Set (Fin r)) 3 → (S.card : ℝ) ≤ η * r := by
  classical
  set η' : ℝ := min (η / 2) (1 / 2)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'_le_half : η' ≤ η / 2 := min_le_left _ _
  have hη'_le_one : η' ≤ 1 / 2 := min_le_right _ _
  set c : ℕ := Nat.ceil (4 / η' ^ 3)
  have hc_pos : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h1 : (4 : ℝ) / η' ^ 3 ≤ (c : ℝ) := Nat.le_ceil _
    rw [h0] at h1
    have h2 : (0 : ℝ) < 4 / η' ^ 3 := by positivity
    linarith)
  have hc_bound : 4 ≤ (c : ℝ) * η' ^ 3 := by
    have h1 : 4 / η' ^ 3 ≤ (c : ℝ) := Nat.le_ceil _
    have h2 : (0 : ℝ) < η' ^ 3 := by positivity
    calc (4 : ℝ) = (4 / η' ^ 3) * η' ^ 3 := by field_simp
      _ ≤ (c : ℝ) * η' ^ 3 := mul_le_mul_of_nonneg_right h1 h2.le
  -- Choose r sufficiently large (pure natural-number threshold)
  set r : ℕ := max (Nat.ceil (6 / η')) (200000 * c ^ 4)
  have hr_pos : 1 ≤ r := by
    have : 200000 ≤ 200000 * c ^ 4 := by
      have : 1 ≤ c ^ 4 := Nat.one_le_pow 4 c hc_pos
      omega
    exact le_trans (by omega : 1 ≤ 200000 * c ^ 4) (le_max_right _ _)
  have hr_ge_c4 : 200000 * c ^ 4 ≤ r := le_max_right _ _
  have hr_ge_eta : 6 ≤ η' * (r : ℝ) := by
    have h1 : 6 / η' ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    calc (6 : ℝ) = η' * (6 / η') := by field_simp
      _ ≤ η' * r := mul_le_mul_of_nonneg_left h1 hη'_pos.le
  set M : ℕ := c * r
  let Ω := Fin M → Triple r
  have hΩ_card : Fintype.card Ω = (r ^ 3) ^ M := by
    simp [Ω, Triple, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
    ring
  have hΩ_pos : 0 < Fintype.card Ω := by rw [hΩ_card]; positivity
  -- Bad event 1: exists triangle-free subset S with |S| ≥ η' * r
  let badTriSet : Finset Ω :=
    Finset.univ.filter (fun ω => ∃ S : Finset (Fin r),
      η' * (r : ℝ) ≤ (S.card : ℝ) ∧ (toGraph ω).CliqueFreeOn (S : Set (Fin r)) 3)
  have hbadTri_bound : 2 * badTriSet.card < Fintype.card Ω := by
    let perS (S : Finset (Fin r)) : Finset Ω :=
      Finset.univ.filter (fun ω => ∀ i : Fin M, ¬ (tripleDistinct (ω i) ∧ allIn S (ω i)))
    have hsub : badTriSet ⊆ (Finset.univ.filter (fun S : Finset (Fin r) =>
        η' * (r : ℝ) ≤ (S.card : ℝ))).biUnion perS := by
      intro ω hω
      obtain ⟨S, hScard, htf⟩ := (Finset.mem_filter.mp hω).2
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScard⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ⟨hd, ha⟩ => ?_⟩
      let t : Finset (Fin r) := {(ω i).1, (ω i).2.1, (ω i).2.2}
      have ht_sub : (t : Set (Fin r)) ⊆ (S : Set (Fin r)) := by
        intro x hx
        simp only [t, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha.1
        · exact ha.2.1
        · exact ha.2.2
      have ht_card : t.card = 3 := by
        have h1 : (ω i).1 ∉ ({(ω i).2.1, (ω i).2.2} : Finset (Fin r)) := by
          simp [hd.1, hd.2.1]
        have h2 : (ω i).2.1 ≠ (ω i).2.2 := hd.2.2
        simp [t, h1, h2]
      exact htf ht_sub ⟨fun x hx y hy hxy => ⟨hxy, i, hd, by simpa [t, memTriple] using hx, by simpa [t, memTriple] using hy⟩, ht_card⟩
    have hperS_bound : ∀ S : Finset (Fin r), η' * (r : ℝ) ≤ (S.card : ℝ) →
        ((perS S).card : ℝ) ≤ Real.exp (-2 * (r : ℝ)) * (Fintype.card Ω : ℝ) := by
      intro S hScard
      have hcard_perS : (perS S).card =
          (r ^ 3 - S.card * (S.card - 1) * (S.card - 2)) ^ M := by
        dsimp only [perS]
        rw [card_filter_pi_all (fun _ t => ¬ (tripleDistinct t ∧ allIn S t))]
        have hterm : ((Finset.univ : Finset (Triple r)).filter
            (fun t => ¬ (tripleDistinct t ∧ allIn S t))).card =
            r ^ 3 - S.card * (S.card - 1) * (S.card - 2) := by
          have htot : ((Finset.univ : Finset (Triple r)).filter (fun t => tripleDistinct t ∧ allIn S t)).card +
              ((Finset.univ : Finset (Triple r)).filter (fun t => ¬ (tripleDistinct t ∧ allIn S t))).card =
              (Finset.univ : Finset (Triple r)).card := Finset.card_filter_add_card_filter_not _
          have huniv : (Finset.univ : Finset (Triple r)).card = r ^ 3 := by
            simp [Triple, Fintype.card_prod, Fintype.card_fin]; ring
          have hg := card_goodTriples_eq S
          omega
        calc ∏ i : Fin M, ((Finset.univ : Finset (Triple r)).filter
              (fun t => ¬ (tripleDistinct t ∧ allIn S t))).card
            = ∏ _i : Fin M, (r ^ 3 - S.card * (S.card - 1) * (S.card - 2)) :=
              Finset.prod_congr rfl fun _ _ => hterm
          _ = (r ^ 3 - S.card * (S.card - 1) * (S.card - 2)) ^ M := by simp
      rw [hcard_perS, hΩ_card]
      have hs6 : (6 : ℝ) ≤ (S.card : ℝ) := hr_ge_eta.trans hScard
      have hsub_le : S.card * (S.card - 1) * (S.card - 2) ≤ r ^ 3 := by
        have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
        have h1 : S.card - 1 ≤ r := by omega
        have h2 : S.card - 2 ≤ r := by omega
        calc S.card * (S.card - 1) * (S.card - 2)
            ≤ r * r * r := Nat.mul_le_mul (Nat.mul_le_mul hle h1) h2
          _ = r ^ 3 := by ring
      have hs_prod_ge : η' ^ 3 * (r : ℝ) ^ 3 / 2 ≤
          ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) := by
        have hs_nat : 6 ≤ S.card := by exact_mod_cast hs6
        have hcast : ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) =
            (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        have hhalf : (S.card : ℝ) ^ 3 / 2 ≤
            (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
          nlinarith [sq_nonneg (S.card : ℝ)]
        have hpow : (η' * (r : ℝ)) ^ 3 ≤ (S.card : ℝ) ^ 3 := by
          gcongr
        nlinarith [show (η' * (r : ℝ)) ^ 3 = η' ^ 3 * (r : ℝ) ^ 3 by ring]
      have hr3_pos : (0 : ℝ) < (r : ℝ) ^ 3 := by positivity
      have hratio_le : ((r ^ 3 - S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) ≤
          Real.exp (- η' ^ 3 / 2) * (r : ℝ) ^ 3 := by
        rw [Nat.cast_sub hsub_le]
        push_cast
        have h1 : 1 - ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3 ≤
            Real.exp (- (((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3)) := by
          linarith [Real.add_one_le_exp (- (((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3))]
        have h2 : - (((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3) ≤
            - η' ^ 3 / 2 := by
          have : η' ^ 3 / 2 ≤ ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3 := by
            rw [le_div_iff₀ hr3_pos]; linarith
          linarith
        have h3 := h1.trans (Real.exp_le_exp.mpr h2)
        have h4 := mul_le_mul_of_nonneg_right h3 hr3_pos.le
        have hlhs : (1 - ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) / (r : ℝ) ^ 3) * (r : ℝ) ^ 3 =
            (r : ℝ) ^ 3 - ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) := by
          field_simp
        have hcast_eq : ((S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) =
            (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ((S.card - 2 : ℕ) : ℝ) := by
          push_cast; rfl
        rw [← hcast_eq]
        linarith
      calc (((r ^ 3 - S.card * (S.card - 1) * (S.card - 2)) ^ M : ℕ) : ℝ)
          = ((r ^ 3 - S.card * (S.card - 1) * (S.card - 2) : ℕ) : ℝ) ^ M := by push_cast; rfl
        _ ≤ (Real.exp (- η' ^ 3 / 2) * (r : ℝ) ^ 3) ^ M := by gcongr
        _ = Real.exp ((M : ℝ) * (- η' ^ 3 / 2)) * (((r ^ 3) ^ M : ℕ) : ℝ) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
        _ ≤ Real.exp (-2 * (r : ℝ)) * (((r ^ 3) ^ M : ℕ) : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply Real.exp_le_exp.mpr
            have hM : (M : ℝ) = (c : ℝ) * (r : ℝ) := by simp [M]
            rw [hM]
            nlinarith
    have hsum_real : (badTriSet.card : ℝ) ≤
        (2 : ℝ) ^ r * Real.exp (-2 * (r : ℝ)) * (Fintype.card Ω : ℝ) := by
      calc (badTriSet.card : ℝ)
          ≤ (((Finset.univ.filter (fun S : Finset (Fin r) =>
              η' * (r : ℝ) ≤ (S.card : ℝ))).biUnion perS).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin r) =>
              η' * (r : ℝ) ≤ (S.card : ℝ)), ((perS S).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin r) =>
              η' * (r : ℝ) ≤ (S.card : ℝ)),
              (Real.exp (-2 * (r : ℝ)) * (Fintype.card Ω : ℝ)) :=
            Finset.sum_le_sum fun S hS => hperS_bound S (Finset.mem_filter.mp hS).2
        _ ≤ ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) *
              (Real.exp (-2 * (r : ℝ)) * (Fintype.card Ω : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_filter_le _ _
        _ = (2 : ℝ) ^ r * Real.exp (-2 * (r : ℝ)) * (Fintype.card Ω : ℝ) := by
            simp [Fintype.card_finset, mul_assoc]
    have h2e : (2 : ℝ) ^ r * Real.exp (-2 * (r : ℝ)) < 1 / 2 := by
      have he2 : (4 : ℝ) < Real.exp 2 := by
        have h1 : (2.718281828 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have hbase : (2 : ℝ) * Real.exp (-2) < 1 / 2 := by
        have : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
        rw [this]
        have he2_pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
        field_simp
        linarith
      calc (2 : ℝ) ^ r * Real.exp (-2 * (r : ℝ))
          = (2 * Real.exp (-2)) ^ r := by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        _ ≤ (2 * Real.exp (-2)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) hr_pos
        _ < 1 / 2 := by simpa using hbase
    have hlt_real : 2 * (badTriSet.card : ℝ) < (Fintype.card Ω : ℝ) := by
      have hΩr : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ_pos
      nlinarith
    exact_mod_cast hlt_real
  -- Bad event 2: number of K₄ copies exceeds 10000 * c²
  let k4Count (ω : Ω) : ℕ :=
    ((Finset.univ : Finset (Fin r)).powersetCard 4).filter
      (fun Q => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v) |>.card
  let badK4Set : Finset Ω := Finset.univ.filter (fun ω => 10000 * c ^ 2 < k4Count ω)
  -- Expected number of K₄'s bounded by 5000 * c²
  have hsum_k4 : (∑ ω : Ω, (k4Count ω : ℝ)) ≤ 5000 * (c : ℝ) ^ 2 * (Fintype.card Ω : ℝ) := by
    have hswap : (∑ ω : Ω, k4Count ω) =
        ∑ Q ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
          ((Finset.univ : Finset Ω).filter
            (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)).card := by
      simp only [k4Count, Finset.card_filter]
      exact Finset.sum_comm
    have hQ_bound : ∀ Q ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
        (((Finset.univ : Finset Ω).filter
          (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)).card : ℝ) ≤
          (4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4 +
           64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5 +
           48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ) := by
      intro Q hQmem
      have hQ : Q.card = 4 := (Finset.mem_powersetCard.mp hQmem).2
      have hcA := card_allIn_le Q hQ
      have hcB := card_twoIn_le Q hQ
      let E1 : Finset Ω := ((Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)).biUnion
        (fun p => Finset.univ.filter (fun ω => allIn Q (ω p.1) ∧ allIn Q (ω p.2)))
      let E2 : Finset Ω := ((Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).filter
        (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup)).biUnion
        (fun p => Finset.univ.filter (fun ω =>
          allIn Q (ω p.1) ∧ twoIn Q (ω p.2.1) ∧ twoIn Q (ω p.2.2.1) ∧ twoIn Q (ω p.2.2.2)))
      let E3 : Finset Ω := ((Finset.univ : Finset (Fin 6 → Fin M)).filter Function.Injective).biUnion
        (fun j => Finset.univ.filter (fun ω => ∀ k : Fin 6, twoIn Q (ω (j k))))
      have hsub : (Finset.univ : Finset Ω).filter
          (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v) ⊆ E1 ∪ (E2 ∪ E3) := by
        intro ω hω
        rcases k4_pattern ω Q hQ (Finset.mem_filter.mp hω).2 with
          ⟨i₁, i₂, hne, h1, h2⟩ | ⟨i₀, j₁, j₂, j₃, hnd, h0, h1, h2, h3⟩ | ⟨j, hinj, hj⟩
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨(i₀, j₁, j₂, j₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2, h3⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩))
      have hM_ge : 200000 ≤ M := by
        have h1c4 : 1 ≤ c ^ 4 := Nat.one_le_pow 4 c hc_pos
        have hr200k : 200000 ≤ r := le_trans (by
          calc 200000 = 200000 * 1 := (Nat.mul_one _).symm
            _ ≤ 200000 * c ^ 4 := Nat.mul_le_mul_left _ h1c4) hr_ge_c4
        calc 200000 = 1 * 200000 := (Nat.one_mul _).symm
          _ ≤ c * r := Nat.mul_le_mul hc_pos hr200k
      have hE1_le : (E1.card : ℝ) ≤ (4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4) * (Fintype.card Ω : ℝ) := by
        have hterm : ∀ p : Fin M × Fin M, p.1 ≠ p.2 →
            (((Finset.univ : Finset Ω).filter (fun ω => allIn Q (ω p.1) ∧ allIn Q (ω p.2))).card : ℝ) ≤
              (64 : ℝ) ^ 2 / (r : ℝ) ^ 6 * (Fintype.card Ω : ℝ) := by
          intro p hne
          let I : Finset (Fin M) := {p.1, p.2}
          have hI_card : I.card = 2 := Finset.card_pair hne
          have hrew : (Finset.univ : Finset Ω).filter (fun ω => allIn Q (ω p.1) ∧ allIn Q (ω p.2)) =
              (Finset.univ : Finset Ω).filter (fun ω => ∀ i ∈ I, allIn Q (ω i)) := by
            ext ω; simp [I]
          rw [hrew, card_filter_pi_subset I (fun _ t => allIn Q t)]
          rw [hΩ_card]
          have hprod : (∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card) ≤ 64 ^ 2 := by
            calc ∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card
                ≤ ∏ _i ∈ I, 64 := by gcongr
              _ = 64 ^ 2 := by simp [hI_card]
          have hM2 : 2 ≤ M := by omega
          have hsplit : (((r ^ 3) ^ M : ℕ) : ℝ) = ((r : ℝ) ^ 3) ^ (M - 2) * (r : ℝ) ^ 6 := by
            have : M = (M - 2) + 2 := by omega
            conv_lhs => rw [this]
            rw [pow_add]; push_cast; ring
          have hprod_r : ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card : ℕ) : ℝ) ≤ 64 ^ 2 := by
            exact_mod_cast hprod
          have hcast_lhs : (((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card) * (r ^ 3) ^ (M - I.card) : ℕ) : ℝ) =
              ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 2) := by
            rw [hI_card]; push_cast; rfl
          rw [hcast_lhs, hsplit]
          calc ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => allIn Q t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 2)
              ≤ 64 ^ 2 * ((r : ℝ) ^ 3) ^ (M - 2) := mul_le_mul_of_nonneg_right hprod_r (by positivity)
            _ = (64 : ℝ) ^ 2 / (r : ℝ) ^ 6 * (((r : ℝ) ^ 3) ^ (M - 2) * (r : ℝ) ^ 6) := by field_simp
        have hidx_card : ((Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2)).card ≤ M ^ 2 := by
          calc _ ≤ (Finset.univ : Finset (Fin M × Fin M)).card := Finset.card_filter_le _ _
            _ = M ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin]; ring
        calc (E1.card : ℝ)
            ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2),
                (((Finset.univ : Finset Ω).filter (fun ω => allIn Q (ω p.1) ∧ allIn Q (ω p.2))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × Fin M)).filter (fun p => p.1 ≠ p.2),
                ((64 : ℝ) ^ 2 / (r : ℝ) ^ 6 * (Fintype.card Ω : ℝ)) :=
              Finset.sum_le_sum fun p hp => hterm p (Finset.mem_filter.mp hp).2
          _ ≤ (M : ℝ) ^ 2 * ((64 : ℝ) ^ 2 / (r : ℝ) ^ 6 * (Fintype.card Ω : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hidx_card
          _ = (4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4) * (Fintype.card Ω : ℝ) := by
              have hMr : (M : ℝ) = (c : ℝ) * (r : ℝ) := by simp [M]
              rw [hMr]; field_simp; ring
      have hE2_le : (E2.card : ℝ) ≤ (64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5) * (Fintype.card Ω : ℝ) := by
        have hterm : ∀ p : Fin M × Fin M × Fin M × Fin M, [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup →
            (((Finset.univ : Finset Ω).filter (fun ω =>
              allIn Q (ω p.1) ∧ twoIn Q (ω p.2.1) ∧ twoIn Q (ω p.2.2.1) ∧ twoIn Q (ω p.2.2.2))).card : ℝ) ≤
              (64 * (48 * (r : ℝ)) ^ 3) / (r : ℝ) ^ 12 * (Fintype.card Ω : ℝ) := by
          intro p hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
          obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnd
          let I : Finset (Fin M) := {p.1, p.2.1, p.2.2.1, p.2.2.2}
          let P : Fin M → Triple r → Prop := fun i t => if i = p.1 then allIn Q t else twoIn Q t
          have hI_card : I.card = 4 := by
            have hn1 : p.1 ∉ ({p.2.1, p.2.2.1, p.2.2.2} : Finset (Fin M)) := by simp [h01, h02, h03]
            have hn2 : p.2.1 ∉ ({p.2.2.1, p.2.2.2} : Finset (Fin M)) := by simp [h12, h13]
            simp [I, hn1, hn2, h23]
          have hrew : (Finset.univ : Finset Ω).filter (fun ω =>
              allIn Q (ω p.1) ∧ twoIn Q (ω p.2.1) ∧ twoIn Q (ω p.2.2.1) ∧ twoIn Q (ω p.2.2.2)) =
              (Finset.univ : Finset Ω).filter (fun ω => ∀ i ∈ I, P i (ω i)) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_insert,
              Finset.mem_singleton, P]
            constructor
            · rintro ⟨ha, hb, hc, hd⟩ i (rfl | rfl | rfl | rfl)
              · simpa using ha
              · simpa [Ne.symm h01] using hb
              · simpa [Ne.symm h02] using hc
              · simpa [Ne.symm h03] using hd
            · intro h
              refine ⟨by simpa using h p.1 (Or.inl rfl),
                      by simpa [Ne.symm h01] using h p.2.1 (Or.inr (Or.inl rfl)),
                      by simpa [Ne.symm h02] using h p.2.2.1 (Or.inr (Or.inr (Or.inl rfl))),
                      by simpa [Ne.symm h03] using h p.2.2.2 (Or.inr (Or.inr (Or.inr rfl)))⟩
          rw [hrew, card_filter_pi_subset I P, hΩ_card]
          have hprod : (∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card) ≤
              64 * (48 * r) ^ 3 := by
            have hp1 : p.1 ∈ I := by simp [I]
            have hI_erase : (I.erase p.1).card = 3 := by rw [Finset.card_erase_of_mem hp1, hI_card]
            rw [← Finset.mul_prod_erase I _ hp1]
            apply Nat.mul_le_mul
            · simpa [P] using hcA
            · calc ∏ i ∈ I.erase p.1, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card
                  ≤ ∏ _i ∈ I.erase p.1, (48 * r) := by
                    gcongr with i hi
                    have hne : i ≠ p.1 := Finset.ne_of_mem_erase hi
                    simpa [P, hne] using hcB
                _ = (48 * r) ^ 3 := by simp [hI_erase]
          have hM4 : 4 ≤ M := by omega
          have hsplit : (((r ^ 3) ^ M : ℕ) : ℝ) = ((r : ℝ) ^ 3) ^ (M - 4) * (r : ℝ) ^ 12 := by
            have : M = (M - 4) + 4 := by omega
            conv_lhs => rw [this]
            rw [pow_add]; push_cast; ring
          have hprod_r : ((∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card : ℕ) : ℝ) ≤
              64 * (48 * (r : ℝ)) ^ 3 := by exact_mod_cast hprod
          have hcast_lhs : (((∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card) * (r ^ 3) ^ (M - I.card) : ℕ) : ℝ) =
              ((∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 4) := by
            rw [hI_card]; push_cast; rfl
          rw [hcast_lhs, hsplit]
          calc ((∏ i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => P i t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 4)
              ≤ (64 * (48 * (r : ℝ)) ^ 3) * ((r : ℝ) ^ 3) ^ (M - 4) := mul_le_mul_of_nonneg_right hprod_r (by positivity)
            _ = (64 * (48 * (r : ℝ)) ^ 3) / (r : ℝ) ^ 12 * (((r : ℝ) ^ 3) ^ (M - 4) * (r : ℝ) ^ 12) := by field_simp
        have hidx_card : ((Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).filter
            (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup)).card ≤ M ^ 4 := by
          calc _ ≤ (Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).card := Finset.card_filter_le _ _
            _ = M ^ 4 := by simp [Fintype.card_prod, Fintype.card_fin]; ring
        calc (E2.card : ℝ)
            ≤ ∑ p ∈ (Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).filter
                (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup),
                (((Finset.univ : Finset Ω).filter (fun ω =>
                  allIn Q (ω p.1) ∧ twoIn Q (ω p.2.1) ∧ twoIn Q (ω p.2.2.1) ∧ twoIn Q (ω p.2.2.2))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ (Finset.univ : Finset (Fin M × Fin M × Fin M × Fin M)).filter
                (fun p => [p.1, p.2.1, p.2.2.1, p.2.2.2].Nodup),
                ((64 * (48 * (r : ℝ)) ^ 3) / (r : ℝ) ^ 12 * (Fintype.card Ω : ℝ)) :=
              Finset.sum_le_sum fun p hp => hterm p (Finset.mem_filter.mp hp).2
          _ ≤ (M : ℝ) ^ 4 * ((64 * (48 * (r : ℝ)) ^ 3) / (r : ℝ) ^ 12 * (Fintype.card Ω : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hidx_card
          _ = (64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5) * (Fintype.card Ω : ℝ) := by
              have hMr : (M : ℝ) = (c : ℝ) * (r : ℝ) := by simp [M]
              rw [hMr]; field_simp
      have hE3_le : (E3.card : ℝ) ≤ (48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ) := by
        have hterm : ∀ j : Fin 6 → Fin M, Function.Injective j →
            (((Finset.univ : Finset Ω).filter (fun ω => ∀ k : Fin 6, twoIn Q (ω (j k)))).card : ℝ) ≤
              (48 * (r : ℝ)) ^ 6 / (r : ℝ) ^ 18 * (Fintype.card Ω : ℝ) := by
          intro j hinj
          let I : Finset (Fin M) := Finset.univ.image j
          have hI_card : I.card = 6 := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
          have hrew : (Finset.univ : Finset Ω).filter (fun ω => ∀ k : Fin 6, twoIn Q (ω (j k))) =
              (Finset.univ : Finset Ω).filter (fun ω => ∀ i ∈ I, twoIn Q (ω i)) := by
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_image]
            constructor
            · rintro h i ⟨k, rfl⟩; exact h k
            · intro h k; exact h (j k) ⟨k, rfl⟩
          rw [hrew, card_filter_pi_subset I (fun _ t => twoIn Q t), hΩ_card]
          have hprod : (∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card) ≤
              (48 * r) ^ 6 := by
            calc ∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card
                ≤ ∏ _i ∈ I, (48 * r) := by gcongr
              _ = (48 * r) ^ 6 := by simp [hI_card]
          have hM6 : 6 ≤ M := by omega
          have hsplit : (((r ^ 3) ^ M : ℕ) : ℝ) = ((r : ℝ) ^ 3) ^ (M - 6) * (r : ℝ) ^ 18 := by
            have : M = (M - 6) + 6 := by omega
            conv_lhs => rw [this]
            rw [pow_add]; push_cast; ring
          have hprod_r : ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card : ℕ) : ℝ) ≤
              (48 * (r : ℝ)) ^ 6 := by exact_mod_cast hprod
          have hcast_lhs : (((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card) * (r ^ 3) ^ (M - I.card) : ℕ) : ℝ) =
              ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 6) := by
            rw [hI_card]; push_cast; rfl
          rw [hcast_lhs, hsplit]
          calc ((∏ _i ∈ I, ((Finset.univ : Finset (Triple r)).filter (fun t => twoIn Q t)).card : ℕ) : ℝ) * ((r : ℝ) ^ 3) ^ (M - 6)
              ≤ (48 * (r : ℝ)) ^ 6 * ((r : ℝ) ^ 3) ^ (M - 6) := mul_le_mul_of_nonneg_right hprod_r (by positivity)
            _ = (48 * (r : ℝ)) ^ 6 / (r : ℝ) ^ 18 * (((r : ℝ) ^ 3) ^ (M - 6) * (r : ℝ) ^ 18) := by field_simp
        have hidx_card : ((Finset.univ : Finset (Fin 6 → Fin M)).filter Function.Injective).card ≤ M ^ 6 := by
          calc _ ≤ (Finset.univ : Finset (Fin 6 → Fin M)).card := Finset.card_filter_le _ _
            _ = M ^ 6 := by simp [Fintype.card_pi, Fintype.card_fin]
        calc (E3.card : ℝ)
            ≤ ∑ j ∈ (Finset.univ : Finset (Fin 6 → Fin M)).filter Function.Injective,
                (((Finset.univ : Finset Ω).filter (fun ω => ∀ k : Fin 6, twoIn Q (ω (j k)))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin 6 → Fin M)).filter Function.Injective,
                ((48 * (r : ℝ)) ^ 6 / (r : ℝ) ^ 18 * (Fintype.card Ω : ℝ)) :=
              Finset.sum_le_sum fun j hj => hterm j (Finset.mem_filter.mp hj).2
          _ ≤ (M : ℝ) ^ 6 * ((48 * (r : ℝ)) ^ 6 / (r : ℝ) ^ 18 * (Fintype.card Ω : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hidx_card
          _ = (48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ) := by
              have hMr : (M : ℝ) = (c : ℝ) * (r : ℝ) := by simp [M]
              rw [hMr]; field_simp
      calc (((Finset.univ : Finset Ω).filter
            (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)).card : ℝ)
          ≤ ((E1 ∪ (E2 ∪ E3)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ (E1.card : ℝ) + ((E2.card : ℝ) + (E3.card : ℝ)) := by
            exact_mod_cast (Finset.card_union_le E1 (E2 ∪ E3)).trans
              (Nat.add_le_add_left (Finset.card_union_le E2 E3) _)
        _ ≤ (4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4 +
             64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5 +
             48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ) := by linarith
    have hpow_card : (((Finset.univ : Finset (Fin r)).powersetCard 4).card : ℝ) ≤ (r : ℝ) ^ 4 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hnat : r.choose 4 ≤ r ^ 4 := by
        calc r.choose 4
            ≤ Nat.factorial 4 * r.choose 4 := Nat.le_mul_of_pos_left _ (by decide)
          _ = r.descFactorial 4 := (Nat.descFactorial_eq_factorial_mul_choose r 4).symm
          _ ≤ r ^ 4 := Nat.descFactorial_le_pow r 4
      exact_mod_cast hnat
    have hcast_sum : (∑ ω : Ω, (k4Count ω : ℝ)) =
        ∑ Q ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
          (((Finset.univ : Finset Ω).filter
            (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)).card : ℝ) := by
      exact_mod_cast hswap
    rw [hcast_sum]
    calc ∑ Q ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
            (((Finset.univ : Finset Ω).filter
              (fun ω => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)).card : ℝ)
        ≤ ∑ _Q ∈ (Finset.univ : Finset (Fin r)).powersetCard 4,
            ((4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4 +
              64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5 +
              48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ)) :=
          Finset.sum_le_sum hQ_bound
      _ ≤ (r : ℝ) ^ 4 * ((4096 * (c : ℝ) ^ 2 / (r : ℝ) ^ 4 +
              64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ^ 5 +
              48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 6) * (Fintype.card Ω : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right hpow_card (by positivity)
      _ = (4096 * (c : ℝ) ^ 2 +
           64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) +
           48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 2) * (Fintype.card Ω : ℝ) := by
          field_simp
      _ ≤ 5000 * (c : ℝ) ^ 2 * (Fintype.card Ω : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hrr : (200000 * (c : ℝ) ^ 4) ≤ (r : ℝ) := by exact_mod_cast hr_ge_c4
          have hr_pos' : (0 : ℝ) < (r : ℝ) := by positivity
          have hc_pos' : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_pos
          have ht1 : 64 * 48 ^ 3 * (c : ℝ) ^ 4 / (r : ℝ) ≤ 400 * (c : ℝ) ^ 2 := by
            rw [div_le_iff₀ hr_pos']
            have hc4_le_6 : (c : ℝ) ^ 4 ≤ (c : ℝ) ^ 6 := pow_le_pow_right₀ hc_pos' (by omega)
            calc 64 * 48 ^ 3 * (c : ℝ) ^ 4
                ≤ 64 * 48 ^ 3 * (c : ℝ) ^ 6 := by gcongr
              _ ≤ (400 * 200000) * (c : ℝ) ^ 6 := by
                  have hnum : (64 : ℝ) * 48 ^ 3 ≤ 400 * 200000 := by norm_num
                  gcongr
              _ = 400 * (c : ℝ) ^ 2 * (200000 * (c : ℝ) ^ 4) := by ring
              _ ≤ 400 * (c : ℝ) ^ 2 * (r : ℝ) := by gcongr
          have ht2 : 48 ^ 6 * (c : ℝ) ^ 6 / (r : ℝ) ^ 2 ≤ 400 * (c : ℝ) ^ 2 := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (r : ℝ) ^ 2)]
            have hr2 : (200000 * (c : ℝ) ^ 4) ^ 2 ≤ (r : ℝ) ^ 2 := by gcongr
            have hc6_le_10 : (c : ℝ) ^ 6 ≤ (c : ℝ) ^ 10 := pow_le_pow_right₀ hc_pos' (by omega)
            calc 48 ^ 6 * (c : ℝ) ^ 6
                ≤ 48 ^ 6 * (c : ℝ) ^ 10 := by gcongr
              _ ≤ 400 * (c : ℝ) ^ 2 * (200000 * (c : ℝ) ^ 4) ^ 2 := by
                  have hnum : (48 : ℝ) ^ 6 ≤ 400 * 200000 ^ 2 := by norm_num
                  calc 48 ^ 6 * (c : ℝ) ^ 10
                      ≤ (400 * 200000 ^ 2) * (c : ℝ) ^ 10 := by gcongr
                    _ = 400 * (c : ℝ) ^ 2 * (200000 * (c : ℝ) ^ 4) ^ 2 := by ring
              _ ≤ 400 * (c : ℝ) ^ 2 * (r : ℝ) ^ 2 := by gcongr
          nlinarith [sq_nonneg (c : ℝ)]
  have hbadK4_bound : 2 * badK4Set.card ≤ Fintype.card Ω := by
    have hmarkov : (10000 * (c : ℝ) ^ 2) * (badK4Set.card : ℝ) ≤ ∑ ω : Ω, (k4Count ω : ℝ) := by
      calc (10000 * (c : ℝ) ^ 2) * (badK4Set.card : ℝ)
          = ∑ _ω ∈ badK4Set, (10000 * (c : ℝ) ^ 2) := by simp [mul_comm]
        _ ≤ ∑ ω ∈ badK4Set, (k4Count ω : ℝ) :=
            Finset.sum_le_sum fun ω hω => le_of_lt (by
              exact_mod_cast (Finset.mem_filter.mp hω).2)
        _ ≤ ∑ ω : Ω, (k4Count ω : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hle_real : 2 * (badK4Set.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
      have hc2 : (0 : ℝ) < (c : ℝ) ^ 2 := by positivity
      nlinarith
    exact_mod_cast hle_real
  -- Pigeonhole: there exists ω outside both bad sets
  have hex : ∃ ω : Ω, ω ∉ badTriSet ∧ ω ∉ badK4Set := by
    by_contra h
    push Not at h
    have huniv_sub : (Finset.univ : Finset Ω) ⊆ badTriSet ∪ badK4Set := by
      intro ω _
      by_cases h1 : ω ∈ badTriSet
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (h ω h1)
    have htot := (Finset.card_le_card huniv_sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_univ] at htot
    omega
  obtain ⟨ω, hω1, hω2⟩ := hex
  have htri_ω : ∀ S : Finset (Fin r), (toGraph ω).CliqueFreeOn (S : Set (Fin r)) 3 →
      (S.card : ℝ) < η' * (r : ℝ) := by
    intro S htf
    by_contra hge
    push Not at hge
    exact hω1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, hge, htf⟩)
  have hk4_ω : k4Count ω ≤ 10000 * c ^ 2 := by
    by_contra hgt
    push Not at hgt
    exact hω2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  -- Delete one vertex from each K₄
  let k4s := ((Finset.univ : Finset (Fin r)).powersetCard 4).filter
    (fun Q => ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → (toGraph ω).Adj u v)
  let rep (Q : Finset (Fin r)) : Fin r :=
    if h : Q.Nonempty then h.choose else ⟨0, hr_pos⟩
  let D : Finset (Fin r) := k4s.image rep
  have hD_card : D.card ≤ 10000 * c ^ 2 :=
    (Finset.card_image_le).trans hk4_ω
  have hD_hit : ∀ Q ∈ k4s, ∃ v ∈ Q, v ∈ D := by
    intro Q hQ
    have hne : Q.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2]; decide)
    exact ⟨rep Q, by simp only [rep, dite_eq_left hne]; exact hne.choose_spec, Finset.mem_image_of_mem _ hQ⟩
  let r' : ℕ := Fintype.card {v : Fin r // v ∉ D}
  have hr'_ge : r ≤ 2 * r' := by
    have hsub : r' = r - D.card := by
      change Fintype.card {v : Fin r // v ∉ D} = r - D.card
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    have hc4 : 1 ≤ c ^ 2 := Nat.one_le_pow 2 c hc_pos
    have : 20000 * c ^ 2 ≤ r := by nlinarith
    omega
  have hr'_pos : 1 ≤ r' := by omega
  obtain ⟨e⟩ := Fintype.card_eq.mp (by rw [Fintype.card_fin] : Fintype.card {v : Fin r // v ∉ D} = Fintype.card (Fin r'))
  let H₀ : SimpleGraph (Fin r') :=
    ((toGraph ω).induce {v : Fin r | v ∉ D}).map e.toEmbedding
  refine ⟨r', hr'_pos, H₀, ?_, ?_⟩
  · -- H₀ is K₄-free
    intro Q hQ
    let Q₀ : Finset (Fin r) := Q.image (fun x => (e.symm x).1)
    have hQ₀_card : Q₀.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun a b h => e.symm.injective (Subtype.ext h))]
      exact hQ.2
    have hQ₀_mem : Q₀ ∈ k4s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ₀_card⟩, ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => huv (congrArg (fun x => (e.symm x).1) h)
      have hadj : H₀.Adj a b := hQ.1 ha hb hab
      obtain ⟨_hne, x, y, hxy, hxa, hyb⟩ := hadj
      have hx : x = e.symm a := e.injective (by simpa using hxa)
      have hy : y = e.symm b := e.injective (by simpa using hyb)
      rw [hx, hy] at hxy
      exact hxy
    obtain ⟨v, hvQ, hvD⟩ := hD_hit Q₀ hQ₀_mem
    rcases Finset.mem_image.mp hvQ with ⟨a, _, rfl⟩
    exact (e.symm a).2 hvD
  · -- Every triangle-free subset of H₀ has size ≤ η * r'
    intro S htf
    let S₀ : Finset (Fin r) := S.image (fun x => (e.symm x).1)
    have hS₀_card : S₀.card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => e.symm.injective (Subtype.ext h))
    have hS₀_tf : (toGraph ω).CliqueFreeOn (S₀ : Set (Fin r)) 3 := by
      intro t ht_sub ht_cl
      let t' : Finset (Fin r') := S.filter (fun a => (e.symm a).1 ∈ t)
      have ht'_sub : (t' : Set (Fin r')) ⊆ (S : Set (Fin r')) := fun _ h => (Finset.mem_filter.mp h).1
      have ht'_card : t'.card = 3 := by
        have himg : t'.image (fun a => (e.symm a).1) = t := by
          ext v
          constructor
          · intro hv
            rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
            exact (Finset.mem_filter.mp ha).2
          · intro hv
            have hvS₀ : v ∈ S₀ := ht_sub hv
            rcases Finset.mem_image.mp hvS₀ with ⟨a, haS, rfl⟩
            exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨haS, hv⟩, rfl⟩
        rw [← Finset.card_image_of_injective t' (fun a b h => e.symm.injective (Subtype.ext h)), himg]
        exact ht_cl.2
      apply htf ht'_sub
      refine ⟨?_, ht'_card⟩
      intro a ha b hb hab
      have h1 : (e.symm a).1 ∈ t := (Finset.mem_filter.mp ha).2
      have h2 : (e.symm b).1 ∈ t := (Finset.mem_filter.mp hb).2
      have hne : (e.symm a).1 ≠ (e.symm b).1 := fun h => hab (e.symm.injective (Subtype.ext h))
      exact ⟨hab, e.symm a, e.symm b, ht_cl.1 h1 h2 hne, by simp, by simp⟩
    have hlt := htri_ω S₀ hS₀_tf
    rw [hS₀_card] at hlt
    have hr'_real : (r : ℝ) ≤ 2 * (r' : ℝ) := by exact_mod_cast hr'_ge
    nlinarith

end Helpers

open scoped Classical in
/--
The observation $\delta_3(7) \geq 1/4$ of Erdős, Hajnal, Simonovits, Sós, and Szemerédi
[EHSSS94], via a construction of Erdős and Rogers [ErRo62]: for every $\epsilon, \delta > 0$
and all sufficiently large $n$ there is a $K_7$-free graph $G$ on $n$ vertices in which every
triangle-free vertex set has at most $\delta n$ vertices, yet which has at least
$(1/4 - \epsilon)n^2$ edges.
-/
public theorem erdos_533.variants.delta_seven_ge_quarter (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), G.CliqueFree 7 ∧
        (∀ S : Finset (Fin n),
            G.CliqueFreeOn (S : Set (Fin n)) 3 → (S.card : ℝ) ≤ δ * n) ∧
        (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ G.edgeFinset.card := by
  obtain ⟨r, hr, H₀, hK4, htri⟩ := exists_K4_free_small_triFree (δ / 3) (by linarith)
  refine Filter.eventually_atTop.mpr ⟨max (12 * r) (Nat.ceil (1 / (4 * ε)) + 1), ?_⟩
  intro n hn
  have hn_r : 12 * r ≤ n := le_trans (le_max_left _ _) hn
  have hn_eps : (1 / (4 * ε) : ℝ) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (by omega) (le_trans (le_max_right _ _) hn)))
  set m : ℕ := n / 2
  let part (v : Fin n) : Fin r := ⟨(if v.1 < m then v.1 else v.1 - m) % r, Nat.mod_lt _ hr⟩
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => (u.1 < m ↔ ¬ v.1 < m) ∨ H₀.Adj (part u) (part v)
      symm := ⟨fun _ _ h => by
        rcases h with h | h
        · left; tauto
        · right; exact h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with h | h
        · tauto
        · exact H₀.loopless.irrefl (part u) h⟩ }
  refine ⟨G, ?_, ?_, ?_⟩
  · -- G is K₇-free: any clique has ≤ 3 vertices in each side
    intro K hK
    let K1 : Finset (Fin n) := K.filter (fun v => v.1 < m)
    let K2 : Finset (Fin n) := K.filter (fun v => ¬ v.1 < m)
    have hside_le : ∀ (L : Finset (Fin n)), L ⊆ K →
        (∀ u ∈ L, ∀ v ∈ L, u.1 < m ↔ v.1 < m) → L.card ≤ 3 := by
      intro L hLK hsame
      have hinj : Set.InjOn part (L : Set (Fin n)) := by
        intro u hu v hv heq
        by_contra hne
        have hadj := hK.1 (hLK hu) (hLK hv) hne
        rcases hadj with h | h
        · exact absurd (hsame u hu v hv) (by tauto)
        · rw [heq] at h; exact H₀.loopless.irrefl _ h
      have hcl : H₀.IsNClique L.card (L.image part) := by
        refine ⟨?_, Finset.card_image_of_injOn hinj⟩
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        have hne : u ≠ v := fun h => hab (congrArg part h)
        rcases hK.1 (hLK hu) (hLK hv) hne with h | h
        · exact absurd (hsame u hu v hv) (by tauto)
        · exact h
      by_contra hgt
      push Not at hgt
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq (show 4 ≤ (L.image part).card by
        rw [Finset.card_image_of_injOn hinj]; omega)
      exact hK4 t ⟨hcl.1.subset ht_sub, ht_card⟩
    have h1 : K1.card ≤ 3 := hside_le K1 (Finset.filter_subset _ _)
      (fun u hu v hv => by simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2])
    have h2 : K2.card ≤ 3 := hside_le K2 (Finset.filter_subset _ _)
      (fun u hu v hv => by simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2])
    have hpart : K1.card + K2.card = K.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [K1, K2, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
    have hK7 := hK.2
    omega
  · -- Every triangle-free subset S has |S| ≤ δ * n
    intro S htf
    let S1 : Finset (Fin n) := S.filter (fun v => v.1 < m)
    let S2 : Finset (Fin n) := S.filter (fun v => ¬ v.1 < m)
    have hside_card : ∀ (L : Finset (Fin n)), L ⊆ S →
        (∀ u ∈ L, ∀ v ∈ L, u.1 < m ↔ v.1 < m) →
        (∀ i : Fin r, (L.filter (fun v => part v = i)).card ≤ (n - m) / r + 1) →
        (L.card : ℝ) ≤ (δ / 3) * (r : ℝ) * (((n - m) / r + 1 : ℕ) : ℝ) := by
      intro L hLS _ hfiber
      let I : Finset (Fin r) := L.image part
      have hI_tf : H₀.CliqueFreeOn (I : Set (Fin r)) 3 := by
        intro t ht_sub ht_cl
        let rep (i : Fin r) : Fin n :=
          if h : ∃ v ∈ L, part v = i then h.choose else ⟨0, by omega⟩
        have hrep_mem : ∀ i ∈ t, rep i ∈ L ∧ part (rep i) = i := by
          intro i hi
          have hiI : i ∈ I := ht_sub hi
          have hex : ∃ v ∈ L, part v = i := Finset.mem_image.mp hiI
          simp only [rep, dite_eq_left hex]
          exact hex.choose_spec
        let t' : Finset (Fin n) := t.image rep
        have ht'_sub : (t' : Set (Fin n)) ⊆ (S : Set (Fin n)) := by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
          exact hLS (hrep_mem i hi).1
        have ht'_card : t'.card = 3 := by
          rw [Finset.card_image_of_injOn]
          · exact ht_cl.2
          · intro i hi j hj heq
            have h1 := (hrep_mem i hi).2
            have h2 := (hrep_mem j hj).2
            rw [← h1, ← h2, heq]
        apply htf ht'_sub
        refine ⟨?_, ht'_card⟩
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun h => huv (congrArg rep h)
        right
        rw [(hrep_mem i hi).2, (hrep_mem j hj).2]
        exact ht_cl.1 hi hj hij
      have hI_le : (I.card : ℝ) ≤ (δ / 3) * (r : ℝ) := htri I hI_tf
      have hL_le : L.card ≤ I.card * ((n - m) / r + 1) := by
        calc L.card
            = ∑ i ∈ I, (L.filter (fun v => part v = i)).card := by
              rw [Finset.card_eq_sum_card_fiberwise (fun v hv => Finset.mem_image_of_mem part hv)]
          _ ≤ ∑ _i ∈ I, ((n - m) / r + 1) := Finset.sum_le_sum fun i _ => hfiber i
          _ = I.card * ((n - m) / r + 1) := by simp
      calc (L.card : ℝ)
          ≤ (I.card : ℝ) * (((n - m) / r + 1 : ℕ) : ℝ) := by exact_mod_cast hL_le
        _ ≤ (δ / 3) * (r : ℝ) * (((n - m) / r + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hI_le (by positivity)
    have hfib_bound : ∀ (a len : ℕ), len ≤ n - m →
        ((Finset.range len).filter (fun k => k % r = a)).card ≤ (n - m) / r + 1 := by
      intro a len hlen
      let B := (Finset.range ((n - m) / r + 1)).image (fun q => q * r + a)
      have hsub : (Finset.range len).filter (fun k => k % r = a) ⊆ B := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hklen, hkmod⟩
        have hklt : k < len := Finset.mem_range.mp hklen
        refine Finset.mem_image.mpr ⟨k / r, Finset.mem_range.mpr ?_, ?_⟩
        · have : k / r ≤ (n - m) / r := Nat.div_le_div_right (by omega)
          omega
        · have := Nat.div_add_mod k r
          rw [hkmod] at this
          linarith
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    have hfib1 : ∀ i : Fin r, (S1.filter (fun v => part v = i)).card ≤ (n - m) / r + 1 := by
      intro i
      have hsub : (S1.filter (fun v => part v = i)).image Fin.val ⊆
          (Finset.range m).filter (fun k => k % r = i.1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨hvS1, hvpart⟩
        have hvm : v.1 < m := (Finset.mem_filter.mp hvS1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvm, ?_⟩
        have := congrArg Fin.val hvpart
        simpa [part, hvm] using this
      calc (S1.filter (fun v => part v = i)).card
          = ((S1.filter (fun v => part v = i)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ((Finset.range m).filter (fun k => k % r = i.1)).card := Finset.card_le_card hsub
        _ ≤ (n - m) / r + 1 := hfib_bound i.1 m (by omega)
    have hfib2 : ∀ i : Fin r, (S2.filter (fun v => part v = i)).card ≤ (n - m) / r + 1 := by
      intro i
      have hsub : (S2.filter (fun v => part v = i)).image (fun v => v.1 - m) ⊆
          (Finset.range (n - m)).filter (fun k => k % r = i.1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
        rcases Finset.mem_filter.mp hv with ⟨hvS2, hvpart⟩
        have hvm : ¬ v.1 < m := (Finset.mem_filter.mp hvS2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
        have := congrArg Fin.val hvpart
        simpa [part, hvm] using this
      have hinj : Set.InjOn (fun v : Fin n => v.1 - m) ((S2.filter (fun v => part v = i)) : Set (Fin n)) := by
        intro u hu v hv heq
        dsimp only at heq
        have hu' : ¬ u.1 < m := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
        have hv' : ¬ v.1 < m := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        exact Fin.ext (by omega)
      calc (S2.filter (fun v => part v = i)).card
          = ((S2.filter (fun v => part v = i)).image (fun v => v.1 - m)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (n - m)).filter (fun k => k % r = i.1)).card := Finset.card_le_card hsub
        _ ≤ (n - m) / r + 1 := hfib_bound i.1 (n - m) le_rfl
    have h1 := hside_card S1 (Finset.filter_subset _ _)
      (fun u hu v hv => by simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]) hfib1
    have h2 := hside_card S2 (Finset.filter_subset _ _)
      (fun u hu v hv => by simp [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]) hfib2
    have hpart : S1.card + S2.card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
    have hmul_le : r * ((n - m) / r + 1) ≤ (n - m) + r := by
      have := Nat.mul_div_le (n - m) r
      nlinarith
    have hmul_real : (r : ℝ) * (((n - m) / r + 1 : ℕ) : ℝ) ≤ ((n - m + r : ℕ) : ℝ) := by
      exact_mod_cast hmul_le
    have hnm_real : ((n - m + r : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      have : 2 * (n - m + r) ≤ 3 * n := by omega
      have : (2 : ℝ) * ((n - m + r : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast this
      linarith
    have hS_real : (S.card : ℝ) = (S1.card : ℝ) + (S2.card : ℝ) := by exact_mod_cast hpart.symm
    nlinarith
  · -- Edge count ≥ m * (n - m) ≥ (1/4 - ε) * n²
    let L : Finset (Fin n) := Finset.univ.filter (fun v => v.1 < m)
    let R : Finset (Fin n) := Finset.univ.filter (fun v => ¬ v.1 < m)
    have hL_card : L.card = m := by
      have : L.image Fin.val = Finset.range m := by
        ext k
        simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective L Fin.val_injective, this, Finset.card_range]
    have hR_card : R.card = n - m := by
      have hsum : L.card + R.card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have : L ∪ R = Finset.univ := by
            ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; tauto
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro v hv1 hv2
          exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
      omega
    let crossEdges : Finset (Sym2 (Fin n)) := (L ×ˢ R).image (fun p => s(p.1, p.2))
    have hcross_card : crossEdges.card = m * (n - m) := by
      rw [Finset.card_image_of_injOn]
      · simp [Finset.card_product, hL_card, hR_card]
      · intro p hp q hq heq
        have hp1 : p.1.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hp2 : ¬ p.2.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        have hq1 : q.1.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        have hq2 : ¬ q.2.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1] at hp1; exact hq2 hp1
    have hcross_sub : crossEdges ⊆ G.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      left
      have hu : u.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
      have hv : ¬ v.1 < m := (Finset.mem_filter.mp (Finset.mem_product.mp huv).2).2
      tauto
    have hedge_ge : m * (n - m) ≤ G.edgeFinset.card := by
      rw [← hcross_card]; exact Finset.card_le_card hcross_sub
    have hmn_real : ((n : ℝ) ^ 2 - 1) / 4 ≤ ((m * (n - m) : ℕ) : ℝ) := by
      have hdiv : n = 2 * m ∨ n = 2 * m + 1 := by omega
      have hnat : n ^ 2 - 1 ≤ 4 * (m * (n - m)) := by
        rcases hdiv with h | h
        · rw [h]
          have h1 : 2 * m - m = m := by omega
          rw [h1]
          have h2 : (2 * m) ^ 2 = 4 * (m * m) := by ring
          omega
        · rw [h]
          have h1 : 2 * m + 1 - m = m + 1 := by omega
          rw [h1]
          have h2 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
          omega
      have hcast : ((n ^ 2 - 1 : ℕ) : ℝ) ≤ 4 * ((m * (n - m) : ℕ) : ℝ) := by exact_mod_cast hnat
      have h1le : 1 ≤ n ^ 2 := by nlinarith
      rw [Nat.cast_sub h1le] at hcast
      push_cast at hcast
      have hcast_rhs : ((m * (n - m) : ℕ) : ℝ) = (m : ℝ) * ((n - m : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast_rhs]
      linarith
    have hε_bound : (1 / 4 : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h1 : (1 / 4 : ℝ) ≤ ε * (n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hn_eps (show (0 : ℝ) ≤ ε by linarith)
        have hsimp : ε * (1 / (4 * ε)) = 1 / 4 := by field_simp
        linarith
      nlinarith
    have hcast_edge : ((m * (n - m) : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hedge_ge
    convert hcast_edge.trans' (show (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ ((m * (n - m) : ℕ) : ℝ) by
      calc (1 / 4 - ε) * (n : ℝ) ^ 2
          = (n : ℝ) ^ 2 / 4 - ε * (n : ℝ) ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 / 4 - 1 / 4 := by linarith
        _ = ((n : ℝ) ^ 2 - 1) / 4 := by ring
        _ ≤ ((m * (n - m) : ℕ) : ℝ) := hmn_real) using 2
    apply congrArg Finset.card
    ext e
    simp [SimpleGraph.mem_edgeFinset]

end Erdos533
