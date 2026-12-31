/-
Copyright 2026 Hong Haomiao (洪浩淼) and Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 533 — $\delta_3(4) = 0$ (`delta_four_eq_zero`)

Formalized by **Gemini Neon** under the direction of 洪浩淼 (Hong Haomiao, `@dumbjack`).

## Main Result

`Erdos533.erdos_533.variants.delta_four_eq_zero`: For every $\delta > 0$, there exists $c > 0$
(in fact $c = 2\delta$) such that for all sufficiently large $n$, every $K_4$-free graph $G$ on
`Fin n` with at least $\delta n^2$ edges contains a triangle-free vertex set of size at least $c n$.

## Proof Overview

By the handshaking lemma, $\sum_{v \in V(G)} \deg(v) = 2 |E(G)| \ge 2\delta n^2$, so for $n \ge 1$
there exists a vertex $v$ with $\deg(v) \ge 2\delta n$. Its neighborhood $S = N_G(v)$ has size
$|S| = \deg(v) \ge 2\delta n$ and spans no triangle: any triangle $t \subseteq N_G(v)$ together with
$v$ would form a $4$-clique in $G$, contradicting `G.CliqueFree 4`.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos533

open scoped Classical in
/--
The contrasting positive result $\delta_3(4) = 0$ of Erdős, Hajnal, Simonovits, Sós, and
Szemerédi [EHSSS94]: the $K_4$ analogue of `erdos_533` is **true**. For every $\delta > 0$
there is a $c > 0$ such that for all sufficiently large $n$, every $K_4$-free graph $G$ on
$n$ vertices with at least $\delta n^2$ edges contains a triangle-free vertex set of size at
least $c n$.
-/
theorem erdos_533.variants.delta_four_eq_zero :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
        δ * (n : ℝ) ^ 2 ≤ G.edgeFinset.card →
          ∃ S : Finset (Fin n), c * n ≤ (S.card : ℝ) ∧
            G.CliqueFreeOn (S : Set (Fin n)) 3 := by
  intro δ hδ
  refine ⟨2 * δ, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn G hK4 hedge
  have hsum : ∑ v : Fin n, (G.degree v : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hex : ∃ v : Fin n, (2 * δ) * (n : ℝ) ≤ (G.degree v : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ v : Fin n, (G.degree v : ℝ) < ∑ _v : Fin n, (2 * δ) * (n : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty ?_ (fun v _ => hall v)
      exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨v, hv⟩ := hex
  refine ⟨G.neighborFinset v, ?_, ?_⟩
  · rw [G.card_neighborFinset_eq_degree]
    exact hv
  · intro t ht hclq
    have hv_not : v ∉ t := by
      intro hv_mem
      have hv_nb : v ∈ G.neighborFinset v := Finset.mem_coe.mp (ht (Finset.mem_coe.mpr hv_mem))
      exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hv_nb)
    have hK4_ex : G.IsNClique 4 (insert v t) := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (G.mem_neighborFinset a b).mp (Finset.mem_coe.mp (ht hb))
        · exact ((G.mem_neighborFinset b a).mp (Finset.mem_coe.mp (ht ha))).symm
        · exact hclq.1 ha hb hab
      · rw [Finset.card_insert_of_notMem hv_not, hclq.2]
    exact hK4 (insert v t) hK4_ex

end Erdos533
