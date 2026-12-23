/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Walls

/-!
# The surface over some of the pits

Below a level that the sheet has not reached over some of the pits, the surface over these pits is a
planar bordism by itself.

## Main definitions

* `AdditionalLemmas.CircleCore.Pits.inner`: the surface over some of the pits.
* `AdditionalLemmas.CircleCore.squeeze`: a map that pushes a half line to a point near its end.
-/

open HigherBord HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- A smooth map that fixes the numbers on the side of `u` away from `v`, and sends all others to
numbers between `u` and `v`. -/
def squeeze (u v x : ℝ) : ℝ := x + Real.smoothTransition ((x - u) / (v - u)) * (v - x)

theorem contDiff_squeeze (u v : ℝ) : ContDiff ℝ ∞ (squeeze u v) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem squeeze_of_le {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : squeeze u v x = x := by
  rw [squeeze, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 huv).le), zero_mul, add_zero]

theorem squeeze_mem {u v x : ℝ} (huv : u < v) (hx : u ≤ x) : squeeze u v x ∈ Icc u v := by
  rcases le_total x v with h | h
  · have h1 := (convex_Icc u v).add_smul_sub_mem ⟨hx, h⟩ (right_mem_Icc.2 huv.le)
      ⟨Real.smoothTransition.nonneg ((x - u) / (v - u)), Real.smoothTransition.le_one _⟩
    exact h1
  · rw [squeeze, Real.smoothTransition.one_of_one_le
      ((one_le_div (sub_pos.2 huv)).2 (sub_le_sub_right h u)), one_mul, add_sub_cancel]
    exact right_mem_Icc.2 huv.le

namespace Pits

variable {k k' : Fin 3 → ℕ} {l : ℕ} {G : Pits k} (u : Fin (l + 1) → G.space.carrier)
  (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- The map `σ` fixes the pits `P` and sends everything else to places outside the pits that the
sheet has not reached at the level `j`. -/
structure IsRetraction (G : Pits k) (j : Fin (k 1 + 1)) (P : Set (ℝ × ℝ))
    (σ : ℝ × ℝ → ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ σ
  subset : P ⊆ G.pit
  eq : ∀ q ∈ P, σ =ᶠ[𝓝 q] id
  mem : ∀ q ∉ P, σ q ∉ G.pit ∧ σ q ∈ G.high j

variable {P : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ × ℝ} (hσ : G.IsRetraction (g 1 (Fin.last _)) P σ)

include hσ in
/-- Up to the level the surface after the retraction is the surface over the pits `P`. -/
theorem IsRetraction.isIn {s : ExtSimplex l} {x : ℝ} {t : Fin 3 → ℝ}
    (ht : (t, s) ∈ boxFamily (outer u g).I) :
    (G.space.mix u s).1.2 (σ (x, t 0)) = t 1 ↔
      (x, t 0) ∈ P ∧ (G.space.mix u s).1.2 (x, t 0) = t 1 := by
  by_cases hq : (x, t 0) ∈ P
  · rw [(hσ.eq _ hq).self_of_nhds]
    exact (and_iff_right hq).symm
  · have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
    have hs := H.sheet_eq.2.2.2
    obtain ⟨h1, h2⟩ := hσ.mem _ hq
    refine iff_of_false (fun e => ?_) fun e => hq e.1
    exact ((ht 1).2.trans (((hs.2 _).2 _ h2).trans_eq ((hs.1 _ h1).symm.trans e))).false

/-- **The surface over the pits `P`** below a level that the sheet has not reached there. -/
def inner : PlanarFamily 1 k' l where
  I := (outer u g).I
  h _ y := (G.space.simplex u).h 0 (y.1, σ y.2)
  contDiff _ := ((G.space.simplex u).contDiff 0).comp
    (contDiff_fst.prodMk (hσ.contDiff.comp contDiff_snd))
  bounded := ⟨G.R, fun _ s x t ht hx => G.bounded _
    (hσ.subset ((hσ.isIn u g ht).1 ((G.space.mix_apply u s _).trans hx)).1)⟩
  disjoint _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  cut_zero _ j s x t ht hx hj := by
    have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
    exact absurd (hσ.subset ((hσ.isIn u g ht).1 ((G.space.mix_apply u s _).trans hx)).1)
      (H.notMem (j := g 0 j) (q := (x, t 0)) hj)
  cut_one _ j s x t ht hx hj := by
    have H : G.IsSurface (G.space.mix u s).1 := (G.space.mix u s).2
    obtain ⟨hq, hx'⟩ := (hσ.isIn u g ht).1 ((G.space.mix_apply u s _).trans hx)
    have he : (fun q => (G.space.simplex u).h 0 (s.1, σ q)) =ᶠ[𝓝 (x, t 0)]
        (G.space.mix u s).1.2 := by
      filter_upwards [hσ.eq _ hq] with p hp
      rw [hp]
      exact (G.space.mix_apply u s p).symm
    have hj' : t 1 ∈ Icc ((G.space.mix u s).1.1 1 (g 1 j)).1
      ((G.space.mix u s).1.1 1 (g 1 j)).2 := hj
    rw [H.one] at hj'
    rw [he.fderiv_eq]
    exact (G.level (g 1 j)).regular _ (H.level _) _ (hσ.subset hq) (hx'.symm ▸ hj')

end Pits

end AdditionalLemmas.CircleCore

end
