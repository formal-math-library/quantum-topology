/-
The vectors at the ends of a bordism under maps.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Lemmas.Manifold.SumCollar

/-!
# Vectors at the ends of a bordism

`BordismB.stableEndMap c s y u` is the vector of a bordism that a vector `u` of the sum of a line and
the tangent bundle of an end stands for, `c` being the collar of the end.  It is natural in the
bordism and in the surface.

## Main results

* `BordismB.stableEndMap_comp`, `BordismB.stableEndMap_comp_prodMap`: naturality.
* `BordismB.stableEndMap_sumCollar_inl`, `BordismB.stableEndMap_sumCollar_inr`: disjoint unions.
-/

open Manifold
open scoped ContDiff Topology

noncomputable section

namespace BordismB

variable {Y Y' X X' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y']
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
  [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 3) X']

/-- The vectors at the end of a bordism under a map of bordisms. -/
theorem stableEndMap_comp {c : EuclideanHalfSpace 1 × Y → X} {j : X → X'} (s : ℝ) (y : Y)
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y))
    (hj : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) j (c (halfLineMk 0, y)))
    (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    stableEndMap (j ∘ c) s y u =
      mfderiv (𝓡∂ 3) (𝓡∂ 3) j (c (halfLineMk 0, y)) (stableEndMap c s y u) :=
  DFunLike.congr_fun (mfderiv_comp (halfLineMk 0, y) hj hc) _

/-- The vectors at the end of a bordism under a change of its parametrisation. -/
theorem stableEndMap_comp_prodMap {c : EuclideanHalfSpace 1 × Y → X} {f : Y' → Y} (s : ℝ) (y : Y')
    (hc : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, f y))
    (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f y) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y) :
    stableEndMap (c ∘ Prod.map id f) s y u =
      stableEndMap c s (f y) (u.1, mfderiv (𝓡 2) (𝓡 2) f y u.2) := by
  have h := mfderiv_comp (I := (𝓡∂ 1).prod (𝓡 2)) (I' := (𝓡∂ 1).prod (𝓡 2))
    (f := Prod.map (id : EuclideanHalfSpace 1 → _) f) (halfLineMk 0, y) hc
    (mdifferentiableAt_id.prodMap hf)
  refine (DFunLike.congr_fun h _).trans ?_
  rw [mfderiv_prodMap mdifferentiableAt_id hf, mfderiv_id]
  rfl

/-- The left inclusion of a disjoint union is the identity on tangent vectors. -/
theorem mfderiv_inl_apply {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] (x : M) (v : E) :
    (mfderiv I I (Sum.inl : M → M ⊕ M') x : E → E) v = v := by
  rw [mfderiv_sumInl (p := (Sum.inl x : M ⊕ M'))]
  rfl

/-- The right inclusion of a disjoint union is the identity on tangent vectors. -/
theorem mfderiv_inr_apply {E H M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace M'] [ChartedSpace H M'] (x : M') (v : E) :
    (mfderiv I I (Sum.inr : M' → M ⊕ M') x : E → E) v = v := by
  rw [mfderiv_sumInr]
  rfl

variable {c : EuclideanHalfSpace 1 × Y → X} {c' : EuclideanHalfSpace 1 × Y' → X'}

/-- The vectors at the end of a disjoint union of bordisms, on the left. -/
theorem stableEndMap_sumCollar_inl (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c') (s : ℝ) (y : Y)
    (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (sumCollar c c') s (Sum.inl y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap c s y u := by
  have h₁ := stableEndMap_comp_prodMap (c := sumCollar c c') (f := Sum.inl) s y
    ((isLocalDiffeomorph_sumCollar hc hc').mdifferentiable (by simp) _)
    ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)) u
  have h₂ := stableEndMap_comp (j := (Sum.inl : X → X ⊕ X')) s y (hc.mdifferentiable (by simp) _)
    ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp)) u
  rw [mfderiv_inl_apply] at h₁
  exact h₁.symm.trans (h₂.trans (mfderiv_inl_apply (I := 𝓡∂ 3) (M' := X') _ _))

/-- The vectors at the end of a disjoint union of bordisms, on the right. -/
theorem stableEndMap_sumCollar_inr (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c)
    (hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c') (s : ℝ) (y : Y')
    (u : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2)) :
    (stableEndMap (sumCollar c c') s (Sum.inr y) u : EuclideanSpace ℝ (Fin 3)) =
      stableEndMap c' s y u := by
  have h₁ := stableEndMap_comp_prodMap (c := sumCollar c c') (f := Sum.inr) s y
    ((isLocalDiffeomorph_sumCollar hc hc').mdifferentiable (by simp) _)
    ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)) u
  have h₂ := stableEndMap_comp (j := (Sum.inr : X' → X ⊕ X')) s y (hc'.mdifferentiable (by simp) _)
    ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp)) u
  rw [mfderiv_inr_apply] at h₁
  exact h₁.symm.trans (h₂.trans (mfderiv_inr_apply (I := 𝓡∂ 3) (M := X) _ _))

end BordismB
