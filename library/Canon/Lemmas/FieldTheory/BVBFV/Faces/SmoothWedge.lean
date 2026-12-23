/-
The wedge product of a list of smooth forms on a manifold is smooth.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Manifold.DifferentialForm

/-!
# Smoothness of wedge products of lists of forms

* `BVBFV.isSmoothForm_wedgeForm`: the product of a list of smooth forms on a manifold is smooth.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {J : Type*}

/-- **The product of a list of smooth forms is smooth.** -/
theorem isSmoothForm_wedgeForm (q : J → ℕ)
    (a : ∀ j, (y : M) → TangentSpace I y [⋀^Fin (q j)]→L[ℝ] ℝ) (N : ℕ) (L : List J)
    (ha : ∀ j ∈ L, Manifold.IsSmoothForm I (a j)) :
    Manifold.IsSmoothForm I fun y => show TangentSpace I y [⋀^Fin N]→L[ℝ] ℝ from
      wedgeForm (V := E) N (L.map fun j => ⟨q j, a j y⟩) := fun x₀ => by
  refine (contDiffOn_wedgeForm (N := N) q (fun j => Manifold.formInChartB I x₀ (a j)) L
    fun j hj => ha j hj x₀).congr fun z _ => ContinuousAlternatingMap.ext fun v => ?_
  refine (wedgeForm_apply (V := E) _ _).trans (Eq.trans ?_ (wedgeForm_apply _ _).symm)
  refine (wedgeValue_map_comp (V := E) _ (tangentCoordChange I x₀ ((extChartAt I x₀).symm z)
    ((extChartAt I x₀).symm z)) v).symm.trans ?_
  rw [List.map_map]
  rfl

end BVBFV
