/-
Two smooth maps to the circle whose fibres over one cross transversally.
-/
import Canon.Lemmas.CircleFibration.AngularSpeed

/-!
# Transverse pairs of maps to the circle

Two smooth maps `f, g : N → S¹` of a manifold with boundary are a transverse pair when their
fibres over one are regular, also in the boundary, and cross each other transversally there: at a
common point each map turns forward along some vector tangent to the boundary along which the
other stands still.

## Main definitions

* `Circle.IsTransversePair`
-/

open scoped Manifold ContDiff

namespace Circle

/-- The maps `f` and `g` are smooth, each turns forward along a vector tangent to the boundary at
every point where it is one, and at a point where both are one each does so along a vector along
which the other does not turn. -/
structure IsTransversePair {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] (f g : C(N, Circle)) : Prop where
  contMDiff_left : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)
  contMDiff_right : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)
  exists_pos_left : ∀ x, f x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
    ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ 0 < angularSpeed (𝓡∂ 3) f x X ∧
      (g x = 1 → angularSpeed (𝓡∂ 3) g x X = 0)
  exists_pos_right : ∀ x, g x = 1 → ∃ X : EuclideanSpace ℝ (Fin 3),
    ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ 0 < angularSpeed (𝓡∂ 3) g x X ∧
      (f x = 1 → angularSpeed (𝓡∂ 3) f x X = 0)

/-- Being a transverse pair is symmetric. -/
theorem IsTransversePair.symm {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {f g : C(N, Circle)} (h : IsTransversePair f g) :
    IsTransversePair g f :=
  ⟨h.contMDiff_right, h.contMDiff_left, h.exists_pos_right, h.exists_pos_left⟩

end Circle
