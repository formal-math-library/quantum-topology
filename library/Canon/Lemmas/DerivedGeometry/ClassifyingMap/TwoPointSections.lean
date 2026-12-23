import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.TwoPoints
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver

/-!
# The classifying prestack sent to two separate points

The two maps from a classifying prestack to the constant prestack with two points, each to one
of the points, are not naturally equivalent over algebras, and each is equivalent to itself.

## Main results

* `DerivedGeometry.twoPointPrestack.not_areNaturallyEquivalentOver_ofClassifying`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.twoPointPrestack

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The maps to the two points are not naturally equivalent over algebras. -/
theorem not_areNaturallyEquivalentOver_ofClassifying :
    ¬ InfinityCat.AreNaturallyEquivalentOver (twoPointPrestack k).proj
      (ofClassifying k H false).left (ofClassifying k H true).left := by
  intro hh
  obtain ⟨h, h₀, h₁, -, -⟩ := hh.exists_invertibleTransformation
  let t := trivialTorsor k H
  let e : SSet.Edge ((SSet.ι₀ ≫ h).app _ t) ((SSet.ι₁ ≫ h).app _ t) :=
    SSet.Edge.mk (yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ h))
      (InfinityCat.δ_one_component h t) (InfinityCat.δ_zero_component h t)
  refine (isEmpty_edge (k := k) ?_ ?_).false e
  · rw [h₀]
    change (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up false))) :
      (classifyingPoints k H).left ⟶ nerve (Discrete (ULift.{u + 1} Bool))).app (op ⦋0⦌) t = _
    exact InfinityCat.const_app_zero _ _
  · rw [h₁]
    change (SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up true))) :
      (classifyingPoints k H).left ⟶ nerve (Discrete (ULift.{u + 1} Bool))).app (op ⦋0⦌) t = _
    exact InfinityCat.const_app_zero _ _

end DerivedGeometry.twoPointPrestack

end
