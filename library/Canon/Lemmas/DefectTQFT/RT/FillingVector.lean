/-
The vector of a filling is determined by the closed cobordisms glued from it.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.SkeinStructure.Interface.UniversalConstruction

/-!
# The vector of a filling

A cobordism `M` from the empty surface to `S` has a vector in the space of `S`.  The cobordisms `N`
from `S` to the empty surface send it to the invariants of the closed cobordisms glued from `M` and
`N`.  No other vector does so.

## Main results

* `DefectTQFT.RTTheory.eq_fillingVector_iff`
-/

open CategoryTheory MonoidalCategory DGGPR

universe v u

namespace DefectTQFT

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The vector of a filling** `M` is the one whose value under every cobordism `N` to the empty
surface is the invariant of the closed cobordism glued from `M` and `N`. -/
theorem RTTheory.eq_fillingVector_iff (Z : RTTheory k θ D) {S : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty S) (x : Z.obj S) :
    x = fillingVector Z.map Z.unit M ↔ ∀ (N : DecoratedCobordism S DecoratedSurface.empty) (X),
      M.IsGluing N X → Z.unit.inv.hom ((Z.map N).hom x) = closedValue Z.map Z.unit X := by
  have hU := Z.isGraphTQFT.2.1
  constructor
  · rintro rfl N X hX
    exact congrArg Z.unit.inv.hom (hU.map_vector M N X hX)
  · intro h
    refine sub_eq_zero.1 (SkeinStructure.GraphBasis.IsUniversalConstruction.separates hU _
      fun N => ?_)
    obtain ⟨X, hX⟩ := M.exists_isGluing N
    refine (map_sub ..).trans (sub_eq_zero.2 (Z.unit.symm.toLinearEquiv.injective ?_))
    exact (h N X hX).trans (congrArg Z.unit.inv.hom (hU.map_vector M N X hX)).symm

end DefectTQFT
