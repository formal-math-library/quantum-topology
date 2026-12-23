import Canon.CobordismLow.DimensionOne
import Canon.HigherCat.Cell
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.HigherCat.HomotopyClassComponents

/-!
# Lifting maps to the dualizable part

The dualizable objects form path components of the space of objects.  So a map to the space of
objects that is homotopic to one into the dualizable part lifts to it, and the two lifts are
homotopic there.

## Main results

* `CobordismLow.DimensionOne.isComponentInclusion_dualizableCore`: the dualizable part is a union
  of path components.
* `CobordismLow.DimensionOne.exists_lift_dualizableCore`: the lift of a map homotopic to one into
  the dualizable part, homotopic to it there.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord MonoidalCategory
    CartesianMonoidalCategory

namespace CobordismLow.DimensionOne

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The values at the vertices of a map into the dualizable part are dualizable. -/
theorem isDualizable_app (hC : IsSymmetricMonoidalComplete C) {X : SSet.{0}}
    (g : X ⟶ (dualizableCore hC : SSet.{0})) (x : X _⦋0⦌) :
    IsDualizable hC.1 ((g ≫ (dualizableCore hC).ι).app _ x) := by
  have h := (g.app _ x).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact h

/-- The dualizable part is a union of path components. -/
theorem isComponentInclusion_dualizableCore (hC : IsSymmetricMonoidalComplete C) :
    DualLink.IsComponentInclusion (dualizableCore hC).ι :=
  DualLink.isComponentInclusion_fullSubcomplex {x | IsDualizable hC.1 x}
    fun _ _ h hx => (nonempty_hasRightDual_hoSymmMonoidal_iff (A := C) hC.1 h).1 hx

/-- A map homotopic to one into the dualizable part lifts to it by a map homotopic there. -/
theorem exists_lift_dualizableCore (hC : IsSymmetricMonoidalComplete C) {X : SSet.{0}}
    (f : X ⟶ (C.obj (1 : ℕ)).core) (g : X ⟶ (dualizableCore hC : SSet.{0}))
    (h : HomotopyClass.mk f = HomotopyClass.mk (g ≫ (dualizableCore hC).ι)) :
    ∃ φ : X ⟶ (dualizableCore hC : SSet.{0}), φ ≫ (dualizableCore hC).ι = f ∧
      HomotopyClass.mk φ = HomotopyClass.mk g := by
  have hi := isComponentInclusion_dualizableCore hC
  obtain ⟨φ, rfl⟩ := hi.exists_lift f fun x =>
    (hi.mem_range_of_π₀_eq (π₀_mk_app_eq_of_mk_eq h x)).2 ⟨g.app _ x, rfl⟩
  have : SSet.KanComplex (C.obj (1 : ℕ)).core := (hC.2 _).2.1 (zeroIndex 1)
  exact ⟨φ, rfl, hi.homotopyClass_eq h⟩

end CobordismLow.DimensionOne
