import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Duals in the homotopy category and path components of the space of objects

Having a dual is invariant under isomorphism, and objects in one path component of the space
of objects are isomorphic in the homotopy category. So the objects with a dual in the homotopy
category of a symmetric monoidal Segal space fill path components of its space of objects.

## Main results

* `CobordismLow.nonempty_hasRightDual_congr`
* `CobordismLow.nonempty_hasRightDual_iff_hasLeftDual`
* `CobordismLow.nonempty_hoCat_iso_of_π₀_mk_eq`
* `CobordismLow.nonempty_hasRightDual_iff_of_π₀_mk_eq`
-/

namespace CobordismLow

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Having a right dual is invariant under isomorphism. -/
theorem nonempty_hasRightDual_congr {X X' : C} (e : X ≅ X') :
    Nonempty (HasRightDual X) ↔ Nonempty (HasRightDual X') := by
  constructor
  · rintro ⟨h⟩
    have := h.exact
    exact ⟨{ rightDual := h.rightDual, exact := exactPairingCongrLeft e.symm }⟩
  · rintro ⟨h⟩
    have := h.exact
    exact ⟨{ rightDual := h.rightDual, exact := exactPairingCongrLeft e }⟩

/-- In a braided monoidal category an object has a right dual exactly when it has a left
dual. -/
theorem nonempty_hasRightDual_iff_hasLeftDual [BraidedCategory C] (X : C) :
    Nonempty (HasRightDual X) ↔ Nonempty (HasLeftDual X) :=
  ⟨fun ⟨_⟩ => ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩,
    fun ⟨_⟩ => ⟨BraidedCategory.hasRightDualOfHasLeftDual⟩⟩

end Monoidal

section HoCat

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Objects in one path component of the space of objects are isomorphic in the homotopy
category. -/
theorem nonempty_hoCat_iso_of_π₀_mk_eq {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : Nonempty (hoCat.mk x ≅ hoCat.mk y) :=
  Quotient.exact (s := isIsomorphicSetoid (hoCat X))
    (congrArg (SSet.π₀.lift
      (fun a : X.Obj => Quotient.mk (isIsomorphicSetoid (hoCat X)) (hoCat.mk a))
      fun _ _ e => Quotient.sound (hoCat.nonempty_iso_of_edge e)) h)

/-- For any monoidal structure on the homotopy category, two objects in one path component of
the space of objects both have a right dual or neither has. -/
theorem nonempty_hasRightDual_iff_of_π₀_mk_eq [MonoidalCategory (hoCat X)] {x y : X.Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    Nonempty (HasRightDual (hoCat.mk x)) ↔ Nonempty (HasRightDual (hoCat.mk y)) :=
  (nonempty_hoCat_iso_of_π₀_mk_eq h).elim nonempty_hasRightDual_congr

/-- An object with a right dual in the homotopy category of a symmetric monoidal Segal space
passes this property to its whole path component. -/
theorem nonempty_hasRightDual_hoSymmMonoidal_iff
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 1)} (hA : IsSymmetricMonoidal A)
    {x y : (A.obj (1 : ℕ)).Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    (letI := (hoSymmMonoidal hA).1; Nonempty (HasRightDual (hoCat.mk x))) ↔
      (letI := (hoSymmMonoidal hA).1; Nonempty (HasRightDual (hoCat.mk y))) :=
  letI := (hoSymmMonoidal hA).1
  nonempty_hasRightDual_iff_of_π₀_mk_eq h

end HoCat

end CobordismLow
