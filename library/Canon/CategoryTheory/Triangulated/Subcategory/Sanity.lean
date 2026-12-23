import Canon.CategoryTheory.Triangulated.Subcategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

universe w

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace ObjectProperty

/-- In a triangulated subcategory the third vertex of a distinguished triangle whose first two
vertices lie in it lies in it itself, not only up to isomorphism.
Catalogue: ht-def-triangulated-subcategory. -/
theorem IsStrictlyTriangulated.prop_obj₃ (P : ObjectProperty C) [P.IsStrictlyTriangulated]
    (T : Triangle C) (hT : T ∈ distTriang C) (h₁ : P T.obj₁) (h₂ : P T.obj₂) : P T.obj₃ :=
  P.ext_of_isTriangulatedClosed₃ T hT h₁ h₂

/-- A triangulated subcategory contains every zero object (Schwede's immediate consequence).
Catalogue: ht-def-triangulated-subcategory. -/
theorem IsStrictlyTriangulated.prop_of_isZero (P : ObjectProperty C) [P.IsStrictlyTriangulated]
    {X : C} (hX : IsZero X) : P X :=
  P.prop_of_isZero hX

/-- The empty subcategory is not a triangulated subcategory.
Catalogue: ht-def-triangulated-subcategory. -/
theorem not_isStrictlyTriangulated_bot : ¬ (⊥ : ObjectProperty C).IsStrictlyTriangulated := by
  intro h
  obtain ⟨_, _, hZ⟩ := (⊥ : ObjectProperty C).exists_prop_of_containsZero
  exact hZ

/-- The zero objects form a triangulated subcategory.
Catalogue: ht-def-triangulated-subcategory. -/
theorem isStrictlyTriangulated_isZero : IsStrictlyTriangulated (IsZero (C := C)) where
  of_iso e h := h.of_iso e.symm
  isStableUnderShiftBy a := ⟨fun _ hX => (shiftFunctor C a).map_isZero hX⟩
  ext₂' T hT h₁ h₃ := le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)

/-- The whole category is a triangulated subcategory of itself.
Catalogue: ht-def-triangulated-subcategory. -/
theorem isStrictlyTriangulated_top : (⊤ : ObjectProperty C).IsStrictlyTriangulated where
  ext₂' _ _ _ _ := le_isoClosure _ _ trivial

/-- The zero subcategory is thick.
Catalogue: ht-def-thick-subcategory. -/
theorem isThick_isZero : IsThick (IsZero (C := C)) :=
  { isStrictlyTriangulated_isZero with
    of_retract := fun r hY => IsZero.of_mono r.i hY }

/-- The whole category is a thick subcategory of itself.
Catalogue: ht-def-thick-subcategory. -/
theorem isThick_top : (⊤ : ObjectProperty C).IsThick :=
  { isStrictlyTriangulated_top with }

/-- A thick subcategory contains each summand of a biproduct lying in it.
Catalogue: ht-def-thick-subcategory. -/
theorem IsThick.prop_of_biprod_left (P : ObjectProperty C) [P.IsThick] {X Y : C}
    [HasBinaryBiproduct X Y] (h : P (X ⊞ Y)) : P X :=
  IsStableUnderRetracts.of_biprod_left P h

/-- A localizing subcategory contains the coproduct of any family of its objects indexed by a
type in the universe `w`.
Catalogue: ht-def-localizing-subcategory. -/
theorem IsLocalizing.prop_sigma (P : ObjectProperty C) [P.IsLocalizing.{w}] {J : Type w}
    (f : J → C) [HasCoproduct f] (h : ∀ j, P (f j)) : P (∐ f) :=
  P.prop_colimit (Discrete.functor f) fun j => h j.as

/-- The zero subcategory is localizing: a coproduct of zero objects is a zero object.
Catalogue: ht-def-localizing-subcategory. -/
theorem isLocalizing_isZero : IsLocalizing.{w} (IsZero (C := C)) :=
  { isStrictlyTriangulated_isZero with
    isClosedUnderCoproducts := fun _ => ⟨fun _ ⟨h⟩ => (IsZero.iff_id_eq_zero _).2
      (h.isColimit.hom_ext fun j => (h.prop_diag_obj j).eq_of_src _ _)⟩ }

/-- The whole category is a localizing subcategory of itself.
Catalogue: ht-def-localizing-subcategory. -/
theorem isLocalizing_top : (⊤ : ObjectProperty C).IsLocalizing.{w} :=
  { isStrictlyTriangulated_top with isClosedUnderCoproducts := fun _ => inferInstance }

/-- `Loc(S)` contains `S`.
Catalogue: ht-con-localizing-subcategory-generated-by-a-set-of-objects. -/
theorem le_localizingClosure (S : ObjectProperty C) : S ≤ S.localizingClosure.{w} :=
  fun _ hX _ _ hSQ => hSQ _ hX

/-- `Loc(S)` is a localizing subcategory.
Catalogue: ht-con-localizing-subcategory-generated-by-a-set-of-objects. -/
theorem localizingClosure_isLocalizing (S : ObjectProperty C) :
    (S.localizingClosure.{w}).IsLocalizing.{w} := by
  have hiso : (S.localizingClosure.{w}).IsClosedUnderIsomorphisms :=
    ⟨fun e hX Q hQ hSQ => Q.prop_of_iso e (hX Q hQ hSQ)⟩
  exact
    { exists_zero := ⟨0, isZero_zero C, fun Q _ _ => Q.prop_zero⟩
      isStableUnderShiftBy a := ⟨fun X hX Q hQ hSQ => Q.le_shift a X (hX Q hQ hSQ)⟩
      toIsTriangulatedClosed₂ := IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ Q hQ hSQ =>
        Q.ext_of_isTriangulatedClosed₂ T hT (h₁ Q hQ hSQ) (h₃ Q hQ hSQ)
      isClosedUnderCoproducts := fun J => ⟨fun X ⟨h⟩ Q hQ hSQ =>
        (h.ofLE fun Y hY => hY Q hQ hSQ).prop⟩ }

/-- `Loc(∅)` consists exactly of the zero objects.
Catalogue: ht-con-localizing-subcategory-generated-by-a-set-of-objects. -/
theorem localizingClosure_bot_iff (X : C) :
    (⊥ : ObjectProperty C).localizingClosure.{w} X ↔ IsZero X :=
  ⟨fun h => h _ isLocalizing_isZero bot_le, fun h Q _ _ => Q.prop_of_isZero h⟩

end ObjectProperty

namespace SubcategoryPrepWitness

/-- The homotopy category `K(ℤ)` of unbounded cochain complexes of abelian groups. -/
abbrev KZ : Type 1 := HomotopyCategory (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)

/-- The acyclic complexes in `K(ℤ)`. -/
abbrev acyclic : ObjectProperty KZ := HomotopyCategory.subcategoryAcyclic (ModuleCat.{0} ℤ)

/-- The K-projective complexes in `K(ℤ)`: the left orthogonal of the acyclic complexes. -/
abbrev kProjective : ObjectProperty KZ := acyclic.leftOrthogonal

end SubcategoryPrepWitness

/-- The acyclic complexes form a triangulated subcategory of the homotopy category `K(ℤ)`.
Catalogue: ht-def-triangulated-subcategory. -/
theorem acyclic_triangulated_prepWitness :
    SubcategoryPrepWitness.acyclic.IsStrictlyTriangulated where

/-- The acyclic complexes form a thick subcategory of the homotopy category `K(ℤ)`: a retract
of an acyclic complex is acyclic, since each homology functor preserves retracts.
Catalogue: ht-def-thick-subcategory. -/
theorem acyclic_isThick_prepWitness : SubcategoryPrepWitness.acyclic.IsThick :=
  { acyclic_triangulated_prepWitness with
    of_retract := fun {X Y} r hY => by
      refine (HomotopyCategory.mem_subcategoryAcyclic_iff X).2 fun n => ?_
      exact IsZero.of_mono ((HomotopyCategory.homologyFunctor _ _ n).map r.i)
        ((HomotopyCategory.mem_subcategoryAcyclic_iff Y).1 hY n) }

/-- The K-projective complexes form a localizing subcategory of the homotopy category `K(ℤ)`:
a map out of a coproduct vanishes when it vanishes on every summand.
Catalogue: ht-def-localizing-subcategory. -/
theorem kProjective_isLocalizing_prepWitness :
    SubcategoryPrepWitness.kProjective.IsLocalizing.{w} where
  isClosedUnderCoproducts _ := ⟨fun _ ⟨h⟩ _ f hY =>
    h.isColimit.hom_ext fun j => by simpa using h.prop_diag_obj j _ hY⟩

end CategoryTheory
