/-
Tests for equivalence of 2-morphisms inside a sub-4-category.
-/
import Canon.BraidedDualizability.SubEquivalence
import Canon.Lemmas.BraidedDualizability.ZeroCollapse
import Canon.Lemmas.BraidedDualizability.ZeroUnit
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.ZeroCentered

/-!
# Tests for equivalence of 2-morphisms of a sub-4-category

* It is an equivalence relation.
* In `BrTens` it is equivalence in the bicategory of centered bimodule categories.
* In `BrFus` both functors of an equivalence preserve compact objects.
* The zero centered bimodule category is equivalent to the regular one of no central algebra
  with nonzero unit object.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Bicategory (whiskerLeftIso whiskerRightIso)

universe u

variable {k : Type u} [Field k] {S : SubBrTens k} {X Y : S.Obj} {C D : S.One X Y}

/-- Equivalence of 2-morphisms in a sub-4-category is reflexive. -/
theorem isEquivalentTwo_refl (Z : S.Two C D) : IsEquivalentTwo S Z Z :=
  ⟨Bicategory.Equivalence.id _, S.three_id Z.2, S.three_id Z.2⟩

/-- Equivalence of 2-morphisms in a sub-4-category is symmetric. -/
theorem isEquivalentTwo_symm {Z Z' : S.Two C D} (h : IsEquivalentTwo S Z Z') :
    IsEquivalentTwo S Z' Z := by
  obtain ⟨e, h₁, h₂⟩ := h
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm, h₂, h₁⟩

/-- Equivalence of 2-morphisms in a sub-4-category is transitive. -/
theorem isEquivalentTwo_trans {Z Z' Z'' : S.Two C D} (h : IsEquivalentTwo S Z Z')
    (h' : IsEquivalentTwo S Z' Z'') : IsEquivalentTwo S Z Z'' := by
  obtain ⟨e, h₁, h₂⟩ := h
  obtain ⟨e', h₁', h₂'⟩ := h'
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪≫ whiskerLeftIso e.hom ((Bicategory.leftUnitor e.inv).symm ≪≫
        whiskerRightIso e'.unit e.inv ≪≫ Bicategory.associator _ _ _) ≪≫
      (Bicategory.associator e.hom e'.hom (e'.inv ≫ e.inv)).symm)
    (Bicategory.associator e'.inv e.inv (e.hom ≫ e'.hom) ≪≫
      whiskerLeftIso e'.inv ((Bicategory.associator e.inv e.hom e'.hom).symm ≪≫
        whiskerRightIso e.counit e'.hom ≪≫ Bicategory.leftUnitor e'.hom) ≪≫ e'.counit),
    S.three_comp h₁ h₁', S.three_comp h₂' h₂⟩

/-- In `BrTens` equivalence of 2-morphisms is equivalence of centered bimodule categories. -/
theorem isEquivalentTwo_top_iff {X Y : (⊤ : SubBrTens k).Obj} {C D : (⊤ : SubBrTens k).One X Y}
    (Z Z' : (⊤ : SubBrTens k).Two C D) :
    IsEquivalentTwo ⊤ Z Z' ↔ Nonempty (Bicategory.Equivalence Z.1 Z'.1) :=
  ⟨fun ⟨e, _, _⟩ => ⟨e⟩, fun ⟨e⟩ => ⟨e, trivial, trivial⟩⟩

/-- In `BrFus` both functors of an equivalence of 2-morphisms preserve compact objects. -/
theorem isEquivalentTwo_preservesCompactObjects (hS : S.IsBrFus) {Z Z' : S.Two C D}
    (h : IsEquivalentTwo S Z Z') :
    ∃ e : Bicategory.Equivalence Z.1 Z'.1,
      PreservesCompactObjects e.hom.toHom.toBimoduleFunctor.toFunctor ∧
        PreservesCompactObjects e.inv.toHom.toBimoduleFunctor.toFunctor := by
  obtain ⟨e, h₁, h₂⟩ := h
  exact ⟨e, (hS.2.2.2.2 (X := X) (Y := Y) (C := C) (D := D) _).1 h₁,
    (hS.2.2.2.2 (X := X) (Y := Y) (C := C) (D := D) _).1 h₂⟩

/-- A 2-morphism all of whose objects are zero is equivalent to the identity only of a central
algebra all of whose objects are zero. -/
theorem isZero_of_isEquivalentTwo_regular {Z : S.Two C C}
    (h : IsEquivalentTwo S Z ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩)
    (hZ : ∀ z : Z.1.carrier, IsZero z) (c : C.1.carrier) : IsZero c := by
  obtain ⟨e, -, -⟩ := h
  exact isZero_of_equivalence e hZ c

/-- The zero centered bimodule category of the regular central algebra of vector spaces is not
equivalent to its identity 2-morphism. -/
theorem not_isEquivalentTwo_zero_regular (k : Type u) [Field k] :
    ¬ IsEquivalentTwo (⊤ : SubBrTens k) (X := ⟨BrTensCat.vect k, trivial⟩)
      (Y := ⟨BrTensCat.vect k, trivial⟩) (C := ⟨CentralAlg.regular _, trivial⟩)
      (D := ⟨CentralAlg.regular _, trivial⟩)
      ⟨CenteredBimod.zero _ _, trivial⟩ ⟨CenteredBimod.regular _, trivial⟩ :=
  fun h => PrTensorLemmas.not_isZero_tensorUnit_moduleCat k
    (isZero_of_isEquivalentTwo_regular h (fun z => CenteredBimod.isZero_zero _ _ z) _)

end BraidedDualizability
