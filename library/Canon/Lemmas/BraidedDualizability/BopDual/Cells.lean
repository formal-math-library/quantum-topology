/-
Cells of a sub-4-category that the braiding reverse brings into a duality.
-/
import Canon.BraidedDualizability.BrTensDuality
import Canon.Lemmas.PrTensor.CenteredComposite

/-!
# Cells of the duality with the braiding reverse

* `BraidedDualizability.IsEquivalentOne.refl`: equivalence of 1-morphisms is reflexive.
* `BraidedDualizability.obj_bop_of_isBrFus`: `BrFus` contains the braiding reverse of each
  of its objects.
* `BraidedDualizability.one_of_toTensCat_eq`: a central algebra between objects of `BrFus`
  whose tensor category is that of one of them is a 1-morphism of `BrFus`.
-/

namespace BraidedDualizability

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {S : SubBrTens k}

/-- Equivalence of 1-morphisms is reflexive in every sub-4-category: the identity 2-morphism
is its own inverse, by the unit law of the composition of centered bimodules. -/
theorem IsEquivalentOne.refl {X Y : S.Obj} (C : S.One X Y) : IsEquivalentOne S C C :=
  have h : IsEquivalentTwo S (⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ : S.Two C C)
      ⟨CenteredBimod.regular C.1, S.two_regular C.2⟩ :=
    ⟨Bicategory.Equivalence.id _, S.three_id (S.two_regular C.2), S.three_id (S.two_regular C.2)⟩
  ⟨⟨_, S.two_regular C.2⟩, ⟨_, S.two_regular C.2⟩, ⟨_, S.two_regular C.2⟩,
    ⟨_, S.two_regular C.2⟩, ⟨CenteredBimod.Composite.ofLeftAction _⟩, h,
    ⟨CenteredBimod.Composite.ofLeftAction _⟩, h⟩

/-- `BrFus` contains the braiding reverse of each of its objects: being braided fusion with
scalar endomorphisms of the unit says nothing of the braiding. -/
theorem obj_bop_of_isBrFus (hS : S.IsBrFus) {A : BrTensCat k} (hA : S.obj A) : S.obj A.bop :=
  (hS.2.1 A.bop).2 ((hS.2.1 A).1 hA)

/-- The tensor category of an object of `BrFus` is multifusion, so every central algebra on
it between two objects of `BrFus` is a 1-morphism of `BrFus`. -/
theorem one_of_toTensCat_eq (hS : S.IsBrFus) {A X Y : BrTensCat k} (hA : S.obj A) (hX : S.obj X)
    (hY : S.obj Y) {C : CentralAlg X Y} (h : C.toTensCat = A.toTensCat) : S.one C := by
  refine (hS.2.2.1 (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) C).2 ?_
  obtain ⟨T, F, _, _⟩ := C
  subst h
  exact ((hS.2.1 A).1 hA).1.2.1

end BraidedDualizability
