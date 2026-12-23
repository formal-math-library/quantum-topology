/-
Pseudofunctors of two variables from spans of pseudofunctors.
-/
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.CobordismLow.DimensionTwo.LocalSection
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Pseudofunctors of two variables from spans

Let `P : A ⟶ B`, `Q : A ⟶ C` and `R : A ⟶ D` be pseudofunctors such that the first two together
are an equivalence on every category of 1-morphisms and reach every pair of objects up to
equivalence. By the Whitehead theorem they define a pseudofunctor `B × C ⟶ D`, which therefore
carries pairs of adjunctions to adjunctions. At the images of a 1-morphism of `A` it is `R` of
it, up to the comparison equivalences.

* `BraidedDualizability.prodEquivalence`, `prodAdjunction`: pairs in a product of bicategories.
* `BraidedDualizability.pairPseudofunctor`, `pairPseudofunctorSquare`: the pseudofunctor.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BraidedDualizability

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]

/-- A pair of equivalences as an equivalence in the product. -/
def prodEquivalence {b b' : B} {c c' : C} (e : Bicategory.Equivalence b b')
    (e' : Bicategory.Equivalence c c') :
    Bicategory.Equivalence ((b, c) : B × C) (b', c') :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := e.hom ×ₘ e'.hom) (g := e.inv ×ₘ e'.inv)
    (Iso.prod e.unit e'.unit) (Iso.prod e.counit e'.counit)

/-- A pair of adjunctions as an adjunction in the product. -/
def prodAdjunction {b b' : B} {c c' : C} {f : b ⟶ b'} {g : b' ⟶ b} {f' : c ⟶ c'} {g' : c' ⟶ c}
    (h : f ⊣ g) (h' : f' ⊣ g') :
    (f ×ₘ f' : ((b, c) : B × C) ⟶ (b', c')) ⊣ (g ×ₘ g') where
  unit := h.unit ×ₘ h'.unit
  counit := h.counit ×ₘ h'.counit
  left_triangle := Prod.ext h.left_triangle h'.left_triangle
  right_triangle := Prod.ext h.right_triangle h'.right_triangle

variable (P : A ⥤ᵖ B) (Q : A ⥤ᵖ C) (R : A ⥤ᵖ D)
  [∀ a a', ((P.pairing Q).mapFunctor a a').IsEquivalence]
  (g : B × C → A) (e : ∀ p, Bicategory.Equivalence ((P.pairing Q).obj (g p)) p)

/-- The pseudofunctor of two variables of a span. -/
def pairPseudofunctor : B × C ⥤ᵖ D :=
  (Pseudofunctor.Whitehead.inverse (P.pairing Q) g e).comp R

/-- The comparison at an object of the apex. -/
def pairPseudofunctorApp (a : A) :
    (pairPseudofunctor P Q R g e).obj ((P.pairing Q).obj a) ⟶ R.obj a :=
  R.map (Pseudofunctor.Whitehead.unitApp (P.pairing Q) g e a)

/-- The comparisons are equivalences. -/
theorem exists_equivalence_pairPseudofunctorApp (a : A) :
    ∃ E : Bicategory.Equivalence ((pairPseudofunctor P Q R g e).obj ((P.pairing Q).obj a))
      (R.obj a), E.hom = pairPseudofunctorApp P Q R g e a := by
  obtain ⟨q, ⟨i⟩, ⟨j⟩⟩ := Pseudofunctor.Whitehead.isEquivalence_unitApp (P.pairing Q) g e a
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    ((R.mapId _).symm ≪≫ R.map₂Iso i ≪≫ R.mapComp _ _)
    ((R.mapComp _ _).symm ≪≫ R.map₂Iso j ≪≫ R.mapId _), rfl⟩

/-- At the images of a 1-morphism of the apex, the pseudofunctor is the third leg of it. -/
def pairPseudofunctorSquare {a a' : A} (u : a ⟶ a') :
    (pairPseudofunctor P Q R g e).map ((P.pairing Q).map u) ≫
        pairPseudofunctorApp P Q R g e a' ≅
      pairPseudofunctorApp P Q R g e a ≫ R.map u :=
  (R.mapComp _ _).symm ≪≫
    R.map₂Iso (Pseudofunctor.Whitehead.unitNat (P.pairing Q) g e u) ≪≫ R.mapComp _ _

end BraidedDualizability

end
