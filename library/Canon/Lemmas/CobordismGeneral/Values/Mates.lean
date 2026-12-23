import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-!
# Bending by a duality whose whiskerings are functors

In a 3-category a 1-morphism `x` with a dual `x'` gives an equivalence between the 2-morphisms out
of a composite with `x` and the 2-morphisms into a composite with `x'`: whisker with `x'` and
precompose with the unit, and back, whisker with `x` and postcompose with the counit.  Seen in the
two hom bicategories the whiskerings are functors, and all that is used is that they commute with
composition, that whiskering past the other end slides, and that the zigzag is invertible.

## Main results

* `CobordismGeneral.Exchange.bendUnitCounitPreIso`: bending and back precomposes with the zigzag.
* `CobordismGeneral.Exchange.bendUnitCounitIso`, `bendCounitUnitIso`: the two composites.
* `CobordismGeneral.Exchange.isEquivalence_bend`: hence bending is an equivalence.
-/

universe w v u w' v' u'

open CategoryTheory Bicategory

namespace CobordismGeneral.Exchange

variable {B : Type u} [Bicategory.{w, v} B] {B' : Type u'} [Bicategory.{w', v'} B']
  {P Q S c : B} {b M N U : B'}
  (η : b ⟶ M) (G : (P ⟶ c) ⥤ (M ⟶ N)) (F : (b ⟶ N) ⥤ (P ⟶ Q)) (ε : Q ⟶ c)

/-- Bending by the unit: whiskering followed by precomposition with the unit. -/
abbrev bendUnit : (P ⟶ c) ⥤ (b ⟶ N) :=
  G ⋙ (precomposing b M N).obj η

/-- Bending by the counit: whiskering followed by postcomposition with the counit. -/
abbrev bendCounit : (b ⟶ N) ⥤ (P ⟶ c) :=
  F ⋙ (postcomposing P Q c).obj ε

/-- Bending by the unit and back is precomposing with the zigzag at the source. -/
def bendUnitCounitPreIso {F₁ : P ⟶ S} {F₂ : (M ⟶ N) ⥤ (S ⟶ Q)} {ε' : S ⟶ P}
    (φ : (precomposing b M N).obj η ⋙ F ≅ F₂ ⋙ (precomposing P S Q).obj F₁)
    (σ : G ⋙ F₂ ⋙ (postcomposing S Q c).obj ε ≅ (precomposing S P c).obj ε') :
    bendUnit η G ⋙ bendCounit F ε ≅ (precomposing P P c).obj (F₁ ≫ ε') :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft G
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft F₂ (associatorNatIsoMiddle F₁ ε)) ≪≫
    Functor.isoWhiskerLeft G (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ _ ≪≫
    (associatorNatIsoRight F₁ ε' c).symm

/-- Bending by the unit and back is the identity, by the zigzag at the source. -/
def bendUnitCounitIso {F₁ : P ⟶ S} {F₂ : (M ⟶ N) ⥤ (S ⟶ Q)} {ε' : S ⟶ P}
    (φ : (precomposing b M N).obj η ⋙ F ≅ F₂ ⋙ (precomposing P S Q).obj F₁)
    (σ : G ⋙ F₂ ⋙ (postcomposing S Q c).obj ε ≅ (precomposing S P c).obj ε')
    (z : F₁ ≫ ε' ≅ 𝟙 P) : bendUnit η G ⋙ bendCounit F ε ≅ 𝟭 (P ⟶ c) :=
  bendUnitCounitPreIso η G F ε φ σ ≪≫ (precomposing P P c).mapIso z ≪≫ leftUnitorNatIso P c

/-- Bending by the counit and back is the identity, by the zigzag at the target. -/
def bendCounitUnitIso {G₁ : (P ⟶ Q) ⥤ (M ⟶ U)} {h : U ⟶ N} {η' : N ⟶ U}
    (φ : (postcomposing P Q c).obj ε ⋙ G ≅ G₁ ⋙ (postcomposing M U N).obj h)
    (σ : F ⋙ G₁ ⋙ (precomposing b M U).obj η ≅ (postcomposing b N U).obj η')
    (z : η' ≫ h ≅ 𝟙 N) : bendCounit F ε ⋙ bendUnit η G ≅ 𝟭 (b ⟶ N) :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft F
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight φ _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft G₁ (associatorNatIsoMiddle η h).symm) ≪≫
    Functor.isoWhiskerLeft F (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight σ _ ≪≫
    associatorNatIsoLeft b η' h ≪≫ (postcomposing b N N).mapIso z ≪≫ rightUnitorNatIso b N

/-- **Bending is an equivalence.** -/
theorem isEquivalence_bend (e : bendUnit η G ⋙ bendCounit F ε ≅ 𝟭 (P ⟶ c))
    (e' : bendCounit F ε ⋙ bendUnit η G ≅ 𝟭 (b ⟶ N)) :
    (bendUnit η G).IsEquivalence ∧ (bendCounit F ε).IsEquivalence :=
  ⟨(CategoryTheory.Equivalence.mk (bendUnit η G) (bendCounit F ε) e.symm e').isEquivalence_functor,
    (CategoryTheory.Equivalence.mk (bendCounit F ε) (bendUnit η G) e'.symm e).isEquivalence_functor⟩

end CobordismGeneral.Exchange
