import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.End
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Conjugation by a 1-morphism with an inverse

Let `J : b ⟶ a` and `J' : a ⟶ b` be 1-morphisms of a bicategory. Conjugation `X ↦ J ≫ X ≫ J'` is a
functor from the endomorphisms of `a` to those of `b`. If `J` and `J'` are inverse to each other it
is an equivalence, and monoidal for the composition of endomorphisms when the isomorphisms are the
unit and the counit of an adjunction. In a linear bicategory it is linear.

## Main results

* `ComplementaryLemmas.Morita.conj`, `ComplementaryLemmas.Morita.isEquivalence_conj`
* `ComplementaryLemmas.Morita.conjCoreMonoidal`
* `ComplementaryLemmas.Morita.linear_conj`
-/

open CategoryTheory Bicategory

namespace ComplementaryLemmas.Morita

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Conjugation by two 1-morphisms in opposite directions, on categories of endomorphisms. -/
def conj (J : b ⟶ a) (J' : a ⟶ b) : (a ⟶ a) ⥤ (b ⟶ b) where
  obj X := J ≫ X ≫ J'
  map f := J ◁ f ▷ J'

/-- If `J ≫ J'` is an identity then conjugation back and forth is naturally isomorphic to the
identity functor. -/
def conjConj {J : b ⟶ a} {J' : a ⟶ b} (η : 𝟙 b ≅ J ≫ J') : 𝟭 (b ⟶ b) ≅ conj J' J ⋙ conj J J' :=
  NatIso.ofComponents (fun X => ((λ_ X).symm ≪≫ whiskerRightIso η X ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso ((J ≫ J') ≫ X) η ≪⊗≫ Iso.refl (J ≫ (J' ≫ X ≫ J) ≫ J') :))
    fun {X Y} f => by
      change f ≫ (λ_ Y).inv ≫ η.hom ▷ Y ≫ (ρ_ _).inv ≫ ((J ≫ J') ≫ Y) ◁ η.hom ⊗≫ 𝟙 _ =
        ((λ_ X).inv ≫ η.hom ▷ X ≫ (ρ_ _).inv ≫ ((J ≫ J') ≫ X) ◁ η.hom ⊗≫ 𝟙 _) ≫
          J ◁ (J' ◁ f ▷ J) ▷ J'
      calc _ = 𝟙 _ ⊗≫ (𝟙 b ◁ f ≫ η.hom ▷ Y) ⊗≫ ((J ≫ J') ≫ Y) ◁ η.hom ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ η.hom ▷ X ⊗≫ ((((J ≫ J') ◁ f) ▷ 𝟙 b) ≫ ((J ≫ J') ≫ Y) ◁ η.hom) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory

/-- Conjugation by an equivalence is an equivalence. -/
theorem isEquivalence_conj {J : b ⟶ a} {J' : a ⟶ b} (η : 𝟙 b ≅ J ≫ J') (ε : 𝟙 a ≅ J' ≫ J) :
    (conj J J').IsEquivalence :=
  (CategoryTheory.Equivalence.mk (conj J J') (conj J' J) (conjConj ε)
    (conjConj η).symm).isEquivalence_functor

/-- The product of two conjugates is the conjugate of the product. -/
def conjCompIso {J : b ⟶ a} {J' : a ⟶ b} (ε : J' ≫ J ≅ 𝟙 a) (X Y : a ⟶ a) :
    (J ≫ X ≫ J') ≫ J ≫ Y ≫ J' ≅ J ≫ (X ≫ Y) ≫ J' :=
  α_ J (X ≫ J') (J ≫ Y ≫ J') ≪≫ whiskerLeftIso J (α_ X J' (J ≫ Y ≫ J') ≪≫
    whiskerLeftIso X ((α_ J' J (Y ≫ J')).symm ≪≫ whiskerRightIso ε (Y ≫ J') ≪≫ λ_ (Y ≫ J')) ≪≫
      (α_ X Y J').symm)

/-- The isomorphism of `conjCompIso` is `ε` in the middle, up to coherence. -/
theorem conjCompIso_hom {J : b ⟶ a} {J' : a ⟶ b} (ε : J' ≫ J ≅ 𝟙 a) (X Y : a ⟶ a) :
    (conjCompIso ε X Y).hom = 𝟙 _ ⊗≫ (J ≫ X) ◁ ε.hom ▷ (Y ≫ J') ⊗≫ 𝟙 _ := by
  simp only [conjCompIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
  bicategory

/-- Conjugation by an adjoint equivalence is monoidal. -/
noncomputable def conjCoreMonoidal {J : b ⟶ a} {J' : a ⟶ b} (adj : Bicategory.Adjunction J J')
    [IsIso adj.unit] [IsIso adj.counit] : (conj J J').CoreMonoidal where
  εIso := asIso adj.unit ≪≫ whiskerLeftIso J (λ_ J').symm
  μIso := conjCompIso (asIso adj.counit)
  μIso_hom_natural_left {X Y} f Z := by
    change (J ◁ f ▷ J') ▷ (J ≫ Z ≫ J') ≫ (conjCompIso (asIso adj.counit) Y Z).hom =
      (conjCompIso (asIso adj.counit) X Z).hom ≫ J ◁ (f ▷ Z) ▷ J'
    simp only [conjCompIso_hom, asIso_hom]
    calc _ = 𝟙 _ ⊗≫ ((J ◁ f) ▷ (J' ≫ J) ≫ (J ≫ Y) ◁ adj.counit) ▷ (Z ≫ J') ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  μIso_hom_natural_right {X Y} Z f := by
    change (J ≫ Z ≫ J') ◁ (J ◁ f ▷ J') ≫ (conjCompIso (asIso adj.counit) Z Y).hom =
      (conjCompIso (asIso adj.counit) Z X).hom ≫ J ◁ (Z ◁ f) ▷ J'
    simp only [conjCompIso_hom, asIso_hom]
    calc _ = 𝟙 _ ⊗≫ (J ≫ Z) ◁ ((J' ≫ J) ◁ (f ▷ J') ≫ adj.counit ▷ (Y ≫ J')) ⊗≫ 𝟙 _ := by
          bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  associativity X Y Z := by
    change (conjCompIso (asIso adj.counit) X Y).hom ▷ (J ≫ Z ≫ J') ≫
      (conjCompIso (asIso adj.counit) (X ≫ Y) Z).hom ≫ J ◁ (α_ X Y Z).hom ▷ J' = (α_ _ _ _).hom ≫
      (J ≫ X ≫ J') ◁ (conjCompIso (asIso adj.counit) Y Z).hom ≫
        (conjCompIso (asIso adj.counit) X (Y ≫ Z)).hom
    simp only [conjCompIso_hom, asIso_hom]
    calc _ = 𝟙 _ ⊗≫ (J ≫ X) ◁ (adj.counit ▷ (Y ≫ J' ≫ J) ≫ 𝟙 a ◁ Y ◁ adj.counit) ▷ (Z ≫ J')
          ⊗≫ 𝟙 (J ≫ (X ≫ Y ≫ Z) ≫ J') := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  left_unitality X := by
    change (λ_ (J ≫ X ≫ J')).hom = (adj.unit ≫ J ◁ (λ_ J').inv) ▷ (J ≫ X ≫ J') ≫
      (conjCompIso (asIso adj.counit) (𝟙 a) X).hom ≫ J ◁ (λ_ X).hom ▷ J'
    simp only [conjCompIso_hom, asIso_hom]
    calc _ = 𝟙 _ ⊗≫ ((λ_ J).hom ≫ (ρ_ J).inv) ▷ (X ≫ J') ⊗≫ 𝟙 (J ≫ X ≫ J') := by bicategory
      _ = _ := by rw [← adj.left_triangle]; simp only [leftZigzag]; bicategory
  right_unitality X := by
    change (ρ_ (J ≫ X ≫ J')).hom = (J ≫ X ≫ J') ◁ (adj.unit ≫ J ◁ (λ_ J').inv) ≫
      (conjCompIso (asIso adj.counit) X (𝟙 a)).hom ≫ J ◁ (ρ_ X).hom ▷ J'
    simp only [conjCompIso_hom, asIso_hom]
    calc _ = 𝟙 _ ⊗≫ (J ≫ X) ◁ ((ρ_ J').hom ≫ (λ_ J').inv) ⊗≫ 𝟙 (J ≫ X ≫ J') := by bicategory
      _ = _ := by rw [← adj.right_triangle]; simp only [rightZigzag]; bicategory

variable (k : Type*) [CommRing k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [BicategoryLinear k B] (J : b ⟶ a) (J' : a ⟶ b)

include k in
/-- In a linear bicategory conjugation is additive. -/
theorem additive_conj : (conj J J').Additive where
  map_add {X Y f g} := by
    change J ◁ (f + g) ▷ J' = J ◁ f ▷ J' + J ◁ g ▷ J'
    rw [BicategoryLinear.add_whiskerRight k, BicategoryLinear.whiskerLeft_add k]

/-- In a linear bicategory conjugation is linear. -/
theorem linear_conj : (conj J J').Linear k where
  map_smul f r := by
    change J ◁ (r • f) ▷ J' = r • J ◁ f ▷ J'
    rw [BicategoryLinear.smul_whiskerRight, BicategoryLinear.whiskerLeft_smul]

end ComplementaryLemmas.Morita
