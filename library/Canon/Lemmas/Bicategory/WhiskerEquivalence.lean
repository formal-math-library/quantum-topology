/-
Whiskering by an equivalence is a bijection on invertible 2-cells.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.HomCongr

/-!
# Whiskering by an equivalence

If `g` is inverse to `f` up to invertible 2-cells, whiskering with `f` on either side is a
bijection between invertible 2-cells.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a}

/-- Precomposition with an equivalence `f` is an equivalence of categories of 1-cells. -/
def precompEquivalenceOfIso (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) (c : B) :
    (b ⟶ c) ≌ (a ⟶ c) :=
  CategoryTheory.Equivalence.mk ((precomposing a b c).obj f) ((precomposing b a c).obj g)
    ((leftUnitorNatIso b c).symm ≪≫ (precomposing b b c).mapIso ε.symm ≪≫
      associatorNatIsoRight g f c)
    ((associatorNatIsoRight f g c).symm ≪≫ (precomposing a a c).mapIso η.symm ≪≫
      leftUnitorNatIso a c)

/-- Postcomposition with an equivalence `f` is an equivalence of categories of 1-cells. -/
def postcompEquivalenceOfIso (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) (c : B) :
    (c ⟶ a) ≌ (c ⟶ b) :=
  CategoryTheory.Equivalence.mk ((postcomposing c a b).obj f) ((postcomposing c b a).obj g)
    ((rightUnitorNatIso c a).symm ≪≫ (postcomposing c a a).mapIso η ≪≫
      (associatorNatIsoLeft c f g).symm)
    (associatorNatIsoLeft c g f ≪≫ (postcomposing c b b).mapIso ε ≪≫ rightUnitorNatIso c b)

/-- Whiskering on the left with an equivalence is a bijection on invertible 2-cells. -/
noncomputable def whiskerLeftIsoEquiv (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) (h k : b ⟶ c) :
    (h ≅ k) ≃ (f ≫ h ≅ f ≫ k) :=
  (precompEquivalenceOfIso η ε c).fullyFaithfulFunctor.isoEquiv

/-- Whiskering on the right with an equivalence is a bijection on invertible 2-cells. -/
noncomputable def whiskerRightIsoEquiv (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) (h k : c ⟶ a) :
    (h ≅ k) ≃ (h ≫ f ≅ k ≫ f) :=
  (postcompEquivalenceOfIso η ε c).fullyFaithfulFunctor.isoEquiv

end CategoryTheory.Bicategory
