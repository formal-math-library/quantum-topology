import Canon.Lemmas.AGS.CharacterLoop
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Automorphisms of the acting algebra from automorphisms of the module

When an algebra acts faithfully on an object, every automorphism of the object gives exactly one
endomorphism of the algebra that intertwines it, and this is a map of algebras.  It carries the
operators of a matrix and of an invariant element to their conjugates.

## Main results

* `DefectTQFT.exists_endomorphism_of_iso`: the endomorphism and its laws.
* `DefectTQFT.isActionFamily_conjFamily`: conjugate families.
-/

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory MonObj AGS

namespace DefectTQFT

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- A family of operators conjugated by an automorphism of the object. -/
def conjFamily {W : C} (K : W ≅ W) (φ : ∀ V : C, V ⊗ W ⟶ V ⊗ W) (V : C) : V ⊗ W ⟶ V ⊗ W :=
  V ◁ K.inv ≫ φ V ≫ V ◁ K.hom

variable {W : C} {φ ψ : ∀ V : C, V ⊗ W ⟶ V ⊗ W}

/-- Carrying a conjugated map past an object. -/
theorem conjLeft_conjugate (K : W ≅ W) (U V : C) (h : U ⊗ W ⟶ U ⊗ W) :
    conjLeft V (U ◁ K.inv ≫ h ≫ U ◁ K.hom) =
      U ◁ V ◁ K.inv ≫ conjLeft V h ≫ U ◁ V ◁ K.hom := by
  rw [conjLeft_comp, conjLeft_comp, conjLeft_whiskerLeft, conjLeft_whiskerLeft]

/-- A conjugate of a multiplicative family is multiplicative. -/
theorem isActionFamily_conjFamily (hφ : IsActionFamily φ) (K : W ≅ W) :
    IsActionFamily (conjFamily K φ) where
  natural f := by
    simp only [conjFamily, Category.assoc]
    rw [← whisker_exchange_assoc, reassoc_of% hφ.natural f, ← whisker_exchange]
  tensor U V := by
    simp only [conjFamily, conjLeft_conjugate, hφ.tensor U V, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    simp
  unit := by
    simp [conjFamily, hφ.unit]

variable [RightRigidCategory C] {A : C} [MonObj A] {act : A ⊗ W ⟶ W}

omit [BraidedCategory C] in
omit [BraidedCategory C] in
/-- **An automorphism of a faithful module gives a map of algebras.** -/
theorem exists_endomorphism_of_iso (hmul : μ[A] ▷ W ≫ act = (α_ A A W).hom ≫ A ◁ act ≫ act)
    (hone : η[A] ▷ W ≫ act = (λ_ W).hom) (hfaith : IsFaithfulAction act) (K : W ≅ W) :
    ∃ f : A ⟶ A, IsMonHom f ∧ f ▷ W ≫ act = A ◁ K.inv ≫ act ≫ K.hom ∧
      (∀ {Z : C} (x : Z ⟶ A), (x ≫ f) ▷ W ≫ act = Z ◁ K.inv ≫ (x ▷ W ≫ act) ≫ K.hom) ∧
      ∀ f' : A ⟶ A, f' ▷ W ≫ act = A ◁ K.inv ≫ act ≫ K.hom → f' = f := by
  obtain ⟨f, hf⟩ := (hfaith.bijective A).2 (A ◁ K.inv ≫ act ≫ K.hom)
  have hf' : f ▷ W ≫ act = A ◁ K.inv ≫ act ≫ K.hom := hf
  have hx : ∀ {Z : C} (x : Z ⟶ A),
      (x ≫ f) ▷ W ≫ act = Z ◁ K.inv ≫ (x ▷ W ≫ act) ≫ K.hom := fun x => by
    rw [comp_whiskerRight_assoc, hf', ← whisker_exchange_assoc, Category.assoc]
  refine ⟨f, { one_hom := (hfaith.bijective _).1 ?_, mul_hom := (hfaith.bijective _).1 ?_ }, hf',
    hx, fun f' h' => (hfaith.bijective A).1 (h'.trans hf'.symm)⟩
  · change (η[A] ≫ f) ▷ W ≫ act = η[A] ▷ W ≫ act
    rw [hx, hone]
    simp
  · change (μ[A] ≫ f) ▷ W ≫ act = ((f ⊗ₘ f) ≫ μ[A]) ▷ W ≫ act
    rw [hx, hmul, comp_whiskerRight_assoc, hmul, tensorHom_whiskerRight_comp, hf']
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whiskerLeft_comp_assoc A K.hom K.inv, Iso.hom_inv_id]
    simp

end DefectTQFT
