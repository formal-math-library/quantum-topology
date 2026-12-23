/-
Squares of the images of an adjoint pair.
-/
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Adjunction
import Canon.CategoryTheory.Bicategory.Pointed

/-!
# Squares between the images of an adjoint pair

* `Canon.Bridge.imageSquares_mate`: the squares of the images of an adjoint pair between two
  equivalences are mates.
* `Canon.Bridge.isCompatible_isoOfIdSides`: a square over identities is compatible with a
  trivialisation and the one it induces on the other side.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bridge

variable {C : Type*} [Bicategory C] {a a' b b' : C}

/-- The unit of an adjoint equivalence beside its 1-cell is the inverse counit beside it. -/
theorem unit_whiskerRight_eq (e : a ≌ b) :
    e.unit.hom ▷ e.hom = 𝟙 _ ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by
  have h := e.left_triangle_hom
  dsimp [leftZigzag] at h
  calc _ = (e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom) ⊗≫ e.hom ◁ e.counit.inv ⊗≫ 𝟙 _ := by
        simp [bicategoricalComp]
    _ = _ := by
        rw [show e.unit.hom ▷ e.hom ⊗≫ e.hom ◁ e.counit.hom = (λ_ _).hom ≫ (ρ_ _).inv from h]
        bicategory

/-- The squares of the images of an adjoint pair between two equivalences are mates. -/
theorem imageSquares_mate (e₁ : a ≌ a') (e₂ : b ≌ b') {l : a' ⟶ b'} {r : b' ⟶ a'} (A : l ⊣ r) :
    mateEquiv ((Equivalence.homAdjunction e₁).comp (A.comp (Equivalence.invAdjunction e₂))) A
        (((ρ_ _).symm ≪≫ whiskerLeftIso _ e₂.counit.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ e₁.hom l e₂.inv) _ :
            BicatSquare (e₁.hom ≫ l ≫ e₂.inv) l e₁.hom e₂.hom)).hom =
      ((ρ_ _).symm ≪≫ whiskerLeftIso _ e₁.counit.symm ≪≫ (α_ _ _ _).symm :
            BicatSquare ((e₂.hom ≫ r) ≫ e₁.inv) r e₂.hom e₁.hom).inv := by
  refine (BicatSquare.inv_eq_mateEquiv _ A _ _ ?_).symm
  set u₂ := e₂.counit.inv
  calc
    _ = 𝟙 _ ⊗≫ e₁.hom ◁ (((A.unit ⊗≫ l ◁ u₂ ▷ r ⊗≫ 𝟙 ((l ≫ e₂.inv) ≫ e₂.hom ≫ r)) ▷ 𝟙 a') ≫
          ((l ≫ e₂.inv) ≫ e₂.hom ≫ r) ◁ e₁.counit.inv) ⊗≫ 𝟙 _ := by
      simp only [BicatSquare.paste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ e₁.hom ◁ ((𝟙 a' ◁ e₁.counit.inv) ≫
          (A.unit ⊗≫ l ◁ u₂ ▷ r ⊗≫ 𝟙 ((l ≫ e₂.inv) ≫ e₂.hom ≫ r)) ▷ (e₁.inv ≫ e₁.hom)) ⊗≫
          𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙 _ ⊗≫ e₁.hom ◁ e₁.counit.inv ⊗≫ 𝟙 _ :
          𝟙 a ≫ e₁.hom ⟶ (e₁.hom ≫ e₁.inv) ≫ e₁.hom) ⊗≫
          e₁.hom ◁ (A.unit ⊗≫ l ◁ u₂ ▷ r ⊗≫ 𝟙 ((l ≫ e₂.inv) ≫ e₂.hom ≫ r)) ▷
            (e₁.inv ≫ e₁.hom) ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [← unit_whiskerRight_eq]
      simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit, BicatSquare.id,
        Equivalence.homAdjunction, Equivalence.invAdjunction, Iso.trans_hom, Iso.symm_hom]
      bicategory

/-- A square over identities is compatible with a trivialisation and the trivialisation it
induces on the other side. -/
theorem isCompatible_isoOfIdSides {X : C} {u v : X ⟶ X} (σ : BicatSquare u v (𝟙 X) (𝟙 X))
    (p : v ≅ 𝟙 X) :
    BicatSquare.IsCompatible σ (BicatSquare.id (𝟙 X)) (BicatSquare.isoOfIdSides σ ≪≫ p) p := by
  simp [BicatSquare.IsCompatible, BicatSquare.isoOfIdSides, BicatSquare.id,
    unitors_inv_equal]

end Canon.Bridge
