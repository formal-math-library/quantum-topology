import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension

noncomputable section

namespace CategoryTheory

open MonoidalCategory

universe v u

namespace PivotalComparison

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two morphisms into a left dual `P` of `Y` are equal when their whiskered counits are. -/
theorem eq_of_whisker_comp_ev {Z P Y : C} [ExactPairing P Y] {g h : Z ⟶ P}
    (e : Y ◁ g ≫ ε_ P Y = Y ◁ h ≫ ε_ P Y) : g = h := by
  have key : ∀ k : Z ⟶ P, k = (λ_ _).inv ≫ η_ P Y ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (Y ◁ k ≫ ε_ P Y) ≫ (ρ_ _).hom := by
    intro k
    have z := ExactPairing.evaluation_coevaluation P Y
    calc k = k ≫ (λ_ _).inv ≫ (η_ P Y ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ ε_ P Y) ≫ (ρ_ _).hom := by
          rw [z]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
          monoidal
  rw [key g, key h, e]

/-- The counits of two left duals of `Y` are matched by `leftDualIso`. -/
theorem whisker_leftDualIso_ev {X₁ X₂ Y : C} (p : ExactPairing X₁ Y) (q : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p q).hom ≫ ε_ X₂ Y = ε_ X₁ Y := by
  have h := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

/-- The counits of two right duals of `X` are matched by `rightDualIso`. -/
theorem rightDualIso_whisker_ev {X Y₁ Y₂ : C} (p : ExactPairing X Y₁) (q : ExactPairing X Y₂) :
    (rightDualIso p q).hom ▷ X ≫ ε_ X Y₂ = ε_ X Y₁ := by
  have h := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y₂⟩ ⟨Y₁⟩ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

/-- Two morphisms into a right dual `Y` of `X` are equal when their whiskered counits are. -/
theorem eq_of_comp_whisker_ev {Z X Y : C} [ExactPairing X Y] {g h : Z ⟶ Y}
    (e : g ▷ X ≫ ε_ X Y = h ▷ X ≫ ε_ X Y) : g = h := by
  have key : ∀ k : Z ⟶ Y, k = (ρ_ _).inv ≫ _ ◁ η_ X Y ≫ (α_ _ _ _).inv ≫
      (k ▷ X ≫ ε_ X Y) ▷ _ ≫ (λ_ _).hom := by
    intro k
    have z := ExactPairing.coevaluation_evaluation X Y
    calc k = k ≫ (ρ_ _).inv ≫ (_ ◁ η_ X Y ≫ (α_ _ _ _).inv ≫
          ε_ X Y ▷ _) ≫ (λ_ _).hom := by
          rw [z]; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
          monoidal
  rw [key g, key h, e]

/-- Uniqueness of left duals: a morphism matching the counits is `(leftDualIso p q).hom`. -/
theorem leftDualIso_hom_eq {X₁ X₂ Y : C} (p : ExactPairing X₁ Y) (q : ExactPairing X₂ Y)
    (f : X₁ ⟶ X₂) (hf : Y ◁ f ≫ ε_ X₂ Y = ε_ X₁ Y) : (leftDualIso p q).hom = f :=
  eq_of_whisker_comp_ev (Y := Y) (by rw [whisker_leftDualIso_ev, hf])

/-- Uniqueness of right duals: a morphism matching the counits is `(rightDualIso p q).hom`. -/
theorem rightDualIso_hom_eq {X Y₁ Y₂ : C} (p : ExactPairing X Y₁) (q : ExactPairing X Y₂)
    (f : Y₁ ⟶ Y₂) (hf : f ▷ X ≫ ε_ X Y₂ = ε_ X Y₁) : (rightDualIso p q).hom = f :=
  eq_of_comp_whisker_ev (X := X) (by rw [rightDualIso_whisker_ev, hf])

/-- The counit of `(ᘁ(X ⊗ Y), X ⊗ Y)` after `leftDualTensorIso⁻¹` is the nested pair of counits. -/
theorem whisker_leftDualTensorIso_inv [LeftRigidCategory C] (X Y : C) :
    (X ⊗ Y) ◁ (leftDualTensorIso X Y).inv ≫ ε_ (ᘁ(X ⊗ Y) : C) (X ⊗ Y) =
      𝟙 _ ⊗≫ X ◁ (ε_ (ᘁY : C) Y ▷ (ᘁX : C)) ⊗≫ ε_ (ᘁX : C) X := by
  have h := @leftAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    (LeftRigidCategory.leftDual (X ⊗ Y)) ⟨(ᘁY : C) ⊗ (ᘁX : C)⟩ (𝟙 _)
  rw [id_whiskerRight, Category.id_comp] at h
  exact h

end PivotalComparison

namespace MonoidalCategory.PivotalStructure

open PivotalComparison

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C] (φ : PivotalStructure C)

/-- The identification `ᘁA ≅ Aᘁ` of the left and the right dual of `A` that a pivotal structure
`a_A : A ≅ (Aᘁ)ᘁ` gives: transported along `a_A`, the pairing of `Aᘁ` with `(Aᘁ)ᘁ` makes `Aᘁ` a
left dual of `A`, and left duals are unique up to `leftDualIso`. -/
def leftRightDualIso (A : C) : (ᘁA : C) ≅ Aᘁ :=
  leftDualIso (inferInstance : ExactPairing (ᘁA : C) A) (exactPairingCongrRight (φ.iso A))

/-- The pivot `A ≅ ᘁ(ᘁA)` on left duals that a pivotal structure on right duals gives: through
`leftRightDualIso`, `ᘁA` is a right dual of `A`, and left duals of `ᘁA` are unique. -/
def pivotLeft (A : C) : A ≅ ᘁ(ᘁA) :=
  leftDualIso (exactPairingCongrRight (X := A) (Y := (ᘁA : C)) (Y' := Aᘁ) (φ.leftRightDualIso A))
    (inferInstance : ExactPairing (ᘁ(ᘁA) : C) (ᘁA : C))

/-- `leftRightDualIso` carries the counit of `(Aᘁ, A)` made from `a_A` to the counit of
`(ᘁA, A)`. -/
theorem whisker_leftRightDualIso_ev (A : C) :
    A ◁ (φ.leftRightDualIso A).hom ≫ (φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ = ε_ (ᘁA : C) A :=
  whisker_leftDualIso_ev _ _

/-- `pivotLeft` carries the counit of `(ᘁ(ᘁA), ᘁA)` to the counit of `(A, Aᘁ)` read through
`leftRightDualIso`. -/
theorem whisker_pivotLeft_ev (A : C) :
    (ᘁA : C) ◁ (φ.pivotLeft A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
      (φ.leftRightDualIso A).hom ▷ A ≫ ε_ A Aᘁ :=
  whisker_leftDualIso_ev _ _

/-- Naturality of `leftRightDualIso`: it intertwines the left and the right adjoint mates. -/
theorem leftRightDualIso_naturality {A B : C} (f : A ⟶ B) :
    leftAdjointMate f ≫ (φ.leftRightDualIso A).hom =
      (φ.leftRightDualIso B).hom ≫ rightAdjointMate f := by
  let _ : ExactPairing Aᘁ A := exactPairingCongrRight (φ.iso A)
  apply eq_of_whisker_comp_ev (Y := A)
  change A ◁ _ ≫ (φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ =
    A ◁ _ ≫ (φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ
  calc A ◁ (leftAdjointMate f ≫ (φ.leftRightDualIso A).hom) ≫ (φ.iso A).hom ▷ Aᘁ ≫
        ε_ Aᘁ (Aᘁ)ᘁ
      = A ◁ leftAdjointMate f ≫ ε_ (ᘁA : C) A := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, φ.whisker_leftRightDualIso_ev]
    _ = f ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B := leftAdjointMate_comp_evaluation f
    _ = f ▷ (ᘁB : C) ≫ B ◁ (φ.leftRightDualIso B).hom ≫ (φ.iso B).hom ▷ Bᘁ ≫
          ε_ Bᘁ (Bᘁ)ᘁ := by
        rw [φ.whisker_leftRightDualIso_ev]
    _ = A ◁ (φ.leftRightDualIso B).hom ≫ (f ≫ (φ.iso B).hom) ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ := by
        rw [comp_whiskerRight_assoc]
        conv_rhs => rw [whisker_exchange_assoc]
    _ = A ◁ (φ.leftRightDualIso B).hom ≫
          ((φ.iso A).hom ≫ rightAdjointMate (rightAdjointMate f)) ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ := by
        rw [φ.naturality]
    _ = A ◁ (φ.leftRightDualIso B).hom ≫ (φ.iso A).hom ▷ Bᘁ ≫
          (Aᘁ)ᘁ ◁ rightAdjointMate f ≫ ε_ Aᘁ (Aᘁ)ᘁ := by
        rw [comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]
    _ = A ◁ ((φ.leftRightDualIso B).hom ≫ rightAdjointMate f) ≫ (φ.iso A).hom ▷ Aᘁ ≫
          ε_ Aᘁ (Aᘁ)ᘁ := by
        conv_rhs => rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]

/-- Naturality of `pivotLeft`: the field `pivot_naturality` of `PivotalCategory`. -/
theorem pivotLeft_naturality {A B : C} (f : A ⟶ B) :
    f ≫ (φ.pivotLeft B).hom = (φ.pivotLeft A).hom ≫ leftAdjointMate (leftAdjointMate f) := by
  apply eq_of_whisker_comp_ev (Y := (ᘁB : C))
  calc (ᘁB : C) ◁ (f ≫ (φ.pivotLeft B).hom) ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)
      = (ᘁB : C) ◁ f ≫ (φ.leftRightDualIso B).hom ▷ B ≫ ε_ B Bᘁ := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, φ.whisker_pivotLeft_ev]
    _ = (φ.leftRightDualIso B).hom ▷ A ≫ Bᘁ ◁ f ≫ ε_ B Bᘁ := by
        rw [whisker_exchange_assoc]
    _ = (φ.leftRightDualIso B).hom ▷ A ≫ rightAdjointMate f ▷ A ≫ ε_ A Aᘁ := by
        rw [rightAdjointMate_comp_evaluation]
    _ = (leftAdjointMate f ≫ (φ.leftRightDualIso A).hom) ▷ A ≫ ε_ A Aᘁ := by
        rw [φ.leftRightDualIso_naturality, comp_whiskerRight_assoc]
    _ = leftAdjointMate f ▷ A ≫ (ᘁA : C) ◁ (φ.pivotLeft A).hom ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := by
        rw [comp_whiskerRight_assoc, φ.whisker_pivotLeft_ev]
    _ = (ᘁB : C) ◁ (φ.pivotLeft A).hom ≫ leftAdjointMate f ▷ (ᘁ(ᘁA) : C) ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := by
        rw [whisker_exchange_assoc]
    _ = (ᘁB : C) ◁ ((φ.pivotLeft A).hom ≫ leftAdjointMate (leftAdjointMate f)) ≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation]

omit [LeftRigidCategory C] in
/-- Monoidality of the counits made from `a`: the nested pair of counits of `(Bᘁ, B)` and
`(Aᘁ, A)`, read on `(A ⊗ B)ᘁ` through `rightDualTensorIso`, is the counit made from `a_{A ⊗ B}`.
This is where the monoidality field `tensor` of the pivotal structure enters. -/
theorem whisker_rightDualTensorIso_ev (A B : C) :
    (A ⊗ B) ◁ (rightDualTensorIso A B).hom ≫
      (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
        ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ)) =
      (φ.iso (A ⊗ B)).hom ▷ (A ⊗ B)ᘁ ≫ ε_ (A ⊗ B)ᘁ ((A ⊗ B)ᘁ)ᘁ := by
  have hR : (rightDualTensorIso Bᘁ Aᘁ).hom ▷ (Bᘁ ⊗ Aᘁ) ≫
      (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ) =
      ε_ (Bᘁ ⊗ Aᘁ) (Bᘁ ⊗ Aᘁ)ᘁ :=
    rightDualIso_whisker_ev _ _
  have hR' : 𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ =
      (rightDualTensorIso Bᘁ Aᘁ).inv ▷ ((Bᘁ : C) ⊗ (Aᘁ : C)) ≫
        ε_ ((Bᘁ : C) ⊗ (Aᘁ : C)) ((Bᘁ : C) ⊗ (Aᘁ : C))ᘁ := by
    rw [← hR, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have hT : ((φ.iso A).hom ⊗ₘ (φ.iso B).hom) ≫ (rightDualTensorIso Bᘁ Aᘁ).inv =
      (φ.iso (A ⊗ B)).hom ≫ rightAdjointMate (rightDualTensorIso A B).inv := by
    rw [← φ.tensor, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hE : 𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
        ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ) =
      ((φ.iso A).hom ⊗ₘ (φ.iso B).hom) ▷ (Bᘁ ⊗ Aᘁ) ≫
        (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ) := by
    symm
    calc ((φ.iso A).hom ⊗ₘ (φ.iso B).hom) ▷ (Bᘁ ⊗ Aᘁ) ≫
          (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ)
        = 𝟙 _ ⊗≫ (A ◁ ((φ.iso B).hom ▷ Bᘁ) ≫ ((φ.iso A).hom ▷ ((Bᘁ)ᘁ ⊗ Bᘁ) ≫
            ((Aᘁ)ᘁ : C) ◁ ε_ Bᘁ (Bᘁ)ᘁ)) ▷ Aᘁ ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ := by
          rw [tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ((φ.iso B).hom ▷ Bᘁ) ≫ (A ◁ ε_ Bᘁ (Bᘁ)ᘁ ≫
            (φ.iso A).hom ▷ 𝟙_ C)) ▷ Aᘁ ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ := by
          rw [← whisker_exchange]
      _ = _ := by monoidal
  calc (A ⊗ B) ◁ (rightDualTensorIso A B).hom ≫
        (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
          ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ))
      = (A ⊗ B) ◁ (rightDualTensorIso A B).hom ≫
          ((φ.iso (A ⊗ B)).hom ≫ rightAdjointMate (rightDualTensorIso A B).inv) ▷
            (Bᘁ ⊗ Aᘁ) ≫ ε_ (Bᘁ ⊗ Aᘁ) (Bᘁ ⊗ Aᘁ)ᘁ := by
        rw [hE, hR', ← comp_whiskerRight_assoc, hT]
    _ = (A ⊗ B) ◁ (rightDualTensorIso A B).hom ≫ (φ.iso (A ⊗ B)).hom ▷ (Bᘁ ⊗ Aᘁ) ≫
          (((A ⊗ B)ᘁ)ᘁ : C) ◁(rightDualTensorIso A B).inv ≫ ε_ (A ⊗ B)ᘁ ((A ⊗ B)ᘁ)ᘁ := by
        rw [comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]
    _ = (φ.iso (A ⊗ B)).hom ▷ (A ⊗ B)ᘁ ≫
          (((A ⊗ B)ᘁ)ᘁ : C) ◁((rightDualTensorIso A B).hom ≫ (rightDualTensorIso A B).inv) ≫
            ε_ (A ⊗ B)ᘁ ((A ⊗ B)ᘁ)ᘁ := by
        rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = _ := by
        rw [Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Monoidality of `leftRightDualIso`: through `leftDualTensorIso` and `rightDualTensorIso` it
is the tensor of its components, in reversed order. -/
theorem leftRightDualIso_tensor (A B : C) :
    (φ.leftRightDualIso (A ⊗ B)).hom ≫ (rightDualTensorIso A B).hom =
      (leftDualTensorIso A B).hom ≫
        ((φ.leftRightDualIso B).hom ⊗ₘ (φ.leftRightDualIso A).hom) := by
  let _ : ExactPairing Aᘁ A := exactPairingCongrRight (φ.iso A)
  let _ : ExactPairing Bᘁ B := exactPairingCongrRight (φ.iso B)
  let _ : ExactPairing (Bᘁ ⊗ Aᘁ) (A ⊗ B) := ExactPairing.tensor
  apply eq_of_whisker_comp_ev (Y := A ⊗ B) (P := Bᘁ ⊗ Aᘁ)
  change (A ⊗ B) ◁ _ ≫ (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
      ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ)) =
    (A ⊗ B) ◁ _ ≫ (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
      ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ))
  have hL : (A ⊗ B) ◁ (leftDualTensorIso A B).hom ≫
      (𝟙 _ ⊗≫ A ◁ (ε_ (ᘁB : C) B ▷ (ᘁA : C)) ⊗≫ ε_ (ᘁA : C) A) =
      ε_ (ᘁ(A ⊗ B) : C) (A ⊗ B) :=
    whisker_leftDualIso_ev _ _
  have hM : (A ⊗ B) ◁ ((φ.leftRightDualIso B).hom ⊗ₘ (φ.leftRightDualIso A).hom) ≫
      (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
        ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ)) =
      𝟙 _ ⊗≫ A ◁ (ε_ (ᘁB : C) B ▷ (ᘁA : C)) ⊗≫ ε_ (ᘁA : C) A := by
    calc (A ⊗ B) ◁ ((φ.leftRightDualIso B).hom ⊗ₘ (φ.leftRightDualIso A).hom) ≫
          (𝟙 _ ⊗≫ A ◁ (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
            ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ))
        = 𝟙 _ ⊗≫ A ◁ ((B ◁ (φ.leftRightDualIso B).hom) ▷ (ᘁA : C) ≫
            ((B ⊗ Bᘁ) ◁ (φ.leftRightDualIso A).hom ≫
              ((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ)) ⊗≫
            ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ) := by
          rw [tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ (φ.leftRightDualIso B).hom) ▷ (ᘁA : C) ≫
            (((φ.iso B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ (ᘁA : C) ≫
              𝟙_ C ◁ (φ.leftRightDualIso A).hom)) ⊗≫
            ((φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ) := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ (φ.leftRightDualIso B).hom ≫ (φ.iso B).hom ▷ Bᘁ ≫
            ε_ Bᘁ (Bᘁ)ᘁ) ▷ (ᘁA : C)) ⊗≫
            (A ◁ (φ.leftRightDualIso A).hom ≫ (φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ) := by
          monoidal
      _ = _ := by
          rw [φ.whisker_leftRightDualIso_ev, φ.whisker_leftRightDualIso_ev]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    φ.whisker_rightDualTensorIso_ev, φ.whisker_leftRightDualIso_ev, hM, hL]

/-- Monoidality of `pivotLeft`: the field `pivot_tensor` of `PivotalCategory`, square (4.3). -/
theorem pivotLeft_tensor (A B : C) :
    (φ.pivotLeft (A ⊗ B)).hom = ((φ.pivotLeft A).hom ⊗ₘ (φ.pivotLeft B).hom) ≫
      (leftDualTensorIso (ᘁB) (ᘁA)).inv ≫ leftAdjointMate (leftDualTensorIso A B).hom := by
  apply eq_of_whisker_comp_ev (Y := (ᘁ(A ⊗ B) : C))
  rw [φ.whisker_pivotLeft_ev]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_leftDualTensorIso_inv]
  have hP : ((ᘁB : C) ⊗ (ᘁA : C)) ◁ ((φ.pivotLeft A).hom ⊗ₘ (φ.pivotLeft B).hom) ≫
      (𝟙 _ ⊗≫ (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫
        ε_ (ᘁ(ᘁB) : C) (ᘁB : C)) =
      ((φ.leftRightDualIso B).hom ⊗ₘ (φ.leftRightDualIso A).hom) ▷ (A ⊗ B) ≫
        (𝟙 _ ⊗≫ (Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B) ⊗≫ ε_ B Bᘁ) := by
    calc ((ᘁB : C) ⊗ (ᘁA : C)) ◁ ((φ.pivotLeft A).hom ⊗ₘ (φ.pivotLeft B).hom) ≫
          (𝟙 _ ⊗≫ (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫
            ε_ (ᘁ(ᘁB) : C) (ᘁB : C))
        = 𝟙 _ ⊗≫ (ᘁB : C) ◁ (((ᘁA : C) ◁ (φ.pivotLeft A).hom) ▷ B ≫
            (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ (φ.pivotLeft B).hom ≫
              ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C))) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
          rw [tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ (((ᘁA : C) ◁ (φ.pivotLeft A).hom) ▷ B ≫
            (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ (φ.pivotLeft B).hom)) ⊗≫
            ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
          rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ (((ᘁA : C) ◁ (φ.pivotLeft A).hom ≫
            ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
            ((ᘁB : C) ◁ (φ.pivotLeft B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)) := by
          monoidal
      _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ (((φ.leftRightDualIso A).hom ▷ A ≫ ε_ A Aᘁ) ▷ B) ⊗≫
            ((φ.leftRightDualIso B).hom ▷ B ≫ ε_ B Bᘁ) := by
          rw [φ.whisker_pivotLeft_ev, φ.whisker_pivotLeft_ev]
      _ = 𝟙 _ ⊗≫ ((ᘁB : C) ◁ ((φ.leftRightDualIso A).hom ▷ A)) ▷ B ⊗≫
            ((ᘁB : C) ◁ (ε_ A Aᘁ ▷ B) ≫ (φ.leftRightDualIso B).hom ▷ (𝟙_ C ⊗ B)) ⊗≫
            ε_ B Bᘁ := by
          monoidal
      _ = 𝟙 _ ⊗≫ ((ᘁB : C) ◁ ((φ.leftRightDualIso A).hom ▷ A)) ▷ B ⊗≫
            ((φ.leftRightDualIso B).hom ▷ ((Aᘁ ⊗ A) ⊗ B) ≫ Bᘁ ◁ (ε_ A Aᘁ ▷ B)) ⊗≫
            ε_ B Bᘁ := by
          rw [whisker_exchange]
      _ = _ := by
          rw [tensorHom_def']; monoidal
  have hR : (rightDualTensorIso A B).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B) ⊗≫ ε_ B Bᘁ) = ε_ (A ⊗ B) (A ⊗ B)ᘁ :=
    rightDualIso_whisker_ev _ _
  rw [hP, ← comp_whiskerRight_assoc, ← φ.leftRightDualIso_tensor, comp_whiskerRight_assoc, hR]

/-- The pivotal category (Selinger's form, on left duals) that a pivotal structure on right
duals gives over a category with both: the pivot is `pivotLeft`. A definition, never an
instance. -/
@[instance_reducible]
def toPivotalCategory : PivotalCategory C where
  pivot := φ.pivotLeft
  pivot_naturality := φ.pivotLeft_naturality
  pivot_tensor := φ.pivotLeft_tensor

/-- The pivot of `toPivotalCategory` is `pivotLeft`. -/
theorem toPivotalCategory_pivot (A : C) :
    @PivotalCategory.pivot C _ _ _ φ.toPivotalCategory A = φ.pivotLeft A :=
  rfl

end MonoidalCategory.PivotalStructure

namespace PivotalCategory

open PivotalComparison

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- The identification `Aᘁ ≅ ᘁA` that a pivotal category gives: transported along the pivot
`A ≅ ᘁ(ᘁA)`, the pairing of `ᘁ(ᘁA)` with `ᘁA` makes `ᘁA` a right dual of `A`, and right duals are
unique up to `rightDualIso`. -/
def rightLeftDualIso (P : PivotalCategory C) (A : C) : Aᘁ ≅ (ᘁA : C) :=
  rightDualIso (inferInstance : ExactPairing A Aᘁ)
    (exactPairingCongrLeft (X := A) (X' := ᘁ(ᘁA)) (Y := (ᘁA : C)) (pivot A))

/-- The pivot `A ≅ (Aᘁ)ᘁ` on right duals that a pivotal category gives: through
`rightLeftDualIso`, `Aᘁ` is a left dual of `A`, and right duals of `Aᘁ` are unique. -/
def pivotRight (P : PivotalCategory C) (A : C) : A ≅ (Aᘁ)ᘁ :=
  rightDualIso (exactPairingCongrLeft (X := Aᘁ) (X' := (ᘁA : C)) (Y := A) (P.rightLeftDualIso A))
    (inferInstance : ExactPairing Aᘁ (Aᘁ)ᘁ)

/-- `rightLeftDualIso` carries the counit of `(A, ᘁA)` made from the pivot to the counit of
`(A, Aᘁ)`. -/
theorem rightLeftDualIso_whisker_ev (P : PivotalCategory C) (A : C) :
    (P.rightLeftDualIso A).hom ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
      ε_ A Aᘁ :=
  rightDualIso_whisker_ev _ _

/-- `pivotRight` carries the counit of `(Aᘁ, (Aᘁ)ᘁ)` to the counit of `(ᘁA, A)` read through
`rightLeftDualIso`. -/
theorem pivotRight_whisker_ev (P : PivotalCategory C) (A : C) :
    (P.pivotRight A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ = A ◁ (P.rightLeftDualIso A).hom ≫ ε_ (ᘁA : C) A :=
  rightDualIso_whisker_ev _ _

/-- Naturality of `rightLeftDualIso`: it intertwines the right and the left adjoint mates. -/
theorem rightLeftDualIso_naturality (P : PivotalCategory C) {A B : C} (f : A ⟶ B) :
    rightAdjointMate f ≫ (P.rightLeftDualIso A).hom =
      (P.rightLeftDualIso B).hom ≫ leftAdjointMate f := by
  let _ : ExactPairing A (ᘁA : C) :=
    exactPairingCongrLeft (X := A) (X' := ᘁ(ᘁA)) (Y := (ᘁA : C)) (pivot A)
  apply eq_of_comp_whisker_ev (X := A)
  change _ ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
    _ ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)
  calc (rightAdjointMate f ≫ (P.rightLeftDualIso A).hom) ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫
        ε_ (ᘁ(ᘁA) : C) (ᘁA : C)
      = rightAdjointMate f ▷ A ≫ ε_ A Aᘁ := by
        rw [comp_whiskerRight_assoc, P.rightLeftDualIso_whisker_ev]
    _ = Bᘁ ◁ f ≫ ε_ B Bᘁ := rightAdjointMate_comp_evaluation f
    _ = Bᘁ ◁ f ≫ (P.rightLeftDualIso B).hom ▷ B ≫ (ᘁB : C) ◁ (pivot B).hom ≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        rw [P.rightLeftDualIso_whisker_ev]
    _ = (P.rightLeftDualIso B).hom ▷ A ≫ (ᘁB : C) ◁ (f ≫ (pivot B).hom) ≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
    _ = (P.rightLeftDualIso B).hom ▷ A ≫
          (ᘁB : C) ◁ ((pivot A).hom ≫ leftAdjointMate (leftAdjointMate f)) ≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        rw [pivot_naturality]
    _ = (P.rightLeftDualIso B).hom ▷ A ≫ (ᘁB : C) ◁ (pivot A).hom ≫
          leftAdjointMate f ▷ (ᘁ(ᘁA) : C) ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, leftAdjointMate_comp_evaluation]
    _ = ((P.rightLeftDualIso B).hom ≫ leftAdjointMate f) ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) := by
        rw [comp_whiskerRight_assoc, whisker_exchange_assoc]

/-- Naturality of `pivotRight`: the field `naturality` of `PivotalStructure`. -/
theorem pivotRight_naturality (P : PivotalCategory C) {A B : C} (f : A ⟶ B) :
    f ≫ (P.pivotRight B).hom =
      (P.pivotRight A).hom ≫ rightAdjointMate (rightAdjointMate f) := by
  apply eq_of_comp_whisker_ev (X := Bᘁ)
  calc (f ≫ (P.pivotRight B).hom) ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ
      = f ▷ Bᘁ ≫ B ◁ (P.rightLeftDualIso B).hom ≫ ε_ (ᘁB : C) B := by
        rw [comp_whiskerRight_assoc, P.pivotRight_whisker_ev]
    _ = A ◁ (P.rightLeftDualIso B).hom ≫ f ▷ (ᘁB : C) ≫ ε_ (ᘁB : C) B := by
        rw [whisker_exchange_assoc]
    _ = A ◁ (P.rightLeftDualIso B).hom ≫ A ◁ leftAdjointMate f ≫ ε_ (ᘁA : C) A := by
        rw [leftAdjointMate_comp_evaluation]
    _ = A ◁ (rightAdjointMate f ≫ (P.rightLeftDualIso A).hom) ≫ ε_ (ᘁA : C) A := by
        rw [P.rightLeftDualIso_naturality, MonoidalCategory.whiskerLeft_comp_assoc]
    _ = A ◁ rightAdjointMate f ≫ (P.pivotRight A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, P.pivotRight_whisker_ev]
    _ = (P.pivotRight A).hom ▷ Bᘁ ≫ ((Aᘁ)ᘁ : C) ◁ rightAdjointMate f ≫ ε_ Aᘁ (Aᘁ)ᘁ := by
        rw [whisker_exchange_assoc]
    _ = ((P.pivotRight A).hom ≫ rightAdjointMate (rightAdjointMate f)) ▷ Bᘁ ≫
          ε_ Bᘁ (Bᘁ)ᘁ := by
        rw [comp_whiskerRight_assoc, rightAdjointMate_comp_evaluation]

omit [RightRigidCategory C] in
/-- Monoidality of the flipped counit `ᘁA ⊗ A → 𝟙` made from the pivot (from `pivot_tensor`). -/
theorem whisker_pivot_ev_tensor (P : PivotalCategory C) (A B : C) :
    (ᘁ(A ⊗ B) : C) ◁ (pivot (A ⊗ B)).hom ≫ ε_ (ᘁ(ᘁ(A ⊗ B)) : C) (ᘁ(A ⊗ B) : C) =
      (leftDualTensorIso A B).hom ▷ (A ⊗ B) ≫
        (𝟙 _ ⊗≫ (ᘁB : C) ◁ (((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
          ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C))) := by
  rw [pivot_tensor]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftAdjointMate_comp_evaluation, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_leftDualTensorIso_inv]
  congr 1
  rw [tensorHom_def]
  calc _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (pivot A).hom) ▷ B ⊗≫
        (ᘁB : C) ◁ (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ (pivot B).hom ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by monoidal
    _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ (pivot A).hom) ▷ B ⊗≫
        (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ (pivot B).hom) ⊗≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- Monoidality of `rightLeftDualIso`: through `rightDualTensorIso` and `leftDualTensorIso` it
is the tensor of its components, in reversed order. -/
theorem rightLeftDualIso_tensor (P : PivotalCategory C) (A B : C) :
    (P.rightLeftDualIso (A ⊗ B)).hom ≫ (leftDualTensorIso A B).hom =
      (rightDualTensorIso A B).hom ≫
        ((P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom) := by
  let _ : ExactPairing A (ᘁA : C) :=
    exactPairingCongrLeft (X := A) (X' := ᘁ(ᘁA)) (Y := (ᘁA : C)) (pivot A)
  let _ : ExactPairing B (ᘁB : C) :=
    exactPairingCongrLeft (X := B) (X' := ᘁ(ᘁB)) (Y := (ᘁB : C)) (pivot B)
  let _ : ExactPairing (A ⊗ B) ((ᘁB : C) ⊗ (ᘁA : C)) := ExactPairing.tensor
  apply eq_of_comp_whisker_ev (X := A ⊗ B) (Y := (ᘁB : C) ⊗ (ᘁA : C))
  change _ ▷ (A ⊗ B) ≫ (𝟙 _ ⊗≫ (ᘁB : C) ◁
      (((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
      ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C))) =
    _ ▷ (A ⊗ B) ≫ (𝟙 _ ⊗≫ (ᘁB : C) ◁
      (((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
      ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)))
  have hR : (rightDualTensorIso A B).hom ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B) ⊗≫ ε_ B Bᘁ) = ε_ (A ⊗ B) (A ⊗ B)ᘁ :=
    rightDualIso_whisker_ev _ _
  have hM : ((P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom) ▷ (A ⊗ B) ≫
      (𝟙 _ ⊗≫ (ᘁB : C) ◁
        (((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
        ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C))) =
      𝟙 _ ⊗≫ (Bᘁ : C) ◁ (ε_ A Aᘁ ▷ B) ⊗≫ ε_ B Bᘁ := by
    calc ((P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom) ▷ (A ⊗ B) ≫
          (𝟙 _ ⊗≫ (ᘁB : C) ◁
            (((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
            ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)))
        = 𝟙 _ ⊗≫ ((Bᘁ : C) ◁ ((P.rightLeftDualIso A).hom ▷ A) ≫
            ((P.rightLeftDualIso B).hom ▷ ((ᘁA : C) ⊗ A) ≫ (ᘁB : C) ◁
              ((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)))) ▷ B ⊗≫
            ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)) := by
          rw [tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ ((Bᘁ : C) ◁ ((P.rightLeftDualIso A).hom ▷ A) ≫
            ((Bᘁ : C) ◁ ((ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ≫
              (P.rightLeftDualIso B).hom ▷ 𝟙_ C)) ▷ B ⊗≫
            ((ᘁB : C) ◁ (pivot B).hom ≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C)) := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ (Bᘁ : C) ◁ (((P.rightLeftDualIso A).hom ▷ A ≫ (ᘁA : C) ◁ (pivot A).hom ≫
            ε_ (ᘁ(ᘁA) : C) (ᘁA : C)) ▷ B) ⊗≫
            ((P.rightLeftDualIso B).hom ▷ B ≫ (ᘁB : C) ◁ (pivot B).hom ≫
              ε_ (ᘁ(ᘁB) : C) (ᘁB : C)) := by
          monoidal
      _ = _ := by
          rw [P.rightLeftDualIso_whisker_ev, P.rightLeftDualIso_whisker_ev]
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← P.whisker_pivot_ev_tensor,
    P.rightLeftDualIso_whisker_ev, hM, hR]

/-- Monoidality of `pivotRight`: the field `tensor` of `PivotalStructure`. -/
theorem pivotRight_tensor (P : PivotalCategory C) (A B : C) :
    (P.pivotRight (A ⊗ B)).hom ≫ rightAdjointMate (rightDualTensorIso A B).inv ≫
      (rightDualTensorIso Bᘁ Aᘁ).hom = (P.pivotRight A).hom ⊗ₘ (P.pivotRight B).hom := by
  let _ : ExactPairing ((Bᘁ : C) ⊗ (Aᘁ : C)) (((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C)) := ExactPairing.tensor
  apply eq_of_comp_whisker_ev (X := (Bᘁ : C) ⊗ (Aᘁ : C))
    (Y := ((Aᘁ)ᘁ : C) ⊗ ((Bᘁ)ᘁ : C))
  change _ ▷ _ ≫ (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ) =
    _ ▷ _ ≫ (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ)
  have hT : (rightDualTensorIso Bᘁ Aᘁ).hom ▷ ((Bᘁ : C) ⊗ (Aᘁ : C)) ≫
      (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ) =
      ε_ ((Bᘁ : C) ⊗ (Aᘁ : C)) ((Bᘁ : C) ⊗ (Aᘁ : C))ᘁ :=
    rightDualIso_whisker_ev _ _
  have hL : (A ⊗ B) ◁ (leftDualTensorIso A B).hom ≫
      (𝟙 _ ⊗≫ A ◁ (ε_ (ᘁB : C) B ▷ (ᘁA : C)) ⊗≫ ε_ (ᘁA : C) A) =
      ε_ (ᘁ(A ⊗ B) : C) (A ⊗ B) :=
    whisker_leftDualIso_ev _ _
  have hE : ((P.pivotRight A).hom ⊗ₘ (P.pivotRight B).hom) ▷ ((Bᘁ : C) ⊗ (Aᘁ : C)) ≫
      (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ) =
      (A ⊗ B) ◁ ((P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom) ≫
        (𝟙 _ ⊗≫ A ◁ (ε_ (ᘁB : C) B ▷ (ᘁA : C)) ⊗≫ ε_ (ᘁA : C) A) := by
    calc ((P.pivotRight A).hom ⊗ₘ (P.pivotRight B).hom) ▷ ((Bᘁ : C) ⊗ (Aᘁ : C)) ≫
          (𝟙 _ ⊗≫ ((Aᘁ)ᘁ : C) ◁ (ε_ Bᘁ (Bᘁ)ᘁ ▷ Aᘁ) ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ)
        = 𝟙 _ ⊗≫ (A ◁ ((P.pivotRight B).hom ▷ Bᘁ) ≫ ((P.pivotRight A).hom ▷ ((Bᘁ)ᘁ ⊗ Bᘁ) ≫
            ((Aᘁ)ᘁ : C) ◁ ε_ Bᘁ (Bᘁ)ᘁ)) ▷ Aᘁ ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ := by
          rw [tensorHom_def']; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ ((P.pivotRight B).hom ▷ Bᘁ) ≫ (A ◁ ε_ Bᘁ (Bᘁ)ᘁ ≫
            (P.pivotRight A).hom ▷ 𝟙_ C)) ▷ Aᘁ ⊗≫ ε_ Aᘁ (Aᘁ)ᘁ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ A ◁ (((P.pivotRight B).hom ▷ Bᘁ ≫ ε_ Bᘁ (Bᘁ)ᘁ) ▷ Aᘁ) ⊗≫
            ((P.pivotRight A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ) := by
          monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ (P.rightLeftDualIso B).hom ≫ ε_ (ᘁB : C) B) ▷ Aᘁ) ⊗≫
            (A ◁ (P.rightLeftDualIso A).hom ≫ ε_ (ᘁA : C) A) := by
          rw [P.pivotRight_whisker_ev, P.pivotRight_whisker_ev]
      _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ (P.rightLeftDualIso B).hom) ▷ Aᘁ ≫
            (ε_ (ᘁB : C) B ▷ Aᘁ ≫ 𝟙_ C ◁ (P.rightLeftDualIso A).hom)) ⊗≫
            ε_ (ᘁA : C) A := by
          monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((B ◁ (P.rightLeftDualIso B).hom) ▷ Aᘁ ≫
            ((B ⊗ (ᘁB : C)) ◁ (P.rightLeftDualIso A).hom ≫ ε_ (ᘁB : C) B ▷ (ᘁA : C))) ⊗≫
            ε_ (ᘁA : C) A := by
          rw [whisker_exchange]
      _ = _ := by
          rw [tensorHom_def]; monoidal
  have hC : (A ⊗ B) ◁ ((P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom) ≫
      (𝟙 _ ⊗≫ A ◁ (ε_ (ᘁB : C) B ▷ (ᘁA : C)) ⊗≫ ε_ (ᘁA : C) A) =
      (A ⊗ B) ◁ (rightDualTensorIso A B).inv ≫ (A ⊗ B) ◁ (P.rightLeftDualIso (A ⊗ B)).hom ≫
        ε_ (ᘁ(A ⊗ B) : C) (A ⊗ B) := by
    have h1 : (P.rightLeftDualIso B).hom ⊗ₘ (P.rightLeftDualIso A).hom =
        (rightDualTensorIso A B).inv ≫ (P.rightLeftDualIso (A ⊗ B)).hom ≫
          (leftDualTensorIso A B).hom := by
      rw [P.rightLeftDualIso_tensor, Iso.inv_hom_id_assoc]
    rw [h1, MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
      hL]
  rw [hE, hC, ← P.pivotRight_whisker_ev, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hT,
    rightAdjointMate_comp_evaluation, whisker_exchange_assoc]

/-- The pivotal structure on right duals (`MonoidalCategory.PivotalStructure`) that a pivotal
category (Selinger's form, on left duals) gives over a category with both: the pivot is
`pivotRight`. No second carrier is declared. -/
def toPivotalStructure (P : PivotalCategory C) : PivotalStructure C where
  iso := P.pivotRight
  naturality := P.pivotRight_naturality
  tensor := P.pivotRight_tensor

/-- The isomorphism of `toPivotalStructure` at `A` is `pivotRight`. -/
theorem toPivotalStructure_iso (P : PivotalCategory C) (A : C) :
    P.toPivotalStructure.iso A = P.pivotRight A :=
  rfl

end PivotalCategory

section RoundTrips

open PivotalComparison

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- Round trip from right duals: the identification `Aᘁ ≅ ᘁA` of `φ.toPivotalCategory` is the
inverse of `φ.leftRightDualIso A`. -/
theorem MonoidalCategory.PivotalStructure.rightLeftDualIso_toPivotalCategory
    (φ : PivotalStructure C) (A : C) :
    (φ.toPivotalCategory.rightLeftDualIso A).hom = (φ.leftRightDualIso A).inv := by
  apply rightDualIso_hom_eq
  change (φ.leftRightDualIso A).inv ▷ A ≫ (ᘁA : C) ◁ (φ.pivotLeft A).hom ≫
    ε_ (ᘁ(ᘁA) : C) (ᘁA : C) = ε_ A Aᘁ
  rw [φ.whisker_pivotLeft_ev, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- Round trip from right duals: the pivot on right duals of `φ.toPivotalCategory` is `φ`'s. -/
theorem MonoidalCategory.PivotalStructure.pivotRight_toPivotalCategory
    (φ : PivotalStructure C) (A : C) :
    (φ.toPivotalCategory.pivotRight A).hom = (φ.iso A).hom := by
  apply rightDualIso_hom_eq
  change (φ.iso A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ =
    A ◁ (φ.toPivotalCategory.rightLeftDualIso A).hom ≫ ε_ (ᘁA : C) A
  rw [φ.rightLeftDualIso_toPivotalCategory, ← φ.whisker_leftRightDualIso_ev,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

/-- Round trip from right duals: `PivotalStructure → PivotalCategory → PivotalStructure` is the
identity. -/
theorem MonoidalCategory.PivotalStructure.toPivotalCategory_toPivotalStructure
    (φ : PivotalStructure C) : φ.toPivotalCategory.toPivotalStructure = φ := by
  have h : ∀ A, φ.toPivotalCategory.toPivotalStructure.iso A = φ.iso A :=
    fun A => Iso.ext (φ.pivotRight_toPivotalCategory A)
  generalize φ.toPivotalCategory.toPivotalStructure = ψ at h
  cases ψ
  cases φ
  congr
  funext A
  exact h A

/-- Round trip from left duals: the identification `ᘁA ≅ Aᘁ` of `P.toPivotalStructure` is the
inverse of `P.rightLeftDualIso A`. -/
theorem PivotalCategory.leftRightDualIso_toPivotalStructure (P : PivotalCategory C) (A : C) :
    (P.toPivotalStructure.leftRightDualIso A).hom = (P.rightLeftDualIso A).inv := by
  apply leftDualIso_hom_eq
  change A ◁ (P.rightLeftDualIso A).inv ≫ (P.pivotRight A).hom ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ =
    ε_ (ᘁA : C) A
  rw [P.pivotRight_whisker_ev, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Round trip from left duals: the pivot on left duals of `P.toPivotalStructure` is `P`'s. -/
theorem PivotalCategory.pivotLeft_toPivotalStructure (P : PivotalCategory C) (A : C) :
    (P.toPivotalStructure.pivotLeft A).hom = (pivot A).hom := by
  apply leftDualIso_hom_eq
  change (ᘁA : C) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA) : C) (ᘁA : C) =
    (P.toPivotalStructure.leftRightDualIso A).hom ▷ A ≫ ε_ A Aᘁ
  rw [P.leftRightDualIso_toPivotalStructure, ← P.rightLeftDualIso_whisker_ev,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Round trip from left duals: `PivotalCategory → PivotalStructure → PivotalCategory` is the
identity. -/
theorem PivotalCategory.toPivotalStructure_toPivotalCategory (P : PivotalCategory C) :
    P.toPivotalStructure.toPivotalCategory = P := by
  have h : ∀ A, @PivotalCategory.pivot C _ _ _ P.toPivotalStructure.toPivotalCategory A =
      @PivotalCategory.pivot C _ _ _ P A :=
    fun A => Iso.ext (P.pivotLeft_toPivotalStructure A)
  generalize P.toPivotalStructure.toPivotalCategory = Q at h
  cases Q
  cases P
  congr
  funext A
  exact h A

/-- Over a monoidal category with both left and right duals, pivotal structures on right duals
(`MonoidalCategory.PivotalStructure`) and pivotal categories in Selinger's form on left duals
(`PivotalCategory`) correspond one to one: `toPivotalCategory` and `toPivotalStructure` are
mutually inverse. -/
def MonoidalCategory.PivotalStructure.equivPivotalCategory :
    PivotalStructure C ≃ PivotalCategory C where
  toFun φ := φ.toPivotalCategory
  invFun P := P.toPivotalStructure
  left_inv φ := φ.toPivotalCategory_toPivotalStructure
  right_inv P := P.toPivotalStructure_toPivotalCategory

end RoundTrips

end CategoryTheory
