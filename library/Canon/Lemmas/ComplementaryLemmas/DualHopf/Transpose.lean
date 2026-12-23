import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Transposes of maps between objects with duals

For duals `X'` of `X` and `Y'` of `Y` in a monoidal category, a map `g : Y' ⟶ X'` is the transpose
of `f : X ⟶ Y` when `⟨g y, x⟩ = ⟨y, f x⟩`. Each map has exactly one transpose; composites, tensor
products, the associator, the unitors and, in a symmetric category, the braiding have the transposes
one expects, for the dual `Y' ⊗ X'` of `X ⊗ Y`.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace ComplementaryLemmas.DualHopf

section Monoidal

variable {C : Type*} [Category* C] [MonoidalCategory C] {X X' Y Y' Z Z' : C} [ExactPairing X X']
  [ExactPairing Y Y'] [ExactPairing Z Z']

/-- `g : Y' ⟶ X'` is the *transpose* of `f : X ⟶ Y`, for duals `X'` of `X` and `Y'` of `Y`:
`⟨g y, x⟩ = ⟨y, f x⟩`. -/
def IsTranspose (f : X ⟶ Y) (g : Y' ⟶ X') : Prop :=
  g ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y'

/-- The transpose of a map, between given duals. -/
def transpose (f : X ⟶ Y) : Y' ⟶ X' :=
  tensorRightHomEquiv Y' X X' (𝟙_ C) (Y' ◁ f ≫ ε_ Y Y') ≫ (λ_ X').hom

omit [ExactPairing Y Y'] [ExactPairing Z Z'] in
/-- A map `f` to a dual, rebuilt from the pairing `⟨f w, x⟩`. -/
theorem tensorRightHomEquiv_evaluation {W : C} (f : W ⟶ X') :
    tensorRightHomEquiv W X X' (𝟙_ C) (f ▷ X ≫ ε_ X X') = f ≫ (λ_ X').inv :=
  @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X W ⟨X'⟩ f

/-- A map has only one transpose. -/
theorem IsTranspose.eq {f : X ⟶ Y} {g g' : Y' ⟶ X'} (h : IsTranspose f g) (h' : IsTranspose f g') :
    g = g' := by
  have := congrArg (tensorRightHomEquiv Y' X X' (𝟙_ C)) (h.trans h'.symm)
  rwa [tensorRightHomEquiv_evaluation, tensorRightHomEquiv_evaluation, cancel_mono] at this

/-- Every map has a transpose. -/
theorem isTranspose_transpose (f : X ⟶ Y) : IsTranspose f (transpose f : Y' ⟶ X') := by
  refine (tensorRightHomEquiv Y' X X' (𝟙_ C)).injective ?_
  rw [tensorRightHomEquiv_evaluation, transpose, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The identity of the dual is the transpose of the identity. -/
theorem isTranspose_id : IsTranspose (𝟙 X) (𝟙 X') := by
  simp [IsTranspose]

/-- The transpose of a composite. -/
theorem IsTranspose.comp {f : X ⟶ Y} {f' : Y' ⟶ X'} {g : Y ⟶ Z} {g' : Z' ⟶ Y'}
    (hf : IsTranspose f f') (hg : IsTranspose g g') : IsTranspose (f ≫ g) (g' ≫ f') := by
  unfold IsTranspose at *
  rw [comp_whiskerRight, Category.assoc, hf, ← whisker_exchange_assoc, hg, whiskerLeft_comp,
    Category.assoc]

/-- The transpose of the inverse of an isomorphism. -/
theorem IsTranspose.inv {f : X ≅ Y} {g : Y' ≅ X'} (h : IsTranspose f.hom g.hom) :
    IsTranspose f.inv g.inv := by
  unfold IsTranspose at *
  rw [← cancel_epi (X' ◁ f.hom), whiskerLeft_hom_inv_assoc, whisker_exchange_assoc, ← h,
    inv_hom_whiskerRight_assoc]

variable (Z Z') in
/-- The transpose of `f ⊗ Z` is `Z' ⊗ f'`. -/
theorem IsTranspose.whiskerRight {f : X ⟶ Y} {f' : Y' ⟶ X'} (h : IsTranspose f f') :
    IsTranspose (f ▷ Z) (Z' ◁ f') := by
  unfold IsTranspose at *
  rw [tensor_evaluation, tensor_evaluation]
  calc
    _ = 𝟙 ((Z' ⊗ Y') ⊗ X ⊗ Z) ⊗≫ Z' ◁ ((f' ▷ X ≫ ε_ X X') ▷ Z) ⊗≫ ε_ Z Z' := by monoidal
    _ = _ := by rw [h]; monoidal

variable (Z Z') in
/-- The transpose of `Z ⊗ f` is `f' ⊗ Z'`. -/
theorem IsTranspose.whiskerLeft {f : X ⟶ Y} {f' : Y' ⟶ X'} (h : IsTranspose f f') :
    IsTranspose (Z ◁ f) (f' ▷ Z') := by
  unfold IsTranspose at *
  rw [tensor_evaluation, tensor_evaluation]
  calc
    _ = 𝟙 ((Y' ⊗ Z') ⊗ Z ⊗ X) ⊗≫ (f' ▷ ((Z' ⊗ Z) ⊗ X) ≫ X' ◁ (ε_ Z Z' ▷ X)) ⊗≫ ε_ X X' := by
      monoidal
    _ = 𝟙 ((Y' ⊗ Z') ⊗ Z ⊗ X) ⊗≫ Y' ◁ (ε_ Z Z' ▷ X) ⊗≫ (f' ▷ X ≫ ε_ X X') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((Y' ⊗ Z') ⊗ Z ⊗ X) ⊗≫ Y' ◁ (ε_ Z Z' ▷ X ≫ 𝟙_ C ◁ f) ⊗≫ ε_ Y Y' := by
      rw [h]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The transpose of `f ⊗ g` is `g' ⊗ f'`. -/
theorem IsTranspose.tensorHom {W W' : C} [ExactPairing W W'] {f : X ⟶ Y} {f' : Y' ⟶ X'} {g : Z ⟶ W}
    {g' : W' ⟶ Z'} (hf : IsTranspose f f') (hg : IsTranspose g g') :
    IsTranspose (f ⊗ₘ g) (g' ⊗ₘ f') := by
  rw [tensorHom_def, tensorHom_def]
  exact (hf.whiskerRight Z Z').comp (hg.whiskerLeft Y Y')

/-- The transpose of the associator of `X, Y, Z` is the associator of `Z', Y', X'`. -/
theorem isTranspose_associator : IsTranspose (α_ X Y Z).hom (α_ Z' Y' X').hom := by
  unfold IsTranspose
  rw [tensor_evaluation, tensor_evaluation, tensor_evaluation, tensor_evaluation]
  monoidal

/-- The transpose of the left unitor is the inverse of the right unitor of the dual. -/
theorem isTranspose_leftUnitor : IsTranspose (λ_ X).hom (ρ_ X').inv := by
  unfold IsTranspose
  rw [tensor_evaluation, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
  monoidal

/-- The transpose of the right unitor is the inverse of the left unitor of the dual. -/
theorem isTranspose_rightUnitor : IsTranspose (ρ_ X).hom (λ_ X').inv := by
  unfold IsTranspose
  rw [tensor_evaluation, show ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom from rfl]
  monoidal

end Monoidal

section Symmetric

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {X X' Y Y' Z Z' : C} [ExactPairing X X'] [ExactPairing Y Y'] [ExactPairing Z Z']

omit [ExactPairing Y Y'] [ExactPairing Z Z'] in
/-- The pairing of `X'` and `X` in `X' ⊗ W ⊗ X` is the same whether `W` is first moved past `X'` or
past `X`. -/
theorem braiding_evaluation (W : C) : (β_ X' W).hom ▷ X ⊗≫ W ◁ ε_ X X' =
    𝟙 ((X' ⊗ W) ⊗ X) ⊗≫ X' ◁ (β_ W X).hom ⊗≫ ε_ X X' ▷ W ⊗≫ 𝟙 (W ⊗ 𝟙_ C) := by
  have h := BraidedCategory.braiding_naturality_left (ε_ X X') W
  rw [BraidedCategory.braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  calc
    _ = 𝟙 ((X' ⊗ W) ⊗ X) ⊗≫ X' ◁ ((β_ W X).hom ≫ (β_ X W).hom) ⊗≫ (β_ X' W).hom ▷ X ⊗≫
        W ◁ ε_ X X' := by
      rw [SymmetricCategory.symmetry]; monoidal
    _ = 𝟙 ((X' ⊗ W) ⊗ X) ⊗≫ X' ◁ (β_ W X).hom ⊗≫ (((α_ _ _ _).hom ≫ X' ◁ (β_ X W).hom ≫
        (α_ _ _ _).inv ≫ (β_ X' W).hom ▷ X ≫ (α_ _ _ _).hom) ≫ W ◁ ε_ X X') := by
      monoidal
    _ = _ := by rw [← h]; monoidal

omit [ExactPairing Z Z'] in
/-- The transpose of the braiding of `X` and `Y` is the braiding of `X'` and `Y'`. -/
theorem isTranspose_braiding : IsTranspose (β_ X Y).hom (β_ X' Y').hom := by
  unfold IsTranspose
  rw [tensor_evaluation, tensor_evaluation]
  have h := BraidedCategory.braiding_naturality_right X (ε_ Y Y')
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  calc
    _ = 𝟙 ((X' ⊗ Y') ⊗ X ⊗ Y) ⊗≫ ((β_ X' Y').hom ▷ X ⊗≫ Y' ◁ ε_ X X') ▷ Y ⊗≫ ε_ Y Y' := by
      monoidal
    _ = 𝟙 ((X' ⊗ Y') ⊗ X ⊗ Y) ⊗≫ X' ◁ (β_ Y' X).hom ▷ Y ⊗≫
        (ε_ X X' ▷ (Y' ⊗ Y) ≫ 𝟙_ C ◁ ε_ Y Y') ⊗≫ 𝟙 (𝟙_ C) := by
      rw [braiding_evaluation]; monoidal
    _ = 𝟙 ((X' ⊗ Y') ⊗ X ⊗ Y) ⊗≫ X' ◁ ((β_ Y' X).hom ▷ Y ⊗≫ (X ◁ ε_ Y Y' ≫ (ρ_ X).hom ≫
        (λ_ X).inv)) ⊗≫ ε_ X X' := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 ((X' ⊗ Y') ⊗ X ⊗ Y) ⊗≫ X' ◁ (((β_ Y' X).hom ≫ (β_ X Y').hom) ▷ Y) ⊗≫
        X' ◁ (Y' ◁ (β_ X Y).hom ⊗≫ ε_ Y Y' ▷ X) ⊗≫ ε_ X X' := by
      rw [h]; monoidal
    _ = _ := by rw [SymmetricCategory.symmetry]; monoidal

/-- The transpose of the exchange `(X ⊗ Y) ⊗ (Z ⊗ W) ⟶ (X ⊗ Z) ⊗ (Y ⊗ W)` of the middle factors is
the same exchange for the duals. -/
theorem isTranspose_tensorμ {W W' : C} [ExactPairing W W'] :
    IsTranspose (tensorμ X Y Z W) (tensorμ W' Y' Z' X') := by
  have h₁ := (isTranspose_associator (X := Y) (X' := Y') (Y := Z) (Y' := Z') (Z := W)
    (Z' := W')).inv.whiskerLeft X X'
  have h₂ := ((isTranspose_braiding (X := Y) (X' := Y') (Y := Z) (Y' := Z')).whiskerRight W
    W').whiskerLeft X X'
  have h₃ := (isTranspose_associator (X := Z) (X' := Z') (Y := Y) (Y' := Y') (Z := W)
    (Z' := W')).whiskerLeft X X'
  have := isTranspose_associator.comp (h₁.comp (h₂.comp (h₃.comp isTranspose_associator.inv)))
  unfold tensorμ
  convert! this using 1
  monoidal

end Symmetric

end ComplementaryLemmas.DualHopf
