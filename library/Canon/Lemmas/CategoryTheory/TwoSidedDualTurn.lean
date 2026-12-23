import Canon.Lemmas.CategoryTheory.TwoSidedDual

/-!
# Turning elements of a tensor product

Let `X` have a two-sided dual.  An element `𝟙 ⟶ X ⊗ W` can be turned: its part in `X` is bent over
to the other side, which gives an element `𝟙 ⟶ W ⊗ X`.  An element of `X` that does not change in a
full turn is balanced.

## Main definitions

* `CategoryTheory.TwoSidedDualB.unit`: the unit object as its own two-sided dual.
* `CategoryTheory.TwoSidedDualB.flip`: an object as a two-sided dual of its dual.
* `CategoryTheory.TwoSidedDualB.turn`

## Main results

* `CategoryTheory.TwoSidedDualB.balanced_coevaluation`,
  `CategoryTheory.TwoSidedDualB.balanced_evaluation`
* `CategoryTheory.TwoSidedDualB.turn_tensor`: a tensor product is turned factor by factor.
* `CategoryTheory.TwoSidedDualB.balanced_of_turn`
-/

namespace CategoryTheory.TwoSidedDualB

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) in
/-- The unit object is its own two-sided dual. -/
def unit : TwoSidedDualB (𝟙_ C) (𝟙_ C) :=
  ⟨exactPairingUnit, exactPairingUnit⟩

theorem unit_right_evaluation' : (unit C).right.evaluation' = (ρ_ (𝟙_ C)).hom := rfl

theorem unit_left_evaluation' : (unit C).left.evaluation' = (ρ_ (𝟙_ C)).hom := rfl

variable {X X' Y Y' W : C}

/-- A two-sided dual of `X` has `X` as a two-sided dual. -/
def flip (D : TwoSidedDualB X X') : TwoSidedDualB X' X :=
  ⟨D.left, D.right⟩

/-- The morphism that balances `f` is balanced by `f`. -/
theorem Balanced.flip {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} {f : X ⟶ Y} {g : Y' ⟶ X'}
    (h : D.Balanced E f g) : E.flip.Balanced D.flip g f :=
  ⟨h.2, h.1⟩

/-- The inverse of an isomorphism that is balanced by an isomorphism is balanced by the inverse. -/
theorem Balanced.symm {D : TwoSidedDualB X X'} {E : TwoSidedDualB Y Y'} {f : X ≅ Y} {g : Y' ≅ X'}
    (h : D.Balanced E f.hom g.hom) : E.Balanced D f.inv g.inv := by
  constructor
  · have := congrArg (g.inv ▷ Y ≫ Y' ◁ f.inv ≫ ·) h.1
    simpa [← whisker_exchange_assoc] using this.symm
  · have := congrArg (f.inv ▷ X' ≫ X ◁ g.inv ≫ ·) h.2
    simpa [← whisker_exchange_assoc] using this.symm

/-- An associator is balanced by an associator. -/
theorem balanced_associator_inv {Z Z' : C} (D : TwoSidedDualB X X') (E : TwoSidedDualB Y Y')
    (F : TwoSidedDualB Z Z') : (D.tensor (E.tensor F)).Balanced ((D.tensor E).tensor F)
      (α_ X Y Z).inv (α_ Z' Y' X').inv := by
  constructor
  · simp only [tensor_right_evaluation']
    monoidal
  · simp only [tensor_left_evaluation']
    monoidal

/-- A left unitor is balanced by a right unitor. -/
theorem balanced_leftUnitor_inv (D : TwoSidedDualB X X') :
    D.Balanced ((unit C).tensor D) (λ_ X).inv (ρ_ X').hom := by
  constructor
  · rw [tensor_right_evaluation', unit_right_evaluation']
    monoidal
  · rw [tensor_left_evaluation', unit_left_evaluation']
    monoidal

/-- A right unitor is balanced by a left unitor. -/
theorem balanced_rightUnitor_inv (D : TwoSidedDualB X X') :
    D.Balanced (D.tensor (unit C)) (ρ_ X).inv (λ_ X').hom := by
  constructor
  · rw [tensor_right_evaluation', unit_right_evaluation']
    monoidal
  · rw [tensor_left_evaluation', unit_left_evaluation']
    monoidal

theorem coevaluation_evaluation_right (D : TwoSidedDualB X X') :
    X' ◁ D.right.coevaluation' ⊗≫ D.right.evaluation' ▷ X' = (ρ_ X').hom ≫ (λ_ X').inv := by
  rw [← D.right.coevaluation_evaluation']
  monoidal

theorem evaluation_coevaluation_right (D : TwoSidedDualB X X') :
    D.right.coevaluation' ▷ X ⊗≫ X ◁ D.right.evaluation' = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← D.right.evaluation_coevaluation']
  monoidal

/-- The coevaluation of a two-sided dual is balanced by the evaluation on the other side. -/
theorem balanced_coevaluation (D : TwoSidedDualB X X') :
    (unit C).Balanced (D.tensor D.flip) D.right.coevaluation' D.left.evaluation' := by
  constructor
  · rw [tensor_right_evaluation']
    change _ ≫ (ρ_ (𝟙_ C)).hom =
      _ ≫ 𝟙 _ ⊗≫ X ◁ (D.right.evaluation' ▷ X') ⊗≫ D.left.evaluation'
    calc
      _ = 𝟙 _ ⊗≫ X ◁ (X' ◁ D.right.coevaluation' ⊗≫ D.right.evaluation' ▷ X') ⊗≫
          D.left.evaluation' := by
        rw [coevaluation_evaluation_right]
        monoidal
      _ = _ := by monoidal
  · rw [tensor_left_evaluation']
    change _ ≫ 𝟙 _ ⊗≫ X ◁ (D.right.evaluation' ▷ X') ⊗≫ D.left.evaluation' =
      _ ≫ (ρ_ (𝟙_ C)).hom
    calc
      _ = 𝟙 _ ⊗≫ (D.right.coevaluation' ▷ X ⊗≫ X ◁ D.right.evaluation') ▷ X' ⊗≫
          D.left.evaluation' := by monoidal
      _ = _ := by rw [evaluation_coevaluation_right]; monoidal

/-- The evaluation of a two-sided dual is balanced by the coevaluation on the other side. -/
theorem balanced_evaluation (D : TwoSidedDualB X X') :
    (D.tensor D.flip).Balanced (unit C) D.left.evaluation' D.right.coevaluation' :=
  D.balanced_coevaluation.flip

/-- An element of `X ⊗ W` with its part in `X` bent over to the other side. -/
def turn (D : TwoSidedDualB X X') (f : 𝟙_ C ⟶ X ⊗ W) : 𝟙_ C ⟶ W ⊗ X :=
  D.left.coevaluation' ≫ (ρ_ X').inv ▷ X ≫ (X' ◁ f) ▷ X ≫ (α_ X' X W).inv ▷ X ≫
    (D.right.evaluation' ▷ W) ▷ X ≫ (λ_ W).hom ▷ X

/-- A tensor product is turned factor by factor. -/
theorem turn_tensor (D : TwoSidedDualB X X') (E : TwoSidedDualB Y Y') (f : 𝟙_ C ⟶ (X ⊗ Y) ⊗ W) :
    (D.tensor E).turn f = E.turn (D.turn (f ≫ (α_ X Y W).hom) ≫ (α_ Y W X).hom) ≫
      (α_ W X Y).hom := by
  have h : (D.tensor E).left.coevaluation' =
    E.left.coevaluation' ⊗≫ (Y' ◁ D.left.coevaluation') ▷ Y ⊗≫ 𝟙 _ := rfl
  rw [turn, turn, turn, tensor_right_evaluation', h]
  monoidal

/-- An element that does not change in a full turn is balanced. -/
theorem balanced_of_turn (D : TwoSidedDualB X X') {f : 𝟙_ C ⟶ X}
    (h : D.turn (f ≫ (ρ_ X).inv) = f ≫ (λ_ X).inv) : ∃ g, (unit C).Balanced D f g := by
  refine ⟨(ρ_ X').inv ≫ X' ◁ f ≫ D.right.evaluation', ?_, ?_⟩
  · change _ ≫ (ρ_ (𝟙_ C)).hom = _
    monoidal
  · change _ = _ ≫ (ρ_ (𝟙_ C)).hom
    have h' : D.turn (f ≫ (ρ_ X).inv) ≫ (λ_ X).hom = f := by rw [h]; simp
    calc
      _ = (D.turn (f ≫ (ρ_ X).inv) ≫ (λ_ X).hom) ▷ X' ≫ D.left.evaluation' := by rw [h']
      _ = 𝟙 _ ⊗≫ D.left.coevaluation' ▷ X' ⊗≫
          ((X' ◁ f ≫ D.right.evaluation') ▷ (X ⊗ X') ≫ 𝟙_ C ◁ D.left.evaluation') ⊗≫ 𝟙 _ := by
        rw [turn]
        monoidal
      _ = 𝟙 _ ⊗≫ (D.left.coevaluation' ▷ X' ⊗≫ X' ◁ D.left.evaluation') ⊗≫
          (X' ◁ f ≫ D.right.evaluation') ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = _ := by
        have hz : D.left.coevaluation' ▷ X' ⊗≫ X' ◁ D.left.evaluation' =
          (λ_ X').hom ≫ (ρ_ X').inv := D.flip.evaluation_coevaluation_right
        rw [hz]
        monoidal

end CategoryTheory.TwoSidedDualB
