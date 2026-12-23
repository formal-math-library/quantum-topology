/-
Averaging a morphism of `C` to a morphism of `C_A`.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Adjoint
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Slides
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Actions

/-!
# Averaged morphisms

A morphism of the underlying objects is made left linear, then enclosed by a line on the second
sheet and by one on the first, each loop followed by averaging the right actions.  The result is
a morphism of `C_A`; morphisms of `C_A` are fixed and commute with the operation.

* `DefectTQFT.SpecialOrbifoldDatum.CrossingObject.averageMap`: the averaged morphism.
* `CrossingObject.averageMap_eq_self`, `averageMap_naturality`: it is a natural projection.
* `CrossingObject.exists_averageMap_factor`: through an object of `C` it factors through a fixed
  object.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- The bubble on a line evaluates to the counit. -/
theorem bubble_evaluation :
    (ρ_ D.A).inv ≫ D.A ◁ η_ D.T (D.Tᘁ : C) ≫ (α_ D.A D.T (D.Tᘁ : C)).inv ≫
        (D.bimodule.actLeft ≫ D.bubbleWeight) ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • ε[D.A] := by
  let g := D.psi.inv ≫ D.psi.inv
  have hg : IsCentralEnd g := D.isCentralEnd_psi_inv.comp D.isCentralEnd_psi_inv
  have h1 : D.bimodule.actLeft ≫ D.weightLeftInv = g ▷ D.T ≫ D.bimodule.actLeft := by
    rw [weightLeftInv_eq]
    exact actLeft_comp_actLeftBy D.bimodule.mul_actLeft hg.mul_right
  have hc : D.weightAt 0 ≫ D.weightAt 1 = D.weightAt 1 ≫ D.weightAt 0 := by
    simp only [weightAt_eq_sheetWeight, Category.assoc]
    rw [reassoc_of% D.sheetWeight_comm 0 1, D.sheetWeight_comm 0 1,
      reassoc_of% D.sheetWeight_comm 0 1, reassoc_of% D.sheetWeight_comm 0 1]
  have h2 : D.bimodule.actLeft ≫ D.bubbleWeight =
      g ▷ D.T ≫ D.A ◁ (D.weightAt 1 ≫ D.weightAt 0) ≫ D.bimodule.actLeft := by
    rw [bubbleWeight_eq, reassoc_of% h1, hc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [D.actLeft_weightAt 0, reassoc_of% D.actLeft_weightAt 1]
  have e : (ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫
        (D.weightAt 1 ≫ D.weightAt 0) ▷ (D.Tᘁ : C)) ≫
      (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • (D.psi.hom ≫ D.psi.hom ≫ ε[D.A]) := by
    have h := D.bubble_fst_snd
    simp only [weightAt, actAt, Matrix.cons_val_zero, Matrix.cons_val_one, actFst, actSnd,
      Category.assoc]
    exact h
  calc
    _ = (ρ_ D.A).inv ≫ (D.A ◁ (η_ D.T (D.Tᘁ : C) ≫ (D.weightAt 1 ≫ D.weightAt 0) ▷ (D.Tᘁ : C)) ≫
        g ▷ (D.T ⊗ (D.Tᘁ : C))) ≫ (α_ D.A D.T (D.Tᘁ : C)).inv ≫
          D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫ evaluationTwisted θ D.T := by
      rw [h2, ← whisker_exchange_assoc]
      monoidal
    _ = g ≫ ((ρ_ D.A).inv ≫ D.A ◁ (η_ D.T (D.Tᘁ : C) ≫
          (D.weightAt 1 ≫ D.weightAt 0) ▷ (D.Tᘁ : C)) ≫
        (α_ D.A D.T (D.Tᘁ : C)).inv ≫ D.bimodule.actLeft ▷ (D.Tᘁ : C) ≫
          evaluationTwisted θ D.T) := by
      rw [whisker_exchange, rightUnitor_inv_naturality_assoc]
      simp only [Category.assoc]
    _ = _ := by rw [e, Linear.comp_smul]; simp [g]

namespace CrossingObject

variable {X Y X' Y' : D.CrossingObject}

/-- The loop of the line around the contraction below it is a multiple of the identity. -/
theorem loop_bubbleWeight_below (X : D.CrossingObject) :
    loop θ (X.X ◁ D.bubbleWeight ≫ X.below) = ((D.phi ^ (-2 : ℤ) : kˣ) : k) • 𝟙 X.X := by
  change loop θ (X.X ◁ D.bubbleWeight ≫ contraction X.bimodule.actRight D.bimodule.actLeft) = _
  rw [whiskerLeft_comp_contraction D D.actLeft_bubbleWeight, contraction_eq,
    Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, loop_whiskerRight_comp]
  have h : loop θ ((α_ X.X D.A D.T).hom ≫ X.X ◁ (D.bimodule.actLeft ≫ D.bubbleWeight)) =
      X.X ◁ (((D.phi ^ (-2 : ℤ) : kˣ) : k) • ε[D.A]) ≫ (ρ_ X.X).hom := by
    rw [← D.bubble_evaluation]
    simp only [loop]
    monoidal
  rw [h, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
  congr 1
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (X.bimodule.actRight ▷ D.A ≫ X.X ◁ ε[D.A]) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (η[D.A] ≫ Δ[D.A] ≫ D.A ◁ ε[D.A]) ⊗≫ X.bimodule.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = (ρ_ X.X).inv ≫ X.X ◁ η[D.A] ≫ X.bimodule.actRight := by
      rw [ComonObj.comul_counit]; monoidal
    _ = _ := by rw [X.bimodule.actRight_one]; simp

/-- A morphism made linear on the left: `a' · f (a'' · x)` for the copairing `a' ⊗ a''`. -/
def averageActLeft (f : X.X ⟶ Y.X) : X.X ⟶ Y.X :=
  (λ_ X.X).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ X.X ≫ (α_ D.A D.A X.X).hom ≫
    D.A ◁ X.bimodule.actLeft ≫ D.A ◁ f ≫ Y.bimodule.actLeft

/-- A morphism made linear on the right: `f (x · a') · a''` for the copairing `a' ⊗ a''`. -/
def averageActRight (f : X.X ⟶ Y.X) : X.X ⟶ Y.X :=
  (ρ_ X.X).inv ≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ X.X D.A D.A).inv ≫
    X.bimodule.actRight ▷ D.A ≫ f ▷ D.A ≫ Y.bimodule.actRight

/-- The morphism made linear on the left is linear on the left. -/
theorem averageActLeft_left (f : X.X ⟶ Y.X) :
    D.A ◁ averageActLeft f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ averageActLeft f := by
  unfold averageActLeft
  have e : D.A ◁ (D.A ◁ X.bimodule.actLeft) ≫ D.A ◁ D.A ◁ f ≫ D.A ◁ Y.bimodule.actLeft ≫
      Y.bimodule.actLeft = (α_ _ _ _).inv ≫ μ[D.A] ▷ (D.A ⊗ X.X) ≫
        D.A ◁ X.bimodule.actLeft ≫ D.A ◁ f ≫ Y.bimodule.actLeft := by
    have h : D.A ◁ Y.bimodule.actLeft ≫ Y.bimodule.actLeft =
        (α_ _ _ _).inv ≫ μ[D.A] ▷ Y.X ≫ Y.bimodule.actLeft := by
      rw [Y.bimodule.mul_actLeft, Iso.inv_hom_id_assoc]
    rw [h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e]
  calc
    _ = 𝟙 _ ⊗≫ ((ρ_ D.A).inv ≫ D.A ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.A D.A D.A).inv ≫
          μ[D.A] ▷ D.A) ▷ X.X ⊗≫
        D.A ◁ X.bimodule.actLeft ⊗≫ D.A ◁ f ≫ Y.bimodule.actLeft := by monoidal
    _ = 𝟙 _ ⊗≫ ((λ_ D.A).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.A ≫ (α_ D.A D.A D.A).hom ≫
          D.A ◁ μ[D.A]) ▷ X.X ⊗≫
        D.A ◁ X.bimodule.actLeft ⊗≫ D.A ◁ f ≫ Y.bimodule.actLeft := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 _ ⊗≫ (η[D.A] ≫ Δ[D.A]) ▷ (D.A ⊗ X.X) ⊗≫
        D.A ◁ ((α_ D.A D.A X.X).inv ≫ μ[D.A] ▷ X.X ≫ X.bimodule.actLeft) ≫
        D.A ◁ f ≫ Y.bimodule.actLeft := by monoidal
    _ = 𝟙 _ ⊗≫ ((η[D.A] ≫ Δ[D.A]) ▷ (D.A ⊗ X.X) ≫ (D.A ⊗ D.A) ◁ X.bimodule.actLeft) ⊗≫
        D.A ◁ X.bimodule.actLeft ≫ D.A ◁ f ≫ Y.bimodule.actLeft := by
      rw [X.bimodule.mul_actLeft, Iso.inv_hom_id_assoc]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Making linear on the left fixes left linear morphisms. -/
theorem averageActLeft_eq_self {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f) : averageActLeft f = f := by
  unfold averageActLeft
  rw [hf, ← reassoc_of% X.bimodule.mul_actLeft, ← comp_whiskerRight_assoc,
    copairing_mul D.comul_mul, reassoc_of% X.bimodule.one_actLeft, Iso.inv_hom_id_assoc]

/-- The morphism made linear on the right is linear on the right. -/
theorem averageActRight_right (f : X.X ⟶ Y.X) :
    averageActRight f ▷ D.A ≫ Y.bimodule.actRight =
      X.bimodule.actRight ≫ averageActRight f := by
  unfold averageActRight
  have e : (X.bimodule.actRight ▷ D.A) ▷ D.A ≫ f ▷ D.A ▷ D.A ≫ Y.bimodule.actRight ▷ D.A ≫
      Y.bimodule.actRight = (α_ _ _ _).hom ≫ (X.X ⊗ D.A) ◁ μ[D.A] ≫
        X.bimodule.actRight ▷ D.A ≫ f ▷ D.A ≫ Y.bimodule.actRight := by
    have h : Y.bimodule.actRight ▷ D.A ≫ Y.bimodule.actRight =
        (α_ _ _ _).hom ≫ Y.X ◁ μ[D.A] ≫ Y.bimodule.actRight := by
      rw [Y.bimodule.actRight_mul, Iso.hom_inv_id_assoc]
    rw [h, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [e]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ ((λ_ D.A).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ D.A ≫ (α_ D.A D.A D.A).hom ≫
          D.A ◁ μ[D.A]) ⊗≫
        X.bimodule.actRight ▷ D.A ⊗≫ f ▷ D.A ≫ Y.bimodule.actRight := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ ((ρ_ D.A).inv ≫ D.A ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ D.A D.A D.A).inv ≫
          μ[D.A] ▷ D.A) ⊗≫
        X.bimodule.actRight ▷ D.A ⊗≫ f ▷ D.A ≫ Y.bimodule.actRight := by
      rw [copairing_mul_left, copairing_mul_right]
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.A) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        ((α_ X.X D.A D.A).hom ≫ X.X ◁ μ[D.A] ≫ X.bimodule.actRight) ▷ D.A ⊗≫
        f ▷ D.A ≫ Y.bimodule.actRight := by monoidal
    _ = 𝟙 _ ⊗≫ ((X.X ⊗ D.A) ◁ (η[D.A] ≫ Δ[D.A]) ≫ X.bimodule.actRight ▷ (D.A ⊗ D.A)) ⊗≫
        X.bimodule.actRight ▷ D.A ≫ f ▷ D.A ≫ Y.bimodule.actRight := by
      rw [X.bimodule.actRight_mul, Iso.hom_inv_id_assoc]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Making linear on the right fixes right linear morphisms. -/
theorem averageActRight_eq_self {f : X.X ⟶ Y.X}
    (hf : f ▷ D.A ≫ Y.bimodule.actRight = X.bimodule.actRight ≫ f) : averageActRight f = f := by
  unfold averageActRight
  rw [hf, ← reassoc_of% X.bimodule.actRight_mul, ← MonoidalCategory.whiskerLeft_comp_assoc,
    copairing_mul D.comul_mul, reassoc_of% X.bimodule.actRight_one, Iso.inv_hom_id_assoc]

/-- Making linear on the right keeps linearity on the left. -/
theorem averageActRight_left {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f) :
    D.A ◁ averageActRight f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ averageActRight f := by
  unfold averageActRight
  calc
    _ = 𝟙 _ ⊗≫ (D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ D.A ◁ X.bimodule.actRight ▷ D.A ⊗≫
        D.A ◁ f ▷ D.A ⊗≫ ((α_ D.A Y.X D.A).hom ≫ D.A ◁ Y.bimodule.actRight ≫
          Y.bimodule.actLeft) := by monoidal
    _ = 𝟙 _ ⊗≫ (D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ D.A ◁ X.bimodule.actRight ▷ D.A ⊗≫
        (D.A ◁ f ≫ Y.bimodule.actLeft) ▷ D.A ≫ Y.bimodule.actRight := by
      rw [← Y.bimodule.actLeft_actRight]; monoidal
    _ = 𝟙 _ ⊗≫ (D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ ((α_ D.A X.X D.A).hom ≫
          D.A ◁ X.bimodule.actRight ≫ X.bimodule.actLeft) ▷ D.A ⊗≫
        f ▷ D.A ≫ Y.bimodule.actRight := by
      rw [hf]; monoidal
    _ = 𝟙 _ ⊗≫ ((D.A ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A]) ≫ X.bimodule.actLeft ▷ (D.A ⊗ D.A)) ⊗≫
        X.bimodule.actRight ▷ D.A ⊗≫ f ▷ D.A ≫ Y.bimodule.actRight := by
      rw [← X.bimodule.actLeft_actRight]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Below a crossing, averaging the right actions is contracting. -/
theorem below_whiskerRight_sigma (f : X.X ⟶ Y.X) (j : Fin 2) :
    X.below ≫ f ▷ D.T ≫ Y.sigma j = averageActRight f ▷ D.T ≫ Y.sigma j := by
  have hb : IsBalancedPairing Y.bimodule.actRight D.bimodule.actLeft (Y.sigma j) := by
    rw [← Y.below_sigma j]
    exact (contraction_isBalanced Y.bimodule.actRight_mul D.bimodule.mul_actLeft).comp _
  unfold IsBalancedPairing at hb
  simp only [CrossingObject.below, contraction_eq, averageActRight]
  calc
    _ = 𝟙 _ ⊗≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.T ⊗≫ X.bimodule.actRight ▷ D.A ▷ D.T ⊗≫
        (X.X ◁ D.bimodule.actLeft ≫ f ▷ D.T) ⊗≫ Y.sigma j := by monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ▷ D.T ⊗≫ X.bimodule.actRight ▷ D.A ▷ D.T ⊗≫
        f ▷ D.A ▷ D.T ⊗≫ ((α_ Y.X D.A D.T).hom ≫ Y.X ◁ D.bimodule.actLeft ≫ Y.sigma j) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← hb]; monoidal

/-- When a morphism above a crossing is one below it, so is its average over the right actions. -/
theorem sigma_averageActRight {f g : X.X ⟶ Y.X} {j : Fin 2}
    (h : X.sigma j ≫ D.T ◁ f = g ▷ D.T ≫ Y.sigma j) :
    X.sigma j ≫ D.T ◁ averageActRight f = g ▷ D.T ≫ Y.sigma j := by
  have hX := (X.isCrossing_sigma j).right
  have hY := (Y.isCrossing_sigma j).right
  simp only [actSecondRight, Category.assoc] at hX hY
  unfold averageActRight
  calc
    _ = 𝟙 _ ⊗≫ (X.sigma j ▷ 𝟙_ C ≫ (D.T ⊗ X.X) ◁ (η[D.A] ≫ Δ[D.A])) ⊗≫
        D.T ◁ X.bimodule.actRight ▷ D.A ⊗≫ D.T ◁ f ▷ D.A ⊗≫ D.T ◁ Y.bimodule.actRight := by
      monoidal
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.T) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫
        (X.sigma j ▷ D.A ≫ (α_ D.T X.X D.A).hom ≫ D.T ◁ X.bimodule.actRight) ▷ D.A ⊗≫
        D.T ◁ f ▷ D.A ⊗≫ D.T ◁ Y.bimodule.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.T) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ (X.X ◁ D.actAt j) ▷ D.A ⊗≫
        (X.sigma j ≫ D.T ◁ f) ▷ D.A ⊗≫ D.T ◁ Y.bimodule.actRight := by
      rw [← hX]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.T) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ (X.X ◁ D.actAt j) ▷ D.A ⊗≫
        g ▷ D.T ▷ D.A ⊗≫
        (Y.sigma j ▷ D.A ≫ (α_ D.T Y.X D.A).hom ≫ D.T ◁ Y.bimodule.actRight) := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (X.X ⊗ D.T) ◁ (η[D.A] ≫ Δ[D.A]) ⊗≫ (X.X ◁ D.actAt j) ▷ D.A ⊗≫
        (g ▷ (D.T ⊗ D.A) ≫ Y.X ◁ D.actAt j) ≫ Y.sigma j := by
      rw [← hY]; monoidal
    _ = 𝟙 _ ⊗≫ X.X ◁ (D.T ◁ (η[D.A] ≫ Δ[D.A]) ≫
          ((α_ D.T D.A D.A).inv ≫ D.actAt j ▷ D.A ≫ D.actAt j)) ⊗≫
        g ▷ D.T ≫ Y.sigma j := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← D.actAt_mul j, ← MonoidalCategory.whiskerLeft_comp_assoc D.T,
        copairing_mul D.comul_mul, D.actAt_one]
      monoidal

/-- A loop is left linear. -/
theorem lineLoop_left (i : Fin 2) (f : X.X ⟶ Y.X) :
    D.A ◁ lineLoop i f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ lineLoop i f := by
  have h : actFirstLeft X.bimodule.actLeft D.T ≫ (X.X ◁ D.bubbleWeight ≫ throughLine i f) =
      D.A ◁ (X.X ◁ D.bubbleWeight ≫ throughLine i f) ≫
        actFirstLeft Y.bimodule.actLeft D.T := by
    simp only [throughLine, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← (Y.isCrossingBar_sigmaBar i).left, actFirstLeft_natural_snd_assoc,
      ← reassoc_of% (X.isCrossing_sigma i).left, actFirstLeft_natural_snd_assoc]
  rw [lineLoop, ← loop_whiskerLeft, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
  congr 1
  simp only [actFirstLeft, Category.assoc] at h
  rw [← cancel_epi (α_ D.A X.X D.T).inv, h]
  simp

/-- A morphism enclosed by a line on the sheet `i`. -/
def enclose (i : Fin 2) (f : X.X ⟶ Y.X) : X.X ⟶ Y.X :=
  ((D.phi ^ 2 : kˣ) : k) • averageActRight (lineLoop i f)

/-- An enclosed morphism is right linear. -/
theorem enclose_right (i : Fin 2) (f : X.X ⟶ Y.X) :
    enclose i f ▷ D.A ≫ Y.bimodule.actRight = X.bimodule.actRight ≫ enclose i f := by
  simp [enclose, averageActRight_right]

/-- An enclosed morphism is left linear. -/
theorem enclose_left (i : Fin 2) (f : X.X ⟶ Y.X) :
    D.A ◁ enclose i f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ enclose i f := by
  simp [enclose, averageActRight_left (lineLoop_left i f)]

/-- A crossing commutes with an enclosure when the loop moves down through it. -/
theorem sigma_enclose_of_lineLoop {i j : Fin 2} {f : X.X ⟶ Y.X}
    (h : X.sigma j ≫ D.T ◁ lineLoop i f = X.below ≫ lineLoop i f ▷ D.T ≫ Y.sigma j) :
    enclose i f ▷ D.T ≫ Y.sigma j = X.sigma j ≫ D.T ◁ enclose i f := by
  rw [below_whiskerRight_sigma] at h
  simp [enclose, sigma_averageActRight h]

/-- An enclosure on the first sheet keeps commuting with the second crossing. -/
theorem sigma_one_enclose_zero {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f)
    (hc : f ▷ D.T ≫ Y.sigma 1 = X.sigma 1 ≫ D.T ◁ f) :
    enclose 0 f ▷ D.T ≫ Y.sigma 1 = X.sigma 1 ≫ D.T ◁ enclose 0 f := by
  refine sigma_enclose_of_lineLoop ?_
  rw [sigma_lineLoop 0 1 D.vertex_vertexBar (vertexBar_contraction D) X.dblCross_slide_snd
    Y.dblCross_slide_snd hf hc, D.loopPair_vertex (below_throughLine 0 f), Category.assoc]
  rfl

/-- An enclosure on the second sheet commutes with the second crossing. -/
theorem sigma_one_enclose_one {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f) :
    enclose 1 f ▷ D.T ≫ Y.sigma 1 = X.sigma 1 ≫ D.T ◁ enclose 1 f := by
  refine sigma_enclose_of_lineLoop ?_
  rw [sigma_lineLoop 1 1 D.vertex_vertexBar (vertexBar_contraction D) X.dblCross_slide_third
    Y.dblCross_slide_third hf (braiding_naturality_left f D.T),
    D.loopPair_vertex (below_throughLine 1 f), Category.assoc]
  rfl

section Fusion

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- An enclosure on the first sheet commutes with the first crossing. -/
theorem sigma_zero_enclose_zero {f : X.X ⟶ Y.X}
    (hf : D.A ◁ f ≫ Y.bimodule.actLeft = X.bimodule.actLeft ≫ f) :
    enclose 0 f ▷ D.T ≫ Y.sigma 0 = X.sigma 0 ≫ D.T ◁ enclose 0 f := by
  refine sigma_enclose_of_lineLoop ?_
  have h := sigma_lineLoop 0 0 D.vertexBar_vertex D.vertex_contraction X.dblCross_slide_fst
    Y.dblCross_slide_fst hf (braiding_inv_naturality_left f D.T)
  have hL := D.loopPair_vertexBar (P := X.bimodule) (Q := Y.bimodule) (throughLine_below 0 f)
  have e := congrArg (fun z => z ≫ Y.sigma 0) hL
  simp only [Category.assoc] at e
  rw [Y.below_sigma, ← h, X.below_sigma_assoc] at e
  exact e

end Fusion

/-- The crossing back is natural in morphisms of `C_A`. -/
theorem sigmaBar_naturality (v : Y ⟶ Y') (i : Fin 2) :
    Y.sigmaBar i ≫ v.1 ▷ D.T = D.T ◁ v.1 ≫ Y'.sigmaBar i := by
  have hb := contraction_natural (g := 𝟙 D.T) (l := D.bimodule.actLeft)
    (l' := D.bimodule.actLeft) v.2.2.1 (by simp)
  have ha := contraction_natural (f := 𝟙 D.T) (r := D.actAt i) (r' := D.actAt i) (by simp) v.2.1
  rw [tensorHom_id] at hb
  rw [id_tensorHom] at ha
  calc
    _ = Y.sigmaBar i ≫ Y.below ≫ v.1 ▷ D.T := by rw [Y.sigmaBar_below_assoc]
    _ = Y.sigmaBar i ≫ v.1 ▷ D.T ≫ Y'.sigma i ≫ Y'.sigmaBar i := by
      rw [Y'.sigma_sigmaBar]; exact congrArg (Y.sigmaBar i ≫ ·) hb.symm
    _ = Y.above i ≫ D.T ◁ v.1 ≫ Y'.sigmaBar i := by
      rw [reassoc_of% sigma_naturality v i, reassoc_of% Y.sigmaBar_sigma i]
    _ = _ := by rw [← reassoc_of% ha, Y'.above_sigmaBar]

/-- Enclosing commutes with morphisms of `C_A`. -/
theorem enclose_naturality (i : Fin 2) (u : X' ⟶ X) (f : X.X ⟶ Y.X) (v : Y ⟶ Y') :
    enclose i (u.1 ≫ f ≫ v.1) = u.1 ≫ enclose i f ≫ v.1 := by
  have h : lineLoop i (u.1 ≫ f ≫ v.1) = u.1 ≫ lineLoop i f ≫ v.1 := by
    rw [lineLoop, lineLoop, ← loop_comp_whiskerRight, ← loop_whiskerRight_comp]
    congr 1
    simp only [throughLine, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← sigmaBar_naturality v i, ← reassoc_of% sigma_naturality u i,
      ← whisker_exchange_assoc]
  have hr : averageActRight (u.1 ≫ lineLoop i f ≫ v.1) =
      u.1 ≫ averageActRight (lineLoop i f) ≫ v.1 := by
    simp only [averageActRight, comp_whiskerRight, Category.assoc]
    rw [v.2.2.1, ← comp_whiskerRight_assoc, ← u.2.2.1, comp_whiskerRight_assoc,
      ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  simp [enclose, h, hr]

/-- Enclosing fixes a bimodule map that commutes with the crossing of its sheet. -/
theorem enclose_eq_self (i : Fin 2) (f : X ⟶ Y) : enclose i f.1 = f.1 := by
  have h : throughLine i f.1 = f.1 ▷ D.T ≫ Y.below := by
    rw [throughLine, ← reassoc_of% sigma_naturality f i, Y.sigma_sigmaBar]
  rw [enclose, lineLoop, h, whisker_exchange_assoc, loop_whiskerRight_comp,
    loop_bubbleWeight_below, Linear.comp_smul, Category.comp_id]
  have hs : averageActRight (((D.phi ^ (-2 : ℤ) : kˣ) : k) • f.1) =
      ((D.phi ^ (-2 : ℤ) : kˣ) : k) • f.1 :=
    averageActRight_eq_self (by simp [f.2.2.1])
  rw [hs, smul_smul, ← Units.val_mul]
  simp [zpow_neg]

/-- Making linear on the left commutes with morphisms of `C_A`. -/
theorem averageActLeft_naturality (u : X' ⟶ X) (f : X.X ⟶ Y.X) (v : Y ⟶ Y') :
    averageActLeft (u.1 ≫ f ≫ v.1) = u.1 ≫ averageActLeft f ≫ v.1 := by
  simp only [averageActLeft, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [v.2.1, ← MonoidalCategory.whiskerLeft_comp_assoc, ← u.2.1,
    MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

section Average

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The average of a morphism of `C`, a morphism of `C_A`. -/
def averageMap (f : X.X ⟶ Y.X) : X ⟶ Y :=
  ⟨enclose 0 (enclose 1 (averageActLeft f)),
    enclose_left 0 _, enclose_right 0 _, fun i => by
    have hl := enclose_left 1 (averageActLeft f)
    have hs : ∀ j : Fin 2, enclose 0 (enclose 1 (averageActLeft f)) ▷ D.T ≫ Y.sigma j =
        X.sigma j ≫ D.T ◁ enclose 0 (enclose 1 (averageActLeft f)) := fun j => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · exact sigma_zero_enclose_zero hl
      · exact sigma_one_enclose_zero hl (sigma_one_enclose_one (averageActLeft_left f))
    have e : ∀ Z : D.CrossingObject,
        Z.X ◁ D.leftWeight.inv ≫ Z.sigma i ≫ (D.sheetWeight i).inv ▷ Z.X = Z.tau i := fun Z => by
      simp [CrossingObject.sigma, SpecialOrbifoldDatum.weighted]
    rw [← e X, ← e Y, ← whisker_exchange_assoc, reassoc_of% hs i, Category.assoc, Category.assoc,
      whisker_exchange]⟩

/-- Averaging fixes morphisms of `C_A`. -/
theorem averageMap_eq_self (f : X ⟶ Y) : averageMap f.1 = f := by
  refine Subtype.ext ?_
  change enclose 0 (enclose 1 (averageActLeft f.1)) = f.1
  rw [averageActLeft_eq_self f.2.1, enclose_eq_self, enclose_eq_self]

/-- Averaging commutes with morphisms of `C_A`. -/
theorem averageMap_naturality (u : X' ⟶ X) (f : X.X ⟶ Y.X) (v : Y ⟶ Y') :
    averageMap (u.1 ≫ f ≫ v.1) = u ≫ averageMap f ≫ v := by
  refine Subtype.ext ?_
  change enclose 0 (enclose 1 (averageActLeft (u.1 ≫ f ≫ v.1))) =
    u.1 ≫ enclose 0 (enclose 1 (averageActLeft f)) ≫ v.1
  rw [averageActLeft_naturality, enclose_naturality, enclose_naturality]

/-- Averaging is additive. -/
theorem averageMap_add (f g : X.X ⟶ Y.X) :
    averageMap (f + g) = averageMap f + averageMap g := by
  refine Subtype.ext ?_
  change _ = (averageMap f).1 + (averageMap g).1
  simp [averageMap, enclose, averageActLeft, averageActRight, lineLoop, throughLine, loop,
    smul_add]

/-- Averages of morphisms through an object `S` of `C` factor through one object, the first
factor depending only on the map into `S` and the second only on the map out of it. -/
theorem exists_averageMap_factor (S : C) : ∃ (W : C)
    (a : ∀ X : D.CrossingObject, (X.X ⟶ S) → (X.X ⟶ W))
    (b : ∀ Y : D.CrossingObject, (S ⟶ Y.X) → (W ⟶ Y.X)),
      ∀ (X Y : D.CrossingObject) (p : X.X ⟶ S) (q : S ⟶ Y.X),
        (averageMap (p ≫ q)).1 = a X p ≫ b Y q := by
  have step : ∀ (i : Fin 2) (S' : C), ∃ (W : C)
      (a : ∀ X : D.CrossingObject, (X.X ⟶ S') → (X.X ⟶ W))
      (b : ∀ Y : D.CrossingObject, (S' ⟶ Y.X) → (W ⟶ Y.X)),
        ∀ (X Y : D.CrossingObject) (p : X.X ⟶ S') (q : S' ⟶ Y.X),
          enclose i (p ≫ q) = a X p ≫ b Y q := by
    intro i S'
    refine ⟨((D.T ⊗ S') ⊗ (D.Tᘁ : C)) ⊗ D.A, fun X p =>
      (ρ_ X.X).inv ≫ X.X ◁ (η[D.A] ≫ Δ[D.A]) ≫ (α_ X.X D.A D.A).inv ≫
        X.bimodule.actRight ▷ D.A ≫ ((ρ_ X.X).inv ≫ X.X ◁ η_ D.T (D.Tᘁ : C) ≫
          (α_ X.X D.T (D.Tᘁ : C)).inv ≫
            (X.X ◁ D.bubbleWeight ≫ X.sigma i ≫ D.T ◁ p) ▷ (D.Tᘁ : C)) ▷ D.A, fun Y q =>
      ((D.phi ^ 2 : kˣ) : k) • (((D.T ◁ q ≫ Y.sigmaBar i) ▷ (D.Tᘁ : C) ≫
        (α_ Y.X D.T (D.Tᘁ : C)).hom ≫ Y.X ◁ evaluationTwisted θ D.T ≫ (ρ_ Y.X).hom) ▷ D.A ≫
          Y.bimodule.actRight), fun X Y p q => ?_⟩
    simp [enclose, averageActRight, lineLoop, throughLine, loop]
  obtain ⟨W₁, a₁, b₁, h₁⟩ := step 1 (D.A ⊗ S)
  obtain ⟨W, a, b, h₀⟩ := step 0 W₁
  refine ⟨W, fun X p => a X (a₁ X ((λ_ X.X).inv ≫ (η[D.A] ≫ Δ[D.A]) ▷ X.X ≫
    (α_ D.A D.A X.X).hom ≫ D.A ◁ X.bimodule.actLeft ≫ D.A ◁ p)),
    fun Y q => b Y (b₁ Y (D.A ◁ q ≫ Y.bimodule.actLeft)), fun X Y p q => ?_⟩
  change enclose 0 (enclose 1 (averageActLeft (p ≫ q))) = _
  rw [← h₀, ← h₁]
  simp [averageActLeft]

end Average

end CrossingObject

end DefectTQFT.SpecialOrbifoldDatum

end
