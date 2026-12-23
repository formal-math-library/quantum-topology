/-
Strands that begin on a line pass a coupon.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Turned

/-!
# Strands that begin on a line

The strands `w` round a disc may all begin on one of the lines there, by a morphism `𝟙 ⟶ A ⊗ w` and
the action.  Then they may begin on the line before or on the line after, so a coupon between two
lines loses its strands.  Beside a line with the disc on its left the strands go down and end on it.

## Main definitions

* `DefectTQFT.growRight r c`, `DefectTQFT.shrinkLeft θ l c`: the strands that `c` gives, on the
  right and on the left of a line.

## Main results

* `DefectTQFT.growRight_passRight`, `DefectTQFT.growRight_passUp`, `DefectTQFT.growRight_passDown`,
  `DefectTQFT.growRight_passBelow`, `DefectTQFT.passLeft_shrinkLeft`,
  `DefectTQFT.passAbove_shrinkLeft`: they pass a coupon.
* `DefectTQFT.growRight_stripRight`, `DefectTQFT.stripLeft_shrinkLeft`: a piece of a network on
  these strands.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M M₁ M₂ N₁ N₂ w w' Z : C}

/-- Strands `w` that begin on a line, on its right. -/
def growRight (r : M ⊗ A ⟶ M) (c : 𝟙_ C ⟶ A ⊗ w) : M ⟶ M ⊗ w :=
  (ρ_ M).inv ≫ stripRight r c

/-- A piece of a network on strands that begin on a line, on its right. -/
theorem growRight_stripRight [MonObj A] {r : M ⊗ A ⟶ M}
    (mul_r : M ◁ μ[A] ≫ r = (α_ M A A).inv ≫ r ▷ A ≫ r) (c : 𝟙_ C ⟶ A ⊗ w) (s : w ⟶ A ⊗ w') :
    growRight r c ≫ stripRight r s =
      growRight r (c ≫ A ◁ s ≫ (α_ A A w').inv ≫ μ[A] ▷ w') := by
  rw [growRight, Category.assoc, stripRight_comp mul_r, growRight]

/-- Strands that begin on the second line below begin on the second line above. -/
theorem growRight_passRight {r : M₂ ⊗ A ⟶ M₂} {r' : N₂ ⊗ A ⟶ N₂} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actSecondRight r' N₁) (c : 𝟙_ C ⟶ A ⊗ w) :
    M₁ ◁ growRight r c ≫ passRight w f = f ≫ N₁ ◁ growRight r' c := by
  have h := strip_passRight hf c
  simp only [growRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, passRight]
  monoidal

section Braided

variable [BraidedCategory C] (ov : Bool)

/-- Strands that begin on the first line below begin on the second line above. -/
theorem growRight_passUp {r : M₁ ⊗ A ⟶ M₁} {r' : N₂ ⊗ A ⟶ N₂} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actFirstRight ov r M₂ ≫ f = f ▷ A ≫ actSecondRight r' N₁) (c : 𝟙_ C ⟶ A ⊗ w) :
    growRight r c ▷ M₂ ≫ passUp ov w f = f ≫ N₁ ◁ growRight r' c := by
  have h := strip_passUp ov hf c
  have h1 : (crossLeftwards ov (𝟙_ C) M₂).inv = (λ_ M₂).hom ≫ (ρ_ M₂).inv := by
    rw [← cancel_epi (crossLeftwards ov (𝟙_ C) M₂).hom, Iso.hom_inv_id,
      BraidedCategory.crossLeftwards_unit]
    simp
  simp only [growRight, comp_whiskerRight, Category.assoc]
  rw [h, passUp, h1, passRight]
  monoidal

/-- Strands that begin on the second line below begin on the first line above. -/
theorem growRight_passDown {r : M₂ ⊗ A ⟶ M₂} {r' : N₁ ⊗ A ⟶ N₁} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actSecondRight r M₁ ≫ f = f ▷ A ≫ actFirstRight ov r' N₂) (c : 𝟙_ C ⟶ A ⊗ w) :
    M₁ ◁ growRight r c ≫ passDown ov w f = f ≫ growRight r' c ▷ N₂ := by
  have h := strip_passDown ov hf c
  simp only [growRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, passDown, BraidedCategory.crossLeftwards_unit, passRight]
  monoidal

variable [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Strands `w` that begin on a line and go down on its left, where they end again. -/
def shrinkLeft (θ : 𝟭 C ≅ 𝟭 C) (l : A ⊗ M ⟶ M) (c : 𝟙_ C ⟶ A ⊗ w) : (wᘁ : C) ⊗ M ⟶ M :=
  ((λ_ (wᘁ : C)).inv ≫ c ▷ (wᘁ : C) ≫ (α_ A w (wᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w ≫
    (ρ_ A).hom) ▷ M ≫ l

/-- A piece of a network on strands that end on a line, on its left. -/
theorem stripLeft_shrinkLeft (hθ : IsRibbon θ) [MonObj A] {l : A ⊗ M ⟶ M}
    (mul_l : μ[A] ▷ M ≫ l = (α_ A A M).hom ≫ A ◁ l ≫ l) (c : 𝟙_ C ⟶ A ⊗ w) (s : w ⟶ A ⊗ w') :
    stripLeft l (turnedStrip θ s) ≫ shrinkLeft θ l c =
      shrinkLeft θ l (c ≫ A ◁ s ≫ (α_ A A w').inv ≫ μ[A] ▷ w') := by
  simp only [stripLeft, shrinkLeft]
  calc
    _ = turnedStrip θ s ▷ M ⊗≫ ((wᘁ : C) ◁ l ≫ ((λ_ (wᘁ : C)).inv ≫ c ▷ (wᘁ : C) ≫
        (α_ A w (wᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w ≫ (ρ_ A).hom) ▷ M) ≫ l := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ turnedStrip θ s ≫ c ▷ ((wᘁ : C) ⊗ A)) ▷ M ⊗≫
        A ◁ evaluationTwisted θ w ▷ A ▷ M ⊗≫ ((α_ A A M).hom ≫ A ◁ l ≫ l) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (w'ᘁ : C) ▷ M ⊗≫ A ◁ (w ◁ turnedStrip θ s ≫ (α_ w (wᘁ : C) A).inv ≫
        evaluationTwisted θ w ▷ A ≫ (λ_ A).hom) ▷ M ⊗≫ μ[A] ▷ M ≫ l := by
      rw [← mul_l, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (w'ᘁ : C) ▷ M ⊗≫ A ◁ s ▷ (w'ᘁ : C) ▷ M ⊗≫
        ((A ⊗ A) ◁ evaluationTwisted θ w' ≫ μ[A] ▷ 𝟙_ C) ▷ M ⊗≫ l := by
      rw [← turnedStrip_evaluationTwisted hθ]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- Strands that begin on the first line below end on the second one. -/
theorem growRight_passBelow {r : M₁ ⊗ A ⟶ M₁} {l : A ⊗ M₂ ⟶ M₂} {f : M₁ ⊗ M₂ ⟶ Z}
    (hf : IsBalancedPairing r l f) (c : 𝟙_ C ⟶ A ⊗ w) :
    growRight r c ▷ ((wᘁ : C) ⊗ M₂) ≫ passBelow (evaluationTwisted θ w) f =
      M₁ ◁ shrinkLeft θ l c ≫ f := by
  unfold IsBalancedPairing at hf
  simp only [growRight, stripRight, passBelow, shrinkLeft]
  calc
    _ = 𝟙 _ ⊗≫ M₁ ◁ c ▷ (wᘁ : C) ▷ M₂ ⊗≫
        (r ▷ (w ⊗ (wᘁ : C)) ≫ M₁ ◁ evaluationTwisted θ w) ▷ M₂ ⊗≫ f := by monoidal
    _ = 𝟙 _ ⊗≫ M₁ ◁ (c ▷ (wᘁ : C) ≫ (α_ A w (wᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w ≫
        (ρ_ A).hom) ▷ M₂ ⊗≫ (r ▷ M₂ ≫ f) := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [hf]; monoidal

/-- Strands that end on the first line above end on the first line below. -/
theorem passLeft_shrinkLeft {l : A ⊗ M₁ ⟶ M₁} {l' : A ⊗ N₁ ⟶ N₁} {f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂}
    (hf : actFirstLeft l M₂ ≫ f = A ◁ f ≫ actFirstLeft l' N₂) (c : 𝟙_ C ⟶ A ⊗ w) :
    passLeft (wᘁ : C) f ≫ shrinkLeft θ l' c ▷ N₂ = shrinkLeft θ l c ▷ M₂ ≫ f := by
  simp only [passLeft, shrinkLeft, actFirstLeft] at hf ⊢
  generalize (λ_ (wᘁ : C)).inv ≫ c ▷ (wᘁ : C) ≫ (α_ A w (wᘁ : C)).hom ≫
    A ◁ evaluationTwisted θ w ≫ (ρ_ A).hom = g
  calc
    _ = 𝟙 _ ⊗≫ ((wᘁ : C) ◁ f ≫ g ▷ (N₁ ⊗ N₂)) ≫ (α_ A N₁ N₂).inv ≫ l' ▷ N₂ := by monoidal
    _ = 𝟙 _ ⊗≫ g ▷ (M₁ ⊗ M₂) ≫ (A ◁ f ≫ (α_ A N₁ N₂).inv ≫ l' ▷ N₂) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← hf]; monoidal

/-- Strands that end on the second line above begin on the first one. -/
theorem passAbove_shrinkLeft [FrobeniusObj A] (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
    {r : N₁ ⊗ A ⟶ N₁} {l : A ⊗ N₂ ⟶ N₂} {f : Z ⟶ N₁ ⊗ N₂}
    (hf : f ≫ coRight r ▷ N₂ ≫ (α_ N₁ A N₂).hom = f ≫ N₁ ◁ coLeft l) (c : 𝟙_ C ⟶ A ⊗ w) :
    passAbove (η_ w (wᘁ : C)) f ≫ (N₁ ⊗ w) ◁ shrinkLeft θ l c = f ≫ growRight r c ▷ N₂ := by
  -- the dual `U` of the unit object is the unit object
  let E := RightRigidCategory.rightDual (𝟙_ C)
  let U := E.rightDual
  let u : U ⟶ 𝟙_ C := (ρ_ U).inv ≫ ε_ (𝟙_ C) U
  have h1 : η_ (𝟙_ C) U ≫ (λ_ U).hom ≫ u = 𝟙 (𝟙_ C) := by
    have h := ExactPairing.evaluation_coevaluation (𝟙_ C) U
    rw [← cancel_epi (λ_ (𝟙_ C)).hom, ← cancel_mono (ρ_ (𝟙_ C)).inv]
    simp only [Category.assoc, Category.comp_id]
    rw [← h]
    simp only [u]
    monoidal
  have h2 : evaluationTwisted θ (𝟙_ C) = (λ_ U).hom ≫ u := by
    rw [evaluationTwisted, hθ.1.app_unit]
    simp [u, braiding_tensorUnit_left, U, E]
  have h3 : turnedStrip θ c ≫ u ▷ A ≫ (λ_ A).hom = (λ_ (wᘁ : C)).inv ≫ c ▷ (wᘁ : C) ≫
      (α_ A w (wᘁ : C)).hom ≫ A ◁ evaluationTwisted θ w ≫ (ρ_ A).hom := by
    rw [turnedStrip_evaluationTwisted hθ c, h2]
    monoidal
  have h4 : stripLeft l (turnedStrip θ c) ≫ u ▷ N₂ ≫ (λ_ N₂).hom = shrinkLeft θ l c := by
    rw [shrinkLeft, ← h3, stripLeft]
    calc
      _ = turnedStrip θ c ▷ N₂ ⊗≫ (U ◁ l ≫ u ▷ N₂) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have h := congrArg (fun g => g ≫ (N₁ ⊗ w) ◁ (u ▷ N₂ ≫ (λ_ N₂).hom))
    (turnedStrip_passAbove hθ hs hf c)
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h4] at h
  rw [← h, ← whisker_exchange, growRight, passAbove]
  calc
    _ = f ⊗≫ N₁ ◁ (η_ (𝟙_ C) U ≫ (λ_ U).hom ≫ u) ▷ N₂ ⊗≫ stripRight r c ▷ N₂ := by monoidal
    _ = _ := by rw [h1]; monoidal

end Braided

end DefectTQFT

end
