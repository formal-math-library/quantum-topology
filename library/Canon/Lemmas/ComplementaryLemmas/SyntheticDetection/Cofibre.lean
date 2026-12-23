import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Cofibres of maps to the unit

For `ℓ : L → 𝟙` in a triangulated category with an exact smash product, the cofibre of `L ⊗ A → A`
is the cofibre of `ℓ` smashed with `A`.
-/

universe v u

open CategoryTheory MonoidalCategory Limits Pretriangulated

namespace ComplementaryLemmas

/-- The map `ℓ₁ ∘ (L₁ ⊗ ℓ)` smashed with `X` is `ℓ₁ ⊗ X` after `L₁ ⊗ (ℓ ⊗ X)`. -/
theorem lambda_step {D : Type u} [Category.{v} D] [MonoidalCategory D] {L₁ L L' X P : D}
    (m : L₁ ⊗ L ≅ L') (ℓ₁ : L₁ ⟶ 𝟙_ D) (ℓ : L ⟶ 𝟙_ D) (i : P ≅ L ⊗ X) (p : P ⟶ X)
    (hp : i.inv ≫ p = ℓ ▷ X ≫ (λ_ X).hom) :
    (whiskerLeftIso L₁ i ≪≫ (α_ L₁ L X).symm ≪≫ whiskerRightIso m X).inv ≫
      L₁ ◁ p ≫ ℓ₁ ▷ X ≫ (λ_ X).hom =
        (m.inv ≫ L₁ ◁ ℓ ≫ (ρ_ L₁).hom ≫ ℓ₁) ▷ X ≫ (λ_ X).hom := by
  simp only [Iso.trans_inv, Category.assoc, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hp]
  simp

/-- Whiskering of a composite of three maps. -/
theorem whiskerRight_comp_three {D : Type u} [Category.{v} D] [MonoidalCategory D]
    {A B E F X : D} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ F) {Y : D} (y : F ⊗ X ⟶ Y) :
    a ▷ X ≫ b ▷ X ≫ c ▷ X ≫ y = (a ≫ b ≫ c) ▷ X ≫ y := by
  simp only [comp_whiskerRight, Category.assoc]

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [HasZeroObject D] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D] [(curriedTensor D).CommShift₂Int] [∀ X : D, (tensorLeft X).IsTriangulated]

/-- Smashing the cofibre of `ℓ : L → 𝟙` with `A` gives the cofibre of `ℓ ⊗ A`, naturally in `A`. -/
theorem exists_cofibre_iso {L : D} (ℓ : L ⟶ 𝟙_ D) (E : D → D) (p : ∀ A, A ⟶ E A)
    (q : ∀ A, E A ⟶ (L ⊗ A)⟦(1 : ℤ)⟧)
    (h : ∀ A, Triangle.mk (ℓ ▷ A ≫ (λ_ A).hom) (p A) (q A) ∈ distTriang D) :
    ∃ a : ∀ A, E (𝟙_ D) ⊗ A ≅ E A, ∀ {A B : D} (g : A ⟶ B),
      ∃ u : Triangle.mk (ℓ ▷ A ≫ (λ_ A).hom) (p A) (q A) ⟶
        Triangle.mk (ℓ ▷ B ≫ (λ_ B).hom) (p B) (q B),
        u.hom₁ = L ◁ g ∧ u.hom₂ = g ∧ u.hom₃ = (a A).inv ≫ E (𝟙_ D) ◁ g ≫ (a B).hom := by
  let T : Triangle D := Triangle.mk (ℓ ▷ 𝟙_ D ≫ (λ_ _).hom) (p _) (q _)
  have key : ∀ A, ∃ φ : (tensorLeft A).mapTriangle.obj T ≅
      Triangle.mk (ℓ ▷ A ≫ (λ_ A).hom) (p A) (q A),
      φ.hom.hom₁ = A ◁ (ρ_ L).hom ≫ (β_ A L).hom ∧ φ.hom.hom₂ = (ρ_ A).hom := fun A => by
    refine ⟨isoTriangleOfIso₁₂ _ _ ((tensorLeft A).map_distinguished _ (h _)) (h A)
      (whiskerLeftIso A (ρ_ L) ≪≫ β_ A L) (ρ_ A) ?_, rfl, rfl⟩
    change A ◁ (ℓ ▷ 𝟙_ D ≫ (λ_ _).hom) ≫ (ρ_ A).hom =
      (A ◁ (ρ_ L).hom ≫ (β_ A L).hom) ≫ ℓ ▷ A ≫ (λ_ A).hom
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor,
      unitors_equal, rightUnitor_naturality, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  choose φ h₁ h₂ using key
  refine ⟨fun A => β_ _ _ ≪≫ Triangle.π₃.mapIso (φ A), fun {A B} g => ?_⟩
  let N : (tensorLeft A).mapTriangle.obj T ⟶ (tensorLeft B).mapTriangle.obj T :=
    { hom₁ := g ▷ _
      hom₂ := g ▷ _
      hom₃ := g ▷ _
      comm₁ := whisker_exchange g _
      comm₂ := whisker_exchange g _
      comm₃ := by
        have c := NatTrans.shift_app_comm ((curriedTensor D).map g) (1 : ℤ) (L ⊗ 𝟙_ D)
        dsimp at c
        have c' : (A ◁ q _ ≫ (((curriedTensor D).obj A).commShiftIso (1 : ℤ)).hom.app (L ⊗ 𝟙_ D)) ≫
            (g ▷ (L ⊗ 𝟙_ D))⟦(1 : ℤ)⟧' = g ▷ _ ≫ B ◁ q _ ≫
              (((curriedTensor D).obj B).commShiftIso (1 : ℤ)).hom.app (L ⊗ 𝟙_ D) := by
          rw [Category.assoc, ← whisker_exchange_assoc, c]
        exact c' }
  have e : (φ A).hom ≫ (φ A).inv ≫ N ≫ (φ B).hom = N ≫ (φ B).hom := Iso.hom_inv_id_assoc _ _
  have c₁ : g ▷ (L ⊗ 𝟙_ D) ≫ B ◁ (ρ_ L).hom ≫ (β_ B L).hom =
      (A ◁ (ρ_ L).hom ≫ (β_ A L).hom) ≫ L ◁ g := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_left, whisker_exchange_assoc]
  have c₃ : g ▷ E (𝟙_ D) = (β_ _ _).inv ≫ E (𝟙_ D) ◁ g ≫ (β_ _ _).hom := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc]
  refine ⟨(φ A).inv ≫ N ≫ (φ B).hom, ?_, ?_, ?_⟩
  · refine (cancel_epi (A ◁ (ρ_ L).hom ≫ (β_ A L).hom)).1 ?_
    exact (congrArg (· ≫ _) (h₁ A).symm).trans ((congrArg TriangleMorphism.hom₁ e).trans
      ((congrArg (g ▷ (L ⊗ 𝟙_ D) ≫ ·) (h₁ B)).trans c₁))
  · refine (cancel_epi (ρ_ A).hom).1 ?_
    exact (congrArg (· ≫ _) (h₂ A).symm).trans ((congrArg TriangleMorphism.hom₂ e).trans
      ((congrArg (g ▷ 𝟙_ D ≫ ·) (h₂ B)).trans (rightUnitor_naturality g)))
  · change (φ A).inv.hom₃ ≫ g ▷ E (𝟙_ D) ≫ (φ B).hom.hom₃ =
      ((φ A).inv.hom₃ ≫ (β_ _ _).inv) ≫ E (𝟙_ D) ◁ g ≫ (β_ _ _).hom ≫ (φ B).hom.hom₃
    have c₄ : ∀ {X Y : D} (x : X ⟶ A ⊗ E (𝟙_ D)) (y : B ⊗ E (𝟙_ D) ⟶ Y), x ≫ g ▷ E (𝟙_ D) ≫ y =
        (x ≫ (β_ _ _).inv) ≫ E (𝟙_ D) ◁ g ≫ (β_ _ _).hom ≫ y := fun x y => by
      rw [c₃]
      simp only [Category.assoc]
    exact c₄ _ _

end ComplementaryLemmas
