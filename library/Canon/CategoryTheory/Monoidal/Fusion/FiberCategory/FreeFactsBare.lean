import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

noncomputable section

universe v₁ u₁

open CategoryTheory MonoidalCategory CategoryTheory.MonObj

namespace CategoryTheory.FreeFactsBare

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] (A : D) [MonObj A]
  (b : ∀ U : D, U ⊗ A ⟶ A ⊗ U)

/-- The right action `(a x) a' ↦ (a a') x` of `A` on the free module `A ⊗ X`. -/
def ra (X : D) : (A ⊗ X) ⊗ A ⟶ A ⊗ X :=
  (α_ A X A).hom ≫ A ◁ b X ≫ (α_ A A X).inv ≫ μ[A] ▷ X

/-- `ν X Y : (A ⊗ X) ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y)`, `(a x)(a' y) ↦ (a a') x y`. -/
def nuB (X Y : D) : (A ⊗ X) ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y) :=
  (α_ (A ⊗ X) A Y).inv ≫ ra A b X ▷ Y ≫ (α_ A X Y).hom

/-- Left and right actions on a free module commute: `c ((a x) a') = ((c a) x) a'`. -/
theorem bimod (X : D) :
    A ◁ ra A b X ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      (α_ A (A ⊗ X) A).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ A ≫ ra A b X := by
  calc A ◁ ra A b X ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
        (𝟙 (A ⊗ ((A ⊗ X) ⊗ A)) ⊗≫ A ◁ (A ◁ b X) ⊗≫ (A ◁ μ[A] ≫ μ[A]) ▷ X) := by
          unfold ra
          monoidal
    _ = (𝟙 (A ⊗ ((A ⊗ X) ⊗ A)) ⊗≫ ((A ⊗ A) ◁ b X ≫ μ[A] ▷ (A ⊗ X)) ⊗≫ μ[A] ▷ X) := by
          rw [MonObj.mul_assoc_flip]
          monoidal
    _ = (𝟙 (A ⊗ ((A ⊗ X) ⊗ A)) ⊗≫ (μ[A] ▷ (X ⊗ A) ≫ A ◁ b X) ⊗≫ μ[A] ▷ X) := by
          rw [whisker_exchange]
    _ = (α_ A (A ⊗ X) A).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ A ≫ ra A b X := by
          unfold ra
          monoidal

/-- `ν` is `A`-linear for the action through the first factor. -/
theorem smul_nuB (X Y : D) :
    A ◁ nuB A b X Y ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
      (α_ A (A ⊗ X) (A ⊗ Y)).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫ nuB A b X Y := by
  calc A ◁ nuB A b X Y ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
        (𝟙 (A ⊗ ((A ⊗ X) ⊗ (A ⊗ Y))) ⊗≫
          (A ◁ ra A b X ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ▷ Y ⊗≫ 𝟙 (A ⊗ (X ⊗ Y))) := by
          unfold nuB
          monoidal
    _ = (𝟙 (A ⊗ ((A ⊗ X) ⊗ (A ⊗ Y))) ⊗≫
          ((α_ A (A ⊗ X) A).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ A ≫ ra A b X) ▷ Y ⊗≫
            𝟙 (A ⊗ (X ⊗ Y))) := by rw [bimod]
    _ = _ := by
          unfold nuB
          monoidal

/-- Right unit law of `ν`. -/
theorem nuB_rightUnit (hone : ∀ U : D, U ◁ η[A] ≫ b U = (ρ_ U).hom ≫ (λ_ U).inv ≫ η[A] ▷ U)
    (X : D) :
    (A ⊗ X) ◁ ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ≫ nuB A b X (𝟙_ D) ≫ A ◁ (ρ_ X).hom =
      (ρ_ (A ⊗ X)).hom := by
  calc (A ⊗ X) ◁ ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ≫ nuB A b X (𝟙_ D) ≫ A ◁ (ρ_ X).hom =
        (𝟙 ((A ⊗ X) ⊗ 𝟙_ D) ⊗≫ A ◁ (X ◁ η[A] ≫ b X) ⊗≫ μ[A] ▷ X) := by
          unfold nuB ra
          monoidal
    _ = (𝟙 ((A ⊗ X) ⊗ 𝟙_ D) ⊗≫ A ◁ ((ρ_ X).hom ≫ (λ_ X).inv ≫ η[A] ▷ X) ⊗≫ μ[A] ▷ X) := by
          rw [hone]
    _ = (𝟙 ((A ⊗ X) ⊗ 𝟙_ D) ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ X) := by monoidal
    _ = (ρ_ (A ⊗ X)).hom := by
          rw [MonObj.mul_one]
          monoidal

/-- Left unit law of `ν`. -/
theorem nuB_leftUnit (hb1 : b (𝟙_ D) = (λ_ A).hom ≫ (ρ_ A).inv) (X : D) :
    ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ▷ (A ⊗ X) ≫ nuB A b (𝟙_ D) X ≫ A ◁ (λ_ X).hom =
      (λ_ (A ⊗ X)).hom := by
  calc ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ▷ (A ⊗ X) ≫ nuB A b (𝟙_ D) X ≫ A ◁ (λ_ X).hom =
        (𝟙 (𝟙_ D ⊗ (A ⊗ X)) ⊗≫ (η[A] ▷ (𝟙_ D ⊗ A) ≫ A ◁ b (𝟙_ D) ⊗≫ μ[A] ▷ 𝟙_ D) ▷ X ⊗≫
          𝟙 (A ⊗ X)) := by
          unfold nuB ra
          monoidal
    _ = (𝟙 (𝟙_ D ⊗ (A ⊗ X)) ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ X) := by
          rw [hb1]
          monoidal
    _ = (λ_ (A ⊗ X)).hom := by
          rw [MonObj.one_mul]
          monoidal

variable (hmul : ∀ U : D, U ◁ μ[A] ≫ b U = (α_ U A A).inv ≫ b U ▷ A ≫ (α_ A U A).hom ≫
  A ◁ b U ≫ (α_ A A U).inv ≫ μ[A] ▷ U)
include hmul

/-- `ν` is natural in maps `h : Y ⟶ A ⊗ Y'` of free modules on the right. -/
theorem nuB_natural_right (X Y Y' : D) (h : Y ⟶ A ⊗ Y') :
    (A ⊗ X) ◁ (A ◁ h ≫ (α_ A A Y').inv ≫ μ[A] ▷ Y') ≫ nuB A b X Y' =
      nuB A b X Y ≫ A ◁ (X ◁ h ≫ (α_ X A Y').inv ≫ b X ▷ Y' ≫ (α_ A X Y').hom) ≫
        (α_ A A (X ⊗ Y')).inv ≫ μ[A] ▷ (X ⊗ Y') := by
  calc (A ⊗ X) ◁ (A ◁ h ≫ (α_ A A Y').inv ≫ μ[A] ▷ Y') ≫ nuB A b X Y' =
        (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ ((A ⊗ X) ⊗ A) ◁ h ⊗≫ A ◁ ((X ◁ μ[A] ≫ b X) ▷ Y') ⊗≫
          μ[A] ▷ (X ⊗ Y')) := by
          unfold nuB ra
          monoidal
    _ = (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ ((A ⊗ X) ⊗ A) ◁ h ⊗≫ A ◁ (b X ▷ (A ⊗ Y')) ⊗≫
          (A ⊗ A) ◁ (b X ▷ Y') ⊗≫ (A ◁ μ[A] ≫ μ[A]) ▷ (X ⊗ Y')) := by
          rw [hmul]
          monoidal
    _ = (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ ((A ⊗ X) ⊗ A) ◁ h ⊗≫ A ◁ (b X ▷ (A ⊗ Y')) ⊗≫
          ((A ⊗ A) ◁ (b X ▷ Y') ≫ μ[A] ▷ ((A ⊗ X) ⊗ Y')) ⊗≫ μ[A] ▷ (X ⊗ Y')) := by
          rw [MonObj.mul_assoc_flip]
          monoidal
    _ = (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ ((A ⊗ X) ⊗ A) ◁ h ⊗≫ A ◁ (b X ▷ (A ⊗ Y')) ⊗≫
          (μ[A] ▷ ((X ⊗ A) ⊗ Y') ≫ A ◁ (b X ▷ Y')) ⊗≫ μ[A] ▷ (X ⊗ Y')) := by
          rw [whisker_exchange]
    _ = (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ (((A ⊗ X) ⊗ A) ◁ h ≫ ra A b X ▷ (A ⊗ Y')) ⊗≫
          A ◁ (b X ▷ Y') ⊗≫ μ[A] ▷ (X ⊗ Y')) := by
          unfold ra
          monoidal
    _ = (𝟙 ((A ⊗ X) ⊗ (A ⊗ Y)) ⊗≫ (ra A b X ▷ Y ≫ (A ⊗ X) ◁ h) ⊗≫
          A ◁ (b X ▷ Y') ⊗≫ μ[A] ▷ (X ⊗ Y')) := by
          rw [whisker_exchange]
    _ = _ := by
          unfold nuB
          monoidal

/-- `ν` is associative against the associator of `D`. -/
theorem nuB_assoc
    (htens : ∀ X₁ X₂ : D, b (X₁ ⊗ X₂) = (α_ X₁ X₂ A).hom ≫ X₁ ◁ b X₂ ≫ (α_ X₁ A X₂).inv ≫
      b X₁ ▷ X₂ ≫ (α_ A X₁ X₂).hom)
    (X₁ X₂ X₃ : D) :
    nuB A b X₁ X₂ ▷ (A ⊗ X₃) ≫ nuB A b (X₁ ⊗ X₂) X₃ ≫ A ◁ (α_ X₁ X₂ X₃).hom =
      (α_ (A ⊗ X₁) (A ⊗ X₂) (A ⊗ X₃)).hom ≫ (A ⊗ X₁) ◁ nuB A b X₂ X₃ ≫
        nuB A b X₁ (X₂ ⊗ X₃) := by
  calc nuB A b X₁ X₂ ▷ (A ⊗ X₃) ≫ nuB A b (X₁ ⊗ X₂) X₃ ≫ A ◁ (α_ X₁ X₂ X₃).hom =
        (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫ A ◁ (b X₁ ▷ (X₂ ⊗ (A ⊗ X₃))) ⊗≫
          ((μ[A] ▷ ((X₁ ⊗ X₂) ⊗ A) ≫ A ◁ b (X₁ ⊗ X₂)) ▷ X₃) ⊗≫
            μ[A] ▷ ((X₁ ⊗ X₂) ⊗ X₃) ⊗≫ 𝟙 (A ⊗ (X₁ ⊗ (X₂ ⊗ X₃)))) := by
          unfold nuB ra
          monoidal
    _ = (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫ A ◁ (b X₁ ▷ (X₂ ⊗ (A ⊗ X₃))) ⊗≫
          (((A ⊗ A) ◁ b (X₁ ⊗ X₂) ≫ μ[A] ▷ (A ⊗ (X₁ ⊗ X₂))) ▷ X₃) ⊗≫
            μ[A] ▷ ((X₁ ⊗ X₂) ⊗ X₃) ⊗≫ 𝟙 (A ⊗ (X₁ ⊗ (X₂ ⊗ X₃)))) := by
          rw [← whisker_exchange]
    _ = (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫
          A ◁ ((b X₁ ▷ (X₂ ⊗ A) ≫ (A ⊗ X₁) ◁ b X₂) ▷ X₃) ⊗≫
            (A ⊗ A) ◁ (b X₁ ▷ (X₂ ⊗ X₃)) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ (X₁ ⊗ (X₂ ⊗ X₃))) := by
          rw [htens]
          monoidal
    _ = (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫
          A ◁ (((X₁ ⊗ A) ◁ b X₂ ≫ b X₁ ▷ (A ⊗ X₂)) ▷ X₃) ⊗≫
            (A ⊗ A) ◁ (b X₁ ▷ (X₂ ⊗ X₃)) ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ (X₁ ⊗ (X₂ ⊗ X₃))) := by
          rw [← whisker_exchange]
    _ = (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫ (A ⊗ X₁) ◁ (A ◁ (b X₂ ▷ X₃)) ⊗≫
          A ◁ (b X₁ ▷ (A ⊗ (X₂ ⊗ X₃))) ⊗≫ (A ⊗ A) ◁ (b X₁ ▷ (X₂ ⊗ X₃)) ⊗≫
            (A ◁ μ[A] ≫ μ[A]) ▷ (X₁ ⊗ (X₂ ⊗ X₃))) := by
          rw [MonObj.mul_assoc_flip]
          monoidal
    _ = (𝟙 (((A ⊗ X₁) ⊗ (A ⊗ X₂)) ⊗ (A ⊗ X₃)) ⊗≫ (A ⊗ X₁) ◁ (A ◁ (b X₂ ▷ X₃)) ⊗≫
          A ◁ ((X₁ ◁ μ[A] ≫ b X₁) ▷ (X₂ ⊗ X₃)) ⊗≫ μ[A] ▷ (X₁ ⊗ (X₂ ⊗ X₃))) := by
          rw [hmul]
          monoidal
    _ = _ := by
          unfold nuB ra
          monoidal

omit hmul

/-- `ν` in the shape of `CentralCommAlgebra.nu` (right action through the half-braiding of
`A ⊗ X`). -/
def nuB' (X Y : D) : (A ⊗ X) ⊗ (A ⊗ Y) ⟶ A ⊗ (X ⊗ Y) :=
  ((α_ (A ⊗ X) A Y).inv ≫ (b (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X) ▷ Y) ≫ (α_ A X Y).hom

/-- `toMod` of a map `f : X ⟶ A ⊗ Y` of free modules. -/
def toModB {X Y : D} (f : X ⟶ A ⊗ Y) : A ⊗ X ⟶ A ⊗ Y :=
  A ◁ f ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y

/-- `toMod` of a pure map is `A ◁ f`. -/
theorem toModB_pure {X Y : D} (f : X ⟶ Y) :
    toModB A (f ≫ (λ_ Y).inv ≫ η[A] ▷ Y) = A ◁ f := by
  unfold toModB
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight, MonObj.mul_one]
  monoidal

variable {A b}
variable (htens : ∀ X₁ X₂ : D, b (X₁ ⊗ X₂) = (α_ X₁ X₂ A).hom ≫ X₁ ◁ b X₂ ≫
    (α_ X₁ A X₂).inv ≫ b X₁ ▷ X₂ ≫ (α_ A X₁ X₂).hom)
  (hcomm : b A ≫ μ[A] = μ[A])
include htens hcomm

/-- The two shapes of `ν` agree (the braiding of `A ⊗ X` and commutativity of `A`). -/
theorem nuB'_eq (X Y : D) : nuB' A b X Y = nuB A b X Y := by
  have h : b (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = ra A b X := by
    rw [htens]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight, hcomm]
    rfl
  rw [nuB', h, Category.assoc]
  rfl

/-- `A`-linearity, in the shape of `FreeFacts.smul_nu`. -/
theorem smul_nuB' (X Y : D) :
    A ◁ nuB' A b X Y ≫ (α_ A A (X ⊗ Y)).inv ≫ μ[A] ▷ (X ⊗ Y) =
      (α_ A (A ⊗ X) (A ⊗ Y)).inv ≫ ((α_ A A X).inv ≫ μ[A] ▷ X) ▷ (A ⊗ Y) ≫ nuB' A b X Y := by
  rw [nuB'_eq htens hcomm]
  exact smul_nuB A b X Y

/-- Right unit law, in the shape of `FreeFacts.nu_rightUnit`. -/
theorem nuB'_rightUnit (hone : ∀ U : D, U ◁ η[A] ≫ b U = (ρ_ U).hom ≫ (λ_ U).inv ≫ η[A] ▷ U)
    (X : D) :
    (A ⊗ X) ◁ ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ≫ nuB' A b X (𝟙_ D) ≫
      toModB A ((ρ_ X).hom ≫ (λ_ X).inv ≫ η[A] ▷ X) = (ρ_ (A ⊗ X)).hom := by
  rw [nuB'_eq htens hcomm, toModB_pure]
  exact nuB_rightUnit A b hone X

/-- Left unit law, in the shape of `FreeFacts.nu_leftUnit`. -/
theorem nuB'_leftUnit (hb1 : b (𝟙_ D) = (λ_ A).hom ≫ (ρ_ A).inv) (X : D) :
    ((λ_ (𝟙_ D)).inv ≫ η[A] ▷ 𝟙_ D) ▷ (A ⊗ X) ≫ nuB' A b (𝟙_ D) X ≫
      toModB A ((λ_ X).hom ≫ (λ_ X).inv ≫ η[A] ▷ X) = (λ_ (A ⊗ X)).hom := by
  rw [nuB'_eq htens hcomm, toModB_pure]
  exact nuB_leftUnit A b hb1 X

variable (hmul : ∀ U : D, U ◁ μ[A] ≫ b U = (α_ U A A).inv ≫ b U ▷ A ≫ (α_ A U A).hom ≫
  A ◁ b U ≫ (α_ A A U).inv ≫ μ[A] ▷ U)
include hmul

/-- Right naturality, in the shape of `FreeFacts.nu_natural_right`. -/
theorem nuB'_natural_right (X Y Y' : D) (h : Y ⟶ A ⊗ Y') :
    (A ⊗ X) ◁ toModB A h ≫ nuB' A b X Y' =
      nuB' A b X Y ≫ toModB A (X ◁ h ≫ (α_ X A Y').inv ≫ b X ▷ Y' ≫ (α_ A X Y').hom) := by
  rw [nuB'_eq htens hcomm, nuB'_eq htens hcomm]
  exact nuB_natural_right A b hmul X Y Y' h

/-- Associativity, in the shape of `FreeFacts.nu_assoc`. -/
theorem nuB'_assoc (X₁ X₂ X₃ : D) :
    nuB' A b X₁ X₂ ▷ (A ⊗ X₃) ≫ nuB' A b (X₁ ⊗ X₂) X₃ ≫
      toModB A ((α_ X₁ X₂ X₃).hom ≫ (λ_ _).inv ≫ η[A] ▷ _) =
      (α_ (A ⊗ X₁) (A ⊗ X₂) (A ⊗ X₃)).hom ≫ (A ⊗ X₁) ◁ nuB' A b X₂ X₃ ≫
        nuB' A b X₁ (X₂ ⊗ X₃) := by
  rw [nuB'_eq htens hcomm, nuB'_eq htens hcomm, nuB'_eq htens hcomm, nuB'_eq htens hcomm,
    toModB_pure]
  exact nuB_assoc A b hmul htens X₁ X₂ X₃

end CategoryTheory.FreeFactsBare
