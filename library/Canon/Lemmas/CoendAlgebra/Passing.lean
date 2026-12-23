import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Products of two algebras along a passing map

A map `τ : F ⊗ T ⟶ T ⊗ F` that passes the units and the products of two monoid structures, a
distributive law, makes `T ⊗ F` a monoid.

## Main results

* `CategoryTheory.MonoidalCategory.IsPassing`: the four compatibilities.
* `CategoryTheory.MonoidalCategory.IsPassing.one_mul`, `mul_one`, `mul_assoc`: the monoid laws
  of the product along `τ`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {T F : C}

/-- The map `τ` passes the units and the products of `T` and `F`. -/
structure IsPassing (ηT : 𝟙_ C ⟶ T) (μT : T ⊗ T ⟶ T) (ηF : 𝟙_ C ⟶ F) (μF : F ⊗ F ⟶ F)
    (τ : F ⊗ T ⟶ T ⊗ F) : Prop where
  /-- The unit of `F` passes. -/
  one_left : ηF ▷ T ≫ τ = (λ_ T).hom ≫ (ρ_ T).inv ≫ T ◁ ηF
  /-- The unit of `T` passes. -/
  one_right : F ◁ ηT ≫ τ = (ρ_ F).hom ≫ (λ_ F).inv ≫ ηT ▷ F
  /-- A product of `F` passes as its factors do. -/
  mul_left : μF ▷ T ≫ τ =
    (α_ F F T).hom ≫ F ◁ τ ≫ (α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom ≫ T ◁ μF
  /-- A product of `T` passes as its factors do. -/
  mul_right : F ◁ μT ≫ τ =
    (α_ F T T).inv ≫ τ ▷ T ≫ (α_ T F T).hom ≫ T ◁ τ ≫ (α_ T T F).inv ≫ μT ▷ F

/-- The product on `T ⊗ F` along `τ`. -/
def passingMul (μT : T ⊗ T ⟶ T) (μF : F ⊗ F ⟶ F) (τ : F ⊗ T ⟶ T ⊗ F) :
    (T ⊗ F) ⊗ (T ⊗ F) ⟶ T ⊗ F :=
  (α_ _ F _).hom ≫ (T ◁ ((α_ F T F).inv ≫ (τ ▷ F) ≫ (α_ _ F F).hom)) ≫
    (α_ _ _ _).inv ≫ (μT ⊗ₘ μF)

namespace IsPassing

variable {ηT : 𝟙_ C ⟶ T} {μT : T ⊗ T ⟶ T} {ηF : 𝟙_ C ⟶ F} {μF : F ⊗ F ⟶ F}
  {τ : F ⊗ T ⟶ T ⊗ F}

/-- The product along `τ` has `ηT ⊗ ηF` as left unit. -/
theorem one_mul (h : IsPassing ηT μT ηF μF τ) (hT : ηT ▷ T ≫ μT = (λ_ T).hom)
    (hF : ηF ▷ F ≫ μF = (λ_ F).hom) :
    ((λ_ (𝟙_ C)).inv ≫ (ηT ⊗ₘ ηF)) ▷ (T ⊗ F) ≫ passingMul μT μF τ = (λ_ (T ⊗ F)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ ηT ▷ (T ⊗ F) ⊗≫ T ◁ (ηF ▷ T ≫ τ) ▷ F ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
      simp only [passingMul, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ηT ▷ (T ⊗ F) ⊗≫ ((T ⊗ T) ◁ ηF ▷ F ≫ μT ▷ (F ⊗ F)) ⊗≫ T ◁ μF := by
      rw [h.one_left]; monoidal
    _ = 𝟙 _ ⊗≫ (ηT ▷ T ≫ μT) ▷ F ⊗≫ T ◁ (ηF ▷ F ≫ μF) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [hT, hF]; monoidal

/-- The product along `τ` has `ηT ⊗ ηF` as right unit. -/
theorem mul_one (h : IsPassing ηT μT ηF μF τ) (hT : T ◁ ηT ≫ μT = (ρ_ T).hom)
    (hF : F ◁ ηF ≫ μF = (ρ_ F).hom) :
    (T ⊗ F) ◁ ((λ_ (𝟙_ C)).inv ≫ (ηT ⊗ₘ ηF)) ≫ passingMul μT μF τ = (ρ_ (T ⊗ F)).hom := by
  calc
    _ = 𝟙 _ ⊗≫ T ◁ F ◁ ηT ⊗≫ T ◁ ((F ⊗ T) ◁ ηF ≫ τ ▷ F) ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
      simp only [passingMul, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (F ◁ ηT ≫ τ) ⊗≫ ((T ⊗ T) ◁ (F ◁ ηF) ≫ μT ▷ (F ⊗ F)) ≫ T ◁ μF := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ ηT ≫ μT) ▷ F ⊗≫ T ◁ (F ◁ ηF ≫ μF) := by
      rw [h.one_right, whisker_exchange]; monoidal
    _ = _ := by rw [hT, hF]; monoidal

/-- The product along `τ` is associative. -/
theorem mul_assoc (h : IsPassing ηT μT ηF μF τ)
    (hT : μT ▷ T ≫ μT = (α_ T T T).hom ≫ T ◁ μT ≫ μT)
    (hF : μF ▷ F ≫ μF = (α_ F F F).hom ≫ F ◁ μF ≫ μF) :
    passingMul μT μF τ ▷ (T ⊗ F) ≫ passingMul μT μF τ =
      (α_ (T ⊗ F) (T ⊗ F) (T ⊗ F)).hom ≫ (T ⊗ F) ◁ passingMul μT μF τ ≫ passingMul μT μF τ := by
  have hR : (α_ (T ⊗ F) (T ⊗ F) (T ⊗ F)).hom ≫ (T ⊗ F) ◁ passingMul μT μF τ ≫
      passingMul μT μF τ =
      𝟙 _ ⊗≫ (T ⊗ F ⊗ T) ◁ τ ▷ F ⊗≫ T ◁ τ ▷ (T ⊗ F ⊗ F) ⊗≫ T ◁ T ◁ τ ▷ (F ⊗ F) ⊗≫
        (T ◁ μT ≫ μT) ▷ (F ⊗ F ⊗ F) ⊗≫ T ◁ (F ◁ μF ≫ μF) := by
    calc
      _ = 𝟙 _ ⊗≫ (T ⊗ F ⊗ T) ◁ τ ▷ F ⊗≫ T ◁ F ◁ μT ▷ (F ⊗ F) ⊗≫
            T ◁ ((F ⊗ T) ◁ μF ≫ τ ▷ F) ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
        simp only [passingMul, tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ (T ⊗ F ⊗ T) ◁ τ ▷ F ⊗≫ T ◁ (F ◁ μT ≫ τ) ▷ (F ⊗ F) ⊗≫
            ((T ⊗ T) ◁ (F ◁ μF) ≫ μT ▷ (F ⊗ F)) ≫ T ◁ μF := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [h.mul_right, whisker_exchange]; monoidal
  rw [hR]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ (F ⊗ T ⊗ F) ⊗≫ μT ▷ (F ⊗ F ⊗ T ⊗ F) ⊗≫ T ◁ (μF ▷ T ≫ τ) ▷ F ⊗≫
          μT ▷ (F ⊗ F) ≫ T ◁ μF := by
      simp only [passingMul, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ (F ⊗ T ⊗ F) ⊗≫ μT ▷ (F ⊗ F ⊗ T ⊗ F) ⊗≫ T ◁ F ◁ τ ▷ F ⊗≫
          T ◁ τ ▷ (F ⊗ F) ⊗≫ ((T ⊗ T) ◁ μF ▷ F ≫ μT ▷ (F ⊗ F)) ≫ T ◁ μF := by
      rw [h.mul_left]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ (F ⊗ T ⊗ F) ⊗≫
          (μT ▷ ((F ⊗ F) ⊗ T ⊗ F) ≫ T ◁ ((α_ F F (T ⊗ F)).hom ≫ F ◁ ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom) ≫
            (α_ F T (F ⊗ F)).inv ≫ τ ▷ (F ⊗ F))) ⊗≫
          μT ▷ (F ⊗ F ⊗ F) ⊗≫ T ◁ (μF ▷ F ≫ μF) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ τ ▷ (F ⊗ T ⊗ F) ⊗≫
          (T ⊗ T) ◁ ((α_ F F (T ⊗ F)).hom ≫ F ◁ ((α_ F T F).inv ≫ τ ▷ F ≫ (α_ T F F).hom) ≫
            (α_ F T (F ⊗ F)).inv ≫ τ ▷ (F ⊗ F)) ⊗≫
          (μT ▷ T ≫ μT) ▷ (F ⊗ F ⊗ F) ⊗≫ T ◁ (μF ▷ F ≫ μF) := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (τ ▷ (F ⊗ T) ≫ (T ⊗ F) ◁ τ) ▷ F ⊗≫ T ◁ T ◁ τ ▷ (F ⊗ F) ⊗≫
          (T ◁ μT ≫ μT) ▷ (F ⊗ F ⊗ F) ⊗≫ T ◁ (F ◁ μF ≫ μF) := by
      rw [hT, hF]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

variable {F' G : C} {ηG : 𝟙_ C ⟶ G} {μG : G ⊗ G ⟶ G} {σ : G ⊗ T ⟶ T ⊗ G}
  {c : G ⊗ F ⟶ F ⊗ G}

/-- `G` passes the product of `T` and `F` when it passes both and the three passings satisfy the
hexagon. -/
theorem extend (h : IsPassing ηT μT ηG μG σ) (hc : IsPassing ηF μF ηG μG c)
    (hex : (α_ G F T).hom ≫ G ◁ τ ≫ (α_ G T F).inv ≫ σ ▷ F ≫ (α_ T G F).hom ≫ T ◁ c ≫
        (α_ T F G).inv =
      c ▷ T ≫ (α_ F G T).hom ≫ F ◁ σ ≫ (α_ F T G).inv ≫ τ ▷ G) :
    IsPassing ((λ_ (𝟙_ C)).inv ≫ (ηT ⊗ₘ ηF)) (passingMul μT μF τ) ηG μG
      ((α_ G T F).inv ≫ σ ▷ F ≫ (α_ T G F).hom ≫ T ◁ c ≫ (α_ T F G).inv) where
  one_left := by
    calc
      _ = 𝟙 _ ⊗≫ (ηG ▷ T ≫ σ) ▷ F ⊗≫ T ◁ c ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ T ◁ (ηG ▷ F ≫ c) ⊗≫ 𝟙 _ := by rw [h.one_left]; monoidal
      _ = _ := by rw [hc.one_left]; monoidal
  one_right := by
    calc
      _ = 𝟙 _ ⊗≫ G ◁ ηT ⊗≫ ((G ⊗ T) ◁ ηF ≫ σ ▷ F) ⊗≫ T ◁ c ⊗≫ 𝟙 _ := by
        simp only [tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ (G ◁ ηT ≫ σ) ⊗≫ T ◁ (G ◁ ηF ≫ c) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [h.one_right, hc.one_right]; simp only [tensorHom_def]; monoidal
  mul_left := by
    calc
      _ = 𝟙 _ ⊗≫ (μG ▷ T ≫ σ) ▷ F ⊗≫ T ◁ c ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ G ◁ σ ▷ F ⊗≫ σ ▷ (G ⊗ F) ⊗≫ T ◁ (μG ▷ F ≫ c) ⊗≫ 𝟙 _ := by
        rw [h.mul_left]; monoidal
      _ = 𝟙 _ ⊗≫ G ◁ σ ▷ F ⊗≫ (σ ▷ (G ⊗ F) ≫ (T ⊗ G) ◁ c) ⊗≫ T ◁ c ▷ G ⊗≫ T ◁ F ◁ μG ⊗≫
            𝟙 _ := by
        rw [hc.mul_left]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  mul_right := by
    calc
      _ = 𝟙 _ ⊗≫ G ◁ T ◁ τ ▷ F ⊗≫ G ◁ μT ▷ (F ⊗ F) ⊗≫ ((G ⊗ T) ◁ μF ≫ σ ▷ F) ⊗≫ T ◁ c ⊗≫
            𝟙 _ := by
        simp only [passingMul, tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ G ◁ T ◁ τ ▷ F ⊗≫ (G ◁ μT ≫ σ) ▷ (F ⊗ F) ⊗≫ T ◁ (G ◁ μF ≫ c) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ G ◁ T ◁ τ ▷ F ⊗≫ σ ▷ T ▷ (F ⊗ F) ⊗≫ T ◁ σ ▷ (F ⊗ F) ⊗≫
            (μT ▷ (G ⊗ F ⊗ F) ≫
              T ◁ ((α_ G F F).inv ≫ c ▷ F ≫ (α_ F G F).hom ≫ F ◁ c ≫ (α_ F F G).inv ≫ μF ▷ G)) ⊗≫ 𝟙 _ := by
        rw [h.mul_right, hc.mul_right]; monoidal
      _ = 𝟙 _ ⊗≫ ((G ⊗ T) ◁ τ ≫ σ ▷ (T ⊗ F)) ▷ F ⊗≫ T ◁ σ ▷ (F ⊗ F) ⊗≫
            (T ⊗ T) ◁ (c ▷ F) ⊗≫ (T ⊗ T ⊗ F) ◁ c ⊗≫
            ((T ⊗ T) ◁ μF ≫ μT ▷ F) ▷ G ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ σ ▷ (F ⊗ T) ▷ F ⊗≫
            T ◁ ((α_ G F T).hom ≫ G ◁ τ ≫ (α_ G T F).inv ≫ σ ▷ F ≫ (α_ T G F).hom ≫ T ◁ c ≫
              (α_ T F G).inv) ▷ F ⊗≫
            (T ⊗ T ⊗ F) ◁ c ⊗≫ (μT ▷ (F ⊗ F) ≫ T ◁ μF) ▷ G ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ σ ▷ (F ⊗ T) ▷ F ⊗≫ T ◁ c ▷ T ▷ F ⊗≫ T ◁ F ◁ σ ▷ F ⊗≫
            T ◁ ((τ ▷ (G ⊗ F)) ≫ (T ⊗ F) ◁ c) ⊗≫ (μT ▷ (F ⊗ F) ≫ T ◁ μF) ▷ G ⊗≫ 𝟙 _ := by
        rw [hex]; monoidal
      _ = _ := by
        rw [← whisker_exchange]
        simp only [passingMul, tensorHom_def]
        monoidal

end IsPassing

end CategoryTheory.MonoidalCategory
