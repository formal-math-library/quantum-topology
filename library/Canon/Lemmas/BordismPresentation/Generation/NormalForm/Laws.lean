/-
The laws of a commutative Frobenius object on the first strands of a tensor power.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.Strands
import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# The laws of a commutative Frobenius object on the first strands

The unit, counit, associativity, commutativity and Frobenius laws of a commutative and
cocommutative Frobenius object, for the structure maps on the first strands, and the rules that
move these maps past the first strand.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace BordismPresentation.NormalForm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A : C)

open BraidRep (tensorPow)

attribute [-simp] BraidRep.tensorPow_succ BraidRep.tensorPow_zero

section Slide

variable [MonObj A]

/-- The unit passes the first strand. -/
theorem unitFront_slide (n : ℕ) :
    unitFront A (n + 1) = up A (unitFront A n) ≫ swapFront A n := by
  change (λ_ (A ⊗ tensorPow A n)).inv ≫ η[A] ▷ (A ⊗ tensorPow A n) =
    A ◁ ((λ_ (tensorPow A n)).inv ≫ η[A] ▷ tensorPow A n) ≫ (α_ A A (tensorPow A n)).inv ≫
        (β_ A A).hom ▷ tensorPow A n ≫
      (α_ A A (tensorPow A n)).hom
  have h : A ◁ η[A] ≫ (β_ A A).hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ η[A] ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  calc _ = A ◁ (λ_ (tensorPow A n)).inv ≫ (α_ A (𝟙_ C) (tensorPow A n)).inv ≫
        ((ρ_ A).hom ≫ (λ_ A).inv ≫ η[A] ▷ A) ▷ tensorPow A n ≫
            (α_ A A (tensorPow A n)).hom := by monoidal
    _ = A ◁ (λ_ (tensorPow A n)).inv ≫ (α_ A (𝟙_ C) (tensorPow A n)).inv ≫
        (A ◁ η[A] ≫ (β_ A A).hom) ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom := by rw [h]
    _ = _ := by monoidal

/-- The multiplication passes the first strand. -/
theorem mulFront_slide (n : ℕ) :
    swapFront A (n + 1) ≫ up A (swapFront A n) ≫ mulFront A (n + 1) =
      up A (mulFront A n) ≫ swapFront A n := by
  change ((α_ A A (A ⊗ tensorPow A n)).inv ≫ (β_ A A).hom ▷ (A ⊗ tensorPow A n) ≫
      (α_ A A (A ⊗ tensorPow A n)).hom) ≫
      A ◁ ((α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫
          (α_ A A (tensorPow A n)).hom) ≫
        (α_ A A (A ⊗ tensorPow A n)).inv ≫ μ[A] ▷ (A ⊗ tensorPow A n) =
    A ◁ ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) ≫
      (α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom
  have h : A ◁ μ[A] ≫ (β_ A A).hom = (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
      A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
    simp only [Category.assoc]
  calc _ = A ◁ (α_ A A (tensorPow A n)).inv ≫ (α_ A (A ⊗ A) (tensorPow A n)).inv ≫
        ((α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ (α_ A A A).hom ≫
          A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ tensorPow A n ≫
              (α_ A A (tensorPow A n)).hom := by
        monoidal
    _ = A ◁ (α_ A A (tensorPow A n)).inv ≫ (α_ A (A ⊗ A) (tensorPow A n)).inv ≫
        (A ◁ μ[A] ≫ (β_ A A).hom) ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom := by rw [h]
    _ = _ := by monoidal

end Slide

section Coslide

variable [ComonObj A]

/-- The counit passes the first strand. -/
theorem counitFront_slide (n : ℕ) :
    up A (counitFront A n) = swapFront A n ≫ counitFront A (n + 1) := by
  change A ◁ (ε[A] ▷ tensorPow A n ≫ (λ_ (tensorPow A n)).hom) =
    ((α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫
      ε[A] ▷ (A ⊗ tensorPow A n) ≫ (λ_ (A ⊗ tensorPow A n)).hom
  have h : A ◁ ε[A] ≫ (ρ_ A).hom = (β_ A A).hom ≫ ε[A] ▷ A ≫ (λ_ A).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor]
  calc _ = (α_ A A (tensorPow A n)).inv ≫ (A ◁ ε[A] ≫ (ρ_ A).hom) ▷ tensorPow A n := by monoidal
    _ = (α_ A A (tensorPow A n)).inv ≫ ((β_ A A).hom ≫ ε[A] ▷ A ≫
        (λ_ A).hom) ▷ tensorPow A n := by rw [h]
    _ = _ := by monoidal

/-- The comultiplication passes the first strand. -/
theorem comulFront_slide (n : ℕ) :
    swapFront A n ≫ comulFront A (n + 1) =
      up A (comulFront A n) ≫ swapFront A (n + 1) ≫ up A (swapFront A n) := by
  change ((α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫
      (α_ A A (tensorPow A n)).hom) ≫
      Δ[A] ▷ (A ⊗ tensorPow A n) ≫ (α_ A A (A ⊗ tensorPow A n)).hom =
    A ◁ (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫
      ((α_ A A (A ⊗ tensorPow A n)).inv ≫ (β_ A A).hom ▷ (A ⊗ tensorPow A n) ≫
          (α_ A A (A ⊗ tensorPow A n)).hom) ≫
        A ◁ ((α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫
            (α_ A A (tensorPow A n)).hom)
  have h : (β_ A A).hom ≫ Δ[A] ▷ A = A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
      (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv := by
    rw [← BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  calc _ = (α_ A A (tensorPow A n)).inv ≫ ((β_ A A).hom ≫ Δ[A] ▷ A) ▷ tensorPow A n ≫
        (α_ (A ⊗ A) A (tensorPow A n)).hom ≫ (α_ A A (A ⊗ tensorPow A n)).hom := by monoidal
    _ = (α_ A A (tensorPow A n)).inv ≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫
        (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv) ▷ tensorPow A n ≫
          (α_ (A ⊗ A) A (tensorPow A n)).hom ≫ (α_ A A (A ⊗ tensorPow A n)).hom := by rw [h]
    _ = _ := by monoidal

end Coslide

variable [FrobeniusObj A]

omit [SymmetricCategory C] in
/-- The new first strand of a unit is absorbed by the multiplication. -/
@[reassoc]
theorem unitFront_mulFront (n : ℕ) : unitFront A (n + 1) ≫ mulFront A n = 𝟙 _ := by
  change ((λ_ (A ⊗ tensorPow A n)).inv ≫ η[A] ▷ (A ⊗ tensorPow A n)) ≫
      (α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n =
    𝟙 (A ⊗ tensorPow A n)
  calc _ = (λ_ A).inv ▷ tensorPow A n ≫ (η[A] ▷ A ≫ μ[A]) ▷ tensorPow A n := by monoidal
    _ = (λ_ A).inv ▷ tensorPow A n ≫ (λ_ A).hom ▷ tensorPow A n := by rw [MonObj.one_mul]
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- A unit on the second strand is absorbed by the multiplication. -/
@[reassoc]
theorem up_unitFront_mulFront (n : ℕ) : up A (unitFront A n) ≫ mulFront A n = 𝟙 _ := by
  change A ◁ ((λ_ (tensorPow A n)).inv ≫ η[A] ▷ tensorPow A n) ≫ (α_ A A (tensorPow A n)).inv ≫
      μ[A] ▷ tensorPow A n =
    𝟙 (A ⊗ tensorPow A n)
  calc _ = (ρ_ A).inv ▷ tensorPow A n ≫ (A ◁ η[A] ≫ μ[A]) ▷ tensorPow A n := by monoidal
    _ = (ρ_ A).inv ▷ tensorPow A n ≫ (ρ_ A).hom ▷ tensorPow A n := by rw [MonObj.mul_one]
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- A comultiplication followed by the counit on the first strand does nothing. -/
@[reassoc]
theorem comulFront_counitFront (n : ℕ) : comulFront A n ≫ counitFront A (n + 1) = 𝟙 _ := by
  change (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫ ε[A] ▷ (A ⊗ tensorPow A n) ≫
      (λ_ (A ⊗ tensorPow A n)).hom =
    𝟙 (A ⊗ tensorPow A n)
  calc _ = (Δ[A] ≫ ε[A] ▷ A) ▷ tensorPow A n ≫ (λ_ A).hom ▷ tensorPow A n := by monoidal
    _ = (λ_ A).inv ▷ tensorPow A n ≫ (λ_ A).hom ▷ tensorPow A n := by rw [ComonObj.counit_comul]
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- The multiplication of two neighbours after the comultiplication of the second is the
comultiplication after the multiplication. -/
@[reassoc]
theorem up_comulFront_mulFront (n : ℕ) :
    up A (comulFront A n) ≫ mulFront A (n + 1) = mulFront A n ≫ comulFront A n := by
  change A ◁ (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫
      (α_ A A (A ⊗ tensorPow A n)).inv ≫
      μ[A] ▷ (A ⊗ tensorPow A n) =
    ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) ≫ Δ[A] ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom
  calc _ = (α_ A A (tensorPow A n)).inv ≫ (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom := by monoidal
    _ = (α_ A A (tensorPow A n)).inv ≫ (μ[A] ≫ Δ[A]) ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom := by
        rw [FrobeniusObj.mul_comul']
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- The multiplication of the second and third strands after the comultiplication of the first
is the comultiplication after the multiplication of the first two. -/
@[reassoc]
theorem comulFront_up_mulFront (n : ℕ) :
    comulFront A (n + 1) ≫ up A (mulFront A n) = mulFront A n ≫ comulFront A n := by
  change (Δ[A] ▷ (A ⊗ tensorPow A n) ≫ (α_ A A (A ⊗ tensorPow A n)).hom) ≫
      A ◁ ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) =
    ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) ≫ Δ[A] ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom
  calc _ = (α_ A A (tensorPow A n)).inv ≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom := by monoidal
    _ = (α_ A A (tensorPow A n)).inv ≫ (μ[A] ≫ Δ[A]) ▷ tensorPow A n ≫
        (α_ A A (tensorPow A n)).hom := by
        rw [FrobeniusObj.mul_comul]
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- The multiplication is associative on the first strands. -/
@[reassoc]
theorem mulFront_mulFront (n : ℕ) :
    mulFront A (n + 1) ≫ mulFront A n = up A (mulFront A n) ≫ mulFront A n := by
  change ((α_ A A (A ⊗ tensorPow A n)).inv ≫ μ[A] ▷ (A ⊗ tensorPow A n)) ≫
      (α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n =
    A ◁ ((α_ A A (tensorPow A n)).inv ≫ μ[A] ▷ tensorPow A n) ≫ (α_ A A (tensorPow A n)).inv ≫
        μ[A] ▷ tensorPow A n
  calc _ = (α_ A A (A ⊗ tensorPow A n)).inv ≫ (α_ (A ⊗ A) A (tensorPow A n)).inv ≫ (μ[A] ▷ A ≫
      μ[A]) ▷ tensorPow A n := by
        monoidal
    _ = (α_ A A (A ⊗ tensorPow A n)).inv ≫ (α_ (A ⊗ A) A (tensorPow A n)).inv ≫
        ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ▷ tensorPow A n := by rw [MonObj.mul_assoc]
    _ = _ := by monoidal

omit [SymmetricCategory C] in
/-- The comultiplication is coassociative on the first strands. -/
@[reassoc]
theorem comulFront_comulFront (n : ℕ) :
    comulFront A n ≫ up A (comulFront A n) = comulFront A n ≫ comulFront A (n + 1) := by
  change (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫ A ◁ (Δ[A] ▷ tensorPow A n ≫
      (α_ A A (tensorPow A n)).hom) =
    (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫ Δ[A] ▷ (A ⊗ tensorPow A n) ≫
        (α_ A A (A ⊗ tensorPow A n)).hom
  calc _ = (Δ[A] ≫ A ◁ Δ[A]) ▷ tensorPow A n ≫ (α_ A (A ⊗ A) (tensorPow A n)).hom ≫
        A ◁ (α_ A A (tensorPow A n)).hom := by monoidal
    _ = (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) ▷ tensorPow A n ≫ (α_ A (A ⊗ A) (tensorPow A n)).hom ≫
        A ◁ (α_ A A (tensorPow A n)).hom := by rw [ComonObj.comul_assoc]
    _ = _ := by monoidal

/-- The comultiplication is cocommutative on the first strands. -/
@[reassoc]
theorem comulFront_swapFront [IsCommComonObj A] (n : ℕ) :
    comulFront A n ≫ swapFront A n = comulFront A n := by
  change (Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom) ≫
      (α_ A A (tensorPow A n)).inv ≫ (β_ A A).hom ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom =
    Δ[A] ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom
  calc _ = (Δ[A] ≫ (β_ A A).hom) ▷ tensorPow A n ≫ (α_ A A (tensorPow A n)).hom := by monoidal
    _ = _ := by rw [IsCommComonObj.comul_comm]

omit [SymmetricCategory C] in
/-- A handle on the first factor passes the multiplication. -/
@[reassoc]
theorem handleFront_mulFront (n : ℕ) :
    handleFront A (n + 1) ≫ mulFront A n = mulFront A n ≫ handleFront A n := by
  simp only [handleFront, Category.assoc]
  rw [mulFront_mulFront, comulFront_up_mulFront_assoc]

omit [SymmetricCategory C] in
/-- A handle on the second factor passes the multiplication. -/
@[reassoc]
theorem up_handleFront_mulFront (n : ℕ) :
    up A (handleFront A n) ≫ mulFront A n = mulFront A n ≫ handleFront A n := by
  rw [handleFront, up_comp, Category.assoc, ← mulFront_mulFront, up_comulFront_mulFront_assoc]

omit [SymmetricCategory C] in
/-- A handle on the first factor passes the comultiplication. -/
@[reassoc]
theorem comulFront_handleFront (n : ℕ) :
    comulFront A n ≫ handleFront A (n + 1) = handleFront A n ≫ comulFront A n := by
  simp only [handleFront, Category.assoc]
  rw [← comulFront_comulFront_assoc, up_comulFront_mulFront]

/-- The unit on the second strand is a new first strand moved behind it. -/
theorem up_unitFront_eq (n : ℕ) :
    up A (unitFront A n) = unitFront A (n + 1) ≫ swapFront A n := by
  rw [unitFront_slide, Category.assoc, swapFront_swapFront, Category.comp_id]

/-- The comultiplication of the second strand, written on the first strand. -/
theorem up_comulFront_eq (n : ℕ) :
    up A (comulFront A n) = swapFront A n ≫ comulFront A (n + 1) ≫
      up A (swapFront A n) ≫ swapFront A (n + 1) := by
  rw [reassoc_of% comulFront_slide A n, ← up_comp_assoc, swapFront_swapFront, up_id,
    Category.id_comp, swapFront_swapFront, Category.comp_id]

/-- The multiplication of the second and third strands, written on the first strands. -/
theorem up_mulFront_eq (n : ℕ) :
    up A (mulFront A n) = swapFront A (n + 1) ≫ up A (swapFront A n) ≫
      mulFront A (n + 1) ≫ swapFront A n := by
  rw [reassoc_of% mulFront_slide A n, swapFront_swapFront, Category.comp_id]

/-- The handle on the second strand, written on the first strand. -/
theorem up_handleFront_eq (n : ℕ) :
    up A (handleFront A n) = swapFront A n ≫ handleFront A (n + 1) ≫ swapFront A n := by
  simp only [handleFront, Category.assoc]
  rw [reassoc_of% comulFront_slide A n, reassoc_of% mulFront_slide A n, swapFront_swapFront,
    Category.comp_id, up_comp]

/-- A new first strand and the choice of another strand. -/
@[reassoc]
theorem unitFront_toFront_succ {n : ℕ} (i : Fin (n + 1)) :
    unitFront A (n + 1) ≫ toFront A i.succ = toFront A i ≫ up A (unitFront A n) := by
  rw [toFront_succ, unitFront_natural_assoc, up_unitFront_eq]

/-- The comultiplication of the first strand and the choice of another strand. -/
@[reassoc]
theorem comulFront_toFront_succ_succ {n : ℕ} (i : Fin (n + 1)) :
    comulFront A (n + 1) ≫ toFront A i.succ.succ =
      toFront A i.succ ≫ up A (comulFront A n) := by
  rw [toFront_succ, toFront_succ, up_comp, up_comulFront_eq, Category.assoc, Category.assoc,
    comulFront_natural_assoc, swapFront_swapFront_assoc]

/-- A handle on the first strand and the choice of another strand. -/
@[reassoc]
theorem handleFront_toFront_succ {n : ℕ} (i : Fin (n + 1)) :
    handleFront A (n + 1) ≫ toFront A i.succ = toFront A i.succ ≫ up A (handleFront A n) := by
  rw [toFront_succ, up_handleFront_eq, Category.assoc, handleFront_natural_assoc,
    swapFront_swapFront_assoc]

/-- The multiplication of the ends of a comultiplication and of the third strand. -/
@[reassoc]
theorem comulFront_up_swapFront_mulFront [IsCommComonObj A] (n : ℕ) :
    comulFront A (n + 1) ≫ up A (swapFront A n) ≫ mulFront A (n + 1) =
      mulFront A n ≫ comulFront A n ≫ swapFront A n := by
  calc _ = comulFront A (n + 1) ≫ swapFront A (n + 1) ≫ up A (swapFront A n) ≫
        mulFront A (n + 1) := by rw [comulFront_swapFront_assoc]
    _ = _ := by rw [mulFront_slide, comulFront_up_mulFront_assoc]

end BordismPresentation.NormalForm
