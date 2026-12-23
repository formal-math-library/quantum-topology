/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarNames
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CollarSums

/-!
# The tetrahedra of a collar slot by slot

The product of the weights of the tetrahedra of the collar of a segment is the product over the
slots and sheets of the weights at the bottom and at the top.  A weight vanishes when one of its
states is not among those of its labels.

## Main results

* `FieldTheoryResults.CouponWeights.prod_cellWeight_collar`: the product.
* `FieldTheoryResults.CouponWeights.gp_eq_zero_of_notMem`, `gn_eq_zero_of_notMem`: the vanishing.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.PinchCollar
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT

universe u u₁ v₁

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S : J → C) {I₀ : Type*} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- A positive weight vanishes unless each state is one of its three labels. -/
theorem gp_eq_zero_of_notMem {st : J → J → J → Finset I₀}
    (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0) {a b c d e f : J}
    {i₀ i₁ i₂ i₃ : I₀}
    (h : i₀ ∉ st d e c ∨ i₁ ∉ st d f b ∨ i₂ ∉ st e f a ∨ i₃ ∉ st c b a) :
    (categoryLabelModel tr S B B' hB).gp a b c d e f i₀ i₁ i₂ i₃ = 0 := by
  show posWeight tr (S a) (S b) (S c) (S d) (S e) (S f) (B d f b i₁) (B c b a i₃) (B' d e c i₀)
    (B' e f a i₂) = 0
  rcases h with h | h | h | h <;> obtain ⟨h₁, h₂⟩ := hvan _ _ _ _ h <;> simp [posWeight, h₁, h₂]

/-- A negative weight vanishes unless each state is one of its three labels. -/
theorem gn_eq_zero_of_notMem {st : J → J → J → Finset I₀}
    (hvan : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0) {a b c d e f : J}
    {i₀ i₁ i₂ i₃ : I₀}
    (h : i₀ ∉ st d e c ∨ i₁ ∉ st d f b ∨ i₂ ∉ st e f a ∨ i₃ ∉ st c b a) :
    (categoryLabelModel tr S B B' hB).gn a b c d e f i₀ i₁ i₂ i₃ = 0 := by
  show negWeight tr (S a) (S b) (S c) (S d) (S e) (S f) (B d e c i₀) (B e f a i₂) (B' d f b i₁)
    (B' c b a i₃) = 0
  rcases h with h | h | h | h <;> obtain ⟨h₁, h₂⟩ := hvan _ _ _ _ h <;> simp [negWeight, h₁, h₂]

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (s : Segment n)
  (χ : (s.doublePattern w).Space → J) (σ : (s.doublePattern w).Space → I₀)

/-- **The tetrahedra of the collar, slot by slot and sheet by sheet.** -/
theorem prod_cellWeight_collar (l : s.EdgeName → J) (r : s.FaceName → I₀)
    (κ : (s.doublePattern w).Space → J) (τ : (s.doublePattern w).Space → I₀)
    (hl : ∀ x, κ (s.edgePoint w x) = l x)
    (hκ : ∀ d p, κ (s.innerSide w d p) = χ (s.innerSide w d p))
    (hr : ∀ x, τ (s.facePoint w x) = r x)
    (hτ : ∀ d, τ (s.innerMiddle w d) = σ (s.innerMiddle w d)) :
    ∏ t, cellWeight ((s.doublePattern w).collarSystem id) (categoryLabelModel tr S B B' hB).gp
        (categoryLabelModel tr S B B' hB).gn t κ τ =
      ∏ e : Bool, ∏ j : Fin s.size,
        bottomWeight S B B' hB e (l (.inl false)) ((s.bottomLayer w χ σ l r).sides e j.castSucc)
            (leftSide (s.innerFirst w χ) (s.innerCells w χ σ e) j.castSucc)
            (χ (s.innerSide w ((j, .inl false), e) 0))
            ((s.bottomLayer w χ σ l r).beside e j.castSucc)
            (s.innerCells w χ σ e j) ((s.bottomLayer w χ σ l r).cells e j)
            ((s.bottomLayer w χ σ l r).beside e j.succ) ((s.bottomLayer w χ σ l r).corner e j) *
          topWeight S B B' hB e (l (.inl true)) ((s.topLayer l r).sides e j.castSucc)
            ((s.bottomLayer w χ σ l r).sides e j.castSucc)
            (χ (s.innerSide w ((j, .inl true), e) 2)) ((s.topLayer l r).beside e j.castSucc)
            ((s.bottomLayer w χ σ l r).cells e j) ((s.topLayer l r).cells e j)
            ((s.topLayer l r).beside e j.succ) ((s.topLayer l r).corner e j) := by
  classical
  have hcorner : ∀ x, s.cornerEquiv w x = Sum.elim
      (fun x => s.cornerNumber w (s.halfCorner w x.1 x.2))
      (fun x => s.cornerNumber w (s.slitCorner w x.1 x.2.1 x.2.2)) x := fun _ => rfl
  rw [← (s.cornerEquiv w).prod_comp, Fintype.prod_sum_type]
  simp only [hcorner, Sum.elim_inl, Sum.elim_inr,
    Fintype.prod_prod_type, Fintype.prod_bool, Segment.cellWeight_halfCorner,
    Segment.cellWeight_slitCorner, hl, hκ, hr, hτ, cond_true, cond_false,
    Bool.bne_false, Bool.bne_true, Bool.not_true, Bool.not_false, Segment.gapSideOf_eq_gapAt]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have u₂ : ∀ e,
      s.innerSide w ((j, .inl false), e) 2 = s.innerSide w (s.halfCell (j, false, e)) 2 :=
    fun e => s.innerSide_glue w rfl
  have u₁ : ∀ e, s.innerSide w ((j, .inl false), e) 1 = s.innerSide w (s.halfCell (j, true, e)) 2 :=
    fun e => s.innerSide_glue w rfl
  have v₁ : ∀ e, s.innerSide w ((j, .inl true), e) 1 = s.innerSide w (s.halfCell (j, false, e)) 0 :=
    fun e => s.innerSide_glue w rfl
  have v₀ : ∀ e, s.innerSide w ((j, .inl true), e) 0 = s.innerSide w (s.halfCell (j, true, e)) 0 :=
    fun e => s.innerSide_glue w rfl
  simp only [bottomWeight, topWeight, cond_true, cond_false, Segment.sides_bottomLayer,
    Segment.sides_topLayer, Segment.leftSide_innerCells, Segment.innerGap_castSucc, u₁, u₂, v₀, v₁]
  simp only [Segment.bottomLayer, Segment.topLayer, Segment.middleCells, Segment.outerCells,
    Segment.innerCells, Segment.slotCell, Segment.halfCell, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end FieldTheoryResults.CouponWeights

end
