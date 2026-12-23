/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rows.FreeColourings

/-!
# The flips of a letter over labels of finitely many degrees

Labels of finitely many degrees resolve a product of two of them only if its degree is one of
these.  The degrees at the edges of the tetrahedra of an open book are finitely many, so when all
of them are among the chosen ones the nine flips of a letter still carry the trees of its window
to those after it.

This carries `Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookLetter` over to completeness at
the products in a set of degrees.

## Main definitions

* `FieldTheoryResults.HQFTRows.CornerCompleteOn`: completeness at products in a set of degrees.

## Main results

* `FieldTheoryResults.HQFTRows.sum_letterSteps_false`, `sum_letterSteps_true`: the two letters on the free
  colourings of the stages.
-/

open Set Function CategoryTheory MonoidalCategory StateSum TensorNetwork
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex rename)
open TetraSystem
open DefectTQFT.SurgeryHQFT.OpenBook.Presentation (bookStep letterFlip_lt)
open FieldTheoryResults.BookStages

universe w' u u₁ v₁

noncomputable section

namespace FieldTheoryResults.HQFTRows

section Corners

variable {I I₀ : Type*} {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : I → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) [Fintype I₀]
  (B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b))

/-- **The labels resolve products of degrees in a set `H`**: with two sides of a triangle fixed,
the labels of the third resolve the product whenever its degree lies in `H`, in the five orders of
the corners in the trees of a window. -/
structure CornerCompleteOn {G : Type w'} [Group G] (col : G → Finset I) (H : G → Prop) : Prop where
  /-- The order `012`. -/
  c012 : ∀ g h a c, H (g * h) → a ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec012 S S' D B B' a j c i ≫ vec012 S S' D B B' a j c i = 𝟙 (S a ⊗ S c)
  /-- The order `021`. -/
  c021 : ∀ g h a b, H (g⁻¹ * h) → a ∈ col g → b ∈ col h →
    ∑ j ∈ col (g⁻¹ * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec021 S S' D B B' a b j i ≫ vec021 S S' D B B' a b j i = 𝟙 (S' a ⊗ S b)
  /-- The order `120`. -/
  c120 : ∀ g h a b, H (g⁻¹ * h) → a ∈ col g → b ∈ col h →
    ∑ j ∈ col (g⁻¹ * h), tr (S j) (𝟙 (S j)) • ∑ i,
      covec120 S S' D B B' a b j i ≫ vec120 S S' D B B' a b j i = 𝟙 (S' b ⊗ S a)
  /-- The order `102`. -/
  c102 : ∀ g h b c, H (g * h⁻¹) → b ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
      covec102 S S' D B B' j b c i ≫ vec102 S S' D B B' j b c i = 𝟙 (S b ⊗ S' c)
  /-- The order `201`. -/
  c201 : ∀ g h b c, H (g * h⁻¹) → b ∈ col g → c ∈ col h →
    ∑ j ∈ col (g * h⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
      covec201 S S' D B B' j b c i ≫ vec201 S S' D B B' j b c i = 𝟙 (S c ⊗ S' b)

section Trans

variable {G : Type w'} [Group G] {H : G → Prop} (T : Fin 4 → Fin 4 → G)
  (hT : ∀ a b c, T a c = T a b * T b c) (hH : ∀ a b, H (T a b))

include hT hH

/-- A product of two consecutive edges of a tetrahedron is an edge. -/
theorem mul_mem_of_trans (a b c : Fin 4) : H (T a b * T b c) :=
  hT a b c ▸ hH a c

/-- A left quotient of two edges from one corner is an edge. -/
theorem inv_mul_mem_of_trans (a b c : Fin 4) : H ((T a b)⁻¹ * T a c) := by
  rw [hT a b c, inv_mul_cancel_left]
  exact hH b c

/-- A right quotient of two edges to one corner is an edge. -/
theorem mul_inv_mem_of_trans (a b c : Fin 4) : H (T a c * (T b c)⁻¹) := by
  rw [hT a b c, mul_inv_cancel_right]
  exact hH a b

end Trans

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {G : Type w'} [Group G] {col : G → Finset I}
  {H : G → Prop} (hc : CornerCompleteOn (tr := tr) S S' D B B' col H) (T : Fin 4 → Fin 4 → G)
  (hT : ∀ a b c, T a c = T a b * T b c)

variable (hH : ∀ a b, H (T a b))

include hcyc hB hsep hc hT hH

/-- **A flip of a crossing**: the tree before it in those after it, by its weights. -/
theorem windowTree_eq_sum (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀) (q : Fin 9)
    (A : Finset I)
    (hA : ∀ a b, a < b → s(a, b) = s((lowFlip q).order 0, (lowFlip q).order 2) →
      A = col (T b a))
    (he : ∀ a b, a < b → s(a, b) ≠ s((lowFlip q).order 0, (lowFlip q).order 2) →
      windowEdges L ℓ q a b ∈ col (T b a)) :
    windowTree S S' D B B' L ℓ r q.castSucc = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      let r' := update (update r ((lowFlip q).pair false) i) ((lowFlip q).pair true) l
      (lowFlip q).edgeWeight (categoryLabelModel tr S B B' hB).gp
          (categoryLabelModel tr S B B' hB).gn
          ((lowFlip q).newLabels (windowEdges L ℓ q) j) ((lowFlip q).colours r r') •
        windowTree S S' D B B' L (update ℓ (windowDiag q) j) r' q.succ := by
  fin_cases q
  · refine (windowTree0_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 2 3 (by decide) (by decide),
        show T 3 2 = T 3 0 * (T 2 0)⁻¹ by rw [hT 3 2 0, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 0 3 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (4 : Fin 10) ≠ 6 by decide)]; rfl))
  · refine (windowTree1_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 1 (by decide) (by decide),
        show T 1 0 = (T 2 1)⁻¹ * T 2 0 by rw [hT 2 1 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 1 2 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · rfl
  · refine (windowTree2_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = T 2 0 * (T 1 0)⁻¹ by rw [hT 2 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 0 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 1 by decide)]; rfl))
  · refine (windowTree3_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = T 2 0 * (T 1 0)⁻¹ by rw [hT 2 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 0 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree4_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 2 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 2 3 (by decide) (by decide)) (he 0 2 (by decide) (by decide))
    · rfl
  · refine (windowTree5_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 3 (by decide) (by decide),
        show T 3 1 = T 3 0 * (T 1 0)⁻¹ by rw [hT 3 1 0, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 0 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (9 : Fin 10) ≠ 4 by decide)]; rfl))
  · refine (windowTree6_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree7_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 2 (by decide) (by decide), hT 2 1 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 1 2 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree8_eq_sum S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (3 : Fin 10) ≠ 0 by decide)]; rfl))

/-- **A flip of a crossing undone**: the tree after it in those before it, by its weights. -/
theorem windowTree_eq_sum_back (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀)
    (q : Fin 9) (A : Finset I)
    (hA : ∀ a b, a < b → s(a, b) = s((lowFlip q).back.order 0, (lowFlip q).back.order 2) →
      A = col (T b a))
    (he : ∀ a b, a < b → s(a, b) ≠ s((lowFlip q).back.order 0, (lowFlip q).back.order 2) →
      windowEdges L ℓ q a b ∈ col (T b a)) :
    windowTree S S' D B B' L ℓ r q.succ = ∑ j ∈ A, tr (S j) (𝟙 (S j)) • ∑ i, ∑ l,
      let r' := update (update r ((lowFlip q).pair false) i) ((lowFlip q).pair true) l
      (lowFlip q).back.edgeWeight (categoryLabelModel tr S B B' hB).gp
          (categoryLabelModel tr S B B' hB).gn
          ((lowFlip q).back.newLabels (windowEdges L ℓ q) j) ((lowFlip q).back.colours r r') •
        windowTree S S' D B B' L (update ℓ (windowDiag q) j) r' q.castSucc := by
  fin_cases q
  · refine (windowTree1_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 1 (by decide) (by decide),
        show T 1 0 = (T 3 1)⁻¹ * T 3 0 by rw [hT 3 1 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 0 3 (by decide) (by decide))
    · rfl
  · refine (windowTree2_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 2 3 (by decide) (by decide),
        show T 3 2 = T 3 1 * (T 2 1)⁻¹ by rw [hT 3 2 1, mul_inv_cancel_right]]
      exact hc.c102 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 1 2 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 3 by decide)]; rfl))
  · refine (windowTree3_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (5 : Fin 10) ≠ 1 by decide)]; rfl))
  · refine (windowTree4_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 3 (by decide) (by decide), hT 3 1 0]
      exact hc.c012 _ _ _ _ (mul_mem_of_trans T hT hH _ _ _)
        (he 1 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree5_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c120 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · rfl
  · refine (windowTree6_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 0 2 (by decide) (by decide),
        show T 2 0 = (T 3 2)⁻¹ * T 3 0 by rw [hT 3 2 0, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 2 3 (by decide) (by decide)) (he 0 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (9 : Fin 10) ≠ 4 by decide)]; rfl))
  · refine (windowTree7_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (4 : Fin 10) ≠ 6 by decide)]; rfl))
  · refine (windowTree8_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 3 (by decide) (by decide),
        show T 3 1 = T 3 0 * (T 1 0)⁻¹ by rw [hT 3 1 0, mul_inv_cancel_right]]
      exact hc.c201 _ _ _ _ (mul_inv_mem_of_trans T hT hH _ _ _)
        (he 0 3 (by decide) (by decide)) (he 0 1 (by decide) (by decide))
    · rfl
  · refine (windowTree9_eq_sum_back S S' D B B' hcyc hB hsep L ℓ r A ?_).trans ?_
    · rw [hA 1 2 (by decide) (by decide),
        show T 2 1 = (T 3 2)⁻¹ * T 3 1 by rw [hT 3 2 1, inv_mul_cancel_left]]
      exact hc.c021 _ _ _ _ (inv_mul_mem_of_trans T hT hH _ _ _)
        (he 2 3 (by decide) (by decide)) (he 1 3 (by decide) (by decide))
    · exact Finset.sum_congr rfl fun _ _ => congrArg _ (Finset.sum_comm.trans
        (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by
          rw [update_comm (show (3 : Fin 10) ≠ 0 by decide)]; rfl))

end Corners

section Free

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {G : Type w'} [Group G]
  {δ : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G}
  {E : Fin (bookFlips w).length → Fin 4 → Fin 4 → G} (hδ : IsFlipDegrees w δ E)
  {K : Type u} [Field K] {I I₀ : Type*} (col : G → Finset I) (st : I → I → I → Finset I₀)
  (lab : Fin 6 ⊕ (Fin n × Bool) → I)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear K C]
  [MonoidalPreadditive C] [MonoidalLinear K C] {tr : ∀ X : C, (X ⟶ X) →ₗ[K] K} {S S' : I → C}
  (D : ∀ j, TraceDual tr (S j) (S' j)) [Fintype I₀] {B : ∀ a b c : I, I₀ → (S b ⟶ S a ⊗ S c)}
  {B' : ∀ a b c : I, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : I, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  {H : G → Prop} (hc : CornerCompleteOn (tr := tr) S S' D B B' col H)
  (hH : ∀ k a b, H (E k a b))
  (hst : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)
  {Q : Type*} [AddCommMonoid Q] [Module K Q]

section Flips

variable (k : Fin (bookFlips w).length) (q : Fin 9) (π : Fin 10 → Fin (4 * (n + 1)))
  (hπ : Function.Injective π)
  (hp : ∀ b, (bookFlips w)[k.val].pair b = π ((lowFlip q).pair b))
  (L : WindowLabels I) (σ₀ : Fin (4 * (n + 1)) → (Fin 3 → I) × I₀)
  (T : (S L.pt ⟶ L.sides S S') →ₗ[K] Q) (Φ : (Fin (4 * (n + 1)) → (Fin 3 → I) × I₀) → Q)

include hδ hcyc hsep hc hH hst hπ hp

/-- **A flip of a crossing**. -/
theorem sum_freeStep_lowFlip (ho : (bookFlips w)[k.val].order = (lowFlip q).order)
    (hs : (bookFlips w)[k.val].positive = (lowFlip q).positive)
    (z : (Fin 9 → I) × (Fin 10 → I₀))
    (hz : extend π (windowColours L z.1 z.2 q.castSucc) σ₀ ∈ freeColourings w δ col st lab k)
    (hΦ : ∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z'.1 z'.2 q.succ) σ₀ ∈ freeColourings w δ col st lab (k + 1) →
        Φ (extend π (windowColours L z'.1 z'.2 q.succ) σ₀) =
          T (windowTree S S' D B B' L z'.1 z'.2 q.succ)) :
    ∑ σ' ∈ freeColourings w δ col st lab (k + 1),
        freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) k (extend π (windowColours L z.1 z.2 q.castSucc) σ₀) σ' •
          Φ σ' =
      T (windowTree S S' D B B' L z.1 z.2 q.castSucc) := by
  have hlow := windowSides_lower L z.1 q
  rw [sum_freeStep_window hδ k (lowFlip q) π hπ hp ho hs
    (fun e s _ h => (lowFlip q).edgeWeight_eq_zero_of_notMem hB hst e s h) _ σ₀ hz
    (windowEdges L z.1 q) hlow Φ (fun j i l => T (windowTree S S' D B B' L
      (update z.1 (windowDiag q) j)
      (update (update z.2 ((lowFlip q).pair false) i) ((lowFlip q).pair true) l) q.succ))
    fun j i l => by
      rw [← (windowColours_update L z.1 z.2 q j i l).1]
      exact hΦ (_, _)]
  have hlow' : ∀ b, (extend π (windowColours L z.1 z.2 q.castSucc) σ₀
      ((bookFlips w)[k.val].pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  rw [windowTree_eq_sum S S' D B B' hcyc hB hsep hc (E k) (hδ k).trans (hH k) L z.1 z.2 q
    (col (E k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
      (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))))
    (fun a b hab hd => by
      rw [← ho] at hd
      rcases Sym2.eq_iff.1 hd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
      · rw [max_eq_right hab.le, min_eq_left hab.le]
      · rw [max_eq_left hab.le, min_eq_right hab.le])
    (fun a b hab hd => mem_col_edge hδ hz hlow' hab (by rwa [ho]))]
  simp only [map_sum, map_smul]
  rfl

/-- **A flip of a crossing undone**. -/
theorem sum_freeStep_lowFlipBack (ho : (bookFlips w)[k.val].order = (lowFlip q).back.order)
    (hs : (bookFlips w)[k.val].positive = (lowFlip q).back.positive)
    (z : (Fin 9 → I) × (Fin 10 → I₀))
    (hz : extend π (windowColours L z.1 z.2 q.succ) σ₀ ∈ freeColourings w δ col st lab k)
    (hΦ : ∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z'.1 z'.2 q.castSucc) σ₀ ∈ freeColourings w δ col st lab (k + 1) →
        Φ (extend π (windowColours L z'.1 z'.2 q.castSucc) σ₀) =
          T (windowTree S S' D B B' L z'.1 z'.2 q.castSucc)) :
    ∑ σ' ∈ freeColourings w δ col st lab (k + 1),
        freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) k (extend π (windowColours L z.1 z.2 q.succ) σ₀) σ' •
          Φ σ' =
      T (windowTree S S' D B B' L z.1 z.2 q.succ) := by
  have hlow : ∀ b, (windowColours L z.1 z.2 q.succ ((lowFlip q).back.pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (lowFlip q).back.order b) := fun b => by
    rw [((lowFlip q).back_faces b).1]
    exact windowSides_upper L z.1 q b
  rw [sum_freeStep_window hδ k (lowFlip q).back π hπ hp ho hs
    (fun e s _ h => (lowFlip q).back.edgeWeight_eq_zero_of_notMem hB hst e s h) _ σ₀ hz
    (windowEdges L z.1 q) hlow Φ (fun j i l => T (windowTree S S' D B B' L
      (update z.1 (windowDiag q) j)
      (update (update z.2 ((lowFlip q).pair false) i) ((lowFlip q).pair true) l) q.castSucc))
    fun j i l => by
      intro c' hm
      have e := (windowColours_update L z.1 z.2 q j i l).2
      exact (congrArg (fun c => Φ (extend π c σ₀)) e.symm).trans
        (hΦ (_, _) ((congrArg (fun c => extend π c σ₀ ∈ _) e).mpr hm))]
  have hlow' : ∀ b, (extend π (windowColours L z.1 z.2 q.succ) σ₀
      ((bookFlips w)[k.val].pair b)).1 =
      faceSides (windowEdges L z.1 q) (lowerFace (bookFlips w)[k.val].order b) := fun b => by
    rw [hp, hπ.extend_apply, ho]
    exact hlow b
  rw [windowTree_eq_sum_back S S' D B B' hcyc hB hsep hc (E k) (hδ k).trans (hH k) L z.1 z.2 q
    (col (E k (max ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))
      (min ((bookFlips w)[k.val].order 0) ((bookFlips w)[k.val].order 2))))
    (fun a b hab hd => by
      rw [← ho] at hd
      rcases Sym2.eq_iff.1 hd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
      · rw [max_eq_right hab.le, min_eq_left hab.le]
      · rw [max_eq_left hab.le, min_eq_right hab.le])
    (fun a b hab hd => mem_col_edge hδ hz hlow' hab (by rwa [ho]))]
  simp only [map_sum, map_smul]
  rfl

end Flips

variable {j : ℕ} (hj : j < (bookWord w).length) {σ : Index n → (Fin 3 → I) × I₀}
  (hσ : σ ∘ (rowPlace w j).symm ∈ freeColourings w δ col st lab (letterStart n j))
  (L : WindowLabels I) (ℓ : Fin 9 → I) (r : Fin 10 → I₀)
  (T : (S L.pt ⟶ L.sides S S') →ₗ[K] Q) (F : (Index n → (Fin 3 → I) × I₀) → Q)

include hδ hcyc hsep hc hH hst hj hσ

/-- **The letter with the left slit below carries the trees after it back to the tree before it**,
on free colourings. -/
theorem sum_letterSteps_false (hb : (bookWord w)[j].2 = false)
    (hw : ∀ i, σ (windowIndex (bookWord w)[j].1 i) = windowStartColours L ℓ r i)
    (hF : ∀ p : (Fin 9 → I) × (Fin 10 → I₀),
      windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ ∘
            (rowPlace w (j + 1)).symm ∈ freeColourings w δ col st lab (letterStart n j + 9) →
        F (windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ) =
          T (windowTree9 S S' D B B' L p.1 p.2)) :
    ∑ y ∈ freeColourings w δ col st lab (letterStart n j + 9),
        stepSum (freeColourings w δ col st lab)
            (freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
              fun i => tr (S i) (𝟙 (S i))) (letterStart n j) 9 (σ ∘ (rowPlace w j).symm) y •
          F (y ∘ rowPlace w (j + 1)) =
      T (windowTree0 S S' D B B' L ℓ r) := by
  set π := rowPlace w j ∘ windowIndex (bookWord w)[j].1 with hπdef
  have hπ : Function.Injective π := (rowPlace w j).injective.comp (windowIndex_injective _)
  set σ₀ := σ ∘ (rowPlace w j).symm with hσ₀
  have h0 : extend π (windowColours L ℓ r 0) σ₀ = σ₀ := by
    funext y
    by_cases hy : ∃ i, π i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [hπ.extend_apply]
      simp [σ₀, π, hw, windowColours, windowSides, windowStartColours]
    · exact extend_apply' _ _ _ hy
  have hsteps : ∀ t < 9, ∀ z : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀ ∈
          freeColourings w δ col st lab (letterStart n j + t) → ∀ Φ : _ → Q,
      (∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
        extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1))) σ₀ ∈
            freeColourings w δ col st lab (letterStart n j + t + 1) →
          Φ (extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1))) σ₀) =
            T (windowTree S S' D B B' L z'.1 z'.2 (Fin.ofNat 10 (t + 1)))) →
      ∑ y ∈ freeColourings w δ col st lab (letterStart n j + t + 1),
        freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) (letterStart n j + t)
            (extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀) y • Φ y =
        T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t)) := by
    intro t ht z hz Φ hΦ
    obtain ⟨e₁, e₂⟩ : Fin.ofNat 10 t = (⟨t, ht⟩ : Fin 9).castSucc ∧
        Fin.ofNat 10 (t + 1) = (⟨t, ht⟩ : Fin 9).succ := by
      constructor <;> ext <;> simp <;> omega
    rw [e₁] at hz ⊢
    rw [e₂] at hΦ
    have hk := getElem_bookFlips hj ht (letterFlip_lt hj ⟨t, ht⟩)
    simp only [letterFlips, List.getElem_map, hb, windowFlips, List.getElem_ofFn] at hk
    exact sum_freeStep_lowFlip hδ col st lab D hcyc hB hsep hc hH hst
      ⟨_, letterFlip_lt hj ⟨t, ht⟩⟩ ⟨t, ht⟩ π hπ
      (fun b => by simp only [hk, π]; rfl) L σ₀ T Φ
      (by simp only [hk]; rfl) (by simp only [hk]; rfl) z hz hΦ
  have key := sum_stepSum_smul_eq _ _ 9 (letterStart n j)
    (fun t z => extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t)) σ₀)
    (fun t z => T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t))) hsteps (ℓ, r)
    (h0.symm ▸ hσ) (fun y => F (y ∘ rowPlace w (j + 1))) fun p hp => by
      have e : extend π (windowColours L p.1 p.2 (Fin.ofNat 10 9)) σ₀ ∘ rowPlace w (j + 1) =
          windowRowColours (bookWord w)[j].1 (windowEndColours L p.1 p.2) σ := by
        rw [extend_comp_rowPlace_succ w hj, hb]
        refine congrArg (windowRowColours _ · σ) (funext fun i => ?_)
        exact Prod.ext (windowSides_nine L p.1 i) rfl
      show F (_ ∘ _) = _
      rw [e]
      refine hF p ?_
      rw [← e]
      simpa [comp_assoc] using hp
  simp only [show Fin.ofNat 10 0 = 0 from rfl, h0] at key
  exact key

/-- **The letter with the left slit above carries the trees before the crossing back to the tree
after it**, on free colourings. -/
theorem sum_letterSteps_true (hb : (bookWord w)[j].2 = true)
    (hw : ∀ i, σ (windowIndex (bookWord w)[j].1 i) = windowEndColours L ℓ r i)
    (hF : ∀ p : (Fin 9 → I) × (Fin 10 → I₀),
      windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ ∘
            (rowPlace w (j + 1)).symm ∈ freeColourings w δ col st lab (letterStart n j + 9) →
        F (windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ) =
          T (windowTree0 S S' D B B' L p.1 p.2)) :
    ∑ y ∈ freeColourings w δ col st lab (letterStart n j + 9),
        stepSum (freeColourings w δ col st lab)
            (freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
              fun i => tr (S i) (𝟙 (S i))) (letterStart n j) 9 (σ ∘ (rowPlace w j).symm) y •
          F (y ∘ rowPlace w (j + 1)) =
      T (windowTree9 S S' D B B' L ℓ r) := by
  set π₀ := rowPlace w j ∘ windowIndex (bookWord w)[j].1 with hπdef
  have hπ₀ : Function.Injective π₀ := (rowPlace w j).injective.comp (windowIndex_injective _)
  set π := π₀ ∘ turnPlace false with hπ'
  have hπ : Function.Injective π := hπ₀.comp (turnPlace false).injective
  set σ₀ := σ ∘ (rowPlace w j).symm with hσ₀
  have hturn : ∀ i, (turnPlace false).symm i = turnPlace true i := fun i => rfl
  have h0 : extend π (windowColours L ℓ r 9) σ₀ = σ₀ := by
    rw [hπ', extend_comp_perm hπ₀]
    funext y
    by_cases hy : ∃ i, π₀ i = y
    · obtain ⟨i, rfl⟩ := hy
      rw [hπ₀.extend_apply, comp_apply, hturn]
      simp only [σ₀, π₀, comp_apply, Equiv.symm_apply_apply, hw]
      exact Prod.ext (windowSides_nine L ℓ i) rfl
    · exact extend_apply' _ _ _ hy
  have hsteps : ∀ t < 9, ∀ z : (Fin 9 → I) × (Fin 10 → I₀),
      extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀ ∈
          freeColourings w δ col st lab (letterStart n j + t) → ∀ Φ : _ → Q,
      (∀ z' : (Fin 9 → I) × (Fin 10 → I₀),
        extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev) σ₀ ∈
            freeColourings w δ col st lab (letterStart n j + t + 1) →
          Φ (extend π (windowColours L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev) σ₀) =
            T (windowTree S S' D B B' L z'.1 z'.2 (Fin.ofNat 10 (t + 1)).rev)) →
      ∑ y ∈ freeColourings w δ col st lab (letterStart n j + t + 1),
        freeStep w (categoryLabelModel tr S B B' hB).gp (categoryLabelModel tr S B B' hB).gn
            (fun i => tr (S i) (𝟙 (S i))) (letterStart n j + t)
            (extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀) y • Φ y =
        T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t).rev) := by
    intro t ht z hz Φ hΦ
    obtain ⟨e₁, e₂⟩ : (Fin.ofNat 10 t).rev = (⟨t, ht⟩ : Fin 9).rev.succ ∧
        (Fin.ofNat 10 (t + 1)).rev = (⟨t, ht⟩ : Fin 9).rev.castSucc := by
      constructor <;> ext <;> simp [Fin.val_rev] <;> omega
    rw [e₁] at hz ⊢
    rw [e₂] at hΦ
    have hk := getElem_bookFlips hj ht (letterFlip_lt hj ⟨t, ht⟩)
    simp only [letterFlips, List.getElem_map, hb, windowFlips, List.getElem_ofFn] at hk
    exact sum_freeStep_lowFlipBack hδ col st lab D hcyc hB hsep hc hH hst
      ⟨_, letterFlip_lt hj ⟨t, ht⟩⟩ (⟨t, ht⟩ : Fin 9).rev π hπ
      (fun b => by simp only [hk, π, π₀]; rfl) L σ₀ T Φ
      (by simp only [hk]; rfl) (by simp only [hk]; rfl) z hz hΦ
  have key := sum_stepSum_smul_eq _ _ 9 (letterStart n j)
    (fun t z => extend π (windowColours L z.1 z.2 (Fin.ofNat 10 t).rev) σ₀)
    (fun t z => T (windowTree S S' D B B' L z.1 z.2 (Fin.ofNat 10 t).rev)) hsteps (ℓ, r)
    (h0.symm ▸ hσ) (fun y => F (y ∘ rowPlace w (j + 1))) fun p hp => by
      have e : extend π (windowColours L p.1 p.2 (Fin.ofNat 10 9).rev) σ₀ ∘ rowPlace w (j + 1) =
          windowRowColours (bookWord w)[j].1 (windowStartColours L p.1 p.2) σ := by
        rw [hπ', extend_comp_perm hπ₀, extend_comp_rowPlace_succ w hj, hb]
        refine congrArg (windowRowColours _ · σ) (funext fun i => ?_)
        show windowColours L p.1 p.2 0 ((turnPlace false).symm (turnPlace false i)) = _
        rw [Equiv.symm_apply_apply]
        rfl
      show F (_ ∘ _) = _
      rw [e]
      refine hF p ?_
      rw [← e]
      simpa [comp_assoc] using hp
  simp only [show (Fin.ofNat 10 0).rev = 9 from rfl, h0] at key
  exact key

end Free

end FieldTheoryResults.HQFTRows

end
