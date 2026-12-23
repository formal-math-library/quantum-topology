/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStages
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.StaticPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.LowerClasses

/-!
# The lower diagonals of the excursions at rest of an open book

An excursion at rest makes flips and undoes them, so each of its tetrahedra is met twice, once
with either diagonal below.  The degrees of these diagonals follow from those of the first row, and
the product of their dimensions is that of the loops of the excursions.

## Main results

* `DefectTQFT.BookPage.prod_staticFlips`: the product over the excursions at rest.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.prod_staticDims`: the same in an open book.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff

noncomputable section

universe w w' v' v u

namespace DefectTQFT

open SurgeryHQFT.OpenBook.Stages (Index Flip number staticFlips cornerLeft cornerRight middleFlip
  lowRightFlip highLeftFlip sideLeftFlip lowLeftFlip sideRightFlip highRightFlip)

namespace BookPage

variable {G : Type w'} [Group G] {V : Type*} {N : ℕ}

/-! ### A flip and its undoing -/

/-- The degree of the lower diagonal of a flip, its ends in increasing order. -/
abbrev lowerDiag (f : Flip V N) (T : Fin 4 → Fin 4 → G) : G :=
  T (min (f.order 1) (f.order 3)) (max (f.order 1) (f.order 3))

variable {f : Flip V N} {D D' D'' : Fin N → Fin 3 → Fin 3 → G} {T T' : Fin 4 → Fin 4 → G}

/-- A flip and its undoing have one tetrahedron. -/
theorem IsFlipDegree.back_tetra (h : IsFlipDegree f D D' T)
    (h' : IsFlipDegree f.back D' D'' T') : T' = T :=
  (tetra_ext h.trans h'.trans
    (f.order.injective.ne (show (bif false then (3 : Fin 4) else 1) ≠ bif true then 3 else 1 by
      decide))
    (fun p l => (h.upper false p l).symm.trans (h'.of_back.upper false p l))
    (fun p l => (h.upper true p l).symm.trans (h'.of_back.upper true p l))).symm

/-- An edge from the other two sides of its triangle. -/
theorem IsFlipDegree.edge_eq (h : IsFlipDegree f D D' T) (a b e : Fin 4) :
    T b e = (T a b)⁻¹ * T a e := by
  rw [h.trans a b e, inv_mul_cancel_left]

/-! ### The excursions -/

variable {ι : Type} {d : ι → G} {n : ℕ} {lab : Fin n → ι}
  {D₀ D₁ D₂ : Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T₀ T₁ : Fin 4 → Fin 4 → G}

/-- The edge from the bottom to the front of the first gap. -/
theorem IsEdgeDegree.gap_zero_front {D : Index n → Fin 3 → Fin 3 → G}
    (h : IsEdgeDegree d lab D) :
    D (.inr (.inl (0, false))) 0 1 = nextLeg (rimOf D) (rowOf lab D).blocks := by
  rcases n with _ | m
  · rfl
  · show _ = nextLeg _ (List.ofFn (blockOf lab D))
    rw [List.ofFn_succ]
    exact h.gap_leg 0

/-- The degrees that the flip at the left corner needs and makes. -/
theorem cornerLeft_values (hd : IsEdgeDegree d lab fun x => D₀ (number n x))
    (hf : IsFlipDegree (cornerLeft n) D₀ D₁ T₀) :
    T₀ 0 3 = (rimOf fun x => D₀ (number n x)).bw ∧
      T₀ 1 2 = (rimOf fun x => D₀ (number n x)).bv⁻¹ *
          nextLeg (rimOf fun x => D₀ (number n x))
            (rowOf lab fun x => D₀ (number n x)).blocks ∧
      T₀ 0 1 = (rimOf fun x => D₀ (number n x)).bv ∧
      T₀ 1 3 = (rimOf fun x => D₀ (number n x)).vw := by
  have e03 : T₀ 0 3 = D₀ (number n (.inr (.inr false))) 0 2 := (hf.lower false 0 2).symm
  have e01 : T₀ 0 1 = D₀ (number n (.inr (.inr false))) 0 1 := (hf.lower false 0 1).symm
  have e13 : T₀ 1 3 = D₀ (number n (.inr (.inr false))) 1 2 := (hf.lower false 1 2).symm
  have e02 : T₀ 0 2 = D₀ (number n (.inr (.inl (0, false)))) 0 1 := (hf.lower true 0 1).symm
  refine ⟨e03, ?_, e01, e13⟩
  rw [hf.edge_eq 0 1 2, e01, e02]
  exact congrArg _ hd.gap_zero_front

/-- The degrees that the flip at the right corner needs and makes. -/
theorem cornerRight_values (hd : IsEdgeDegree d lab fun x => D₀ (number n x))
    (hf : IsFlipDegree (cornerRight n) D₀ D₁ T₀) :
    T₀ 0 3 = (rimOf fun x => D₀ (number n x)).gt ∧
      T₀ 1 2 = (rowOf lab fun x => D₀ (number n x)).last⁻¹ *
          (rimOf fun x => D₀ (number n x)).gf ∧
      T₀ 0 2 = (rimOf fun x => D₀ (number n x)).gf := by
  have e03 : T₀ 0 3 = D₀ (number n (.inr (.inr true))) 0 2 := (hf.lower false 0 2).symm
  have e02 : T₀ 0 2 = D₀ (number n (.inr (.inr true))) 0 1 := (hf.lower false 0 1).symm
  have e01 : T₀ 0 1 = D₀ (number n (.inr (.inl (Fin.last n, true)))) 0 1 :=
    (hf.lower true 0 1).symm
  refine ⟨e03, ?_, e02⟩
  rw [hf.edge_eq 0 1 2, e01, e02]
  exact congrArg (fun g => g⁻¹ * _) (hd.gap_mid _)

/-- The degrees at the flip in the middle. -/
theorem middleFlip_values {lab : Fin 0 → ι} {D₀ D₁ : Fin (4 * (0 + 1)) → Fin 3 → Fin 3 → G}
    (hd : IsEdgeDegree d lab fun x => D₀ (number 0 x))
    (hf : IsFlipDegree middleFlip D₀ D₁ T₀) :
    let r := rimOf fun x => D₀ (number 0 x)
    let m := middleTetra r (rowOf lab fun x => D₀ (number 0 x)).last
    T₀ 1 2 = m.g12 ∧ T₀ 0 3 = m.g03 := by
  intro r m
  have e12 : T₀ 1 2 = D₀ (number 0 (.inr (.inl (0, false)))) 1 2 := (hf.lower false 1 2).symm
  have e01 : T₀ 0 1 = D₀ (number 0 (.inr (.inl (0, false)))) 0 1 := (hf.lower false 0 1).symm
  have e13 : T₀ 1 3 = D₀ (number 0 (.inr (.inl (0, true)))) 0 2 := (hf.lower true 0 2).symm
  refine ⟨e12, ?_⟩
  rw [hf.trans 0 1 3, e01, e13]
  exact congrArg _ hd.gap_last

section OneSlot

variable {lab : Fin 1 → ι} {D₀ D₁ D₂ : Fin (4 * (1 + 1)) → Fin 3 → Fin 3 → G}
  (hd : IsEdgeDegree d lab fun x => D₀ (number 1 x))

include hd

theorem lowRightFlip_values (hf : IsFlipDegree lowRightFlip D₀ D₁ T₀) :
    T₀ 0 3 = (lowRightTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g03 ∧
      T₀ 1 2 = (lowRightTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g12 := by
  have e03 : T₀ 0 3 = D₀ (number 1 (.inl (0, false))) 0 2 := (hf.lower false 0 2).symm
  have e02 : T₀ 0 2 = D₀ (number 1 (.inl (0, false))) 0 1 := (hf.lower false 0 1).symm
  have e01 : T₀ 0 1 = D₀ (number 1 (.inr (.inl (1, false)))) 0 1 := (hf.lower true 0 1).symm
  refine ⟨e03.trans (hd.slot_leg 0), ?_⟩
  rw [hf.edge_eq 0 1 2, e01, e02]
  rfl

theorem highLeftFlip_values (hf : IsFlipDegree highLeftFlip D₀ D₁ T₀) :
    T₀ 0 3 = (highLeftTetra d (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g03 ∧
      T₀ 1 2 = (highLeftTetra d (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g12 := by
  have e03 : T₀ 0 3 = D₀ (number 1 (.inl (0, true))) 0 2 := (hf.lower false 0 2).symm
  have e01 : T₀ 0 1 = D₀ (number 1 (.inl (0, true))) 0 1 := (hf.lower false 0 1).symm
  have e02 : T₀ 0 2 = D₀ (number 1 (.inr (.inl (0, true)))) 0 1 := (hf.lower true 0 1).symm
  refine ⟨e03, ?_⟩
  rw [hf.edge_eq 0 1 2, e01, e02]
  exact congrArg₂ (fun a b : G => a⁻¹ * b) (hd.upper 0) (hd.gap_mid 0)

theorem sideLeftFlip_values (hf : IsFlipDegree (cornerLeft 1) D₀ D₁ T₀)
    (hg : IsFlipDegree sideLeftFlip D₁ D₂ T₁) :
    T₁ 1 2 = (sideLeftTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g12 ∧
      T₁ 0 3 = (sideLeftTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g03 := by
  have hk : D₁ (number 1 (.inr (.inl (0, true)))) = D₀ (number 1 (.inr (.inl (0, true)))) :=
    hf.keep _ fun b => by cases b <;> exact (number 1).injective.ne (by decide)
  have e12 : T₁ 1 2 = D₁ (number 1 (.inr (.inl (0, true)))) 0 1 := (hg.lower true 0 1).symm
  have e23 : T₁ 2 3 = D₁ (number 1 (.inr (.inl (0, true)))) 1 2 := (hg.lower true 1 2).symm
  have e02 : T₁ 0 2 = T₀ 1 3 := (hg.lower false 0 2).symm.trans (hf.upper false 0 2)
  rw [hk] at e12 e23
  refine ⟨e12.trans (hd.gap_mid 0), ?_⟩
  rw [hg.trans 0 2 3, e02, e23, (cornerLeft_values hd hf).2.2.2]
  rfl

theorem lowLeftFlip_values (hf : IsFlipDegree (cornerLeft 1) D₀ D₁ T₀)
    (hg : IsFlipDegree lowLeftFlip D₁ D₂ T₁) :
    T₁ 0 2 = (lowLeftTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g02 ∧
      T₁ 1 3 = (lowLeftTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)).g13 := by
  have hk : D₁ (number 1 (.inl (0, false))) = D₀ (number 1 (.inl (0, false))) :=
    hf.keep _ fun b => by cases b <;> exact (number 1).injective.ne (by decide)
  have e02 : T₁ 0 2 = D₁ (number 1 (.inl (0, false))) 0 1 := (hg.lower true 0 1).symm
  have e03 : T₁ 0 3 = D₁ (number 1 (.inl (0, false))) 0 2 := (hg.lower true 0 2).symm
  have e01 : T₁ 0 1 = T₀ 0 1 := (hg.lower false 0 1).symm.trans (hf.upper true 0 1)
  rw [hk] at e02 e03
  refine ⟨e02, ?_⟩
  rw [hg.edge_eq 0 1 3, e01, e03, (cornerLeft_values hd hf).2.2.1]
  exact congrArg _ (hd.slot_leg 0)

theorem sideRightFlip_values (hf : IsFlipDegree (cornerRight 1) D₀ D₁ T₀)
    (hg : IsFlipDegree sideRightFlip D₁ D₂ T₁) :
    T₁ 1 2 = (sideRightTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g12 ∧
      T₁ 0 3 = (sideRightTetra (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g03 := by
  have hk : D₁ (number 1 (.inr (.inl (1, false)))) = D₀ (number 1 (.inr (.inl (1, false)))) :=
    hf.keep _ fun b => by cases b <;> exact (number 1).injective.ne (by decide)
  have e12 : T₁ 1 2 = D₁ (number 1 (.inr (.inl (1, false)))) 1 2 := (hg.lower true 1 2).symm
  have e01 : T₁ 0 1 = D₁ (number 1 (.inr (.inl (1, false)))) 0 1 := (hg.lower true 0 1).symm
  have e13 : T₁ 1 3 = T₀ 0 2 := (hg.lower false 0 2).symm.trans (hf.upper true 0 2)
  rw [hk] at e12 e01
  refine ⟨e12, ?_⟩
  rw [hg.trans 0 1 3, e01, e13, (cornerRight_values hd hf).2.2]
  rfl

theorem highRightFlip_values (hf : IsFlipDegree (cornerRight 1) D₀ D₁ T₀)
    (hg : IsFlipDegree highRightFlip D₁ D₂ T₁) :
    T₁ 1 3 = (highRightTetra d (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g13 ∧
      T₁ 0 2 = (highRightTetra d (rimOf fun x => D₀ (number 1 x))
        (blockOf lab (fun x => D₀ (number 1 x)) 0)
        (rowOf lab fun x => D₀ (number 1 x)).last).g02 := by
  have hk : D₁ (number 1 (.inl (0, true))) = D₀ (number 1 (.inl (0, true))) :=
    hf.keep _ fun b => by cases b <;> exact (number 1).injective.ne (by decide)
  have e13 : T₁ 1 3 = D₁ (number 1 (.inl (0, true))) 1 2 := (hg.lower true 1 2).symm
  have e01 : T₁ 0 1 = D₁ (number 1 (.inl (0, true))) 0 1 := (hg.lower true 0 1).symm
  have e12 : T₁ 1 2 = T₀ 1 2 := (hg.lower false 0 1).symm.trans (hf.upper false 0 1)
  rw [hk] at e13 e01
  refine ⟨e13, ?_⟩
  rw [hg.trans 0 1 2, e01, e12, (cornerRight_values hd hf).2.1]
  exact congrArg (· * _) (hd.upper 0)

end OneSlot

/-! ### The product -/

section Product

variable {n : ℕ}
  {D : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T : ℕ → Fin 4 → Fin 4 → G}

/-- An excursion of two flips. -/
theorem walk_two {f g : Flip V (4 * (n + 1))} {m : ℕ}
    (h₀ : IsFlipDegree f (D m) (D (m + 1)) (T m))
    (h₁ : IsFlipDegree g (D (m + 1)) (D (m + 2)) (T (m + 1)))
    (h₂ : IsFlipDegree g.back (D (m + 2)) (D (m + 3)) (T (m + 2)))
    (h₃ : IsFlipDegree f.back (D (m + 3)) (D (m + 4)) (T (m + 3))) :
    D (m + 4) = D m ∧ T (m + 3) = T m ∧ T (m + 2) = T (m + 1) := by
  rw [h₁.back_eq h₂] at h₃
  exact ⟨h₀.back_eq h₃, h₀.back_tetra h₃, h₁.back_tetra h₂⟩

end Product

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

omit [MonoidalPreadditive C] in
/-- **The product over the excursions at rest**: along degrees that follow their flips from those
of a row, the dimensions of the lower diagonals multiply to the loops of the excursions. -/
theorem prod_staticFlips : ∀ {n : ℕ} (lab : Fin n → ι)
    (D : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G) (T : ℕ → Fin 4 → Fin 4 → G),
    IsEdgeDegree d lab (fun x => D 0 (number n x)) →
    (∀ (m : ℕ) f, (staticFlips n)[m]? = some f → IsFlipDegree f (D m) (D (m + 1)) (T m)) →
    ∏ m : Fin (staticFlips n).length,
        PivotalCategoryB.scalarDim k (col S c (lowerDiag (staticFlips n)[m.val] (T m))) =
      staticDims S c d (rimOf fun x => D 0 (number n x))
        (rowOf lab fun x => D 0 (number n x))
  | 0, lab, D, T, hd, h => by
    let φ : G → k := fun g => PivotalCategoryB.scalarDim k (col S c g)
    have e₂ := (h 0 (cornerLeft 0) rfl).back_eq (h 1 (cornerLeft 0).back rfl)
    have e₄ := (h 2 (cornerRight 0) rfl).back_eq (h 3 (cornerRight 0).back rfl)
    have hR := h 2 (cornerRight 0) rfl
    have hM := h 4 middleFlip rfl
    have hM' := h 5 middleFlip.back rfl
    rw [e₂] at hR
    rw [e₄, e₂] at hM
    obtain ⟨a₁, b₁, -⟩ := cornerLeft_values hd (h 0 (cornerLeft 0) rfl)
    obtain ⟨a₂, b₂, -⟩ := cornerRight_values hd hR
    obtain ⟨a₃, b₃⟩ := middleFlip_values hd hM
    have t₁ : T 1 = T 0 := (h 0 _ rfl).back_tetra (h 1 (cornerLeft 0).back rfl)
    have t₃ : T 3 = T 2 := (h 2 _ rfl).back_tetra (h 3 (cornerRight 0).back rfl)
    have t₅ : T 5 = T 4 := (h 4 _ rfl).back_tetra hM'
    show ∏ m : Fin 6, φ (lowerDiag (staticFlips 0)[m.val] (T m)) = _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    show φ (T 0 0 3) * (φ (T 1 1 2) * (φ (T 2 0 3) * (φ (T 3 1 2) *
      (φ (T 4 1 2) * φ (T 5 0 3))))) = _
    rw [t₁, t₃, t₅, a₁, b₁, a₂, b₂, a₃, b₃]
    simp only [φ, staticDims, rowOf, List.ofFn_zero, cornerDims, leftTetra, rightTetra,
      middleTetra, nextLeg]
    ring
  | 1, lab, D, T, hd, h => by
    let φ : G → k := fun g => PivotalCategoryB.scalarDim k (col S c g)
    have e₂ := (h 0 (cornerLeft 1) rfl).back_eq (h 1 (cornerLeft 1).back rfl)
    have e₄ := (h 2 (cornerRight 1) rfl).back_eq (h 3 (cornerRight 1).back rfl)
    have e₆ := (h 4 lowRightFlip rfl).back_eq (h 5 lowRightFlip.back rfl)
    have e₈ := (h 6 highLeftFlip rfl).back_eq (h 7 highLeftFlip.back rfl)
    obtain ⟨e₁₂, t₁₁, t₁₀⟩ := walk_two (h 8 (cornerLeft 1) rfl) (h 9 sideLeftFlip rfl)
      (h 10 sideLeftFlip.back rfl) (h 11 (cornerLeft 1).back rfl)
    obtain ⟨e₁₆, t₁₅, t₁₄⟩ := walk_two (h 12 (cornerLeft 1) rfl) (h 13 lowLeftFlip rfl)
      (h 14 lowLeftFlip.back rfl) (h 15 (cornerLeft 1).back rfl)
    obtain ⟨e₂₀, t₁₉, t₁₈⟩ := walk_two (h 16 (cornerRight 1) rfl) (h 17 sideRightFlip rfl)
      (h 18 sideRightFlip.back rfl) (h 19 (cornerRight 1).back rfl)
    obtain ⟨-, t₂₃, t₂₂⟩ := walk_two (h 20 (cornerRight 1) rfl) (h 21 highRightFlip rfl)
      (h 22 highRightFlip.back rfl) (h 23 (cornerRight 1).back rfl)
    have t₁ : T 1 = T 0 := (h 0 _ rfl).back_tetra (h 1 (cornerLeft 1).back rfl)
    have t₃ : T 3 = T 2 := (h 2 _ rfl).back_tetra (h 3 (cornerRight 1).back rfl)
    have t₅ : T 5 = T 4 := (h 4 _ rfl).back_tetra (h 5 lowRightFlip.back rfl)
    have t₇ : T 7 = T 6 := (h 6 _ rfl).back_tetra (h 7 highLeftFlip.back rfl)
    have h₂ := h 2 (cornerRight 1) rfl
    have h₄ := h 4 lowRightFlip rfl
    have h₆ := h 6 highLeftFlip rfl
    have h₈ := h 8 (cornerLeft 1) rfl
    have h₁₂ := h 12 (cornerLeft 1) rfl
    have h₁₆ := h 16 (cornerRight 1) rfl
    have h₂₀ := h 20 (cornerRight 1) rfl
    rw [e₂] at e₄
    rw [e₄] at e₆
    rw [e₆] at e₈
    rw [e₈] at e₁₂
    rw [e₁₂] at e₁₆
    rw [e₁₆] at e₂₀
    rw [e₂] at h₂
    rw [e₄] at h₄
    rw [e₆] at h₆
    rw [e₈] at h₈
    rw [e₁₂] at h₁₂
    rw [e₁₆] at h₁₆
    rw [e₂₀] at h₂₀
    obtain ⟨a₀, b₀, -⟩ := cornerLeft_values hd (h 0 (cornerLeft 1) rfl)
    obtain ⟨a₂, b₂, -⟩ := cornerRight_values hd h₂
    obtain ⟨a₄, b₄⟩ := lowRightFlip_values hd h₄
    obtain ⟨a₆, b₆⟩ := highLeftFlip_values hd h₆
    obtain ⟨a₈, b₈, -⟩ := cornerLeft_values hd h₈
    obtain ⟨a₉, b₉⟩ := sideLeftFlip_values hd h₈ (h 9 sideLeftFlip rfl)
    obtain ⟨a₁₂, b₁₂, -⟩ := cornerLeft_values hd h₁₂
    obtain ⟨a₁₃, b₁₃⟩ := lowLeftFlip_values hd h₁₂ (h 13 lowLeftFlip rfl)
    obtain ⟨a₁₆, b₁₆, -⟩ := cornerRight_values hd h₁₆
    obtain ⟨a₁₇, b₁₇⟩ := sideRightFlip_values hd h₁₆ (h 17 sideRightFlip rfl)
    obtain ⟨a₂₀, b₂₀, -⟩ := cornerRight_values hd h₂₀
    obtain ⟨a₂₁, b₂₁⟩ := highRightFlip_values hd h₂₀ (h 21 highRightFlip rfl)
    show ∏ m : Fin 24, φ (lowerDiag (staticFlips 1)[m.val] (T m)) = _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    show φ (T 0 0 3) * (φ (T 1 1 2) * (φ (T 2 0 3) * (φ (T 3 1 2) *
      (φ (T 4 0 3) * (φ (T 5 1 2) * (φ (T 6 0 3) * (φ (T 7 1 2) *
      (φ (T 8 0 3) * (φ (T 9 1 2) * (φ (T 10 0 3) * (φ (T 11 1 2) *
      (φ (T 12 0 3) * (φ (T 13 0 2) * (φ (T 14 1 3) * (φ (T 15 1 2) *
      (φ (T 16 0 3) * (φ (T 17 1 2) * (φ (T 18 0 3) * (φ (T 19 1 2) *
      (φ (T 20 0 3) * (φ (T 21 1 3) * (φ (T 22 0 2) * φ (T 23 1 2))))))))))))))))))))))) = _
    rw [t₁, t₃, t₅, t₇, t₁₀, t₁₁, t₁₄, t₁₅, t₁₈, t₁₉, t₂₂, t₂₃, a₀, b₀, a₂, b₂, a₄, b₄, a₆, b₆,
      a₈, b₈, a₉, b₉, a₁₂, b₁₂, a₁₃, b₁₃, a₁₆, b₁₆, a₁₇, b₁₇, a₂₀, b₂₀, a₂₁, b₂₁]
    simp only [φ, staticDims, rowOf, List.ofFn_succ, List.ofFn_zero, cornerDims, leftTetra,
      rightTetra, nextLeg]
    ring
  | n + 2, lab, D, T, hd, h => by
    let φ : G → k := fun g => PivotalCategoryB.scalarDim k (col S c g)
    have e₂ := (h 0 (cornerLeft _) rfl).back_eq (h 1 (cornerLeft _).back rfl)
    have h₂ := h 2 (cornerRight (n + 2)) rfl
    rw [e₂] at h₂
    have t₁ : T 1 = T 0 := (h 0 _ rfl).back_tetra (h 1 (cornerLeft _).back rfl)
    have t₃ : T 3 = T 2 := (h 2 _ rfl).back_tetra (h 3 (cornerRight _).back rfl)
    obtain ⟨a₀, b₀, -⟩ := cornerLeft_values hd (h 0 (cornerLeft _) rfl)
    obtain ⟨a₂, b₂, -⟩ := cornerRight_values hd h₂
    show ∏ m : Fin 4, φ (lowerDiag (staticFlips (n + 2))[m.val] (T m)) = _
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    show φ (T 0 0 3) * (φ (T 1 1 2) * (φ (T 2 0 3) * φ (T 3 1 2))) = _
    rw [t₁, t₃, a₀, b₀, a₂, b₂]
    simp only [φ, staticDims, rowOf, List.ofFn_succ, cornerDims, leftTetra, rightTetra, nextLeg]
    ring

end BookPage

namespace SurgeryHQFT.OpenBook.Presentation

open BookPage Stages
open ReshetikhinTuraev (Component)

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- The excursions at rest are flips of the book. -/
theorem length_staticFlips_le : (staticFlips n).length ≤ (bookFlips w).length := by
  rw [bookFlips, List.length_append]
  exact Nat.le_add_right _ _

omit [MonoidalPreadditive C] in
/-- **The lower diagonals of the excursions at rest** of an open book with a labelled row. -/
theorem prod_staticDims (hρ : P.IsRowLabelled ρ t d) :
    ∏ m : Fin (staticFlips n).length, PivotalCategoryB.scalarDim k (col S c
        (((bookLayering w).withHeights hh).lowerDiagDegree P.isBookMap_bookMap ρ
          ⟨m, m.isLt.trans_le length_staticFlips_le⟩)) =
      staticDims S c d (rimOf (P.rowEdge hh ρ)) (rowOf (Component.mk w) (P.rowEdge hh ρ)) := by
  have hd : IsEdgeDegree d (Component.mk w) (P.rowEdge hh ρ) := by
    simpa [P.stageEdge_zero hh ρ, (stageLab_ends w).1] using
      P.isEdgeDegree_stageEdge hh hρ (Nat.zero_le (bookWord w).length)
  let T : ℕ → Fin 4 → Fin 4 → G := fun m =>
    if hm : m < (bookFlips w).length then P.flipDegree hh ρ ⟨m, hm⟩ else fun _ _ => 1
  refine Eq.trans (Finset.prod_congr rfl fun m _ => ?_) (prod_staticFlips S c (Component.mk w)
    (fun m => P.bookDegree hh ρ m) T hd fun m f hm => ?_)
  · refine congrArg (fun g => PivotalCategoryB.scalarDim k (col S c g)) ?_
    simp only [T, dif_pos (m.isLt.trans_le (length_staticFlips_le (w := w)))]
    have e : (bookFlips w)[m.val]'(m.isLt.trans_le length_staticFlips_le) =
        (staticFlips n)[m.val] := List.getElem_append_left m.isLt
    rw [← e]
    rfl
  · obtain ⟨hm', rfl⟩ := List.getElem?_eq_some_iff.1 hm
    have hk := Nat.lt_of_lt_of_le hm' (length_staticFlips_le (w := w))
    simp only [T, dif_pos hk]
    have := P.isFlipDegree_bookDegree hh ρ ⟨m, hk⟩
    rwa [show (bookFlips w)[(⟨m, hk⟩ : Fin _).val] = (staticFlips n)[m] from
      List.getElem_append_left hm'] at this

end SurgeryHQFT.OpenBook.Presentation

end DefectTQFT

end
