/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.PresentationLayout
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Book
import Canon.Lemmas.FurtherProofs.Exterior.GraphBody

/-!
# The graph of a surgery presentation in the drawn book

The boxes of the coupons and the arcs of a surgery presentation are the boxes and square tubes of
its layout in the drawn book, and the slots of no arc are those of the link.

## Main definitions

* `FieldTheoryResults.CutExterior.couponPlace`, `arcPlace`: the drawn points of the points of the boxes.
* `FieldTheoryResults.CutExterior.drawnPlace`: the point of the manifold of a point of the drawn book.

## Main results

* `FieldTheoryResults.CutExterior.notMem_arcSlots_iff_link`: the slots of the link.
* `FieldTheoryResults.CutExterior.graphBody_eq`: the boxes are the images of the full set.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

variable (Q : SurgeryPresentation P)

/-- **The slots of no arc are those of the link.** -/
theorem notMem_arcSlots_iff_link (i : Fin Q.slots) :
    i ∉ Q.layout.arcSlots ↔
      ∃ c, (Braid.strandPerm Q.word).SameCycle (Q.componentSlot c) i := by
  set π := Braid.strandPerm Q.word
  set T := layerTop P.drawnInputs Q.shift Q.segments
  have harc : ∀ a j, j < Q.turns a →
      T[((π ^ j) (Q.slot a)).val]?.map Prod.snd = some (Sum.inl a) := fun a j => by
    induction j with
    | zero => exact fun _ => Q.label_slot a
    | succ j ih =>
      intro hj
      have hp : IsPassing P.drawnInputs Q.segments ((π ^ (j + 1)) (Q.slot a) : Fin Q.slots) :=
        (Q.isPassing_iff _).2 fun a' e => Q.turns_between a (j + 1) j.succ_pos hj a' e.symm
      rw [pow_succ', Equiv.Perm.mul_apply] at hp ⊢
      rw [← Q.label_of_isPassing hp]
      exact ih (by omega)
  constructor
  · intro hi
    rcases Q.cover i with ⟨a, j, hj, e⟩ | h
    · exact absurd ⟨a, j, hj, by rw [Q.layout_slot]; exact e⟩ hi
    · exact h
  · rintro ⟨c, hc⟩ hi
    obtain ⟨j, hj⟩ := hc.symm
    obtain ⟨a, i', hi', e⟩ := (Q.layout.zpow_mem_arcSlots_iff j i).2 hi
    replace e := (congrArg _ (Q.layout_slot a)).symm.trans e
    rw [hj] at e
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    have := harc a i' hi'
    rw [e, ht] at this
    simp at this

/-- The point of the manifold of a point of the drawn book. -/
def drawnPlace (y : ℂ × ℝ) : P.bare.W :=
  Q.surgery (DefectTQFT.SurgeryHQFT.OpenBook.binding Q.slots (y.1, 2 * Real.pi * y.2))

theorem drawnPlace_samePoint {q : ℂ} {T : ℝ} (j : ℤ) :
    drawnPlace Q (q, T + j) = drawnPlace Q (q, T) := by
  refine congrArg Q.surgery (Subtype.ext ?_)
  simp only [DefectTQFT.SurgeryHQFT.OpenBook.binding, DefectTQFT.SurgeryHQFT.OpenBook.bindingVec]
  rw [show 2 * Real.pi * (T + j) = 2 * Real.pi * T + j * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Near the braid it is the surgery map at a point of space. -/
theorem drawnPlace_eq {q : ℂ} (T : ℝ) (h₁ : q.re ≤ Q.slots - 1 / 2) (h₂ : -1 ≤ q.re)
    (h₃ : |q.im| ≤ 1) :
    drawnPlace Q (q, T) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots q (2 * Real.pi * T))) := by
  rw [drawnPlace, DefectTQFT.SurgeryHQFT.OpenBook.binding_eq_stereoInv
    (DefectTQFT.SurgeryHQFT.OpenBook.stretchDen_ne_zero
      (DefectTQFT.SurgeryHQFT.OpenBook.norm_add_nine_lt_of_safe h₁ h₂ h₃)),
    DefectTQFT.SurgeryHQFT.OpenBook.stretch_of_safe h₁ h₂ h₃]
  rfl

/-- The point of the drawn book of a point of the box of a coupon. -/
def couponPlace (c : Fin P.graph.coupons) (q : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (((P.firstSlot Q.segments c : ℝ) - 3 / 8 + q.1 * ((P.graph.size c : ℝ) - 1 / 4) : ℝ) -
    (q.2.2 / 8 : ℝ) * Complex.I, (1 - 2 * q.2.1) / 8)

/-- The point of the drawn book of a point of the box of an arc. -/
def arcPlace (a : P.graph.Arc) (q : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (strandAt Q.word (Q.slot a) (drawnAngle (Q.turns a) (1 - q.2.1) / (2 * Real.pi)) +
      (((q.1 - 1 / 2) / 4 : ℝ) : ℂ) - (q.2.2 / 8 : ℝ) * Complex.I,
    drawnAngle (Q.turns a) (1 - q.2.1) / (2 * Real.pi))

theorem coupon_eq_drawnPlace (c : Fin P.graph.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    P.graph.coupon c q = drawnPlace Q (couponPlace Q c q) := by
  obtain ⟨⟨a₁, a₂⟩, hb, ⟨c₁, c₂⟩⟩ := hq
  have h₁ : (P.firstSlot Q.segments c : ℝ) + P.graph.size c ≤ Q.slots := by
    exact_mod_cast Q.layout.first_add_le c
  have h₂ : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  have h₃ : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
  rw [Q.coupon_eq c q ⟨⟨a₁, a₂⟩, hb, ⟨c₁, c₂⟩⟩, couponPlace, drawnPlace_eq]
  · rw [drawnCoupon, show 2 * Real.pi * ((1 - 2 * q.2.1) / 8) =
      Real.pi / 4 * (1 - 2 * q.2.1) by ring]
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    nlinarith
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    nlinarith
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_sub, abs_neg]
    rw [abs_le]
    constructor <;> linarith

theorem arc_eq_drawnPlace (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) :
    P.graph.arc a q = drawnPlace Q (arcPlace Q a q) := by
  obtain ⟨⟨a₁, a₂⟩, hb, ⟨c₁, c₂⟩⟩ := hq
  rw [Q.arc_eq a q ⟨⟨a₁, a₂⟩, hb, ⟨c₁, c₂⟩⟩, arcPlace]
  set T := drawnAngle (Q.turns a) (1 - q.2.1) / (2 * Real.pi) with hT
  have hs := strandAt_re_mem Q.word (Q.slot a) T
  have hi := abs_le.1 (abs_im_strandAt_le Q.word (Q.slot a) T)
  have e : 2 * Real.pi * T = drawnAngle (Q.turns a) (1 - q.2.1) := by
    rw [hT]
    field_simp
  rw [drawnPlace_eq]
  · rw [drawnArc, strandAt, e]
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    linarith
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero]
    linarith
  · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    rw [abs_le]
    constructor <;> linarith

/-- The boxes of the graph lie in the drawn images of the full set. -/
theorem graphBody_subset : graphBody P.graph ⊆ drawnPlace Q '' Q.layout.fullSet := by
  have hst : ∀ a T (z : ℂ), ((strandAt Q.word (Q.slot a) T + z) -
      strandAt Q.word (Q.slot a) T) = z := fun a T z => add_sub_cancel_left _ _
  rintro y (hy | hy) <;> simp only [mem_iUnion, mem_image] at hy <;>
    obtain ⟨i, q, hq, rfl⟩ := hy
  · refine ⟨couponPlace Q i q, Or.inl ⟨i, ?_, ?_⟩, (coupon_eq_drawnPlace Q i hq).symm⟩
    · obtain ⟨⟨a₁, a₂⟩, -, ⟨c₁, c₂⟩⟩ := hq
      have h₂ : (1 : ℝ) ≤ P.graph.size i := by exact_mod_cast P.graph.size_pos i
      simp only [couponPlace, Layout.rect, SurgeryPresentation.layout, Complex.mem_reProdIm,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · obtain ⟨-, ⟨b₁, b₂⟩, -⟩ := hq
      refine timeDist_le_iff.2 ⟨0, ?_⟩
      simp only [couponPlace, Int.cast_zero, sub_zero, abs_le]
      constructor <;> linarith
  · refine ⟨arcPlace Q i q, Or.inr ?_, (arc_eq_drawnPlace Q i hq).symm⟩
    obtain ⟨⟨a₁, a₂⟩, -, ⟨c₁, c₂⟩⟩ := hq
    set T := drawnAngle (Q.turns i) (1 - q.2.1) / (2 * Real.pi) with hT
    refine ⟨Q.slot i, Q.layout_slot i ▸ Q.layout.slot_mem_arcSlots i, ?_⟩
    simp only [arcPlace, ← hT, add_sub_assoc, hst, square, Complex.mem_reProdIm,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
      add_zero, zero_sub, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A drawn point over the rectangle of a coupon near its time is in the graph body. -/
theorem drawnPlace_mem_of_rect {z : ℂ} {T : ℝ} {c : Fin P.graph.coupons} {j : ℤ}
    (hc : z ∈ Q.layout.rect c) (hj : |T - j| ≤ 1 / 8) :
    drawnPlace Q (z, T) ∈ graphBody P.graph := by
  obtain ⟨⟨a₁, a₂⟩, c₁, c₂⟩ := Complex.mem_reProdIm.1 hc
  obtain ⟨b₁, b₂⟩ := abs_le.1 hj
  have h₂ : (1 : ℝ) ≤ P.graph.size c := by exact_mod_cast P.graph.size_pos c
  change (P.firstSlot Q.segments c : ℝ) - 3 / 8 ≤ z.re at a₁
  change z.re ≤ (P.firstSlot Q.segments c : ℝ) + P.graph.size c - 5 / 8 at a₂
  set q : ℝ × ℝ × ℝ := ((z.re - ((P.firstSlot Q.segments c : ℝ) - 3 / 8)) /
    ((P.graph.size c : ℝ) - 1 / 4), (1 - 8 * (T - j)) / 2, -8 * z.im)
  have hd : (0 : ℝ) < (P.graph.size c : ℝ) - 1 / 4 := by linarith
  have hq : q ∈ box := ⟨⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩,
    ⟨show (0 : ℝ) ≤ (1 - 8 * (T - j)) / 2 by linarith,
      show (1 - 8 * (T - j)) / 2 ≤ (1 : ℝ) by linarith⟩,
    ⟨show (-1 : ℝ) ≤ -8 * z.im by linarith, show -8 * z.im ≤ (1 : ℝ) by linarith⟩⟩
  refine Or.inl (mem_iUnion.2 ⟨c, q, hq, ?_⟩)
  rw [coupon_eq_drawnPlace Q c hq, ← drawnPlace_samePoint Q j]
  congr 1
  simp only [couponPlace, q]
  refine Prod.ext ?_ (by ring)
  apply Complex.ext <;> simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  · rw [div_mul_cancel₀ _ hd.ne']
    ring
  · ring

/-- A drawn point near an arc at an end of the arc is in the box of the coupon there. -/
theorem drawnPlace_mem_of_end {z : ℂ} {T T₁ : ℝ} {k : Fin Q.slots} {a b : P.graph.Arc} {i : ℕ}
    {j : ℤ} (hT₁ : T₁ = Int.fract T + (i : ℝ))
    (hs : strandAt Q.word (Q.slot a) T₁ = strandAt Q.word k T)
    (hsq : z - strandAt Q.word k T ∈ square (1 / 8)) (hj : |T₁ - j| ≤ 1 / 8)
    (hb : (Braid.strandPerm Q.word ^ j) (Q.slot a) = Q.slot b) :
    drawnPlace Q (z, T) ∈ graphBody P.graph := by
  obtain ⟨⟨s₁, s₂⟩, u₁, u₂⟩ := Complex.mem_reProdIm.1 hsq
  simp only [Complex.sub_re, Complex.sub_im] at s₁ s₂ u₁ u₂
  have hk' : strandAt Q.word k T = ((Q.slot b).val : ℂ) := by
    rw [← hs, strandAt_of_still _ _ (j := j) (by linarith), hb]
  rw [hk', Complex.natCast_re] at s₁ s₂
  rw [hk', Complex.natCast_im] at u₁ u₂
  have hv : ((Q.slot b).val : ℝ) = P.firstSlot Q.segments b.1 + (b.2 : ℕ) := by
    exact_mod_cast Q.slot_eq b
  have hb' : ((b.2 : ℕ) : ℝ) + 1 ≤ P.graph.size b.1 := by exact_mod_cast b.2.isLt
  have hb0 : (0 : ℝ) ≤ (b.2 : ℕ) := Nat.cast_nonneg _
  refine drawnPlace_mem_of_rect Q (c := b.1) (j := ⌊T⌋ + j - i) ?_ ?_
  · refine Complex.mem_reProdIm.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change (P.firstSlot Q.segments b.1 : ℝ) - 3 / 8 ≤ z.re
      linarith
    · change z.re ≤ (P.firstSlot Q.segments b.1 : ℝ) + P.graph.size b.1 - 5 / 8
      linarith
    all_goals linarith
  · rwa [show T - ((⌊T⌋ + j - i : ℤ) : ℝ) = T₁ - j by
      rw [hT₁, ← Int.self_sub_floor]; push_cast; ring]

/-- A drawn point near an arc is in the graph body. -/
theorem drawnPlace_mem_of_square {z : ℂ} {T : ℝ} {k : Fin Q.slots} (hk : k ∈ Q.layout.arcSlots)
    (hsq : z - strandAt Q.word k T ∈ square (1 / 8)) : drawnPlace Q (z, T) ∈ graphBody P.graph := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨a, i, hi, e⟩ := (Q.layout.zpow_mem_arcSlots_iff ⌊T⌋ k).2 hk
  replace e := (congrArg _ (Q.layout_slot a)).symm.trans e
  change i < Q.turns a at hi
  set T₁ := Int.fract T + (i : ℝ) with hT₁
  have hs : strandAt Q.word (Q.slot a) T₁ = strandAt Q.word k T := by
    rw [hT₁, ← Int.cast_natCast, strandAt_add_int, zpow_natCast, e, ← strandAt_add_int,
      Int.fract_add_floor]
  obtain ⟨⟨s₁, s₂⟩, u₁, u₂⟩ := Complex.mem_reProdIm.1 hsq
  simp only [Complex.sub_re, Complex.sub_im] at s₁ s₂ u₁ u₂
  have hi' : (i : ℝ) + 1 ≤ Q.turns a := by exact_mod_cast hi
  have h₀ := Int.fract_nonneg T
  have h₁ := Int.fract_lt_one T
  rcases le_or_gt T₁ (1 / 8) with hlo | hlo
  · refine drawnPlace_mem_of_end Q (b := a) (j := 0) hT₁ hs hsq ?_ (by simp)
    rw [Int.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    exact hlo
  rcases le_or_gt ((Q.turns a : ℝ) - 1 / 8) T₁ with hhi | hhi
  · refine drawnPlace_mem_of_end Q (b := P.graph.perm a) (j := Q.turns a) hT₁ hs hsq ?_
      (by rw [zpow_natCast]; exact Q.turns_end a)
    rw [Int.cast_natCast, abs_le]
    constructor <;> linarith
  have hcont : Continuous fun s => drawnAngle (Q.turns a) s / (2 * Real.pi) := by
    unfold drawnAngle
    fun_prop
  have hend₀ : drawnAngle (Q.turns a) 0 / (2 * Real.pi) ≤ T₁ := by
    rw [div_le_iff₀ hpi, drawnAngle, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    nlinarith [Real.pi_pos]
  have hend₁ : T₁ ≤ drawnAngle (Q.turns a) 1 / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi, drawnAngle, Real.smoothTransition.one_of_one_le (by norm_num)]
    nlinarith [Real.pi_pos]
  obtain ⟨s, hs₀, hs₁⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn
    ⟨hend₀, hend₁⟩
  set q : ℝ × ℝ × ℝ := (1 / 2 + 4 * (z.re - (strandAt Q.word k T).re), 1 - s,
    -8 * (z.im - (strandAt Q.word k T).im))
  have hq : q ∈ box := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [q] <;> linarith [hs₀.1, hs₀.2]
  refine Or.inr (mem_iUnion.2 ⟨a, q, hq, ?_⟩)
  rw [arc_eq_drawnPlace Q a hq]
  simp only [arcPlace, q, sub_sub_cancel,
    show drawnAngle (Q.turns a) s / (2 * Real.pi) = T₁ from hs₁, hs]
  rw [show T₁ = T + ((i - ⌊T⌋ : ℤ) : ℝ) by rw [hT₁, ← Int.self_sub_floor]; push_cast; ring,
    drawnPlace_samePoint]
  congr 2
  apply Complex.ext
  · simp
  · simp
    ring

/-- **The boxes of the graph are the images of the full set.** -/
theorem graphBody_eq : graphBody P.graph = drawnPlace Q '' Q.layout.fullSet := by
  refine (graphBody_subset Q).antisymm ?_
  rintro _ ⟨⟨z, T⟩, ⟨c, hc, hT⟩ | ⟨k, hk, hsq⟩, rfl⟩
  · obtain ⟨j, hj⟩ := timeDist_le_iff.1 hT
    exact drawnPlace_mem_of_rect Q hc hj
  · exact drawnPlace_mem_of_square Q hk hsq

end FieldTheoryResults.CutExterior

end
