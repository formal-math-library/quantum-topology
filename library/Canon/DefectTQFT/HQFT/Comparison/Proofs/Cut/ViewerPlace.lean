/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Map
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.FreeSide
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation

/-!
# The viewer's curves in the cut book

The line of the page high on the viewer's side, the column below the middle of a coupon and the
loop about a slot a quarter turn on lie in the cut book where it is the drawn book, so they are
the curves of space along which a presentation is seen.

## Main results

* `FieldTheoryResults.CutExterior.exists_bookPlace_high`: the high line is off the graph and seen as the
  base point.
* `FieldTheoryResults.CutExterior.bookPlace_beside`, `bookPlace_edge`, `bookPlace_column`: above and below
  a coupon, its long sides and the column below it.
* `FieldTheoryResults.CutExterior.bookPlace_slotLoop`: the loops about the slots.
-/

open Set Complex CategoryTheory TensorCat DefectTQFT HQFT HQFTExterior
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook (page cutQuot slotLoopAt)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

namespace Layout

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)

/-- **Below the rectangle of a coupon nothing is pushed** at its time. -/
theorem pushMove_below (c : Fin L.coupons) {q : ℂ}
    (hre : q.re - L.first c ∈ Icc (-3 / 8 : ℝ) (L.size c - 5 / 8)) (him : 1 / 8 ≤ |q.im|) :
    L.pushMove (q, 0) = (q, 0) := by
  have hc : ((q, (0 : ℝ)) : ℂ × ℝ) ∈ L.strip c := by
    show q.re ∈ Ioo _ _
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  have h0 : timeDist (0 : ℝ) = 0 := by simp [timeDist_eq]
  set z : ℂ × ℝ := (q - L.first c, 0) with hz
  obtain ⟨e₁, e₂⟩ := spreadMove_zero (r := L.size c) (z := z) h0
  have hK : spreadKnot (L.size c) z.1.re z.2 = 1 / 4 := by
    have hcov : cover (L.size c) z.1.re = 1 :=
      cover_eq_one (by simpa [hz] using hre.1) (by simpa [hz] using hre.2)
    rw [spreadKnot, hcov, fade_of_le (by rw [h0]; norm_num)]
    ring
  rw [hK] at e₂
  have hy : 1 / 4 ≤ |(spreadMove (L.size c) z).1.im| := by
    rw [e₂, abs_oddBend (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      knot_le_bend_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simpa [hz] using him
  have hA : L.spreadCoupons (q, 0) = ((L.first c : ℂ) + (spreadMove (L.size c) z).1, 0) := by
    rw [L.spreadCoupons_apply hc, shiftMove_apply]
    rfl
  have hre' : (spreadMove (L.size c) z).1.re = q.re - L.first c := by simpa [hz] using e₁
  rw [pushMove_apply, hA, L.squareArcs_far fun k _ => ?_, L.lowerCoupons_apply (c := c) ?_,
    shiftMove_apply]
  · simp only [add_sub_cancel_left]
    have e : ((spreadMove (L.size c) z).1, (0 : ℝ)) = spreadMove (L.size c) z := rfl
    rw [e, lowerMove_spreadMove (z := z) h0]
    simp [hz]
  · show _ ∈ Ioo _ _
    rw [add_re, natCast_re, hre']
    exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
  · refine le_trans ?_ (abs_im_le_norm _)
    rw [strandAt_of_timeDist_le w k (by rw [h0]; norm_num)]
    simp only [sub_im, add_im, natCast_im, zero_add, sub_zero]
    linarith

/-- Above and below the band no time is moved. -/
theorem totalRamp_of_im {q : ℂ} (h : 1 / 8 ≤ |q.im|) : L.totalRamp q = 0 :=
  L.totalRamp_eq_zero fun c hc => by
    obtain ⟨-, -, a, b⟩ := L.mem_openRect.1 hc
    exact absurd (abs_lt.2 ⟨a, b⟩) h.not_gt

end Layout

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- **Where nothing moves the cut book is the drawn book.** -/
theorem bookPlace_of_fixed {y : page Q.slots × Icc (0 : ℝ) 1}
    (hR : Q.layout.totalRamp (turnedPoint Q.word y).1 = 0)
    (hfar : ∀ k, 1 / 10 ≤ ‖(turnedPoint Q.word y).1 - strandAt Q.word k y.2‖)
    (hpush : Q.layout.pushMove (turnedPoint Q.word y) = turnedPoint Q.word y) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      drawnPlace Q (turnedPoint Q.word y) := by
  have e : (Q.layout.pushedPoint y : ℂ × ℝ) = turnedPoint Q.word y := by
    rw [Q.layout.coe_pushedPoint, Q.layout.opened_of_far fun p => ?_]
    · rw [hR, shiftTime_of_zero]
      exact hpush
    · rw [Q.layout.holeAt_eq, turnedPoint_snd]
      linarith [hfar ((Braid.strandPerm Q.word ^ (p.2 : ℕ)) (Q.layout.slot p.1))]
  rw [bookPlace_cutQuot, linkPlace_eq_drawnPlace]
  · rw [e]
  · intro k _
    rw [e, turnedPoint_snd]
    exact hfar k

/-- On the high line the cut book is the drawn book. -/
theorem bookPlace_high {y : page Q.slots × Icc (0 : ℝ) 1} (him : (y.1 : ℂ).im = -1) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) = drawnPlace Q ((y.1 : ℂ), (y.2 : ℝ)) := by
  have hb : (y.1 : ℂ) ∉ DefectTQFT.SurgeryHQFT.OpenBook.box Q.slots := fun h => by
    have := h.2.2
    rw [him] at this
    norm_num at this
  have e : turnedPoint Q.word y = ((y.1 : ℂ), (y.2 : ℝ)) :=
    Prod.ext (DefectTQFT.SurgeryHQFT.OpenBook.turn_of_notMem_box Q.word _ hb) rfl
  rw [bookPlace_of_fixed Q (Q.layout.totalRamp_of_im (by rw [e, him]; norm_num)) (fun k => ?_)
    (by rw [e]; exact Q.layout.pushMove_outside hb _), e]
  rw [e]
  refine le_trans ?_ (abs_im_le_norm _)
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_im_strandAt_le Q.word k y.2)
  rw [sub_im, him, abs_of_nonpos (by linarith)]
  linarith

/-- **The high line is off the graph and seen as the base point.** -/
theorem exists_bookPlace_high {y : page Q.slots × Icc (0 : ℝ) 1}
    (hre : -1 ≤ (y.1 : ℂ).re ∧ (y.1 : ℂ).re ≤ Q.slots - 1 / 2) (him : (y.1 : ℂ).im = -1) :
    ∃ h : bookPlace Q (cutQuot Q.word Q.layout.rects y) ∈ P.graph.supportᶜ,
      Q.viewed ⟨_, h⟩ = x := by
  have e := bookPlace_high Q (y := y) him
  have hz : ((y.1 : ℂ), (y.2 : ℝ)) ∈ Q.layout.linkPage ∧
      ∀ k ∉ Q.layout.arcSlots, 1 / 10 ≤ ‖(y.1 : ℂ) - strandAt Q.word k y.2‖ := by
    have hd : ∀ k, 1 / 10 ≤ ‖(y.1 : ℂ) - strandAt Q.word k y.2‖ := fun k => by
      refine le_trans ?_ (abs_im_le_norm _)
      obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_im_strandAt_le Q.word k y.2)
      rw [sub_im, him, abs_of_nonpos (by linarith)]
      linarith
    exact ⟨⟨y.1.2.1, fun k _ => le_trans (by norm_num) (hd k)⟩, fun k _ => hd k⟩
  have hbody : drawnPlace Q ((y.1 : ℂ), (y.2 : ℝ)) ∉ graphBody P.graph := by
    rw [graphBody_eq_linkPlace, ← linkPlace_eq_drawnPlace Q (z := ⟨_, hz.1⟩) hz.2]
    rintro ⟨z, hzf, ez⟩
    have him' : |(z : ℂ × ℝ).1.im| ≤ 7 / 8 := by
      rcases (hzf : (z : ℂ × ℝ) ∈ Q.layout.fullSet) with ⟨c, hc, -⟩ | ⟨l, -, ho⟩
      · obtain ⟨-, -, a, b⟩ := Q.layout.mem_rect.1 hc
        exact (abs_le.2 ⟨a, b⟩).trans (by norm_num)
      · obtain ⟨-, h⟩ := mem_square_iff.1 ho
        obtain ⟨a, b⟩ := abs_le.1 (abs_im_strandAt_le Q.word l (z : ℂ × ℝ).2)
        rw [sub_im, abs_le] at h
        exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases (linkPlace_eq_iff Q _ _).1 ez with ⟨e₁, -⟩ | ⟨k, -, hk, -, hn, -⟩
    · rw [show (z : ℂ × ℝ).1.im = (y.1 : ℂ).im from congrArg Complex.im e₁, him] at him'
      norm_num at him'
    · have := (Q.layout.fullSet_facts hzf).1 k hk
      rw [hn] at this
      norm_num at this
  have hs : bookPlace Q (cutQuot Q.word Q.layout.rects y) ∈ P.graph.supportᶜ := by
    rw [e]
    refine fun h => hbody ?_
    rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
      obtain ⟨i, ⟨s, t, z⟩, hp, ep⟩ := h
    · obtain ⟨hs, ht, rfl : z = 0⟩ := hp
      exact Or.inl (mem_iUnion.2 ⟨i, (s, t, 0), ⟨hs, ht, by norm_num⟩, ep⟩)
    · obtain ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩ := hp
      exact Or.inr (mem_iUnion.2 ⟨i, (1 / 2, t, 0), ⟨by norm_num, ht, by norm_num⟩, ep⟩)
  refine ⟨hs, ?_⟩
  have e' : bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots (y.1 : ℂ) (2 * Real.pi * (y.2 : ℝ)))) :=
    e.trans (drawnPlace_eq Q _ hre.2 hre.1 (by rw [him]; norm_num))
  have hv := Q.viewed_high (spacePoint Q.slots (y.1 : ℂ) (2 * Real.pi * (y.2 : ℝ)))
    (by rw [spacePoint_apply_two, him]; norm_num) (e' ▸ hs)
  exact Eq.trans (congrArg Q.viewed (Subtype.ext e')) hv

/-- **Above and below the rectangle of a coupon the cut book is space** at the time of the
coupon. -/
theorem bookPlace_beside (c : Fin P.graph.coupons) {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) = 0)
    (hre : (y.1 : ℂ).re - (P.firstSlot Q.segments c : ℝ) ∈
      Icc (-3 / 8 : ℝ) ((P.graph.size c : ℝ) - 5 / 8))
    (him : 1 / 8 ≤ |(y.1 : ℂ).im| ∧ |(y.1 : ℂ).im| ≤ 1) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots (y.1 : ℂ) 0)) := by
  have e := turnedPoint_zero (w := Q.word) (x := y) ht
  rw [bookPlace_of_fixed Q (Q.layout.totalRamp_of_im (by rw [e]; exact him.1)) (fun k => ?_)
    (by rw [e]; exact Q.layout.pushMove_below c hre him.1), e]
  · have h₁ : (P.firstSlot Q.segments c : ℝ) + P.graph.size c ≤ Q.slots := by
      exact_mod_cast Q.layout.first_add_le c
    have h₂ : (0 : ℝ) ≤ P.firstSlot Q.segments c := Nat.cast_nonneg _
    rw [drawnPlace_eq Q _ (by linarith [hre.2]) (by linarith [hre.1]) him.2, mul_zero]
  · rw [e, ht, strandAt_of_timeDist_le Q.word k (T := 0) (by norm_num [timeDist])]
    refine le_trans (le_trans (by norm_num) him.1) (le_trans (le_of_eq ?_) (abs_im_le_norm _))
    simp

/-- **The long sides of the rectangle of a coupon** are the sides of its box. -/
theorem bookPlace_edge (c : Fin P.graph.coupons) {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {z : ℝ} (hz : |z| = 1)
    (hy : (y.1 : ℂ) = ((P.firstSlot Q.segments c : ℝ) - 3 / 8 +
      u * ((P.graph.size c : ℝ) - 1 / 4) : ℝ) - (z / 8 : ℝ) * I) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) = P.graph.coupon c (u, 1 / 2, z) := by
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  have him : |(y.1 : ℂ).im| = 1 / 8 := by
    rw [hy]
    simp [abs_div, hz]
  have hre : (y.1 : ℂ).re - (P.firstSlot Q.segments c : ℝ) =
      -3 / 8 + u * ((P.graph.size c : ℝ) - 1 / 4) := by
    rw [hy]
    simp
    ring
  rw [bookPlace_beside Q c ht (by rw [hre]; constructor <;> nlinarith [hu.1, hu.2])
    (by rw [him]; norm_num), Q.coupon_eq c _ ⟨hu, by norm_num, abs_le.1 hz.le⟩, drawnCoupon,
    show Real.pi / 4 * (1 - 2 * (1 / 2 : ℝ)) = 0 by ring, hy]

/-- **The column below the middle of a coupon.** -/
theorem bookPlace_column (c : Fin P.graph.coupons) {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : (y.1 : ℂ) = ((P.firstSlot Q.segments c : ℝ) - 3 / 8 +
      ((P.graph.size c : ℝ) - 1 / 4) / 2 : ℝ) - (1 - 7 / 8 * s : ℝ) * I) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots (y.1 : ℂ) 0)) := by
  have hr : (1 : ℝ) ≤ P.graph.size c := Nat.one_le_cast.2 (P.graph.size_pos c)
  refine bookPlace_beside Q c ht ?_ ?_
  · rw [hy]
    simp
    constructor <;> linarith
  · rw [hy]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, I_re, mul_one, mul_zero, zero_sub,
      add_zero, abs_neg]
    rw [abs_of_nonneg (by linarith [hs.2])]
    constructor <;> linarith [hs.1, hs.2]

/-- **The loops about the slots a quarter turn on.** -/
theorem bookPlace_slotLoop (a : Fin Q.slots) {y : page Q.slots × Icc (0 : ℝ) 1}
    (ht : (y.2 : ℝ) = 1 / 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : (y.1 : ℂ) = slotLoop a s) :
    bookPlace Q (cutQuot Q.word Q.layout.rects y) =
      Q.surgery (Knot.stereoInv (spacePoint Q.slots (slotLoop a s) (Real.pi / 2))) := by
  obtain ⟨⟨h₁, h₂, h₃⟩, hd⟩ := DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt_facts a
    (ρ := 1 / 4) (by norm_num) le_rfl hs
  rw [DefectTQFT.SurgeryHQFT.OpenBook.slotLoopAt_quarter] at h₁ h₂ h₃ hd
  have e : turnedPoint Q.word y = ((y.1 : ℂ), (y.2 : ℝ)) := by
    refine Prod.ext (DefectTQFT.SurgeryHQFT.OpenBook.turn_of_nonpos Q.word ?_ _) rfl
    rw [ht]
    norm_num
  rw [bookPlace_eq_drawnPlace Q (Or.inl (by rw [ht]; constructor <;> norm_num)) (fun k => ?_), e,
    hy, drawnPlace_eq Q _ h₁ h₂ h₃, ht]
  · ring_nf
  · rw [e, hy, ht, strandAt_of_timeDist_le Q.word k (T := 1 / 4)
      (by norm_num [timeDist])]
    exact le_trans (by norm_num) (hd _)

end FieldTheoryResults.CutExterior

end
