/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Opened
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnTube
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Quotient

/-!
# The drawn book of a surgery, straightened at the link

A surgery of coefficient zero on the strands of no arc of a drawn book is a quotient of the drawn
book without the open discs of radius `1 / 20` about these strands: the circle about a strand
becomes the core of the new solid torus of its component, read by the direction from the strand.
Away from the discs of radius `1 / 10` the quotient map is the surgery map on the turned page.
Its fibres are the full turns, the outer circle at all times, and the equal offsets on the
circles of one component.

## Main definitions

* `FieldTheoryResults.CutExterior.Layout.linkBook`: the turned page with the discs about the link squeezed.
* `FieldTheoryResults.CutExterior.Layout.linkQuot`: its composite with a surgery along round tubes.

## Main results

* `FieldTheoryResults.CutExterior.Layout.exists_linkBook`: the quotient map and its fibres.
-/

open scoped Manifold ContDiff
open Complex (I)
open Set
open DefectTQFT.SurgeryHQFT.OpenBook
open FieldTheoryResults.SurgeryHQFT (spacePoint drawnPoint drawnLoop)
open Metric (sphere)

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- A point near a drawn strand lies in the strip that the stretch fixes. -/
theorem safe_of_near {q : ℂ} {k : Fin n} {T : ℝ} (h : ‖q - strandAt w k T‖ ≤ 1 / 4) :
    q.re ≤ n - 1 / 2 ∧ -1 ≤ q.re ∧ |q.im| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := strandAt_re_mem w k T
  have h₃ := abs_le.1 (abs_im_strandAt_le w k T)
  have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans h)
  have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans h)
  simp only [Complex.sub_re, Complex.sub_im] at hr hi
  exact ⟨by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- A point of the outer circle is far from the drawn strands. -/
theorem far_of_outer {q : ℂ} (h : ‖q + 9‖ = n + 9) (k : Fin n) (T : ℝ) :
    1 / 4 < ‖q - strandAt w k T‖ :=
  not_le.1 fun h' => (norm_add_nine_lt_of_near_strandAt w h').ne h

/-- Full turns do not change the turned disc. -/
theorem binding_add_int_mul (q : ℂ) (T : ℝ) (j : ℤ) :
    binding n (q, 2 * Real.pi * (T + j)) = binding n (q, 2 * Real.pi * T) := by
  refine Subtype.ext ?_
  simp only [binding, bindingVec, show 2 * Real.pi * (T + j) = 2 * Real.pi * T + j * (2 * Real.pi)
    by ring, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

namespace Layout

variable (L : Layout w)

/-! ### The squeeze -/

/-- Near a strand of no arc the squeeze scales the offset. -/
theorem linkSqueeze_of_near {q : ℂ} {k : Fin n} {T : ℝ} (hk : k ∉ L.arcSlots)
    (h : ‖q - strandAt w k T‖ ≤ 1 / 2) : L.linkSqueeze T q =
      strandAt w k T + (holeScale ‖q - strandAt w k T‖ : ℝ) * (q - strandAt w k T) := by
  rw [linkSqueeze, Finset.sum_eq_single k, if_neg hk]
  · push_cast
    ring
  · intro j _ hj
    split_ifs with hA
    · rfl
    have h₁ := one_le_norm_strandAt_sub w hj T
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (strandAt w j T) q (strandAt w k T)
    rw [norm_sub_rev (strandAt w j T) q] at h₂
    rw [holeScale, holeProfile_of_ge (by linarith), div_self (by linarith), sub_self,
      Complex.ofReal_zero, zero_mul]
  · simp

/-- Away from the strands of no arc the squeeze fixes points. -/
theorem linkSqueeze_of_far {q : ℂ} {T : ℝ}
    (h : ∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖q - strandAt w k T‖) : L.linkSqueeze T q = q := by
  rw [linkSqueeze, Finset.sum_eq_zero, add_zero]
  intro k _
  split_ifs with hk
  · rfl
  · rw [holeScale, holeProfile_of_ge (h k hk), div_self (by linarith [h k hk]), sub_self,
      Complex.ofReal_zero, zero_mul]

/-- The squeeze is periodic in the time. -/
theorem linkSqueeze_add_int (q : ℂ) (T : ℝ) (j : ℤ) :
    L.linkSqueeze (T + j) q = L.linkSqueeze T q := by
  rw [linkSqueeze, linkSqueeze]
  congr 1
  refine Fintype.sum_equiv (Braid.strandPerm w ^ j) _ _ fun k => ?_
  simp only [strandAt_add_int]
  by_cases hk : k ∈ L.arcSlots <;> simp [hk, L.zpow_mem_arcSlots_iff j k]

variable {x : ℂ × ℝ}

/-- The distance from a strand after the squeeze. -/
theorem norm_linkSqueeze_sub (hx : x ∈ L.linkPage) {k : Fin n} (hk : k ∉ L.arcSlots)
    (h : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 2) :
    ‖L.linkSqueeze x.2 x.1 - strandAt w k x.2‖ = holeProfile ‖x.1 - strandAt w k x.2‖ := by
  have h₀ : 0 < ‖x.1 - strandAt w k x.2‖ := by linarith [hx.2 k hk]
  rw [L.linkSqueeze_of_near hk h, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, holeScale, abs_div, abs_norm, abs_of_nonneg (holeProfile_nonneg (hx.2 k hk)),
    div_mul_cancel₀ _ h₀.ne']

/-- The squeeze keeps the discs of radius `1 / 10` about the strands of no arc. -/
theorem linkSqueeze_near_iff (hx : x ∈ L.linkPage) {k : Fin n} (hk : k ∉ L.arcSlots) :
    ‖L.linkSqueeze x.2 x.1 - strandAt w k x.2‖ < 1 / 10 ↔
      ‖x.1 - strandAt w k x.2‖ < 1 / 10 := by
  by_cases hj : ∃ j ∉ L.arcSlots, ‖x.1 - strandAt w j x.2‖ < 1 / 10
  · obtain ⟨j, hjA, hj⟩ := hj
    have e := L.norm_linkSqueeze_sub hx hjA (by linarith)
    have hle := holeProfile_le (d := ‖x.1 - strandAt w j x.2‖)
    rcases eq_or_ne j k with rfl | hne
    · exact iff_of_true (by linarith) hj
    · exact iff_of_false
        (fun h => hne (eq_of_near_strandAt w (q := L.linkSqueeze x.2 x.1) (T := x.2)
            (by linarith) (by linarith)))
        fun h => hne (eq_of_near_strandAt w (q := x.1) (T := x.2) (by linarith) (by linarith))
  · push Not at hj
    rw [L.linkSqueeze_of_far hj]

/-- The squeeze keeps the inside of the disc of the page. -/
theorem norm_linkSqueeze_add_nine_lt (hx : x ∈ L.linkPage) (h : ‖x.1 + 9‖ < n + 9) :
    ‖L.linkSqueeze x.2 x.1 + 9‖ < n + 9 := by
  by_cases hk : ∃ k ∉ L.arcSlots, ‖x.1 - strandAt w k x.2‖ < 1 / 10
  · obtain ⟨k, hkA, hk⟩ := hk
    exact norm_add_nine_lt_of_near_strandAt w
      (((L.linkSqueeze_near_iff hx hkA).2 hk).le.trans (by norm_num))
  · push Not at hk
    rwa [L.linkSqueeze_of_far hk]

/-- Off the circles the squeeze is injective. -/
theorem linkSqueeze_injective {y : ℂ} (hx : x ∈ L.linkPage)
    (hx' : ∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) (hy : (y, x.2) ∈ L.linkPage)
    (e : L.linkSqueeze x.2 x.1 = L.linkSqueeze x.2 y) : x.1 = y := by
  by_cases hk : ∃ k ∉ L.arcSlots, ‖L.linkSqueeze x.2 x.1 - strandAt w k x.2‖ < 1 / 10
  · obtain ⟨k, hkA, hk⟩ := hk
    have h₁ := (L.linkSqueeze_near_iff hx hkA).1 hk
    have h₂ := (L.linkSqueeze_near_iff hy hkA).1 (e ▸ hk)
    dsimp only at h₂
    have hd : ‖x.1 - strandAt w k x.2‖ = ‖y - strandAt w k x.2‖ :=
      strictMono_holeProfile.injective <| by
        rw [← L.norm_linkSqueeze_sub hx hkA (by linarith),
          ← L.norm_linkSqueeze_sub hy hkA (by linarith), e]
    rw [L.linkSqueeze_of_near hkA (by linarith), L.linkSqueeze_of_near hkA (by linarith),
      ← hd] at e
    have hne : (holeScale ‖x.1 - strandAt w k x.2‖ : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos (holeProfile_pos (hx' k hkA)) (by linarith [hx' k hkA])).ne'
    exact sub_left_inj.1 (mul_left_cancel₀ hne (add_left_cancel e))
  · push Not at hk
    have h₁ : ∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖x.1 - strandAt w k x.2‖ := fun k hkA =>
      not_lt.1 fun h => (hk k hkA).not_gt ((L.linkSqueeze_near_iff hx hkA).2 h)
    have h₂ : ∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖y - strandAt w k x.2‖ := fun k hkA =>
      not_lt.1 fun h => (e ▸ hk k hkA).not_gt ((L.linkSqueeze_near_iff hy hkA).2 h)
    rwa [L.linkSqueeze_of_far h₁, L.linkSqueeze_of_far h₂] at e

/-- Off the circles the squeeze reaches every point of the disc off the strands of no arc. -/
theorem exists_linkSqueeze_eq {z : ℂ} {T : ℝ} (hz : ‖z + 9‖ < n + 9)
    (h : ∀ k ∉ L.arcSlots, z ≠ strandAt w k T) :
    ∃ q, (q, T) ∈ L.linkPage ∧ ‖q + 9‖ < n + 9 ∧
      (∀ k ∉ L.arcSlots, 1 / 20 < ‖q - strandAt w k T‖) ∧ L.linkSqueeze T q = z := by
  by_cases hk : ∃ k ∉ L.arcSlots, ‖z - strandAt w k T‖ < 1 / 10
  · obtain ⟨k, hkA, hk⟩ := hk
    have h₀ : 0 < ‖z - strandAt w k T‖ := norm_pos_iff.2 (sub_ne_zero.2 (h k hkA))
    obtain ⟨d, hd, e⟩ := exists_holeProfile_eq h₀
    have hd' : d ≤ 1 / 10 := not_lt.1 fun h' => by
      rw [holeProfile_of_ge h'.le] at e
      linarith
    set o : ℂ := (d / ‖z - strandAt w k T‖ : ℝ) * (z - strandAt w k T) with ho
    have hno : ‖strandAt w k T + o - strandAt w k T‖ = d := by
      rw [add_sub_cancel_left, ho, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) h₀), div_mul_cancel₀ _ h₀.ne']
    have hlt : ‖strandAt w k T + o + 9‖ < n + 9 :=
      norm_add_nine_lt_of_near_strandAt w (k := k) (T := T) (by linarith)
    have hd20 : ∀ j ∉ L.arcSlots, 1 / 20 < ‖strandAt w k T + o - strandAt w j T‖ := fun j _ => by
      rcases eq_or_ne k j with rfl | hj
      · rwa [hno]
      · by_contra h'
        exact hj (eq_of_near_strandAt w (q := strandAt w k T + o) (T := T)
          (by linarith [not_lt.1 h']) (by linarith [not_lt.1 h']))
    refine ⟨_, ⟨hlt.le, fun j hj => (hd20 j hj).le⟩, hlt, hd20, ?_⟩
    rw [L.linkSqueeze_of_near hkA (by linarith), hno, add_sub_cancel_left, ho, ← mul_assoc,
      ← Complex.ofReal_mul, holeScale, e, div_mul_div_cancel₀ (by linarith), div_self h₀.ne']
    simp
  · push Not at hk
    exact ⟨z, ⟨hz.le, fun k hkA => by linarith [hk k hkA]⟩, hz,
      fun k hkA => by linarith [hk k hkA], L.linkSqueeze_of_far hk⟩

/-- The squeeze is continuous off the open discs. -/
theorem continuousOn_linkSqueeze :
    ContinuousOn (fun x : ℂ × ℝ => L.linkSqueeze x.2 x.1) L.linkPage := by
  simp only [linkSqueeze]
  refine continuous_fst.continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
  split_ifs with hk
  · exact continuousOn_const
  have hd : Continuous fun x : ℂ × ℝ => x.1 - strandAt w k x.2 :=
    continuous_fst.sub ((continuous_strandAt w k).comp continuous_snd)
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) hd.continuousOn
  refine ContinuousOn.sub ?_ continuousOn_const
  exact (contDiff_holeProfile.continuous.comp hd.norm).continuousOn.div hd.norm.continuousOn
    fun x hx h0 => by linarith [hx.2 k hk]

/-- The drawn book without the open discs about the link is closed. -/
theorem isClosed_linkPage : IsClosed L.linkPage := by
  refine (isClosed_le (f := fun x : ℂ × ℝ => ‖x.1 + 9‖) (by fun_prop) continuous_const).inter ?_
  change IsClosed {x : ℂ × ℝ | ∀ k ∉ L.arcSlots, 1 / 20 ≤ ‖x.1 - strandAt w k x.2‖}
  rw [ofPred_forall]
  refine isClosed_iInter fun k => ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const
    (continuous_fst.sub ((continuous_strandAt w k).comp continuous_snd)).norm

/-! ### The book -/

/-- **The drawn book straightened at the link**: the page is turned about its outer circle and
the discs about the strands of no arc are squeezed to these strands. -/
def linkBook (x : ℂ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  binding n (L.linkSqueeze x.2 x.1, 2 * Real.pi * x.2)

/-- The straightened book is continuous off the open discs. -/
theorem continuousOn_linkBook : ContinuousOn L.linkBook L.linkPage :=
  (continuous_binding n).comp_continuousOn
    (L.continuousOn_linkSqueeze.prodMk (Continuous.continuousOn (by fun_prop)))

/-- Away from the link the straightened book is the turned page. -/
theorem linkBook_of_far (h : ∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖x.1 - strandAt w k x.2‖) :
    L.linkBook x = binding n (x.1, 2 * Real.pi * x.2) := by
  rw [linkBook, L.linkSqueeze_of_far h]

/-- Over the outer circle the straightened book is the turned page. -/
theorem linkBook_of_outer (h : ‖x.1 + 9‖ = n + 9) :
    L.linkBook x = binding n (x.1, 2 * Real.pi * x.2) :=
  L.linkBook_of_far fun k _ => by linarith [far_of_outer (w := w) h k x.2]

/-- Over the inside of the page the straightened book is a point of space over a page. -/
theorem linkBook_eq_spacePoint (hx : x ∈ L.linkPage) (h : ‖x.1 + 9‖ < n + 9) :
    L.linkBook x = Knot.stereoInv
      (spacePoint n (stretch n (L.linkSqueeze x.2 x.1)) (2 * Real.pi * x.2)) :=
  binding_eq_stereoInv (stretchDen_ne_zero (L.norm_linkSqueeze_add_nine_lt hx h)) _

/-- If the book meets a point of space next to a strand, the squeezed point has the same offset
from a strand at the same time. -/
theorem exists_linkSqueeze_eq_of_linkBook_eq (hx : x ∈ L.linkPage) {l : Fin n}
    (hl : l ∉ L.arcSlots) {v : ℂ} (hv : ‖v‖ ≤ 1 / 10) {T' : ℝ}
    (e : Knot.stereoInv (spacePoint n (strandAt w l T' + v) (2 * Real.pi * T')) = L.linkBook x) :
    ∃ k ∉ L.arcSlots, L.linkSqueeze x.2 x.1 = strandAt w k x.2 + v := by
  have hnear : ‖strandAt w l T' + v - strandAt w l T'‖ ≤ 1 / 4 := by
    rw [add_sub_cancel_left]
    linarith
  obtain ⟨h₁, h₂, h₃⟩ := safe_of_near hnear
  rcases hx.1.lt_or_eq with hlt | heq
  · rw [L.linkBook_eq_spacePoint hx hlt] at e
    have hsq := L.norm_linkSqueeze_add_nine_lt hx hlt
    obtain ⟨e₁, j, hj⟩ := SurgeryHQFT.eq_of_spacePoint_eq (by linarith) (re_stretch_lt hsq)
      (Knot.stereoInv_injective e)
    obtain rfl : T' = x.2 + j := by
      have := Real.pi_pos
      nlinarith
    refine ⟨(Braid.strandPerm w ^ j) l, fun h => hl ((L.zpow_mem_arcSlots_iff j l).1 h), ?_⟩
    rw [← strandAt_add_int]
    exact stretch_injOn hsq (norm_add_nine_lt_of_safe h₁ h₂ h₃)
      (e₁.symm.trans (stretch_of_safe h₁ h₂ h₃).symm)
  · exfalso
    have hax := book_axis_of_outer (w := w) heq x.2
    rw [book_of_outer heq, ← L.linkBook_of_outer heq, ← e] at hax
    exact stereoInv_cyl_axis (by linarith : (strandAt w l T' + v).re < n) _ hax

/-- **The fibres of the book off the circles.** -/
theorem linkBook_eq_iff {y : ℂ × ℝ} (hx : x ∈ L.linkPage)
    (hx' : ∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) (hy : y ∈ L.linkPage) :
    L.linkBook x = L.linkBook y ↔
      x.1 = y.1 ∧ ((∃ j : ℤ, y.2 = x.2 + j) ∨ ‖x.1 + 9‖ = n + 9) := by
  constructor
  · intro e
    rcases hx.1.lt_or_eq with hxl | hxe <;> rcases hy.1.lt_or_eq with hyl | hye
    · rw [L.linkBook_eq_spacePoint hx hxl, L.linkBook_eq_spacePoint hy hyl] at e
      have hsx := L.norm_linkSqueeze_add_nine_lt hx hxl
      have hsy := L.norm_linkSqueeze_add_nine_lt hy hyl
      obtain ⟨e₁, j, hj⟩ := SurgeryHQFT.eq_of_spacePoint_eq (re_stretch_lt hsx).le
        (re_stretch_lt hsy) (Knot.stereoInv_injective e)
      have hT : y.2 = x.2 + ((-j : ℤ) : ℝ) := by
        have := Real.pi_pos
        push_cast
        nlinarith
      refine ⟨L.linkSqueeze_injective hx hx' ?_ ?_, Or.inl ⟨-j, hT⟩⟩
      · refine ⟨hy.1, fun k hk => ?_⟩
        have := hy.2 ((Braid.strandPerm w ^ j) k) fun h => hk ((L.zpow_mem_arcSlots_iff j k).1 h)
        rwa [← strandAt_add_int, hT, Int.cast_neg, neg_add_cancel_right] at this
      · rw [stretch_injOn hsx hsy e₁, hT, L.linkSqueeze_add_int]
    · exfalso
      have hax := book_axis_of_outer (w := w) hye y.2
      rw [book_of_outer hye, ← L.linkBook_of_outer hye, ← e, L.linkBook_eq_spacePoint hx hxl]
        at hax
      exact stereoInv_cyl_axis (re_stretch_lt (L.norm_linkSqueeze_add_nine_lt hx hxl)) _ hax
    · exfalso
      have hax := book_axis_of_outer (w := w) hxe x.2
      rw [book_of_outer hxe, ← L.linkBook_of_outer hxe, e, L.linkBook_eq_spacePoint hy hyl] at hax
      exact stereoInv_cyl_axis (re_stretch_lt (L.norm_linkSqueeze_add_nine_lt hy hyl)) _ hax
    · rw [L.linkBook_of_outer hxe, L.linkBook_of_outer hye, ← book_of_outer (w := w) hxe,
        ← book_of_outer (w := w) hye] at e
      exact ⟨eq_of_book_eq_of_outer hxe hye e, Or.inr hxe⟩
  · rintro ⟨h₁, ⟨j, hj⟩ | h⟩
    · rw [linkBook, linkBook, ← h₁, hj, L.linkSqueeze_add_int, binding_add_int_mul]
    · rw [L.linkBook_of_outer h, L.linkBook_of_outer (h₁ ▸ h), ← book_of_outer (w := w) h,
        ← book_of_outer (w := w) (h₁ ▸ h), ← h₁, book_outer_time h]

/-! ### The link -/

variable {m : ℕ} {f : Fin m → Fin n} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- The drawn link at the time that an angle gives. -/
theorem link_eq_spacePoint (hlink : ∀ c t, K c t = drawnLoop w (f c) t) (c : Fin m) (u : ℝ) :
    K c u = spacePoint n
      (strandAt w (f c) (Function.minimalPeriod (Braid.strandPerm w) (f c) * u / (2 * Real.pi)))
      (2 * Real.pi * (Function.minimalPeriod (Braid.strandPerm w) (f c) * u / (2 * Real.pi))) := by
  rw [hlink, drawnLoop, strandAt, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]

variable (hlink : ∀ c t, K c t = drawnLoop w (f c) t)
  (hcover : ∀ k, k ∉ L.arcSlots ↔ ∃ c, (Braid.strandPerm w).SameCycle (f c) k)

include hlink hcover in
/-- Off the circles the book avoids the link. -/
theorem linkBook_mem_complement (hx : x ∈ L.linkPage)
    (hx' : ∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) :
    L.linkBook x ∈ K.toSphere.complement := by
  refine (K.toSphere.mem_complement _).2 fun c u e => ?_
  change Knot.stereoInv (K c u) = _ at e
  rw [link_eq_spacePoint hlink] at e
  obtain ⟨k, hk, h⟩ := L.exists_linkSqueeze_eq_of_linkBook_eq hx
    ((hcover _).2 ⟨c, .refl _ _⟩) (v := 0) (by simp) (by rwa [add_zero])
  have hn : ‖L.linkSqueeze x.2 x.1 - strandAt w k x.2‖ = 0 := by simp [h]
  have hd := (L.linkSqueeze_near_iff hx hk).1 (by linarith)
  rw [L.norm_linkSqueeze_sub hx hk (by linarith)] at hn
  linarith [holeProfile_pos (hx' k hk)]

include hlink hcover in
/-- **Off the circles the book covers the complement of the link.** -/
theorem exists_linkBook_eq {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ K.toSphere.complement) : ∃ x ∈ L.linkPage,
      (∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) ∧ L.linkBook x = y := by
  by_cases hax : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 ∧ (y : EuclideanSpace ℝ (Fin 4)) 1 = 0
  · obtain ⟨p, hp, e⟩ := exists_book_eq_of_axis (w := w) hax.1 hax.2
    have hfar : ∀ k ∉ L.arcSlots, 1 / 20 < ‖((p, 0) : ℂ × ℝ).1 - strandAt w k 0‖ := fun k _ => by
      linarith [far_of_outer (w := w) hp k 0]
    refine ⟨(p, 0), ⟨hp.le, fun k hk => (hfar k hk).le⟩, hfar, ?_⟩
    rw [L.linkBook_of_outer hp, ← book_of_outer (w := w) hp, e]
  have hpole : y ≠ Knot.spherePole := fun h => hax (by simp [h, Knot.spherePole])
  obtain ⟨x, rfl⟩ : y ∈ range Knot.stereoInv :=
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hpole⟩
  have hx : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h
    push Not at h
    refine hax ⟨?_, ?_⟩ <;> simp [Knot.stereoInv_apply, h.1, h.2]
  obtain ⟨z, t, hzn, -, rfl⟩ := Braid.Straighten.exists_cylMap_eq (n := n) one_pos 0 x hx
  simp only [Braid.Straighten.cylMap, div_one] at hy ⊢
  obtain ⟨q, hq, rfl⟩ := exists_stretch_eq hzn
  have hne : ∀ k ∉ L.arcSlots, q ≠ strandAt w k t := by
    intro k hk rfl
    obtain ⟨c, i, hi⟩ := (hcover k).1 hk
    refine (K.toSphere.mem_complement _).1 hy c
      (2 * Real.pi * (t + i) / Function.minimalPeriod (Braid.strandPerm w) (f c))
      (congrArg Knot.stereoInv ?_)
    have hN : (Function.minimalPeriod (Braid.strandPerm w) (f c) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.Injective.mem_periodicPts (Braid.strandPerm w).injective _)).ne'
    obtain ⟨h₁, h₂, h₃⟩ := safe_of_near (w := w) (q := strandAt w k t) (k := k) (T := t) (by simp)
    rw [link_eq_spacePoint hlink, mul_div_cancel₀ _ hN,
      mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0), strandAt_add_int, hi,
      stretch_of_safe h₁ h₂ h₃, mul_add, show 2 * Real.pi * (i : ℝ) = i * (2 * Real.pi) by ring,
      SurgeryHQFT.spacePoint_add_int_mul]
    rfl
  obtain ⟨p, hp, hp', hp'', e⟩ := L.exists_linkSqueeze_eq hq hne
  refine ⟨(p, t), hp, hp'', ?_⟩
  rw [L.linkBook_eq_spacePoint hp hp', e]
  rfl

/-! ### The map to the manifold -/

variable {M : Type*}

/-- **The drawn book in the result of a surgery**: on a circle about a strand of the link the
core of the new solid torus of its component, elsewhere the surgery map on the book. -/
def linkQuot (f : Fin m → Fin n) (σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (h : Fin m → ℝ × ℂ → M) (x : ℂ × ℝ) : M :=
  open scoped Classical in
  if hx : ∃ p : Fin m × Fin n, (Braid.strandPerm w).SameCycle (f p.1) p.2 ∧
      ‖x.1 - strandAt w p.2 x.2‖ ≤ 1 / 20 then
    h hx.choose.1 (-Complex.arg (slotDir (x.1 - strandAt w hx.choose.2 x.2)), 0)
  else σ₀ (L.linkBook x)

variable {σ₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {h : Fin m → ℝ × ℂ → M}

include hcover in
/-- Off the circles about the link the map is the surgery map on the book. -/
theorem linkQuot_of_off (hx : ∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖) :
    L.linkQuot f σ₀ h x = σ₀ (L.linkBook x) :=
  dif_neg fun ⟨p, hp, hd⟩ => (hx p.2 ((hcover _).2 ⟨p.1, hp⟩)).not_ge hd

variable (huniq : ∀ c c', (Braid.strandPerm w).SameCycle (f c) (f c') → c = c')

include huniq in
/-- On a circle about the link the map is the core of the new solid torus. -/
theorem linkQuot_of_hole {c : Fin m} {k : Fin n} (hc : (Braid.strandPerm w).SameCycle (f c) k)
    (hk : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20) :
    L.linkQuot f σ₀ h x = h c (-Complex.arg (slotDir (x.1 - strandAt w k x.2)), 0) := by
  have hx : ∃ p : Fin m × Fin n, (Braid.strandPerm w).SameCycle (f p.1) p.2 ∧
      ‖x.1 - strandAt w p.2 x.2‖ ≤ 1 / 20 := ⟨(c, k), hc, hk⟩
  obtain ⟨h₁, h₂⟩ := hx.choose_spec
  have e : hx.choose.2 = k := eq_of_near_strandAt w (q := x.1) (T := x.2)
      (by linarith) (by linarith)
  have ec : hx.choose.1 = c := huniq _ _ (h₁.trans (by rw [e]; exact hc.symm))
  rw [linkQuot, dif_pos hx, ec, e]

variable [TopologicalSpace M] {T₁ : Knot.Tube K} {ε : ℝ} {s : Fin m → ℤ}
  (hT₁ : ∀ c (u : ℝ) (z : ℂ), T₁ c (u, z) = spacePoint n
      (strandAt w (f c) (Function.minimalPeriod (Braid.strandPerm w) (f c) * u / (2 * Real.pi)) +
        (tubeScale ε z : ℂ) * (-I * starRingEnd ℂ z))
      (2 * Real.pi * (Function.minimalPeriod (Braid.strandPerm w) (f c) * u / (2 * Real.pi))))
  (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
  (hemb : Topology.IsOpenEmbedding fun y : K.toSphere.complement => σ₀ y)
  (hh : ∀ c, Continuous (h c))
  (hglue : ∀ (c : Fin m) (y : K.toSphere.complement) (t u θ : ℝ),
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₁.toSphere c (θ + (s c : ℝ) * t,
      Complex.exp ((u : ℂ) + ((-t : ℝ) : ℂ) * I)) →
    σ₀ y = h c (t, Complex.exp ((u : ℂ) + (θ : ℂ) * I)))

omit [TopologicalSpace M] in
include hT₁ hε in
/-- Near a circle the book runs in the round tube. -/
theorem linkBook_near_eq (hx : x ∈ L.linkPage) {c : Fin m} {k : Fin n} (hkA : k ∉ L.arcSlots)
    {i : ℤ} (hi : (Braid.strandPerm w ^ i) (f c) = k)
    (hk : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 10)
    (hg : holeProfile ‖x.1 - strandAt w k x.2‖ ≤ ε / 4) :
    L.linkBook x = T₁.toSphere c
      (2 * Real.pi * (x.2 + i) / Function.minimalPeriod (Braid.strandPerm w) (f c),
        tubeRadius ε (holeProfile ‖x.1 - strandAt w k x.2‖) *
          slotDir (x.1 - strandAt w k x.2)) := by
  set o := x.1 - strandAt w k x.2 with ho
  set g := holeProfile ‖o‖ with hgdef
  have ho0 : o ≠ 0 := fun e => by
    have := hx.2 k hkA
    rw [← ho, e, norm_zero] at this
    linarith
  have hlt : ‖x.1 + 9‖ < n + 9 := norm_add_nine_lt_of_near_strandAt w (hk.trans (by norm_num))
  obtain ⟨h₁, h₂, h₃⟩ := safe_of_near (w := w) (q := L.linkSqueeze x.2 x.1) (k := k) (T := x.2) (by
    rw [L.norm_linkSqueeze_sub hx hkA (by linarith)]
    linarith [holeProfile_le (d := ‖x.1 - strandAt w k x.2‖)])
  have hN : (Function.minimalPeriod (Braid.strandPerm w) (f c) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (Braid.strandPerm w).injective _)).ne'
  rw [L.linkBook_eq_spacePoint hx hlt, stretch_of_safe h₁ h₂ h₃,
    L.linkSqueeze_of_near hkA (by linarith)]
  show _ = Knot.stereoInv (T₁ c _)
  rw [hT₁, mul_div_cancel₀ _ hN, mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0),
    strandAt_add_int, hi, mul_add, show 2 * Real.pi * (i : ℝ) = i * (2 * Real.pi) by ring,
    SurgeryHQFT.spacePoint_add_int_mul]
  have e := tubeScale_tubeRadius hε (holeProfile_nonneg (hx.2 k hkA)) hg (norm_slotDir ho0)
  rw [← ho, map_mul, Complex.conj_ofReal, mul_left_comm (-I), ← mul_assoc, ← Complex.ofReal_mul,
    e, slotDir, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_conj,
    Complex.conj_ofReal, holeScale]
  congr 2
  push_cast
  linear_combination ((holeProfile ‖o‖ : ℂ) * o / (‖o‖ : ℂ)) * Complex.I_mul_I

/-- The book near a circle, read in the new solid torus. -/
def linkNearMap (ε : ℝ) (h : Fin m → ℝ × ℂ → M) (s : Fin m → ℤ) (N : ℝ) (c : Fin m) (k : Fin n)
    (i : ℤ) (x : ℂ × ℝ) : M :=
  h c (-Complex.arg (slotDir (x.1 - strandAt w k x.2)),
    (tubeRadius ε (holeProfile ‖x.1 - strandAt w k x.2‖) : ℂ) *
      Complex.exp (((2 * Real.pi * (x.2 + i) / N : ℝ) : ℂ) * I) *
      slotDir (x.1 - strandAt w k x.2) ^ s c)

omit [TopologicalSpace M] in
include hlink hcover huniq hT₁ hε hglue in
/-- Near a circle the map is read in the new solid torus. -/
theorem linkQuot_eq_linkNearMap (hx : x ∈ L.linkPage) {c : Fin m} {k : Fin n} {i : ℤ}
    (hi : (Braid.strandPerm w ^ i) (f c) = k) (hk : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 10)
    (hg : holeProfile ‖x.1 - strandAt w k x.2‖ ≤ ε / 4) :
    L.linkQuot f σ₀ h x = linkNearMap (w := w) ε h s
      (Function.minimalPeriod (Braid.strandPerm w) (f c)) c k i x := by
  have hkA : k ∉ L.arcSlots := (hcover k).2 ⟨c, i, hi⟩
  rcases (hx.2 k hkA).lt_or_eq with hd | hd
  · have hoff : ∀ j ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w j x.2‖ := fun j _ => by
      rcases eq_or_ne k j with rfl | hj
      · exact hd
      · by_contra h'
        exact hj (eq_of_near_strandAt w (q := x.1) (T := x.2)
            (by linarith [not_lt.1 h']) (by linarith [not_lt.1 h']))
    set o := x.1 - strandAt w k x.2 with ho
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hd; norm_num at hd
    set g := holeProfile ‖o‖ with hgdef
    have hgpos : 0 < g := holeProfile_pos hd
    have hρ : 0 < tubeRadius ε g := by
      have : 0 < ε ^ 2 - 2 * g ^ 2 := by nlinarith
      rw [tubeRadius]
      positivity
    set N : ℝ := ((Function.minimalPeriod (Braid.strandPerm w) (f c) : ℕ) : ℝ) with hN
    set u := 2 * Real.pi * (x.2 + i) / N with hu
    rw [L.linkQuot_of_off hcover hoff, linkNearMap]
    simp only [← ho, ← hgdef]
    set e := slotDir o with he
    have harg := exp_arg_slotDir ho0
    rw [← he] at harg
    refine (hglue c ⟨L.linkBook x, L.linkBook_mem_complement hlink hcover hx hoff⟩
      (-Complex.arg e) (Real.log (tubeRadius ε g)) (u - (s c : ℝ) * -Complex.arg e) ?_).trans ?_
    · rw [sub_add_cancel, neg_neg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, harg]
      exact L.linkBook_near_eq hT₁ hε hx hkA hi hk hg
    · congr 2
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ, mul_assoc,
        show ((u - (s c : ℝ) * -Complex.arg e : ℝ) : ℂ) * I =
          (u : ℂ) * I + (s c : ℂ) * ((Complex.arg e : ℂ) * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, harg]
  · rw [L.linkQuot_of_hole huniq ⟨i, hi⟩ hd.ge, linkNearMap]
    simp only [← hd, holeProfile_self, tubeRadius, zero_div, Complex.ofReal_zero, zero_mul]

include hlink hcover huniq hT₁ hε hε' hemb hh hglue in
/-- The map is continuous up to the circles. -/
theorem continuousOn_linkQuot [T2Space M] : ContinuousOn (L.linkQuot f σ₀ h) L.linkPage := by
  obtain ⟨d, hd, hdε⟩ := exists_holeProfile_eq (by linarith : 0 < ε / 4)
  have hd' : d ≤ 1 / 10 := not_lt.1 fun hlt => by
    rw [holeProfile_of_ge hlt.le] at hdε
    linarith
  set C : Option {k : Fin n // k ∉ L.arcSlots} → Set (ℂ × ℝ) := fun o => o.elim
    (L.linkPage ∩ {x | ∀ k : {k : Fin n // k ∉ L.arcSlots}, d ≤ ‖x.1 - strandAt w k x.2‖})
    fun k => L.linkPage ∩ {x | ‖x.1 - strandAt w k x.2‖ ≤ d} with hC
  have hcov : L.linkPage = ⋃ o, C o := by
    ext x
    simp only [mem_iUnion, Option.exists, hC, Option.elim_none, Option.elim_some, mem_inter_iff,
      mem_ofPred_eq]
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) fun ⟨k, h⟩ => h.1⟩
    by_cases h' : ∀ k : {k : Fin n // k ∉ L.arcSlots}, d ≤ ‖x.1 - strandAt w k x.2‖
    · exact Or.inl ⟨hx, h'⟩
    · push Not at h'
      obtain ⟨k, hk⟩ := h'
      exact Or.inr ⟨k, hx, hk.le⟩
  have hdist : ∀ k : Fin n, Continuous fun x : ℂ × ℝ => ‖x.1 - strandAt w k x.2‖ := fun k =>
    (continuous_fst.sub ((continuous_strandAt w k).comp continuous_snd)).norm
  rw [hcov]
  refine (locallyFinite_of_finite C).continuousOn_iUnion (fun o => ?_) fun o => ?_
  · cases o with
    | none =>
      refine L.isClosed_linkPage.inter ?_
      rw [ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le continuous_const (hdist k)
    | some k => exact L.isClosed_linkPage.inter (isClosed_le (hdist k) continuous_const)
  cases o with
  | none =>
    have hσ : ContinuousOn σ₀ (K.toSphere.complement : Set _) :=
      continuousOn_iff_continuous_domRestrict.2 hemb.continuous
    refine (hσ.comp (L.continuousOn_linkBook.mono inter_subset_left) fun x hx => ?_).congr
      fun x hx => ?_
    · exact L.linkBook_mem_complement hlink hcover hx.1 fun k hk => hd.trans_le (hx.2 ⟨k, hk⟩)
    · exact L.linkQuot_of_off hcover fun k hk => hd.trans_le (hx.2 ⟨k, hk⟩)
  | some k =>
    obtain ⟨c, i, hi⟩ := (hcover k).1 k.2
    have hA : ∀ x ∈ C (some k), holeProfile ‖x.1 - strandAt w k x.2‖ ≤ ε / 4 := fun x hx =>
      hdε ▸ strictMono_holeProfile.monotone hx.2
    refine ContinuousOn.congr ?_ fun x hx => L.linkQuot_eq_linkNearMap hlink hcover huniq hT₁ hε
      hglue hx.1 hi (le_trans hx.2 hd') (hA x hx)
    have hne : ∀ x ∈ C (some k), x.1 - strandAt w k x.2 ≠ 0 := fun x hx e => by
      have := hx.1.2 k k.2
      rw [e, norm_zero] at this
      linarith
    have hdir : ContinuousOn (fun x : ℂ × ℝ => slotDir (x.1 - strandAt w k x.2)) (C (some k)) :=
      continuousOn_slotDir.comp
        (continuous_fst.sub ((continuous_strandAt w k).comp continuous_snd)).continuousOn hne
    have hdir0 : ∀ x ∈ C (some k), slotDir (x.1 - strandAt w k x.2) ≠ 0 := fun x hx e => by
      simpa [e] using norm_slotDir (hne x hx)
    refine continuousOn_solidTorus (hh _)
      (fun a z => periodic_solidTorus T₁.toSphere _ (hh _) (g := σ₀) (hglue _) a z) hdir ?_ hdir0
    refine (ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))).mul
      (hdir.zpow₀ _ fun x hx => Or.inl (hdir0 x hx))
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    have hg : Continuous fun x : ℂ × ℝ => holeProfile ‖x.1 - strandAt w k x.2‖ :=
      contDiff_holeProfile.continuous.comp (hdist k)
    refine hg.continuousOn.div (Continuous.continuousOn (by fun_prop)) fun x hx => ?_
    have h1 := holeProfile_nonneg (hx.1.2 k k.2)
    exact (Real.sqrt_pos.2 (by nlinarith [hA x hx])).ne'

include hlink hcover huniq hglue hh in
/-- Every point of the manifold is a point of the drawn book. -/
theorem exists_linkQuot_eq [T2Space M]
    (hcov : (range (fun y : K.toSphere.complement => σ₀ y) ∪ ⋃ c, range (h c)) = univ) (y : M) :
    ∃ x ∈ L.linkPage, L.linkQuot f σ₀ h x = y := by
  have hout : ∀ z : K.toSphere.complement, ∃ x ∈ L.linkPage, L.linkQuot f σ₀ h x = σ₀ z := by
    intro z
    obtain ⟨x, hx, hx', e⟩ := L.exists_linkBook_eq hlink hcover z.2
    exact ⟨x, hx, by rw [L.linkQuot_of_off hcover hx', e]⟩
  rcases hcov.ge (mem_univ y) with ⟨z, rfl⟩ | hy
  · exact hout z
  obtain ⟨c, hy⟩ := mem_iUnion.1 hy
  obtain ⟨⟨a, z⟩, rfl⟩ := hy
  rcases eq_or_ne z 0 with rfl | hz
  · set o : ℂ := (1 / 20 : ℝ) * (-I) * Complex.exp ((a : ℂ) * I) with ho
    have hno : ‖o‖ = 1 / 20 := by
      rw [ho, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real]
      norm_num
    have hdir : slotDir o = Complex.exp (((-a : ℝ) : ℂ) * I) := by
      rw [slotDir, hno, ho, map_mul, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      field_simp
      linear_combination (-1 : ℂ) * Complex.I_mul_I
    have ho0 : o ≠ 0 := fun e => by rw [e, norm_zero] at hno; norm_num at hno
    obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((exp_arg_slotDir ho0).trans hdir)
    have hj' : -Complex.arg (slotDir o) = a + (-j : ℤ) * (2 * Real.pi) := by
      have := congrArg Complex.im hj
      simp at this
      push_cast
      linarith
    have hd : ‖(strandAt w (f c) 0 + o) - strandAt w (f c) 0‖ = 1 / 20 := by
      rw [add_sub_cancel_left, hno]
    refine ⟨(strandAt w (f c) 0 + o, 0), ⟨(norm_add_nine_lt_of_near_strandAt w (k := f c)
      (T := 0) (by linarith)).le, fun k _ => ?_⟩, ?_⟩
    · rcases eq_or_ne (f c) k with rfl | hk
      · exact hd.ge
      · by_contra h'
        exact hk (eq_of_near_strandAt w (q := strandAt w (f c) 0 + o) (T := 0)
          (by linarith [not_le.1 h']) (by linarith [not_le.1 h']))
    rw [L.linkQuot_of_hole huniq (Equiv.Perm.SameCycle.refl _ (f c)) hd.le, add_sub_cancel_left,
      hj']
    exact (Function.Periodic.int_mul (f := fun b => h c (b, 0))
      (fun b => periodic_solidTorus T₁.toSphere c (hh c) (hglue c) b 0) (-j)) a
  · obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, z = Complex.exp ((u : ℂ) + (θ : ℂ) * I) :=
      ⟨Real.log ‖z‖, Complex.arg z, by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hz),
          Complex.norm_mul_exp_arg_mul_I]⟩
    rw [← hglue c ⟨T₁.toSphere c (θ + (s c : ℝ) * a, Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)),
      T₁.toSphere.mem_complement c _ (Complex.exp_ne_zero _)⟩ a u θ rfl]
    exact hout _

include hlink hcover huniq hemb in
/-- **The fibres of the map.** -/
theorem linkQuot_eq_iff {y : ℂ × ℝ}
    (hinj : ∀ (i j : Fin m) (t t' : ℝ) (z z' : ℂ), h i (t, z) = h j (t', z') →
      i = j ∧ z = z' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi))
    (hcore : ∀ (i : Fin m) (t : ℝ), h i (t, 0) ∉ range fun y : K.toSphere.complement => σ₀ y)
    (hx : x ∈ L.linkPage) (hy : y ∈ L.linkPage) :
    L.linkQuot f σ₀ h x = L.linkQuot f σ₀ h y ↔
      (x.1 = y.1 ∧ ((∃ j : ℤ, y.2 = x.2 + j) ∨ ‖x.1 + 9‖ = n + 9)) ∨
        ∃ k k', k ∉ L.arcSlots ∧ (Braid.strandPerm w).SameCycle k k' ∧
          ‖x.1 - strandAt w k x.2‖ = 1 / 20 ∧
          x.1 - strandAt w k x.2 = y.1 - strandAt w k' y.2 := by
  have hne : ∀ {a b : ℂ × ℝ} {c : Fin m} {k : Fin n}, (Braid.strandPerm w).SameCycle (f c) k →
      ‖a.1 - strandAt w k a.2‖ ≤ 1 / 20 → b ∈ L.linkPage →
      (∀ j ∉ L.arcSlots, 1 / 20 < ‖b.1 - strandAt w j b.2‖) →
      L.linkQuot f σ₀ h a ≠ L.linkQuot f σ₀ h b := fun hc hk hb hb' e => by
    rw [L.linkQuot_of_hole huniq hc hk, L.linkQuot_of_off hcover hb'] at e
    exact hcore _ _ ⟨⟨_, L.linkBook_mem_complement hlink hcover hb hb'⟩, e.symm⟩
  by_cases hxk : ∀ k ∉ L.arcSlots, 1 / 20 < ‖x.1 - strandAt w k x.2‖
  · by_cases hyk : ∀ k ∉ L.arcSlots, 1 / 20 < ‖y.1 - strandAt w k y.2‖
    · rw [L.linkQuot_of_off hcover hxk, L.linkQuot_of_off hcover hyk, or_iff_left
        fun ⟨k, _, hk, _, hd, _⟩ => (hxk k hk).ne' hd, ← L.linkBook_eq_iff hx hxk hy]
      exact ⟨fun e => congrArg Subtype.val (hemb.injective
        (a₁ := ⟨_, L.linkBook_mem_complement hlink hcover hx hxk⟩)
        (a₂ := ⟨_, L.linkBook_mem_complement hlink hcover hy hyk⟩) e), fun e => by rw [e]⟩
    · push Not at hyk
      obtain ⟨k, hk, hd⟩ := hyk
      obtain ⟨c, hc⟩ := (hcover k).1 hk
      refine iff_of_false (hne hc hd hx hxk).symm ?_
      rintro (⟨h₁, ⟨j, hj⟩ | h₁'⟩ | ⟨l, l', hl, -, hl', -⟩)
      · have := hxk ((Braid.strandPerm w ^ j) k) fun h => hk ((L.zpow_mem_arcSlots_iff j k).1 h)
        rw [h₁, ← strandAt_add_int, ← hj] at this
        linarith
      · rw [h₁] at h₁'
        linarith [far_of_outer (w := w) h₁' k y.2]
      · exact (hxk l hl).ne' hl'
  push Not at hxk
  obtain ⟨k, hk, hd⟩ := hxk
  obtain ⟨c, hc⟩ := (hcover k).1 hk
  have hdx : ‖x.1 - strandAt w k x.2‖ = 1 / 20 := le_antisymm hd (hx.2 k hk)
  constructor
  · intro e
    by_cases hyk : ∀ l ∉ L.arcSlots, 1 / 20 < ‖y.1 - strandAt w l y.2‖
    · exact absurd e (hne hc hd hy hyk)
    push Not at hyk
    obtain ⟨k', hk', hd'⟩ := hyk
    obtain ⟨c', hc'⟩ := (hcover k').1 hk'
    rw [L.linkQuot_of_hole huniq hc hd, L.linkQuot_of_hole huniq hc' hd'] at e
    obtain ⟨hcc, -, j, hj⟩ := hinj _ _ _ _ _ _ e
    have hdy : ‖y.1 - strandAt w k' y.2‖ = 1 / 20 := le_antisymm hd' (hy.2 k' hk')
    set o := x.1 - strandAt w k x.2
    set o' := y.1 - strandAt w k' y.2
    have ho : o ≠ 0 := fun e => by rw [e, norm_zero] at hdx; norm_num at hdx
    have ho' : o' ≠ 0 := fun e => by rw [e, norm_zero] at hdy; norm_num at hdy
    refine Or.inr ⟨k, k', hk, hc.symm.trans (hcc ▸ hc'), hdx,
      eq_of_slotDir_eq ho (hdx.trans hdy.symm) ?_⟩
    rw [← exp_arg_slotDir ho, ← exp_arg_slotDir ho', Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-j, ?_⟩
    have : Complex.arg (slotDir o) = Complex.arg (slotDir o') + ((-j : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      linarith
    rw [this]
    push_cast
    ring
  · intro e
    obtain ⟨l, hl, e'⟩ : ∃ l, (Braid.strandPerm w).SameCycle (f c) l ∧
        x.1 - strandAt w k x.2 = y.1 - strandAt w l y.2 := by
      rcases e with ⟨h₁, ⟨j, hj⟩ | h₁'⟩ | ⟨l, l', hl, hll, hl', e⟩
      · exact ⟨(Braid.strandPerm w ^ (-j)) k, Equiv.Perm.sameCycle_zpow_right.2 hc, by
          rw [h₁, hj, strandAt_add_int, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel,
            zpow_zero, Equiv.Perm.one_apply]⟩
      · linarith [far_of_outer (w := w) h₁' k x.2]
      · obtain rfl : k = l := eq_of_near_strandAt w (q := x.1) (T := x.2)
          (by linarith) (by linarith)
        exact ⟨l', hc.trans hll, e⟩
    rw [L.linkQuot_of_hole huniq hc hd, L.linkQuot_of_hole huniq hl (e' ▸ hd), e']

end Layout

/-- **The drawn book of a surgery on the strands of no arc**, straightened at the link. -/
theorem Layout.exists_linkBook (L : Layout w) {m : ℕ} {f : Fin m → Fin n}
    {link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hlink : ∀ c (s : ℝ), link c s = spacePoint n
      (drawnPoint w (f c) (Function.minimalPeriod (Braid.strandPerm w) (f c) * s))
      (Function.minimalPeriod (Braid.strandPerm w) (f c) * s))
    (hcover : ∀ k, k ∉ L.arcSlots ↔ ∃ c, (Braid.strandPerm w).SameCycle (f c) k)
    (huniq : ∀ c c', (Braid.strandPerm w).SameCycle (f c) (f c') → c = c')
    {tube : Knot.Tube link.toSphere}
    (hframe : ∀ c, (tube.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c)))
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [IsManifold I' ∞ M] {o : Manifold.Orientation I' M}
    {σ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) tube 0 1 o σ) :
    ∃ Ω : C(L.linkPage, M), Function.Surjective Ω ∧
      (∀ x : L.linkPage, (∀ k ∉ L.arcSlots, 1 / 10 ≤ ‖x.1.1 - strandAt w k x.1.2‖) →
        Ω x = σ (binding n (x.1.1, 2 * Real.pi * x.1.2))) ∧
      ∀ x y : L.linkPage, Ω x = Ω y ↔
        (x.1.1 = y.1.1 ∧ ((∃ j : ℤ, y.1.2 = x.1.2 + j) ∨ ‖x.1.1 + 9‖ = n + 9)) ∨
          ∃ k k', k ∉ L.arcSlots ∧ (Braid.strandPerm w).SameCycle k k' ∧
            ‖x.1.1 - strandAt w k x.1.2‖ = 1 / 20 ∧
            x.1.1 - strandAt w k x.1.2 = y.1.1 - strandAt w k' y.1.2 := by
  have hlink' : ∀ c t, link c t = drawnLoop w (f c) t := hlink
  obtain ⟨T₀, ε, hε, hε', hT₀o, hT₀lk, hT₀⟩ :=
    SurgeryHQFT.exists_drawnTube huniq hlink' (δ := 1 / 10) (by norm_num)
  set N : Fin m → ℝ := fun c => ((Function.minimalPeriod (Braid.strandPerm w) (f c) : ℕ) : ℝ)
    with hN
  have hdisc : ∀ c u (ζ : ℂ), Braid.ClosedBraid.pageDisc (link c) (N c) (u, ζ) = spacePoint n
      (strandAt w (f c) (N c * u / (2 * Real.pi)) + -I * starRingEnd ℂ ζ)
      (2 * Real.pi * (N c * u / (2 * Real.pi))) := fun c u ζ => by
    rw [Braid.ClosedBraid.pageDisc, Layout.link_eq_spacePoint hlink', hN,
      mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), spacePoint, spacePoint,
      ← Braid.ClosedBraid.cyl_add]
    congr 1
    apply Prod.ext <;> simp [Braid.ClosedBraid.pagePos] <;> ring
  set T₁ : Knot.Tube link := T₀.squash (fun _ => 1) fun _ => zero_le_one with hT₁def
  have hT₁ : ∀ c u z, T₁ c (u, z) = spacePoint n
      (strandAt w (f c) (N c * u / (2 * Real.pi)) + (tubeScale ε z : ℂ) * (-I * starRingEnd ℂ z))
      (2 * Real.pi * (N c * u / (2 * Real.pi))) := fun c u z => by
    rw [show T₁ c (u, z) = T₀ c (u, Knot.radialShrink 1 z) from rfl, hT₀, univBall_squash hε,
      hdisc, map_mul, Complex.conj_ofReal, mul_left_comm (-I)]
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing hσ T₀.toSphere hT₀o
    (fun c => (hframe c).trans (hT₀lk c).symm) T₁.toSphere fun c y => rfl
  obtain ⟨hT2, -, h, r, s, hemb, -, -, hhs, -, hcov, hdet, hglue, hinj, hcore⟩ := hσ₀
  have hh : ∀ c, Continuous (h c) := fun c => (hhs c).continuous
  have hglue' : ∀ (c : Fin m) (y : link.toSphere.complement) (a u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T₁.toSphere c (θ + (s c : ℝ) * a,
        Complex.exp ((u : ℂ) + ((-a : ℝ) : ℂ) * I)) →
      σ₀ y = h c (a, Complex.exp ((u : ℂ) + (θ : ℂ) * I)) := fun c y a u θ hy => by
    refine hglue c y a u θ ?_
    have hr : r c = -1 := by
      have := hdet c
      simp only [Pi.zero_apply, Pi.one_apply] at this
      linarith
    rw [hy, hr]
    simp
  refine ⟨⟨fun x => L.linkQuot f σ₀ h x, (L.continuousOn_linkQuot hlink' hcover huniq hT₁ hε hε'
    hemb hh hglue').comp_continuous continuous_subtype_val fun x => x.2⟩, fun y => ?_,
    fun x hx => ?_, fun x y => L.linkQuot_eq_iff hlink' hcover huniq hemb hinj hcore x.2 y.2⟩
  · obtain ⟨x, hx, e⟩ := L.exists_linkQuot_eq hlink' hcover huniq hh hglue' hcov y
    exact ⟨⟨x, hx⟩, e⟩
  show L.linkQuot f σ₀ h x.1 = _
  rw [L.linkQuot_of_off hcover fun k hk => lt_of_lt_of_le (by norm_num) (hx k hk),
    ← L.linkBook_of_far hx]
  refine hagree _ fun c z e => ?_
  obtain ⟨u, ζ⟩ := z
  change Knot.stereoInv (T₀ c (u, ζ)) = _ at e
  rw [hT₀, hdisc] at e
  have hv := (OpenPartialHomeomorph.univBall (0 : ℂ) ε).map_source
    (show ζ ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ε).source by simp)
  rw [OpenPartialHomeomorph.univBall_target _ hε, Metric.mem_ball, dist_zero_right] at hv
  set v := -I * starRingEnd ℂ (OpenPartialHomeomorph.univBall (0 : ℂ) ε ζ) with hv'
  have hnv : ‖v‖ < 1 / 10 := by
    rw [hv', norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]
    linarith
  obtain ⟨k, hk, h'⟩ := L.exists_linkSqueeze_eq_of_linkBook_eq x.2
    ((hcover _).2 ⟨c, .refl _ _⟩) hnv.le e
  rw [L.linkSqueeze_of_far hx] at h'
  have := hx k hk
  rw [h', add_sub_cancel_left] at this
  linarith

end FieldTheoryResults.CutExterior

end
