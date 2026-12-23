/-
The pinches that splice two triangles, or a disc and a rectangle, to a rectangle.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClass
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSplice

/-!
# Pinches of rectangles

A rectangle for four subsets pinches in two ways into two triangles and at each vertex into a
disc and a rectangle.  A pair of triangles is read in the coordinate of the rectangle in which
the vertex `y` is `-1`: there the first triangle of the first pair keeps its coordinate, and the
second of the second pair too (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.IsFirstPairNeck.fits`, `FloerAnalysis.IsSecondPairNeck.fits`: the two pairs.
* `FloerAnalysis.IsIncomingNeck.fits_rectangle_first`, `…_second`, `…_third`,
  `FloerAnalysis.IsOutgoingNeck.fits_rectangle_last`: the discs.
-/

noncomputable section

open Complex Metric Set HeegaardFloer

namespace FloerAnalysis

variable {X : Type*} {Ta Tb Tc Td : Set X} {x x' y y' z z' u v v' w : X}
  {α k l m : ℝ} {f g : ShiftProfile}

/-- The height that the translation of length `k` carries to zero. -/
def translationHeight (k : ℝ) : ℝ :=
  2 * k / (1 + k ^ 2)

/-- The complementary height: with `translationHeight k` it is a point of the circle. -/
def translationCoheight (k : ℝ) : ℝ :=
  (1 - k ^ 2) / (1 + k ^ 2)

/-- The two heights of a length strictly between `0` and `1` are strictly between `0` and `1`, and
are the coordinates of a point of the circle. -/
theorem translationHeight_spec (hk : k ∈ Ioo (0 : ℝ) 1) :
    translationHeight k ∈ Ioo (0 : ℝ) 1 ∧ translationCoheight k ∈ Ioo (0 : ℝ) 1 ∧
      translationHeight k ^ 2 + translationCoheight k ^ 2 = 1 := by
  obtain ⟨h0, h1⟩ := hk
  have hp : 0 < 1 + k ^ 2 := by positivity
  refine ⟨⟨div_pos (by linarith) hp, (div_lt_one hp).2 ?_⟩,
    ⟨div_pos (by nlinarith) hp, (div_lt_one hp).2 (by nlinarith)⟩, ?_⟩
  · nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]
  · simp only [translationHeight, translationCoheight]
    field_simp
    ring

/-- A larger length carries a larger height to zero. -/
theorem translationHeight_mono {c : ℝ} (hk : 0 ≤ k) (hkc : k ≤ c) (hc : c ≤ 1) :
    translationHeight k ≤ translationHeight c := by
  rw [translationHeight, translationHeight, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hkc)
    (sub_nonneg.2 (mul_le_one₀ (hkc.trans hc) (hk.trans hkc) hc))]

/-- Heights are at most one in absolute value. -/
theorem im_mem_Icc {ζ : ℂ} (hn : ‖ζ‖ = 1) : ζ.im ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_im_le_norm ζ).trans_eq hn)

/-- A non-negative length does not raise heights. -/
theorem im_discShiftFun_le (f : ShiftProfile) {ζ : ℂ} (hn : ‖ζ‖ = 1) (hc : 0 ≤ f.toFun ζ.im) :
    (discShiftFun f 1 ζ).im ≤ ζ.im := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hn
  obtain ⟨h1, h2⟩ := im_mem_Icc hn
  rw [he, div_le_iff₀ hpos]
  nlinarith [mul_nonneg hc (mul_nonneg (sub_nonneg.2 h2) (neg_le_iff_add_nonneg.1 h1))]

/-- A non-positive length does not lower heights. -/
theorem im_le_im_discShiftFun (f : ShiftProfile) {ζ : ℂ} (hn : ‖ζ‖ = 1) (hc : f.toFun ζ.im ≤ 0) :
    ζ.im ≤ (discShiftFun f 1 ζ).im := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hn
  obtain ⟨h1, h2⟩ := im_mem_Icc hn
  rw [he, le_div_iff₀ hpos]
  nlinarith [mul_nonneg (neg_nonneg.2 hc)
    (mul_nonneg (sub_nonneg.2 h2) (neg_le_iff_add_nonneg.1 h1))]

/-- A point not above the height of its length goes to the lower half. -/
theorem im_discShiftFun_nonpos_of_le (f : ShiftProfile) {ζ : ℂ} (hn : ‖ζ‖ = 1)
    (hc : ζ.im ≤ translationHeight (f.toFun ζ.im)) : (discShiftFun f 1 ζ).im ≤ 0 := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hn
  rw [translationHeight, le_div_iff₀ (by positivity)] at hc
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le

/-- A point not below the height of its length goes to the upper half. -/
theorem im_discShiftFun_nonneg_of_le (f : ShiftProfile) {ζ : ℂ} (hn : ‖ζ‖ = 1)
    (hc : translationHeight (f.toFun ζ.im) ≤ ζ.im) : 0 ≤ (discShiftFun f 1 ζ).im := by
  obtain ⟨hpos, he⟩ := im_discShiftFun f hn
  rw [translationHeight, div_le_iff₀ (by positivity)] at hc
  rw [he]
  exact div_nonneg (by linarith) hpos.le

/-- The height of the opposite length is the opposite height. -/
theorem translationHeight_neg (k : ℝ) : translationHeight (-k) = -translationHeight k := by
  simp [translationHeight, neg_div]

/-- On the left half of the circle the real part and the height determine each other in order. -/
theorem re_le_iff_of_re_nonpos {ζ : ℂ} (hn : ‖ζ‖ = 1) {a b : ℝ} (hr : ζ.re ≤ 0) (hb : 0 ≤ b)
    (ha : 0 ≤ a) (hab : a ^ 2 + b ^ 2 = 1) (hi : 0 ≤ ζ.im) : ζ.re ≤ -a ↔ ζ.im ≤ b := by
  have h : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
  constructor <;> intro h' <;> by_contra hc
  · rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.2 hc) (show 0 < ζ.im + b by linarith),
      mul_nonneg (sub_nonneg.2 h') (show 0 ≤ -ζ.re + a by linarith)]
  · rw [not_le] at hc
    nlinarith [mul_pos (show 0 < ζ.re + a by linarith) (show 0 < -ζ.re + a by linarith),
      mul_nonneg (sub_nonneg.2 h') (show 0 ≤ ζ.im + b by linarith)]

/-- The two points `±i` turned by `i`. -/
theorem I_mul_of_eq {ζ : ℂ} : (ζ = -Complex.I → Complex.I * ζ = 1) ∧
    (ζ = Complex.I → Complex.I * ζ = -1) := by
  constructor <;> rintro rfl <;> simp [I_mul_I]

/-- A neck between the two triangles of the first pair: on the part of the first triangle as at
an outgoing vertex, and on that of the second a length at least `k`, equal to `k` from the height
that `k` carries to zero on. -/
structure IsFirstPairNeck (k α : ℝ) (f g : ShiftProfile) : Prop where
  mem : k ∈ Ioo (0 : ℝ) 1
  neck : IsOutgoingNeck α f g
  le : ∀ t, k ≤ g.toFun t
  eq : ∀ t ∈ Icc (translationHeight k) 1, g.toFun t = k

/-- A neck between the two triangles of the second pair: on the part of the second triangle as at
an incoming vertex, and on that of the first a length at most `-k`, equal to `-k` up to the
height that `-k` carries to zero. -/
structure IsSecondPairNeck (k α : ℝ) (f g : ShiftProfile) : Prop where
  mem : k ∈ Ioo (0 : ℝ) 1
  neck : IsIncomingNeck α f g
  le : ∀ t, f.toFun t ≤ -k
  eq : ∀ t ∈ Icc (-1) (-translationHeight k), f.toFun t = -k

/-- The neck of the first pair lies below the third vertex of the rectangle. -/
theorem IsFirstPairNeck.lt (h : IsFirstPairNeck k α f g) : α < translationHeight k := by
  by_contra hc
  obtain ⟨⟨h0, h1⟩, -, -⟩ := translationHeight_spec h.mem
  have e := h.neck.snd_eq (translationHeight k) ⟨by linarith, not_lt.1 hc⟩
  rw [h.eq _ ⟨le_rfl, h1.le⟩] at e
  exact h.mem.2.ne e

/-- The neck of the second pair lies right of the third vertex of the rectangle. -/
theorem IsSecondPairNeck.lt (h : IsSecondPairNeck k α f g) : -translationHeight k < α := by
  by_contra hc
  obtain ⟨⟨h0, h1⟩, -, -⟩ := translationHeight_spec h.mem
  have e := h.neck.fst_eq (-translationHeight k) ⟨not_lt.1 hc, by linarith⟩
  rw [h.eq _ ⟨by linarith, le_rfl⟩, neg_inj] at e
  exact h.mem.2.ne e

/-- The first pair: triangles for `Ta, Tb, Tc` and `Ta, Tc, Td` joined at `w` fit the rectangle
at the heights `0` and `translationHeight k`. -/
theorem IsFirstPairNeck.fits (h : IsFirstPairNeck k α f g) :
    h.neck.pinch.Fits (triangleBoundary Ta Tb Tc x y w) (triangleBoundary Ta Tc Td w z v)
      (rectangleBoundary 0 (translationHeight k) Ta Tb Tc Td x y z v) w := by
  obtain ⟨hα0, hα1⟩ := h.neck.mem_Ioo
  have hlt := h.lt
  have hm0 := (translationHeight_spec h.mem).1.1
  refine ⟨fun p hp => hp.2.2.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  · change discHeight ((1 : Circle) * (ζ : ℂ)) ≤ α at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ζ
    have hid : (ζ : ℂ).im ≤ 0 → discShiftFun f 1 ζ = ζ := fun hi =>
      discShiftFun_eq_self f (by
        rw [discHeight_of_norm_eq_one hn]
        exact h.neck.eq_zero _ ⟨(im_mem_Icc hn).1, hi⟩)
    have e : (h.neck.pinch.fst ζ : ℂ) = discShiftFun f 1 ζ := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hp
    rw [e] at h1 h2 h4 h5 h6
    refine ⟨fun hv => h1 (by rw [hv, discShiftFun_neg_I]),
      fun hr hv => h2 (by rw [hid hv.le]; exact eq_neg_one_of_im_eq_zero hn hv hr),
      fun _ hv => ?_, fun hv => ?_, fun hr => h4 (hre hr),
      fun hr hi => h5 (hre' hr) (by rwa [hid hi]),
      fun hr hi _ => h6 (hre' hr) (im_discShiftFun_nonneg f hn hi (h.neck.nonpos _)),
      fun _ hi => ?_⟩
    · linarith
    · rw [hv, I_im] at hmem
      linarith
    · linarith
  · change α ≤ discHeight ((1 : Circle) * (ζ : ℂ)) at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ζ
    have hdown : (ζ : ℂ).im ≤ translationHeight k → (discShiftFun g 1 ζ).im ≤ 0 := fun hi =>
      im_discShiftFun_nonpos_of_le g hn
        (hi.trans (translationHeight_mono h.mem.1.le (h.le _) (g.mem _).2))
    have hup : translationHeight k ≤ (ζ : ℂ).im → 0 ≤ (discShiftFun g 1 ζ).im := fun hi =>
      im_discShiftFun_nonneg_of_le g hn (by rwa [h.eq _ ⟨hi, (im_mem_Icc hn).2⟩])
    have e : (h.neck.pinch.snd ζ : ℂ) = discShiftFun g 1 ζ := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨-, h2, h3, h4, h5, h6⟩ := hp
    rw [e] at h2 h3 h4 h5 h6
    refine ⟨fun hv => ?_, fun _ hv => ?_, fun hr hv => h2 (eq_neg_one_of_im_eq_zero
        (norm_discShiftFun_eq g ⟨zero_le_one, le_rfl⟩ hn) (le_antisymm (hdown hv.le) (hup hv.ge))
        (hre' hr)),
      fun hv => h3 (by rw [hv, discShiftFun_I]), fun hr => h4 (hre hr), fun _ hi => ?_,
      fun hr _ hi => h5 (hre' hr) (hdown hi), fun hr hi => h6 (hre' hr) (hup hi)⟩
    · rw [hv, neg_im, I_im] at hmem
      linarith
    · linarith
    · linarith

/-- The second pair: triangles for `Tb, Tc, Td` and `Ta, Tb, Td` joined at `u` fit the rectangle
at the heights `0` and `translationCoheight k`. -/
theorem IsSecondPairNeck.fits (h : IsSecondPairNeck k α f g) :
    (h.neck.pinch circleI circleNegI).Fits (triangleBoundary Tb Tc Td y z u)
      (triangleBoundary Ta Tb Td x u v)
      (rectangleBoundary 0 (translationCoheight k) Ta Tb Tc Td x y z v) u := by
  obtain ⟨hα1, hα0⟩ := h.neck.mem_Ioo
  have hlt := h.lt
  obtain ⟨⟨hn0, hn1⟩, ⟨hm0, hm1⟩, hnm⟩ := translationHeight_spec h.mem
  refine ⟨fun p hp => hp.2.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  all_goals
    have hw : ‖(Complex.I : ℂ) * ζ‖ = 1 := by rw [norm_mul, norm_I, one_mul, hn]
    have hwim : ((Complex.I : ℂ) * ζ).im = (ζ : ℂ).re := by simp
    have hwre : ((Complex.I : ℂ) * ζ).re = -(ζ : ℂ).im := by simp
  · change discHeight ((circleI : ℂ) * ζ) ≤ α at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have hdown : 0 ≤ (ζ : ℂ).im → (ζ : ℂ).im ≤ translationCoheight k →
        (discShiftFun f 1 (Complex.I * ζ)).im ≤ 0 := fun hi hi' => by
      have h' : (ζ : ℂ).re ≤ -translationHeight k :=
        (re_le_iff_of_re_nonpos hn (by linarith) hm0.le hn0.le hnm hi).2 hi'
      refine im_discShiftFun_nonpos_of_le f hw ?_
      rw [hwim, h.eq _ ⟨by linarith [neg_abs_le (ζ : ℂ).re, abs_re_le_norm (ζ : ℂ)], h'⟩,
        translationHeight_neg]
      exact h'
    have hup : translationCoheight k ≤ (ζ : ℂ).im →
        0 ≤ (discShiftFun f 1 (Complex.I * ζ)).im := fun hi => by
      have hsq : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
      have h' : -translationHeight k ≤ (ζ : ℂ).re := by
        nlinarith [mul_self_le_mul_self hm0.le hi]
      refine im_discShiftFun_nonneg_of_le f hw ?_
      rw [hwim]
      refine le_trans ?_ h'
      rw [← neg_neg (f.toFun (ζ : ℂ).re), translationHeight_neg, neg_le_neg_iff]
      exact translationHeight_mono h.mem.1.le (by linarith [h.le (ζ : ℂ).re])
        (by linarith [(f.mem (ζ : ℂ).re).1])
    have e : ((h.neck.pinch circleI circleNegI).fst ζ : ℂ) = discShiftFun f 1 (Complex.I * ζ) := by
      refine (coe_discShift f circleI 1 ζ).trans ?_
      rw [Circle.coe_one, one_mul]
      rfl
    obtain ⟨h1, h2, -, h4, h5, h6⟩ := hp
    rw [e] at h1 h2 h4 h5 h6
    refine ⟨fun hv => ?_, fun hr hv => h1 (by
        rw [eq_neg_one_of_im_eq_zero hn hv hr, mul_neg, mul_one, discShiftFun_neg_I]),
      fun _ hv => h2 (eq_neg_one_of_im_eq_zero (norm_discShiftFun_eq f ⟨zero_le_one, le_rfl⟩ hw)
        (le_antisymm (hdown (hm0.le.trans hv.ge) hv.le) (hup hv.ge)) (hre' (by linarith))),
      fun hv => ?_, fun hr => ?_, fun _ hi => h4 (hre (by linarith)),
      fun _ hi hi' => h5 (hre' (by linarith)) (hdown hi hi'),
      fun _ hi => h6 (hre' (by linarith)) (hup hi)⟩
    · simp [hv] at hmem
      linarith
    · simp [hv] at hmem
      linarith
    · linarith
  · change α ≤ discHeight ((circleI : ℂ) * ζ) at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have hid : 0 ≤ (ζ : ℂ).re → discShiftFun g 1 (Complex.I * ζ) = Complex.I * ζ := fun hr =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hw, hwim]
        exact h.neck.eq_zero _ ⟨hr, (re_le_norm _).trans hn.le⟩)
    have himle : (ζ : ℂ).re ≤ 0 → (discShiftFun g 1 (Complex.I * ζ)).im ≤ 0 := fun hr =>
      im_discShiftFun_nonpos g hw (hwim.le.trans hr) (h.neck.nonneg _)
    have habove : (ζ : ℂ).re ≤ 0 → 0 ≤ (ζ : ℂ).im → translationCoheight k < (ζ : ℂ).im :=
      fun hr hi => lt_of_not_ge fun hc => by
        linarith [(re_le_iff_of_re_nonpos hn hr hm0.le hn0.le hnm hi).2 hc]
    have e : ((h.neck.pinch circleI circleNegI).snd ζ : ℂ) =
        -Complex.I * discShiftFun g 1 (Complex.I * ζ) :=
      coe_discShift g circleI circleNegI ζ
    have er : ∀ b : ℂ, (-Complex.I * b).re = b.im ∧ (-Complex.I * b).im = -b.re := fun b => by simp
    obtain ⟨h1, -, h3, h4, h5, h6⟩ := hp
    rw [e] at h1 h3 h4 h5 h6
    rw [(er _).1] at h4 h5 h6
    rw [(er _).2] at h5 h6
    refine ⟨fun hv => h1 ?_, fun hr hv => ?_, fun hr hv => ?_, fun hv => h3 ?_,
      fun hr => h4 (by rw [hid hr, hwim]; exact hr),
      fun hr hi => h5 (himle hr) (by linarith [hre (by linarith)]),
      fun hr hi hi' => ?_, fun hr hi => h6 (himle hr) (by linarith [hre' (by linarith)])⟩
    · rw [hid (by simp [hv]), hv]
      linear_combination Complex.I * I_mul_I
    · linarith [habove hr hv.ge]
    · linarith [habove hr (hv ▸ hm0.le)]
    · rw [hid (by simp [hv]), hv]
      linear_combination (-Complex.I) * I_mul_I
    · linarith [habove hr hi]

/-- A disc at the first vertex of a rectangle, at any heights above the neck. -/
theorem IsIncomingNeck.fits_rectangle_first (h : IsIncomingNeck α f g) (hlm : l ≤ m)
    (hl : ∀ t ∈ Icc l 1, g.toFun t = 0) :
    (h.pinch 1 1).Fits (discBoundary Ta Tb x x') (rectangleBoundary l m Ta Tb Tc Td x' y z v)
      (rectangleBoundary l m Ta Tb Tc Td x y z v) x' := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  have hαl : α < l := by
    by_contra hc
    rcases le_total l (-1) with hl1 | hl1
    · have := h.snd_eq (-1) ⟨le_rfl, hα1.le⟩
      linarith [hl (-1) ⟨hl1, by norm_num⟩]
    · have := h.snd_eq l ⟨hl1, not_lt.1 hc⟩
      linarith [hl l ⟨le_rfl, by linarith⟩]
  refine ⟨fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  · change discHeight ((1 : Circle) * (ζ : ℂ)) ≤ α at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ζ
    have e : ((h.pinch 1 1).fst ζ : ℂ) = discShiftFun f 1 ζ := by
      simp [IsIncomingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨h1, -, h3, h4⟩ := hp
    rw [e] at h1 h3 h4
    refine ⟨fun hv => h1 (by rw [hv, discShiftFun_neg_I]), fun _ hv => ?_, fun _ hv => ?_,
      fun hv => ?_, fun hr => h3 (hre hr), fun hr _ => h4 (hre' hr), fun _ hi _ => ?_,
      fun _ hi => ?_⟩
    · linarith
    · linarith
    · rw [hv, I_im] at hmem
      linarith
    · linarith
    · linarith
  · change α ≤ discHeight ((1 : Circle) * (ζ : ℂ)) at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ζ
    have hid : l ≤ (ζ : ℂ).im → discShiftFun g 1 ζ = ζ := fun hi =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hn]
        exact hl _ ⟨hi, (im_mem_Icc hn).2⟩)
    have e : ((h.pinch 1 1).snd ζ : ℂ) = discShiftFun g 1 ζ := by
      simp [IsIncomingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨-, h2, h3, h4, h5, h6, h7, h8⟩ := hp
    rw [e] at h2 h3 h4 h5 h6 h7 h8
    refine ⟨fun hv => ?_, fun hr hv => h2 (hre' hr) (by rw [hid hv.ge, hv]),
      fun hr hv => h3 (hre' hr) (by rw [hid (hlm.trans hv.ge), hv]),
      fun hv => h4 (by rw [hv, discShiftFun_I]), fun hr => h5 (hre hr),
      fun hr hi => h6 (hre' hr) ((im_discShiftFun_le g hn (h.nonneg _)).trans hi),
      fun hr hi hi' => h7 (hre' hr) (by rwa [hid hi]) (by rwa [hid hi]),
      fun hr hi => h8 (hre' hr) (by rwa [hid (hlm.trans hi)])⟩
    rw [hv, neg_im, I_im] at hmem
    linarith

/-- A disc at the last vertex of a rectangle, at any heights below the neck. -/
theorem IsOutgoingNeck.fits_rectangle_last (h : IsOutgoingNeck α f g) (hlm : l ≤ m)
    (hm : ∀ t ∈ Icc (-1) m, f.toFun t = 0) :
    h.pinch.Fits (rectangleBoundary l m Ta Tb Tc Td x y z v') (discBoundary Ta Td v' v)
      (rectangleBoundary l m Ta Tb Tc Td x y z v) v' := by
  obtain ⟨hα0, hα1⟩ := h.mem_Ioo
  have hmα : m < α := by
    by_contra hc
    have := h.fst_eq α ⟨le_rfl, hα1.le⟩
    linarith [hm α ⟨by linarith, not_lt.1 hc⟩]
  refine ⟨fun p hp => hp.2.2.2.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.1 (by simp [IsOutgoingNeck.pinch, shiftPinch, turnedNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  · change discHeight ((1 : Circle) * (ζ : ℂ)) ≤ α at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ζ
    have hid : (ζ : ℂ).im ≤ m → discShiftFun f 1 ζ = ζ := fun hi =>
      discShiftFun_eq_self f (by
        rw [discHeight_of_norm_eq_one hn]
        exact hm _ ⟨(im_mem_Icc hn).1, hi⟩)
    have e : (h.pinch.fst ζ : ℂ) = discShiftFun f 1 ζ := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := hp
    rw [e] at h1 h2 h3 h5 h6 h7 h8
    refine ⟨fun hv => h1 (by rw [hv, discShiftFun_neg_I]),
      fun hr hv => h2 (hre' hr) (by rw [hid (hv.le.trans hlm), hv]),
      fun hr hv => h3 (hre' hr) (by rw [hid hv.le, hv]), fun hv => ?_,
      fun hr => h5 (hre hr), fun hr hi => h6 (hre' hr) (by rwa [hid (hi.trans hlm)]),
      fun hr hi hi' => h7 (hre' hr) (by rwa [hid hi']) (by rwa [hid hi']),
      fun hr hi => h8 (hre' hr) (hi.trans (im_le_im_discShiftFun f hn (h.nonpos _)))⟩
    rw [hv, I_im] at hmem
    linarith
  · change α ≤ discHeight ((1 : Circle) * (ζ : ℂ)) at hmem
    rw [Circle.coe_one, one_mul, discHeight_of_norm_eq_one hn] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ζ
    have e : (h.pinch.snd ζ : ℂ) = discShiftFun g 1 ζ := by
      simp [IsOutgoingNeck.pinch, shiftPinch, coe_discShift]
    obtain ⟨-, h2, h3, h4⟩ := hp
    rw [e] at h2 h3 h4
    refine ⟨fun hv => ?_, fun _ hv => ?_, fun _ hv => ?_,
      fun hv => h2 (by rw [hv, discShiftFun_I]), fun hr => h3 (hre hr), fun _ hi => ?_,
      fun _ _ hi => ?_, fun hr _ => h4 (hre' hr)⟩
    · rw [hv, neg_im, I_im] at hmem
      linarith
    · linarith
    · linarith
    · linarith
    · linarith

/-- A disc at the second vertex of a rectangle, in the coordinate with this vertex at `-1`, with
the neck left of the third vertex. -/
theorem IsIncomingNeck.fits_rectangle_second (h : IsIncomingNeck α f g) {n : ℝ}
    (hn0 : n ∈ Ioo (0 : ℝ) 1) (hm0 : m ∈ Ioo (0 : ℝ) 1) (hnm : n ^ 2 + m ^ 2 = 1)
    (hq : ∀ t ∈ Icc (-n) 1, g.toFun t = 0) :
    (h.pinch circleI circleNegI).Fits (discBoundary Tb Tc y y')
      (rectangleBoundary 0 m Ta Tb Tc Td x y' z v) (rectangleBoundary 0 m Ta Tb Tc Td x y z v)
      y' := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  have hαn : α < -n := by
    by_contra hc
    have := h.snd_eq (-n) ⟨by linarith [hn0.2], not_lt.1 hc⟩
    linarith [hq (-n) ⟨le_rfl, by linarith [hn0.1]⟩]
  refine ⟨fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])
      (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  all_goals
    have hw : ‖(Complex.I : ℂ) * ζ‖ = 1 := by rw [norm_mul, norm_I, one_mul, hn]
    have hwim : ((Complex.I : ℂ) * ζ).im = (ζ : ℂ).re := by simp
    have hwre : ((Complex.I : ℂ) * ζ).re = -(ζ : ℂ).im := by simp
    have hleft : ∀ b : ℂ, ‖b‖ = 1 → b.re ≤ 0 → 0 ≤ b.im → (b.re ≤ -n ↔ b.im ≤ m) :=
      fun b hb hr hi => re_le_iff_of_re_nonpos hb hr hm0.1.le hn0.1.le hnm hi
  · change discHeight ((circleI : ℂ) * ζ) ≤ α at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have hbelow : 0 ≤ (ζ : ℂ).im → (ζ : ℂ).im < m := fun hi => by
      refine lt_of_le_of_ne ((hleft _ hn (by linarith) hi).1 (by linarith)) fun he => ?_
      have hsq : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
      nlinarith [hn0.1]
    have e : ((h.pinch circleI circleNegI).fst ζ : ℂ) = discShiftFun f 1 (Complex.I * ζ) := by
      refine (coe_discShift f circleI 1 ζ).trans ?_
      rw [Circle.coe_one, one_mul]
      rfl
    obtain ⟨h1, -, h3, h4⟩ := hp
    rw [e] at h1 h3 h4
    refine ⟨fun hv => ?_, fun hr hv => h1 (by
        rw [eq_neg_one_of_im_eq_zero hn hv hr, mul_neg, mul_one, discShiftFun_neg_I]),
      fun _ hv => ?_, fun hv => ?_, fun hr => ?_, fun _ hi => h3 (hre (by linarith)),
      fun _ hi _ => h4 (hre' (by linarith)), fun _ hi => ?_⟩
    · simp [hv] at hmem
      linarith [hn0.1]
    · linarith [hbelow (hm0.1.le.trans hv.ge)]
    · simp [hv] at hmem
      linarith [hn0.1]
    · linarith [hn0.1]
    · linarith [hbelow (hm0.1.le.trans hi)]
  · change α ≤ discHeight ((circleI : ℂ) * ζ) at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have hid : -n ≤ (ζ : ℂ).re → discShiftFun g 1 (Complex.I * ζ) = Complex.I * ζ := fun hr =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hw, hwim]
        exact hq _ ⟨hr, (re_le_norm _).trans hn.le⟩)
    have himle : (discShiftFun g 1 (Complex.I * ζ)).im ≤ (ζ : ℂ).re := by
      rw [← hwim]
      exact im_discShiftFun_le g hw (h.nonneg _)
    set b : ℂ := -Complex.I * discShiftFun g 1 (Complex.I * ζ) with hb
    have hbr : b.re = (discShiftFun g 1 (Complex.I * ζ)).im ∧
        b.im = -(discShiftFun g 1 (Complex.I * ζ)).re := by simp [hb]
    have hbn : ‖b‖ = 1 := by
      rw [hb, norm_mul, norm_neg, norm_I, one_mul, norm_discShiftFun_eq g ⟨zero_le_one, le_rfl⟩ hw]
    have hbid : -n ≤ (ζ : ℂ).re → b = ζ := fun hr => by
      rw [hb, hid hr]
      linear_combination (-(ζ : ℂ)) * I_mul_I
    have e : ((h.pinch circleI circleNegI).snd ζ : ℂ) = b :=
      coe_discShift g circleI circleNegI ζ
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := hp
    rw [e] at h1 h3 h4 h5 h6 h7 h8
    have hge : (ζ : ℂ).re ≤ 0 → m ≤ (ζ : ℂ).im → -n ≤ (ζ : ℂ).re := fun hr hi => by
      have hsq : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
      nlinarith [mul_self_le_mul_self hm0.1.le hi, hn0.1]
    refine ⟨fun hv => h1 (by rw [hbid (by simp [hv, hn0.1.le]), hv]), fun hr hv => ?_,
      fun hr hv => ?_, fun hv => h4 (by rw [hbid (by simp [hv, hn0.1.le]), hv]),
      fun hr => h5 (by rw [hbid (by linarith [hn0.1])]; exact hr),
      fun hr hi => h6 (by rw [hbr.1]; linarith) (by rw [hbr.2]; linarith [hre (by linarith)]),
      fun hr hi hi' => ?_, fun hr hi => ?_⟩
    · simp [eq_neg_one_of_im_eq_zero hn hv hr] at hmem
      linarith
    · rw [hbid (hge hr hv.ge)] at h3
      exact h3 hr hv
    · have hi0 : 0 ≤ b.im := by rw [hbr.2]; linarith [hre' (by linarith)]
      have hr0 : b.re ≤ -n := by
        rw [hbr.1]
        exact himle.trans ((hleft _ hn hr hi).2 hi')
      exact h7 (by linarith [hn0.1]) hi0 ((hleft _ hbn (by linarith [hn0.1]) hi0).1 hr0)
    · rw [hbid (hge hr hi)] at h8
      exact h8 hr hi

/-- A disc at the third vertex of a rectangle, in the coordinate with this vertex at `-1`, with
the neck left of the second vertex. -/
theorem IsIncomingNeck.fits_rectangle_third (h : IsIncomingNeck α f g) {n : ℝ}
    (hn0 : n ∈ Ioo (0 : ℝ) 1) (hm0 : m ∈ Ioo (0 : ℝ) 1) (hnm : n ^ 2 + m ^ 2 = 1)
    (hq : ∀ t ∈ Icc (-n) 1, g.toFun t = 0) :
    (h.pinch circleI circleNegI).Fits (discBoundary Tc Td z z')
      (rectangleBoundary (-m) 0 Ta Tb Tc Td x y z' v)
      (rectangleBoundary (-m) 0 Ta Tb Tc Td x y z v) z' := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  have hαn : α < -n := by
    by_contra hc
    have := h.snd_eq (-n) ⟨by linarith [hn0.2], not_lt.1 hc⟩
    linarith [hq (-n) ⟨le_rfl, by linarith [hn0.1]⟩]
  refine ⟨fun p hp => hp.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedI]),
    fun p hp => hp.2.2.1 (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI])
      (by simp [IsIncomingNeck.pinch, shiftPinch, turnedNegI, circleNegI]),
    fun ζ hn hmem p hp => ?_, fun ζ hn hmem p hp => ?_⟩
  all_goals
    have hw : ‖(Complex.I : ℂ) * ζ‖ = 1 := by rw [norm_mul, norm_I, one_mul, hn]
    have hwim : ((Complex.I : ℂ) * ζ).im = (ζ : ℂ).re := by simp
    have hwre : ((Complex.I : ℂ) * ζ).re = -(ζ : ℂ).im := by simp
    have hleft : ∀ b : ℂ, ‖b‖ = 1 → b.re ≤ 0 → b.im ≤ 0 → (b.re ≤ -n ↔ -m ≤ b.im) := by
      intro b hb hr hi
      have hc := re_le_iff_of_re_nonpos (ζ := (starRingEnd ℂ) b)
        (by rw [RCLike.norm_conj, hb]) (by simpa using hr) hm0.1.le hn0.1.le hnm (by simpa using hi)
      simpa [neg_le] using hc
  · change discHeight ((circleI : ℂ) * ζ) ≤ α at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign f ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have habove : (ζ : ℂ).im ≤ 0 → -m < (ζ : ℂ).im := fun hi => by
      refine lt_of_le_of_ne ((hleft _ hn (by linarith) hi).1 (by linarith)) fun he => ?_
      have hsq : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
      nlinarith [hn0.1]
    have e : ((h.pinch circleI circleNegI).fst ζ : ℂ) = discShiftFun f 1 (Complex.I * ζ) := by
      refine (coe_discShift f circleI 1 ζ).trans ?_
      rw [Circle.coe_one, one_mul]
      rfl
    obtain ⟨h1, -, h3, h4⟩ := hp
    rw [e] at h1 h3 h4
    refine ⟨fun hv => ?_, fun _ hv => ?_, fun hr hv => h1 (by
        rw [eq_neg_one_of_im_eq_zero hn hv hr, mul_neg, mul_one, discShiftFun_neg_I]),
      fun hv => ?_, fun hr => ?_, fun _ hi => ?_,
      fun _ _ hi => h3 (hre (by linarith)), fun _ hi => h4 (hre' (by linarith))⟩
    · simp [hv] at hmem
      linarith [hn0.1]
    · linarith [habove (by linarith [hm0.1])]
    · simp [hv] at hmem
      linarith [hn0.1]
    · linarith [hn0.1]
    · linarith [habove (by linarith [hm0.1])]
  · change α ≤ discHeight ((circleI : ℂ) * ζ) at hmem
    rw [show (circleI : ℂ) = Complex.I from rfl, discHeight_of_norm_eq_one hw, hwim] at hmem
    obtain ⟨hre, hre'⟩ := re_discShiftFun_sign g ((Complex.I : ℂ) * ζ)
    rw [hwre] at hre hre'
    have hid : -n ≤ (ζ : ℂ).re → discShiftFun g 1 (Complex.I * ζ) = Complex.I * ζ := fun hr =>
      discShiftFun_eq_self g (by
        rw [discHeight_of_norm_eq_one hw, hwim]
        exact hq _ ⟨hr, (re_le_norm _).trans hn.le⟩)
    have himle : (discShiftFun g 1 (Complex.I * ζ)).im ≤ (ζ : ℂ).re := by
      rw [← hwim]
      exact im_discShiftFun_le g hw (h.nonneg _)
    set b : ℂ := -Complex.I * discShiftFun g 1 (Complex.I * ζ) with hb
    have hbr : b.re = (discShiftFun g 1 (Complex.I * ζ)).im ∧
        b.im = -(discShiftFun g 1 (Complex.I * ζ)).re := by simp [hb]
    have hbn : ‖b‖ = 1 := by
      rw [hb, norm_mul, norm_neg, norm_I, one_mul, norm_discShiftFun_eq g ⟨zero_le_one, le_rfl⟩ hw]
    have hbid : -n ≤ (ζ : ℂ).re → b = ζ := fun hr => by
      rw [hb, hid hr]
      linear_combination (-(ζ : ℂ)) * I_mul_I
    have e : ((h.pinch circleI circleNegI).snd ζ : ℂ) = b :=
      coe_discShift g circleI circleNegI ζ
    obtain ⟨h1, h2, -, h4, h5, h6, h7, h8⟩ := hp
    rw [e] at h1 h2 h4 h5 h6 h7 h8
    have hge : (ζ : ℂ).re ≤ 0 → (ζ : ℂ).im ≤ -m → -n ≤ (ζ : ℂ).re := fun hr hi => by
      have hsq : (ζ : ℂ).re * (ζ : ℂ).re + (ζ : ℂ).im * (ζ : ℂ).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, hn, one_pow]
      nlinarith [mul_self_le_mul_self hm0.1.le (le_neg.1 hi), hn0.1]
    refine ⟨fun hv => h1 (by rw [hbid (by simp [hv, hn0.1.le]), hv]), fun hr hv => ?_,
      fun hr hv => ?_, fun hv => h4 (by rw [hbid (by simp [hv, hn0.1.le]), hv]),
      fun hr => h5 (by rw [hbid (by linarith [hn0.1])]; exact hr),
      fun hr hi => ?_, fun hr hi hi' => ?_,
      fun hr hi => h8 (by rw [hbr.1]; linarith) (by rw [hbr.2]; linarith [hre' (by linarith)])⟩
    · rw [hbid (hge hr hv.le)] at h2
      exact h2 hr hv
    · simp [eq_neg_one_of_im_eq_zero hn hv hr] at hmem
      linarith
    · rw [hbid (hge hr hi)] at h6
      exact h6 hr hi
    · have hi0 : b.im ≤ 0 := by rw [hbr.2]; linarith [hre (by linarith)]
      have hr0 : b.re ≤ -n := by
        rw [hbr.1]
        exact himle.trans ((hleft _ hn hr hi').2 hi)
      exact h7 (by linarith [hn0.1]) ((hleft _ hbn (by linarith [hn0.1]) hi0).1 hr0) hi0

end FloerAnalysis
