/-
The page of an open book of a closed braid and its map to the half-plane.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Turn
import Canon.Knot.Stereographic
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Braid.ClosedBraid.Strand

/-!
# The page of the open book of a closed braid

In the picture plane of a braid on `n` strands the page is the closed disc of centre `-9` and
radius `n + 9`, which touches the axis line `re p = n` at `n`, without the open discs of radius
`1 / 20` about the slots.  The interior of the page goes diffeomorphically onto the open
half-plane without the slots: `squeeze` shrinks the holes to the slots and `stretch` moves the
boundary of the disc to the line.  The composite is the identity outside the discs of radius
`1 / 10` about the slots near the braid.

Turning the closed half-plane about the axis gives the whole 3-sphere; `binding` is this map read
on the disc, continuous up to its boundary, which goes to the axis and the pole.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.page n`, `pageInterior n`: the page and its interior.
* `DefectTQFT.SurgeryHQFT.OpenBook.squeeze n`, `stretch n`: the two maps.
* `DefectTQFT.SurgeryHQFT.OpenBook.binding n`: the disc turned about its boundary.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.binding_eq_stereoInv`: the binding map off the boundary.
* `DefectTQFT.SurgeryHQFT.OpenBook.continuous_binding`: it is continuous.
-/

open scoped ContDiff Topology
open Complex (normSq I)
open Filter Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ}

/-- The page: a closed disc without open discs about the slots. -/
def page (n : ℕ) : Set ℂ :=
  {p | ‖p + 9‖ ≤ n + 9 ∧ ∀ k : Fin n, 1 / 20 ≤ ‖p - k.val‖}

/-- The interior of the page. -/
def pageInterior (n : ℕ) : Set ℂ :=
  {p | ‖p + 9‖ < n + 9 ∧ ∀ k : Fin n, 1 / 20 < ‖p - k.val‖}

theorem pageInterior_subset_page (n : ℕ) : pageInterior n ⊆ page n :=
  fun _ hp => ⟨hp.1.le, fun k => (hp.2 k).le⟩

theorem isCompact_page (n : ℕ) : IsCompact (page n) := by
  refine (isCompact_closedBall (-9 : ℂ) (n + 9)).of_isClosed_subset ?_ fun p hp => ?_
  · refine (isClosed_le (f := fun p : ℂ => ‖p + 9‖) (by fun_prop) continuous_const).inter ?_
    change IsClosed {p : ℂ | ∀ k : Fin n, 1 / 20 ≤ ‖p - k.val‖}
    rw [show {p : ℂ | ∀ k : Fin n, 1 / 20 ≤ ‖p - k.val‖} =
      ⋂ k : Fin n, {p : ℂ | 1 / 20 ≤ ‖p - k.val‖} from Set.ext fun p => by simp]
    exact isClosed_iInter fun k => isClosed_le continuous_const (by fun_prop)
  · simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1

theorem isOpen_pageInterior (n : ℕ) : IsOpen (pageInterior n) := by
  refine (isOpen_lt (f := fun p : ℂ => ‖p + 9‖) (by fun_prop) continuous_const).inter ?_
  change IsOpen {p : ℂ | ∀ k : Fin n, 1 / 20 < ‖p - k.val‖}
  rw [show {p : ℂ | ∀ k : Fin n, 1 / 20 < ‖p - k.val‖} =
    ⋂ k : Fin n, {p : ℂ | 1 / 20 < ‖p - k.val‖} from Set.ext fun p => by simp]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)

instance (n : ℕ) : CompactSpace (page n) :=
  isCompact_iff_compactSpace.1 (isCompact_page n)

/-! ### Slots -/

theorem one_le_norm_natCast_sub {j k : ℕ} (h : j ≠ k) : 1 ≤ ‖(j : ℂ) - k‖ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem norm_sub_slot_ge {p : ℂ} {k : ℕ} {δ : ℝ} (hp : ‖p - k‖ ≤ δ) {j : ℕ} (hj : j ≠ k) :
    1 - δ ≤ ‖p - j‖ := by
  have h₁ := one_le_norm_natCast_sub hj
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (j : ℂ) p k
  rw [norm_sub_rev (j : ℂ) p] at h₂
  linarith

theorem slot_mem_box (k : Fin n) : (k.val : ℂ) ∈ box n := by
  have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h₀ : (0 : ℝ) ≤ k.val := by positivity
  simp only [box, mem_ofPred_eq, Complex.natCast_re, Complex.natCast_im, abs_zero]
  exact ⟨by linarith, by linarith, one_pos⟩

theorem norm_add_nine_lt_of_near {p : ℂ} {k : Fin n} (hp : ‖p - k.val‖ ≤ 1 / 2) :
    ‖p + 9‖ < n + 9 := by
  have h : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  calc ‖p + 9‖ = ‖(p - k.val) + ((k.val : ℂ) + 9)‖ := by ring_nf
    _ ≤ ‖p - k.val‖ + ‖(k.val : ℂ) + 9‖ := norm_add_le _ _
    _ < n + 9 := by
      have e : ‖(k.val : ℂ) + 9‖ = (k.val : ℝ) + 9 := by
        rw [show (k.val : ℂ) + 9 = ((k.val + 9 : ℕ) : ℂ) by push_cast; rfl,
          Complex.norm_natCast]
        push_cast
        rfl
      linarith

theorem slot_add_mem_page (k : Fin n) {o : ℂ} (ho : 1 / 20 ≤ ‖o‖) (ho' : ‖o‖ ≤ 1 / 2) :
    (k.val : ℂ) + o ∈ page n := by
  refine ⟨(norm_add_nine_lt_of_near (k := k) (by simpa using ho')).le, fun j => ?_⟩
  rcases eq_or_ne j k with rfl | hj
  · simpa using ho
  · have := norm_sub_slot_ge (p := (k.val : ℂ) + o) (k := k.val) (δ := 1 / 2)
      (by simpa using ho') (j := j.val) (fun h => hj (Fin.ext h))
    linarith

/-! ### The squeeze -/

/-- The new distance from a slot. -/
def holeProfile (d : ℝ) : ℝ :=
  d - 1 / 20 * (1 - Real.smoothTransition (20 * d - 1))

theorem contDiff_holeProfile : ContDiff ℝ ∞ holeProfile :=
  contDiff_id.sub (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))))

theorem holeProfile_of_ge {d : ℝ} (h : 1 / 10 ≤ d) : holeProfile d = d := by
  rw [holeProfile, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem holeProfile_self : holeProfile (1 / 20) = 0 := by
  norm_num [holeProfile, Real.smoothTransition.zero_of_nonpos]

theorem monotone_holeProfile_sub : Monotone fun d => holeProfile d - d := fun a b hab => by
  have h : Real.smoothTransition (20 * a - 1) ≤ Real.smoothTransition (20 * b - 1) :=
    Real.smoothTransition.monotone (by linarith)
  simp only [holeProfile]
  linarith

theorem strictMono_holeProfile : StrictMono holeProfile := fun a b hab => by
  have := monotone_holeProfile_sub hab.le
  simp only at this
  linarith

theorem holeProfile_pos {d : ℝ} (h : 1 / 20 < d) : 0 < holeProfile d :=
  holeProfile_self ▸ strictMono_holeProfile h

theorem holeProfile_nonneg {d : ℝ} (h : 1 / 20 ≤ d) : 0 ≤ holeProfile d :=
  holeProfile_self ▸ strictMono_holeProfile.monotone h

theorem holeProfile_le {d : ℝ} : holeProfile d ≤ d := by
  rw [holeProfile]
  linarith [Real.smoothTransition.le_one (20 * d - 1)]

theorem exists_holeProfile_eq {y : ℝ} (hy : 0 < y) : ∃ d, 1 / 20 < d ∧ holeProfile d = y := by
  have h : y ∈ Icc (holeProfile (1 / 20)) (holeProfile (y + 1 / 10)) := by
    rw [holeProfile_self, holeProfile_of_ge (d := y + 1 / 10) (by linarith)]
    exact ⟨hy.le, by linarith⟩
  obtain ⟨d, hd, e⟩ := intermediate_value_Icc (by linarith)
    contDiff_holeProfile.continuous.continuousOn h
  refine ⟨d, lt_of_le_of_ne hd.1 fun h' => ?_, e⟩
  rw [← h', holeProfile_self] at e
  exact hy.ne e

/-- The factor by which an offset from a slot is scaled. -/
def holeScale (d : ℝ) : ℝ :=
  holeProfile d / d

/-- **The squeeze**: it shrinks each disc of radius `1 / 20` about a slot to the slot, within the
disc of radius `1 / 10`. -/
def squeeze (n : ℕ) (p : ℂ) : ℂ :=
  p + ∑ k : Fin n, ((holeScale ‖p - k.val‖ - 1 : ℝ) : ℂ) * (p - k.val)

theorem squeeze_term_eq_zero {p : ℂ} {k : ℕ} (h : 1 / 10 ≤ ‖p - k‖) :
    ((holeScale ‖p - k‖ - 1 : ℝ) : ℂ) * (p - k) = 0 := by
  rw [holeScale, holeProfile_of_ge h, div_self (by linarith), sub_self]
  simp

theorem squeeze_of_far {p : ℂ} (h : ∀ k : Fin n, 1 / 10 ≤ ‖p - k.val‖) : squeeze n p = p := by
  rw [squeeze, Finset.sum_eq_zero fun k _ => squeeze_term_eq_zero (h k), add_zero]

theorem squeeze_of_near {p : ℂ} {k : Fin n} (h : ‖p - k.val‖ ≤ 1 / 2) :
    squeeze n p = k.val + (holeScale ‖p - k.val‖ : ℝ) * (p - k.val) := by
  rw [squeeze, Finset.sum_eq_single k (fun j _ hj => squeeze_term_eq_zero (by
    have := norm_sub_slot_ge h (j := j.val) fun e => hj (Fin.ext e)
    linarith)) (fun hk => absurd (Finset.mem_univ k) hk)]
  push_cast
  ring

theorem squeeze_add {k : Fin n} {o : ℂ} (ho : ‖o‖ ≤ 1 / 2) :
    squeeze n (k.val + o) = k.val + (holeScale ‖o‖ : ℝ) * o := by
  rw [squeeze_of_near (k := k) (by simpa using ho), add_sub_cancel_left]

theorem contDiffAt_squeeze {p : ℂ} (h : ∀ k : Fin n, p ≠ k.val) :
    ContDiffAt ℝ ∞ (squeeze n) p := by
  refine contDiffAt_id.add (ContDiffAt.sum fun k _ => ?_)
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ => ‖q - k.val‖) p :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 (h k))
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (((contDiff_holeProfile.contDiffAt.comp p hn).div hn
      (norm_ne_zero_iff.2 (sub_ne_zero.2 (h k)))).sub contDiffAt_const)).mul
    (contDiffAt_id.sub contDiffAt_const)

theorem ne_slot_of_mem_page {p : ℂ} (hp : p ∈ page n) (k : Fin n) : p ≠ k.val := fun h => by
  have := hp.2 k
  rw [h, sub_self, norm_zero] at this
  linarith

theorem continuousOn_squeeze : ContinuousOn (squeeze n) (page n) := fun _ hp =>
  (contDiffAt_squeeze (ne_slot_of_mem_page hp)).continuousAt.continuousWithinAt

theorem norm_squeeze_sub {p : ℂ} {k : Fin n} (hp : p ∈ page n) (h : ‖p - k.val‖ ≤ 1 / 2) :
    ‖squeeze n p - k.val‖ = holeProfile ‖p - k.val‖ := by
  have h₀ : 0 < ‖p - k.val‖ := by linarith [hp.2 k]
  rw [squeeze_of_near h, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    holeScale, abs_div, abs_norm, abs_of_nonneg (holeProfile_nonneg (hp.2 k)),
    div_mul_cancel₀ _ h₀.ne']

theorem norm_squeeze_add_nine_lt {p : ℂ} (hp : p ∈ page n) (h : ‖p + 9‖ < n + 9) :
    ‖squeeze n p + 9‖ < n + 9 := by
  by_cases hk : ∃ k : Fin n, ‖p - k.val‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hk
    refine norm_add_nine_lt_of_near (k := k) ?_
    rw [norm_squeeze_sub hp (by linarith)]
    linarith [holeProfile_le (d := ‖p - k.val‖)]
  · push Not at hk
    rwa [squeeze_of_far hk]

theorem norm_squeeze_add_nine_le {p : ℂ} (hp : p ∈ page n) : ‖squeeze n p + 9‖ ≤ n + 9 := by
  rcases hp.1.lt_or_eq with h | h
  · exact (norm_squeeze_add_nine_lt hp h).le
  · rw [squeeze_of_far fun k => ?_]
    · exact hp.1
    by_contra hk
    exact (norm_add_nine_lt_of_near (p := p) (k := k) (by linarith [not_le.1 hk])).ne h

theorem squeeze_ne_slot {p : ℂ} (hp : p ∈ pageInterior n) (k : Fin n) :
    squeeze n p ≠ k.val := by
  intro e
  by_cases hj : ∃ j : Fin n, ‖p - j.val‖ < 1 / 10
  · obtain ⟨j, hj⟩ := hj
    have h := norm_squeeze_sub (pageInterior_subset_page n hp) (k := j) (by linarith)
    rw [e] at h
    rcases eq_or_ne k j with rfl | hkj
    · simp only [sub_self, norm_zero] at h
      linarith [holeProfile_pos (hp.2 k)]
    · have := one_le_norm_natCast_sub (j := k.val) (k := j.val) fun h' => hkj (Fin.ext h')
      linarith [holeProfile_le (d := ‖p - j.val‖)]
  · push Not at hj
    rw [squeeze_of_far hj] at e
    have := hj k
    rw [e, sub_self, norm_zero] at this
    linarith

theorem squeeze_injOn : InjOn (squeeze n) (pageInterior n) := by
  have key : ∀ p ∈ pageInterior n, ∀ q ∈ pageInterior n, ∀ k : Fin n, ‖p - k.val‖ < 1 / 10 →
      squeeze n p = squeeze n q → p = q := by
    intro p hp q hq k hk e
    have hp' := pageInterior_subset_page n hp
    have h₁ := norm_squeeze_sub hp' (k := k) (by linarith)
    by_cases hq' : ‖q - k.val‖ ≤ 1 / 2
    · have h₂ := norm_squeeze_sub (pageInterior_subset_page n hq) hq'
      rw [e, h₂] at h₁
      have hd := strictMono_holeProfile.injective h₁
      rw [squeeze_of_near (k := k) (by linarith), squeeze_of_near hq', hd] at e
      have hne : (holeScale ‖p - k.val‖ : ℂ) ≠ 0 := by
        exact_mod_cast (div_pos (holeProfile_pos (hp.2 k)) (by linarith [hp.2 k])).ne'
      have e' := mul_left_cancel₀ hne (add_left_cancel e)
      exact sub_left_inj.1 e'
    · exfalso
      by_cases hj : ∃ j : Fin n, ‖q - j.val‖ < 1 / 10
      · obtain ⟨j, hj⟩ := hj
        have h₂ := norm_squeeze_sub (pageInterior_subset_page n hq) (k := j) (by linarith)
        have hkj : j ≠ k := fun h => hq' (by rw [← h]; linarith)
        have h₃ := one_le_norm_natCast_sub (j := j.val) (k := k.val) fun h' => hkj (Fin.ext h')
        have h₄ := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ) (squeeze n q) k.val
        rw [norm_sub_rev (j.val : ℂ) (squeeze n q), h₂, ← e, h₁] at h₄
        linarith [holeProfile_le (d := ‖p - k.val‖), holeProfile_le (d := ‖q - j.val‖)]
      · push Not at hj
        rw [e, squeeze_of_far hj] at h₁
        linarith [holeProfile_le (d := ‖p - k.val‖), not_le.1 hq']
  intro p hp q hq e
  by_cases hj : ∃ j : Fin n, ‖p - j.val‖ < 1 / 10
  · obtain ⟨j, hj⟩ := hj
    exact key p hp q hq j hj e
  by_cases hj' : ∃ j : Fin n, ‖q - j.val‖ < 1 / 10
  · obtain ⟨j, hj'⟩ := hj'
    exact (key q hq p hp j hj' e.symm).symm
  push Not at hj hj'
  rwa [squeeze_of_far hj, squeeze_of_far hj'] at e

theorem exists_squeeze_eq {z : ℂ} (hz : ‖z + 9‖ < n + 9) (h : ∀ k : Fin n, z ≠ k.val) :
    ∃ p ∈ pageInterior n, squeeze n p = z := by
  by_cases hk : ∃ k : Fin n, ‖z - k.val‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hk
    have h₀ : 0 < ‖z - k.val‖ := norm_pos_iff.2 (sub_ne_zero.2 (h k))
    obtain ⟨d, hd, e⟩ := exists_holeProfile_eq h₀
    have hd' : d ≤ 1 / 10 := by
      by_contra h'
      rw [holeProfile_of_ge (not_le.1 h').le] at e
      linarith
    set o : ℂ := (d / ‖z - k.val‖ : ℝ) * (z - k.val) with ho
    have hno : ‖o‖ = d := by
      rw [ho, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (by linarith) h₀), div_mul_cancel₀ _ h₀.ne']
    refine ⟨k.val + o, ⟨norm_add_nine_lt_of_near (k := k) (by simpa [hno] using by linarith),
      fun j => ?_⟩, ?_⟩
    · rcases eq_or_ne j k with rfl | hj
      · simpa [hno] using hd
      · have := norm_sub_slot_ge (p := (k.val : ℂ) + o) (k := k.val) (δ := 1 / 10)
          (by simpa [hno] using hd') (j := j.val) fun h' => hj (Fin.ext h')
        linarith
    · rw [squeeze_add (by linarith), hno, ho, ← mul_assoc, ← Complex.ofReal_mul, holeScale, e,
        div_mul_div_cancel₀ (by linarith), div_self h₀.ne']
      simp
  · push Not at hk
    exact ⟨z, ⟨hz, fun k => by linarith [hk k]⟩, squeeze_of_far hk⟩

/-! ### The stretch -/

/-- The shift, in the coordinate `1 / (p - n)`, of real part `x`. -/
def axisShift (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition ((x + 2 * (2 * (n + 9) : ℝ)⁻¹) * (2 * (n + 9))) * (2 * (n + 9) : ℝ)⁻¹

/-- The denominator of the stretch. -/
def stretchDen (n : ℕ) (p : ℂ) : ℂ :=
  1 + (p - n) * (axisShift n ((p - n)⁻¹).re : ℝ)

/-- **The stretch**: the translation of `1 / (p - n)` towards the imaginary axis; it carries the
open disc of centre `-9` and radius `n + 9` onto the half-plane `re p < n`. -/
def stretch (n : ℕ) (p : ℂ) : ℂ :=
  n + (p - n) / stretchDen n p

theorem axisShift_nonneg (n : ℕ) (x : ℝ) : 0 ≤ axisShift n x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)

theorem axisShift_le (n : ℕ) (x : ℝ) : axisShift n x ≤ (2 * (n + 9) : ℝ)⁻¹ :=
  mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)

theorem axisShift_of_le {x : ℝ} (h : x ≤ -(n + 9 : ℝ)⁻¹) : axisShift n x = 0 := by
  rw [axisShift, Real.smoothTransition.zero_of_nonpos, zero_mul]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  rw [mul_inv]
  linarith

theorem axisShift_self : axisShift n (-(2 * (n + 9) : ℝ)⁻¹) = (2 * (n + 9) : ℝ)⁻¹ := by
  have h : (2 * ((n : ℝ) + 9))⁻¹ * (2 * (n + 9)) = 1 := inv_mul_cancel₀ (by positivity)
  rw [axisShift, Real.smoothTransition.one_of_one_le, one_mul]
  linarith

theorem strictMono_add_axisShift (n : ℕ) : StrictMono fun x => x + axisShift n x := by
  intro a b hab
  have : axisShift n a ≤ axisShift n b :=
    mul_le_mul_of_nonneg_right (Real.smoothTransition.monotone
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
  simp only
  linarith

theorem add_axisShift_neg_iff {x : ℝ} : x + axisShift n x < 0 ↔ x < -(2 * (n + 9) : ℝ)⁻¹ := by
  have h := (strictMono_add_axisShift n).lt_iff_lt (a := x) (b := -(2 * (n + 9) : ℝ)⁻¹)
  simp only [axisShift_self, neg_add_cancel] at h
  exact h

theorem contDiff_axisShift (n : ℕ) : ContDiff ℝ ∞ (axisShift n) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).mul contDiff_const)).mul contDiff_const

theorem norm_add_nine_lt_iff {p : ℂ} :
    ‖p + 9‖ < n + 9 ↔ p ≠ n ∧ ((p - n)⁻¹).re < -(2 * (n + 9) : ℝ)⁻¹ := by
  set w := p - n with hw
  have hp : p + 9 = w + ((n + 9 : ℝ) : ℂ) := by rw [hw]; push_cast; ring
  rw [hp, show p ≠ (n : ℂ) ↔ w ≠ 0 from sub_ne_zero.symm]
  constructor
  · intro h
    have hw0 : w ≠ 0 := fun e => by
      rw [e, zero_add, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h
      exact h.false
    refine ⟨hw0, ?_⟩
    have hsq : normSq (w + ((n + 9 : ℝ) : ℂ)) < ((n : ℝ) + 9) ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero] at hsq
    have hpos : 0 < normSq w := Complex.normSq_pos.2 hw0
    rw [Complex.inv_re, lt_neg, ← neg_div, inv_lt_iff_one_lt_mul₀ (by positivity),
      div_mul_eq_mul_div, lt_div_iff₀ hpos, Complex.normSq_apply]
    nlinarith
  · rintro ⟨hw0, h⟩
    have hpos : 0 < normSq w := Complex.normSq_pos.2 hw0
    rw [Complex.inv_re, lt_neg, ← neg_div, inv_lt_iff_one_lt_mul₀ (by positivity),
      div_mul_eq_mul_div, lt_div_iff₀ hpos, Complex.normSq_apply] at h
    have hsq : normSq (w + ((n + 9 : ℝ) : ℂ)) < ((n : ℝ) + 9) ^ 2 := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, add_zero]
      nlinarith
    rw [Complex.normSq_eq_norm_sq] at hsq
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

theorem inv_stretch_sub {p : ℂ} (hp : p ≠ n) :
    (stretch n p - n)⁻¹ = (p - n)⁻¹ + (axisShift n ((p - n)⁻¹).re : ℝ) := by
  have h : p - n ≠ 0 := sub_ne_zero.2 hp
  rw [stretch, add_sub_cancel_left, inv_div, stretchDen, add_div, one_div,
    mul_div_cancel_left₀ _ h]

theorem stretchDen_ne_zero {p : ℂ} (hp : ‖p + 9‖ < n + 9) : stretchDen n p ≠ 0 := by
  obtain ⟨hne, hlt⟩ := norm_add_nine_lt_iff.1 hp
  intro h
  have e := inv_stretch_sub hne
  rw [stretch, h, div_zero, add_zero, sub_self, inv_zero] at e
  have := congrArg Complex.re e
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at this
  linarith [(add_axisShift_neg_iff (n := n)).2 hlt]

theorem re_stretch_lt {p : ℂ} (hp : ‖p + 9‖ < n + 9) : (stretch n p).re < n := by
  obtain ⟨hne, hlt⟩ := norm_add_nine_lt_iff.1 hp
  have e := congrArg Complex.re (inv_stretch_sub hne)
  rw [Complex.add_re, Complex.ofReal_re, Complex.inv_re] at e
  have h₁ : (stretch n p - n).re / normSq (stretch n p - n) < 0 := by
    rw [e]
    exact add_axisShift_neg_iff.2 hlt
  rcases div_neg_iff.1 h₁ with ⟨-, h⟩ | ⟨h, -⟩
  · linarith [Complex.normSq_nonneg (stretch n p - n)]
  · simpa [sub_neg] using h

theorem stretch_injOn : InjOn (stretch n) {p | ‖p + 9‖ < n + 9} := by
  intro p hp q hq e
  obtain ⟨hp', -⟩ := norm_add_nine_lt_iff.1 hp
  obtain ⟨hq', -⟩ := norm_add_nine_lt_iff.1 hq
  have h := inv_stretch_sub hp'
  rw [e, inv_stretch_sub hq'] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  rw [← (strictMono_add_axisShift n).injective hre] at h
  exact (sub_left_inj.1 (inv_injective (add_right_cancel h))).symm

theorem exists_stretch_eq {z : ℂ} (hz : z.re < n) :
    ∃ p, ‖p + 9‖ < n + 9 ∧ stretch n p = z := by
  have hz0 : z - n ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    simp [h] at hz
  set u := (z - n)⁻¹ with hu
  have hu0 : u.re < 0 := by
    rw [hu, Complex.inv_re]
    exact div_neg_of_neg_of_pos (by simpa using hz) (Complex.normSq_pos.2 hz0)
  obtain ⟨x, hx⟩ : ∃ x, x + axisShift n x = u.re := by
    have h₁ := axisShift_le n (u.re - (2 * (n + 9) : ℝ)⁻¹)
    have h₂ := axisShift_nonneg n u.re
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (a := u.re - (2 * (n + 9) : ℝ)⁻¹) (b := u.re) (sub_le_self _ (by positivity))
      (continuous_id.add (contDiff_axisShift n).continuous).continuousOn
      (show u.re ∈ Icc _ _ from ⟨by dsimp; linarith, by dsimp; linarith⟩)
    exact ⟨x, hx⟩
  have hx0 : x < -(2 * (n + 9) : ℝ)⁻¹ := add_axisShift_neg_iff.1 (hx ▸ hu0)
  set v : ℂ := ⟨x, u.im⟩ with hv
  have hv0 : v ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [hv] at this
    linarith [show (0 : ℝ) < (2 * (n + 9) : ℝ)⁻¹ by positivity]
  have hne : (n : ℂ) + v⁻¹ ≠ n := by simpa using hv0
  refine ⟨n + v⁻¹, norm_add_nine_lt_iff.2 ⟨hne, by rw [add_sub_cancel_left, inv_inv]; exact hx0⟩,
    ?_⟩
  refine (sub_left_inj (a := (n : ℂ))).1 (inv_injective ?_)
  rw [inv_stretch_sub hne, add_sub_cancel_left, inv_inv, ← hu]
  exact Complex.ext (by rw [Complex.add_re, Complex.ofReal_re]; exact hx)
    (by rw [Complex.add_im, Complex.ofReal_im, add_zero])

theorem stretchDen_of_safe {p : ℂ} (h₁ : p.re ≤ n - 1 / 2) (h₂ : -1 ≤ p.re)
    (h₃ : |p.im| ≤ 1) : stretchDen n p = 1 := by
  have hx : 0 < normSq (p - n) :=
    Complex.normSq_pos.2 fun h => by
      rw [sub_eq_zero] at h
      rw [h] at h₁
      simp at h₁
      linarith
  rw [stretchDen, axisShift_of_le]
  · simp
  · have him : p.im ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h₃
    rw [Complex.inv_re, le_neg, ← neg_div, inv_le_iff_one_le_mul₀' (by positivity),
      mul_div_assoc', le_div_iff₀ hx, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero]
    nlinarith

theorem stretch_of_safe {p : ℂ} (h₁ : p.re ≤ n - 1 / 2) (h₂ : -1 ≤ p.re) (h₃ : |p.im| ≤ 1) :
    stretch n p = p := by
  rw [stretch, stretchDen_of_safe h₁ h₂ h₃, div_one, add_sub_cancel]

theorem stretch_of_mem_box {p : ℂ} (hp : p ∈ box n) : stretch n p = p :=
  stretch_of_safe hp.2.1.le hp.1.le hp.2.2.le

theorem stretch_slot (k : Fin n) : stretch n k.val = k.val :=
  stretch_of_mem_box (slot_mem_box k)

theorem norm_add_nine_lt_of_safe {p : ℂ} (h₁ : p.re ≤ n - 1 / 2) (h₂ : -1 ≤ p.re)
    (h₃ : |p.im| ≤ 1) : ‖p + 9‖ < n + 9 := by
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have him : p.im ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h₃
  simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
  nlinarith

theorem contDiffAt_stretchDen {p : ℂ} (hp : p ≠ n) : ContDiffAt ℝ ∞ (stretchDen n) p := by
  have h : ContDiffAt ℝ ∞ (fun q : ℂ => (q - n)⁻¹) p :=
    (contDiffAt_id.sub contDiffAt_const).inv (sub_ne_zero.2 hp)
  exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p ((contDiff_axisShift n).contDiffAt.comp p
      (Complex.reCLM.contDiff.contDiffAt.comp p h))))

theorem contDiffAt_stretch {p : ℂ} (hp : ‖p + 9‖ < n + 9) : ContDiffAt ℝ ∞ (stretch n) p := by
  have hne := (norm_add_nine_lt_iff.1 hp).1
  have h : ContDiffAt ℝ ∞ (fun q => (stretchDen n q)⁻¹) p :=
    (contDiffAt_stretchDen hne).inv (stretchDen_ne_zero hp)
  change ContDiffAt ℝ ∞ (fun q => (n : ℂ) + (q - n) / stretchDen n q) p
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.add ((contDiffAt_id.sub contDiffAt_const).mul h)

/-! ### The binding -/

theorem continuous_stretchDen (n : ℕ) : Continuous (stretchDen n) := by
  rw [continuous_iff_continuousAt]
  intro p
  rcases eq_or_ne p n with rfl | hp
  · have h₀ : Tendsto (fun q : ℂ => ‖q - n‖ * (2 * (n + 9) : ℝ)⁻¹) (𝓝 (n : ℂ)) (𝓝 0) := by
      have : Continuous fun q : ℂ => ‖q - n‖ * (2 * (n + 9) : ℝ)⁻¹ := by fun_prop
      simpa using this.tendsto (n : ℂ)
    have h : Tendsto (fun q : ℂ => (q - n) * (axisShift n ((q - n)⁻¹).re : ℝ)) (𝓝 (n : ℂ))
        (𝓝 0) := by
      refine squeeze_zero_norm (fun q => ?_) h₀
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (axisShift_nonneg n _)]
      exact mul_le_mul_of_nonneg_left (axisShift_le n _) (norm_nonneg _)
    have h' : Tendsto (stretchDen n) (𝓝 (n : ℂ)) (𝓝 (1 + 0)) := h.const_add (1 : ℂ)
    rw [ContinuousAt, show stretchDen n (n : ℂ) = 1 by simp [stretchDen]]
    rwa [add_zero] at h'
  · exact (contDiffAt_stretchDen hp).continuousAt

theorem normSq_add_stretchDen_pos (n : ℕ) (p : ℂ) :
    0 < normSq (p - n) + normSq (stretchDen n p) := by
  rcases eq_or_ne p n with rfl | hp
  · simp [stretchDen]
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 (sub_ne_zero.2 hp))
      (Complex.normSq_nonneg _)

/-- The direction in `ℝ⁴` of the image of `p` turned by the angle `θ`. -/
def bindingVec (n : ℕ) (x : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[-2 * ((x.1 - n) * starRingEnd ℂ (stretchDen n x.1)).re * Real.cos x.2,
    -2 * ((x.1 - n) * starRingEnd ℂ (stretchDen n x.1)).re * Real.sin x.2,
    -2 * ((x.1 - n) * starRingEnd ℂ (stretchDen n x.1)).im,
    normSq (x.1 - n) - normSq (stretchDen n x.1)]

theorem bindingVec_ne_zero (n : ℕ) (x : ℂ × ℝ) : bindingVec n x ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [bindingVec] at h0 h1 h2 h3
  set W := (x.1 - n) * starRingEnd ℂ (stretchDen n x.1) with hW
  have hW0 : W = 0 := by
    refine Complex.ext ?_ (by simpa [hW] using h2)
    have hs := Real.cos_sq_add_sin_sq x.2
    simp only [Complex.zero_re]
    have a0 : W.re * Real.cos x.2 = 0 := by simpa [hW] using h0
    have a1 : W.re * Real.sin x.2 = 0 := by simpa [hW] using h1
    calc W.re = W.re * (Real.cos x.2 ^ 2 + Real.sin x.2 ^ 2) := by rw [hs, mul_one]
      _ = (W.re * Real.cos x.2) * Real.cos x.2 + (W.re * Real.sin x.2) * Real.sin x.2 := by ring
      _ = 0 := by rw [a0, a1]; simp
  have hpos := normSq_add_stretchDen_pos n x.1
  have hmul : normSq (x.1 - n) * normSq (stretchDen n x.1) = 0 := by
    rw [← Complex.normSq_conj (stretchDen n x.1), ← Complex.normSq_mul, ← hW, hW0, map_zero]
  rcases mul_eq_zero.1 hmul with h' | h' <;> linarith

/-- **The disc turned about its boundary**, onto the 3-sphere: off the boundary it is the
stretched point turned about the axis. -/
def binding (n : ℕ) (x : ℂ × ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨‖bindingVec n x‖⁻¹ • bindingVec n x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (bindingVec_ne_zero n x))]⟩

theorem continuous_binding (n : ℕ) : Continuous (binding n) := by
  have h : Continuous (bindingVec n) := by
    have hD := continuous_stretchDen n
    unfold bindingVec
    generalize stretchDen n = D at hD ⊢
    fun_prop
  exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.2 (bindingVec_ne_zero n x)).smul h).subtype_mk _

/-- **The binding map off the boundary.** -/
theorem binding_eq_stereoInv {p : ℂ} (hp : stretchDen n p ≠ 0) (θ : ℝ) :
    binding n (p, θ) = Knot.stereoInv
      (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (stretch n p)) θ) := by
  set D := stretchDen n p with hD
  have hD0 : 0 < normSq D := Complex.normSq_pos.2 hp
  have hs : stretch n p - n = (p - n) * starRingEnd ℂ D / (normSq D : ℂ) := by
    rw [stretch, add_sub_cancel_left, ← hD, ← Complex.mul_conj]
    have : starRingEnd ℂ D ≠ 0 := by simpa using hp
    field_simp
  set W := (p - n) * starRingEnd ℂ D with hW
  have hr : (stretch n p).re = n + W.re / normSq D := by
    have := congrArg Complex.re hs
    rw [Complex.sub_re, Complex.natCast_re, Complex.div_ofReal_re] at this
    linarith
  have hi : (stretch n p).im = W.im / normSq D := by
    have := congrArg Complex.im hs
    rwa [Complex.sub_im, Complex.natCast_im, sub_zero, Complex.div_ofReal_im] at this
  set v := Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (stretch n p)) θ with hv
  have hvn : ‖v‖ ^ 2 = normSq (p - n) / normSq D := by
    have hWn : W.re * W.re + W.im * W.im = normSq (p - n) * normSq D := by
      rw [← Complex.normSq_apply, hW, Complex.normSq_mul, Complex.normSq_conj]
    rw [Knot.norm_sq_eq_sum_three]
    simp [hv, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos, hr, hi]
    field_simp
    linear_combination hWn + (W.re ^ 2) * Real.cos_sq_add_sin_sq θ
  have hvec : bindingVec n (p, θ) = normSq D • Knot.stereoVec v := by
    ext i
    simp only [bindingVec, Knot.stereoVec, hvn, ← hD, ← hW]
    fin_cases i <;>
      simp [hv, Braid.ClosedBraid.cyl, Braid.ClosedBraid.pagePos, hr, hi] <;> field_simp
  refine Subtype.ext ?_
  simp only [binding, Knot.stereoInv, hvec, norm_smul, Real.norm_of_nonneg hD0.le, smul_smul]
  congr 1
  field_simp

end DefectTQFT.SurgeryHQFT.OpenBook
