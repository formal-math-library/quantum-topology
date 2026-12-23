/-
One-variable profiles for squeezing the standard model of a star chart onto a small neighbourhood
of its planar pieces.
-/
import Canon.Lemmas.Clasper.StdTube

/-!
# Profiles for squeezing the standard pieces

* `Clasper.capAbove a η`: the identity up to `a`, increasing and bounded by `a + η`.
* `Clasper.capBetween a η`: the identity on `[-a, a]`, odd, increasing, bounded by `a + η`.
* `Clasper.sideBound η`: a smooth bound, between the half width of the standard disc with its
  band and that width plus `η`, symmetric about the midpoint of the band.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Clasper

/-! ### Caps -/

/-- The profile lies below the identity. -/
theorem compressProfile_le_self (x : ℝ) : compressProfile x ≤ x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [compressProfile_of_nonpos hx]
  · exact div_le_self hx.le (one_le_compressProfile_den x)

/-- The map of the line which is the identity up to `a` and increases beyond it to at most
`a + η`. -/
def capAbove (a η x : ℝ) : ℝ := a + η * compressProfile ((x - a) / η)

variable {a η x : ℝ}

/-- The cap is the identity up to its threshold. -/
theorem capAbove_of_le (hη : 0 < η) (hx : x ≤ a) : capAbove a η x = x := by
  rw [capAbove, compressProfile_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
  field_simp
  ring

/-- The cap lies below the identity. -/
theorem capAbove_le_self (hη : 0 < η) : capAbove a η x ≤ x := by
  have h := mul_le_mul_of_nonneg_left (compressProfile_le_self ((x - a) / η)) hη.le
  rw [mul_div_cancel₀ _ hη.ne'] at h
  rw [capAbove]
  linarith

/-- The cap is bounded by its threshold plus `η`. -/
theorem capAbove_le (hη : 0 < η) : capAbove a η x ≤ a + η := by
  have h := mul_le_mul_of_nonneg_left (compressProfile_le_one ((x - a) / η)) hη.le
  rw [capAbove]
  linarith

/-- The cap has positive derivative, equal to one up to the threshold. -/
theorem exists_hasDerivAt_capAbove (hη : 0 < η) (x : ℝ) :
    ∃ d, 0 < d ∧ (x ≤ a → d = 1) ∧ HasDerivAt (capAbove a η) d x := by
  have h1 : HasDerivAt (fun y => (y - a) / η) (1 / η) x :=
    ((hasDerivAt_id x).sub_const a).div_const η
  have h2 : HasDerivAt (capAbove a η)
      (η * ((1 - expNegInvGlue ((x - a) / η)) /
        (1 + (x - a) / η * expNegInvGlue ((x - a) / η)) ^ 2 * (1 / η))) x :=
    ((HasDerivAt.comp (h₂ := compressProfile) x (hasDerivAt_compressProfile ((x - a) / η))
      h1).const_mul η).const_add a
  refine ⟨_, mul_pos hη (mul_pos (compressProfile_deriv_pos _) (one_div_pos.2 hη)),
    fun hx => ?_, h2⟩
  rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)]
  simp [field]

/-- The cap is strictly increasing. -/
theorem strictMono_capAbove (hη : 0 < η) : StrictMono (capAbove a η) := fun x y hxy => by
  have := mul_lt_mul_of_pos_left
    (strictMono_compressProfile (div_lt_div_of_pos_right (sub_lt_sub_right hxy a) hη)) hη
  rw [capAbove, capAbove]
  linarith

/-- Beyond its threshold the cap stays beyond it. -/
theorem lt_capAbove (hη : 0 < η) (hx : a < x) : a < capAbove a η x := by
  simpa [capAbove_of_le hη le_rfl] using strictMono_capAbove (a := a) hη hx

/-- The cap depends smoothly on the threshold and the argument. -/
theorem contDiffAt_capAbove {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {A X : V → ℝ}
    {p : V} (η : ℝ) (hA : ContDiffAt ℝ ∞ A p) (hX : ContDiffAt ℝ ∞ X p) :
    ContDiffAt ℝ ∞ (fun q => capAbove (A q) η (X q)) p :=
  hA.add (contDiffAt_const.mul
    (contDiff_compressProfile.contDiffAt.comp p ((hX.sub hA).div_const η)))

/-- The odd map of the line which is the identity on `[-a, a]` and maps the line into
`[-(a + η), a + η]`. -/
def capBetween (a η x : ℝ) : ℝ := capAbove a η x - capAbove a η (-x) - x

/-- The two-sided cap is odd. -/
theorem capBetween_neg (a η x : ℝ) : capBetween a η (-x) = -capBetween a η x := by
  rw [capBetween, capBetween, neg_neg]
  ring

/-- The two-sided cap is the identity between its thresholds. -/
theorem capBetween_of_abs_le (hη : 0 < η) (hx : |x| ≤ a) : capBetween a η x = x := by
  rw [abs_le] at hx
  rw [capBetween, capAbove_of_le hη hx.2, capAbove_of_le hη (by linarith : -x ≤ a)]
  ring

/-- The two-sided cap is bounded by its threshold plus `η`, and does not enlarge. -/
theorem abs_capBetween_le (ha : 0 ≤ a) (hη : 0 < η) :
    |capBetween a η x| ≤ a + η ∧ |capBetween a η x| ≤ |x| := by
  rcases le_or_gt |x| a with h | h
  · rw [capBetween_of_abs_le hη h]
    exact ⟨by linarith, le_rfl⟩
  · rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h
      have e : capBetween a η x = capAbove a η x := by
        rw [capBetween, capAbove_of_le hη (by linarith : -x ≤ a)]
        ring
      have h1 := lt_capAbove hη h
      rw [e, abs_of_nonneg h0, abs_of_nonneg (by linarith)]
      exact ⟨capAbove_le hη, capAbove_le_self hη⟩
    · rw [abs_of_nonpos h0] at h
      have e : capBetween a η x = -capAbove a η (-x) := by
        rw [capBetween, capAbove_of_le hη (by linarith : x ≤ a)]
        ring
      have h1 := lt_capAbove hη h
      rw [e, abs_neg, abs_of_nonpos h0, abs_of_nonneg (by linarith)]
      exact ⟨capAbove_le hη, capAbove_le_self hη⟩

/-- The two-sided cap has positive derivative. -/
theorem exists_hasDerivAt_capBetween (ha : 0 ≤ a) (hη : 0 < η) (x : ℝ) :
    ∃ d, 0 < d ∧ HasDerivAt (capBetween a η) d x := by
  obtain ⟨d, hd0, hd1, hd⟩ := exists_hasDerivAt_capAbove (a := a) hη x
  obtain ⟨e, he0, he1, he⟩ := exists_hasDerivAt_capAbove (a := a) hη (-x)
  refine ⟨d - e * -1 - 1, ?_, (hd.sub (he.comp x (hasDerivAt_neg x))).sub (hasDerivAt_id x)⟩
  rcases le_total x a with h | h
  · rw [hd1 h]
    linarith
  · rw [he1 (by linarith)]
    linarith

/-! ### The side bound -/

/-- The half width `√(841/100 - x²)` of the disc of radius `29/10` at the abscissa `x`. -/
def halfChord (x : ℝ) : ℝ := Real.sqrt (841 / 100 - x ^ 2)

/-- The weight which is `1` on `[1, 2]` and `0` outside `[0, 2 + η / 4]`. -/
def sideWeight (η x : ℝ) : ℝ :=
  Real.smoothTransition ((2 + η / 4 - x) / (η / 4)) * Real.smoothTransition x

/-- A smooth bound for the half width of the standard disc with its band at the abscissa `x`,
exceeding it by at most `η`, and symmetric about the midpoint `13/5` of the band. -/
def sideBound (η x : ℝ) : ℝ :=
  21 / 10 + η + sideWeight η x * (halfChord x - 21 / 10) +
    sideWeight η (26 / 5 - x) * (halfChord (26 / 5 - x) - 21 / 10)

/-- The side bound is symmetric about the midpoint of the band. -/
theorem sideBound_flip (η x : ℝ) : sideBound η (26 / 5 - x) = sideBound η x := by
  rw [sideBound, sideBound, sub_sub_cancel]
  ring

/-- The weight vanishes beyond `2 + η / 4`. -/
theorem sideWeight_of_ge (hη : 0 < η) (hx : 2 + η / 4 ≤ x) : sideWeight η x = 0 := by
  rw [sideWeight, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

/-- The weight lies between `0` and `1`. -/
theorem sideWeight_mem (η x : ℝ) : 0 ≤ sideWeight η x ∧ sideWeight η x ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

/-- The weighted excess is smooth. -/
theorem contDiff_sideWeight_mul (hη : 0 < η) (hη' : η ≤ 1 / 200) :
    ContDiff ℝ ∞ fun x => sideWeight η x * (halfChord x - 21 / 10) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hw : ContDiffAt ℝ ∞ (sideWeight η) x :=
    (Real.smoothTransition.contDiff.contDiffAt.comp x
      ((contDiffAt_const.sub contDiffAt_id).div_const _)).mul
        Real.smoothTransition.contDiffAt
  by_cases hx : -(14 / 5) < x ∧ x < 14 / 5
  · exact hw.mul (((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
      (by nlinarith : (841 / 100 - x ^ 2 : ℝ) ≠ 0)).sub contDiffAt_const)
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    rcases not_and_or.1 hx with h | h
    · filter_upwards [Iio_mem_nhds (show x < 0 by linarith [not_lt.1 h])] with y hy
      simp [sideWeight, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
    · filter_upwards [Ioi_mem_nhds (show (27 / 10 : ℝ) < x by linarith [not_lt.1 h])] with y hy
      have hy' : (27 / 10 : ℝ) < y := hy
      simp [sideWeight_of_ge hη (by linarith : 2 + η / 4 ≤ y)]

/-- The side bound is smooth. -/
theorem contDiff_sideBound (hη : 0 < η) (hη' : η ≤ 1 / 200) : ContDiff ℝ ∞ (sideBound η) :=
  (contDiff_const.add (contDiff_sideWeight_mul hη hη')).add
    ((contDiff_sideWeight_mul hη hη').comp (contDiff_const.sub contDiff_id))

/-- The side bound is positive. -/
theorem sideBound_pos (hη : 0 < η) (hη' : η ≤ 1 / 200) (x : ℝ) : 0 < sideBound η x := by
  have key : ∀ y, -(21 / 10 : ℝ) ≤ sideWeight η y * (halfChord y - 21 / 10) := fun y => by
    obtain ⟨h0, h1⟩ := sideWeight_mem η y
    have := Real.sqrt_nonneg (841 / 100 - y ^ 2)
    rw [halfChord]
    nlinarith
  unfold sideBound
  rcases le_total x (13 / 5) with h | h
  · rw [sideWeight_of_ge hη (by linarith : 2 + η / 4 ≤ 26 / 5 - x), zero_mul]
    linarith [key x]
  · rw [sideWeight_of_ge hη (by linarith : 2 + η / 4 ≤ x), zero_mul]
    linarith [key (26 / 5 - x)]

/-- Between the abscissas `1` and `2` the side bound is the half width of the disc plus `η`. -/
theorem sideBound_of_mem_disc (hη : 0 < η) (hη' : η ≤ 1 / 200) (h1 : 1 ≤ x) (h2 : x ≤ 2) :
    sideBound η x = halfChord x + η := by
  have e : sideWeight η x = 1 := by
    rw [sideWeight, Real.smoothTransition.one_of_one_le h1, mul_one,
      Real.smoothTransition.one_of_one_le]
    rw [le_div_iff₀ (by linarith)]
    linarith
  unfold sideBound
  rw [e, sideWeight_of_ge hη (by linarith : 2 + η / 4 ≤ 26 / 5 - x)]
  ring

/-- Along the band the side bound is strictly between `21/10` and `21/10 + η`, inclusive above. -/
theorem sideBound_of_mem_band (hη : 0 < η) (hη' : η ≤ 1 / 200) (h1 : 2 ≤ x) (h2 : x ≤ 16 / 5) :
    21 / 10 < sideBound η x ∧ sideBound η x ≤ 21 / 10 + η := by
  wlog hx : x ≤ 13 / 5 generalizing x with H
  · rw [← sideBound_flip]
    exact H (by linarith) (by linarith) (by linarith)
  have key : -(η / 2) ≤ sideWeight η x * (halfChord x - 21 / 10) ∧
      sideWeight η x * (halfChord x - 21 / 10) ≤ 0 := by
    obtain ⟨w0, w1⟩ := sideWeight_mem η x
    rcases le_or_gt (2 + η / 4) x with h | h
    · rw [sideWeight_of_ge hη h]
      constructor <;> linarith
    · have a1 : halfChord x ≤ 21 / 10 := by
        rw [halfChord, Real.sqrt_le_left (by norm_num)]
        nlinarith
      have a2 : 21 / 10 - η / 2 ≤ halfChord x := by
        rw [halfChord]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith
      constructor <;> nlinarith
  unfold sideBound
  rw [sideWeight_of_ge hη (by linarith : 2 + η / 4 ≤ 26 / 5 - x)]
  constructor <;> linarith [key.1, key.2]

end Clasper
