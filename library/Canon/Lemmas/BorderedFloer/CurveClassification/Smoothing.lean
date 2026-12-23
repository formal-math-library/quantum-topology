/-
Immersed curves freely homotopic to the curves of reduced words.
-/
import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rounding the corners of a reduced word

The curve through centres of squares of a reduced cyclic word has corners.  We round them: in the
last third of a step the velocity turns from this step to the next one, which is possible without
stopping as no step is followed by its opposite.  The rounded curve stays within a third of the
lines through the centres of squares, so the linear homotopy to the curve of the word misses the
lattice.

## Main definitions

* `BorderedFloer.CurveClassification.turn`: the primitive of the turning function.
* `BorderedFloer.CurveClassification.roundedCurve`: the rounded curve of a word.

## Main statements

* `BorderedFloer.CurveClassification.exists_isImmersedCurve_isFreelyHomotopic_wordCurve`: the
  curve of a reduced word is freely homotopic to an immersed curve.
-/

open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace BorderedFloer.CurveClassification

/-! ### The turning function -/

/-- The weight of the next step in the velocity: zero up to two thirds of a step, one from its
end on. -/
def turnRate (x : ℝ) : ℝ :=
  smoothTransition (3 * x - 2)

/-- The distance covered in the direction of the next step. -/
def turn (x : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..x, turnRate v

/-- The turning weight is continuous. -/
theorem continuous_turnRate : Continuous turnRate :=
  smoothTransition.continuous.comp (by fun_prop)

/-- The derivative of the covered distance is the turning weight. -/
theorem hasDerivAt_turn (x : ℝ) : HasDerivAt turn (turnRate x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right (continuous_turnRate.intervalIntegrable _ _)
    continuous_turnRate.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_turnRate.continuousAt).hasDerivAt

/-- The covered distance is smooth. -/
theorem contDiff_turn : ContDiff ℝ ∞ turn := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAt_turn x).differentiableAt, ?_⟩
  rw [show deriv turn = turnRate from funext fun x => (hasDerivAt_turn x).deriv]
  exact smoothTransition.contDiff.comp (by fun_prop)

/-- There is no turning in the first two thirds of a step. -/
theorem turn_eq_zero {x : ℝ} (hx : x ≤ 2 / 3) : turn x = 0 := by
  have h : Set.EqOn turnRate (fun _ => 0) (Set.uIcc 0 x) := fun v hv => by
    have hv' : v ≤ 2 / 3 := le_trans hv.2 (max_le (by norm_num) hx)
    exact smoothTransition.zero_of_nonpos (by linarith)
  simp [turn, intervalIntegral.integral_congr h]

/-- After the end of a step the curve runs in the direction of the next step alone. -/
theorem turn_one_add {x : ℝ} (hx : 0 ≤ x) : turn (1 + x) = turn 1 + x := by
  have h : Set.EqOn turnRate (fun _ => 1) (Set.uIcc 1 (1 + x)) := fun v hv => by
    have hv' : 1 ≤ v := le_trans (le_min le_rfl (by linarith)) hv.1
    exact smoothTransition.one_of_one_le (by linarith)
  rw [turn, ← intervalIntegral.integral_add_adjacent_intervals
    (continuous_turnRate.intervalIntegrable 0 1) (continuous_turnRate.intervalIntegrable 1 (1 + x)),
    intervalIntegral.integral_congr h]
  simp [turn]

/-- The covered distance lies between zero and a third within a step. -/
theorem turn_mem_Icc {x : ℝ} (hx : x ≤ 1) : turn x ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  have h1 : Monotone turn := monotone_of_deriv_nonneg
    (fun y => (hasDerivAt_turn y).differentiableAt) fun y => by
      rw [(hasDerivAt_turn y).deriv]
      exact smoothTransition.nonneg _
  have hd : ∀ y, HasDerivAt (fun z => z - turn z) (1 - turnRate y) y := fun y =>
    (hasDerivAt_id y).sub (hasDerivAt_turn y)
  have h2 : Monotone fun z => z - turn z := monotone_of_deriv_nonneg
    (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]
      exact sub_nonneg.2 (smoothTransition.le_one _)
  have h3 : (2 / 3 : ℝ) - turn (2 / 3) ≤ 1 - turn 1 := h2 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  rw [turn_eq_zero le_rfl] at h3
  refine ⟨?_, by linarith [h1 hx]⟩
  rcases le_total x (2 / 3) with h | h
  · exact (turn_eq_zero h).ge
  · exact (turn_eq_zero (le_refl (2 / 3 : ℝ))).ge.trans (h1 h)

/-! ### Steps and vertices -/

variable {k : ℕ} (w : Fin (k + 1) → ZMod 4)

/-- The step after the vertex `j` of the periodic path of a word. -/
def wordStep (j : ℤ) : ℝ × ℝ :=
  stepVector (w (Fin.ofNat (k + 1) (j % (k + 1 : ℤ)).toNat))

/-- The steps repeat with the length of the word. -/
theorem wordStep_add_length (j : ℤ) : wordStep w (j + (k + 1 : ℤ)) = wordStep w j := by
  rw [wordStep, wordStep, Int.add_emod_right]

/-- Consecutive vertices differ by the step between them. -/
theorem wordVertex_add_one (j : ℤ) : wordVertex w (j + 1) = wordVertex w j + wordStep w j := by
  have hN : (0 : ℤ) < k + 1 := by omega
  have hr0 := Int.emod_nonneg j hN.ne'
  have hrN := Int.emod_lt_of_pos j hN
  have hj := Int.mul_ediv_add_emod j (k + 1 : ℤ)
  generalize hq : j / (k + 1 : ℤ) = q at hj
  generalize hr : j % (k + 1 : ℤ) = r at hj hr0 hrN
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
  have hn : n < k + 1 := by exact_mod_cast hrN
  have hstep : wordStep w j = stepVector (w ⟨n, hn⟩) := by
    rw [wordStep, hr]
    congr 2
    ext
    simp [Fin.ofNat, Nat.mod_eq_of_lt hn]
  let f : Fin (k + 1) → ℝ × ℝ := fun i => stepVector (w i)
  have key : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < (n : ℤ) + 1), f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < (n : ℤ)), f i +
        f ⟨n, hn⟩ := by
    rw [show Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < (n : ℤ) + 1) =
      insert ⟨n, hn⟩ (Finset.univ.filter fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < (n : ℤ)) from by
        ext i; simp [Fin.ext_iff]; omega]
    rw [Finset.sum_insert (by simp)]
    abel
  rw [hstep]
  simp only [wordVertex, hq, hr]
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with hlt | heq
  · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique hN).2
      (show ((n : ℤ) + 1) + (k + 1 : ℤ) * q = j + 1 ∧ 0 ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 < k + 1 from
        ⟨by linarith, by omega, by omega⟩)
    rw [h1, h2, key]
    simp only [f]
    abel
  · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique hN).2
      (show (0 : ℤ) + (k + 1 : ℤ) * (q + 1) = j + 1 ∧ (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < k + 1 from
        ⟨by rw [mul_add, mul_one]; omega, le_rfl, hN⟩)
    have hall : Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < (n : ℤ) + 1) =
        Finset.univ := Finset.filter_true_of_mem fun i _ => by omega
    have hnone : Finset.univ.filter (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < 0) = ∅ :=
      Finset.filter_false_of_mem fun i _ => by omega
    rw [hall] at key
    rw [h1, h2, hnone, Finset.sum_empty, key]
    simp only [f, Int.cast_add, Int.cast_one, add_smul, one_smul]
    abel

/-- The lattice vector of a step. -/
def stepShift (d : ZMod 4) : ℤ × ℤ :=
  if d = 0 then (0, -1) else if d = 1 then (-1, 0) else if d = 2 then (0, 1) else (1, 0)

/-- A step is the lattice vector with the same coordinates. -/
theorem latticePoint_stepShift (d : ZMod 4) : latticePoint (stepShift d) = stepVector d := by
  unfold stepShift stepVector
  split_ifs <;> simp [latticePoint]

/-- A sum of lattice points is a lattice point. -/
theorem latticePoint_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ × ℤ) :
    latticePoint (∑ i ∈ s, f i) = ∑ i ∈ s, latticePoint (f i) := by
  simp [latticePoint, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

/-- The vertices repeat up to the displacement of the word. -/
theorem wordVertex_add_length (j : ℤ) :
    wordVertex w (j + (k + 1 : ℤ)) = wordVertex w j + latticePoint (∑ i, stepShift (w i)) := by
  simp only [wordVertex, latticePoint_sum, latticePoint_stepShift,
    Int.add_ediv_of_dvd_right (dvd_refl (k + 1 : ℤ)),
    Int.ediv_self (show (k + 1 : ℤ) ≠ 0 by omega), Int.add_emod_right, Int.cast_add, Int.cast_one,
    add_smul, one_smul]
  abel

/-- The vertices are centres of squares. -/
theorem exists_wordVertex_eq (j : ℤ) :
    ∃ p : ℤ × ℤ, wordVertex w j = (1 / 2, 1 / 2) + latticePoint p := by
  refine ⟨(j / (k + 1 : ℤ)) • (∑ i, stepShift (w i)) + ∑ i ∈ Finset.univ.filter
    (fun i : Fin (k + 1) => ((i : ℕ) : ℤ) < j % (k + 1 : ℤ)), stepShift (w i), ?_⟩
  simp only [wordVertex, ← latticePoint_stepShift, ← latticePoint_sum]
  simp [latticePoint, Prod.ext_iff]
  constructor <;> ring

/-- The centre of a square is a half away from every integer line. -/
theorem half_add_ne_intCast {y : ℝ} (h1 : -(1 / 3) ≤ y) (h2 : y ≤ 1 / 3) (a n : ℤ) :
    1 / 2 + (a : ℝ) + y ≠ n := by
  intro h
  have h3 : (0 : ℝ) < n - a := by linarith
  have h4 : (n : ℝ) - a < 1 := by linarith
  have h5 : (0 : ℤ) < n - a := by exact_mod_cast h3
  have h6 : n - a < 1 := by exact_mod_cast h4
  omega

/-- A point within a third of a line of centres of squares is no lattice point. -/
theorem center_add_smul_stepVector_ne (p q : ℤ × ℤ) (a : ℝ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) (1 / 3)) (d e : ZMod 4) (hde : e ≠ d + 2) :
    ((1 / 2, 1 / 2) + latticePoint p : ℝ × ℝ) + a • stepVector d + y • stepVector e ≠
      latticePoint q := by
  intro h
  obtain ⟨hx, hz⟩ := Prod.ext_iff.1 h
  obtain ⟨h1, h2⟩ := hy
  have hc : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hc d with rfl | rfl | rfl | rfl <;> rcases hc e with rfl | rfl | rfl | rfl <;>
    simp +decide [stepVector, latticePoint] at hde hx hz <;>
    first
      | exact half_add_ne_intCast (y := 0) (by norm_num) (by norm_num) p.1 q.1 (by linarith)
      | exact half_add_ne_intCast (y := 0) (by norm_num) (by norm_num) p.2 q.2 (by linarith)
      | exact half_add_ne_intCast (y := y) (by linarith) h2 p.1 q.1 (by linarith)
      | exact half_add_ne_intCast (y := y) (by linarith) h2 p.2 q.2 (by linarith)
      | exact half_add_ne_intCast (y := -y) (by linarith) (by linarith) p.1 q.1 (by linarith)
      | exact half_add_ne_intCast (y := -y) (by linarith) (by linarith) p.2 q.2 (by linarith)

/-- A combination of a step and a next one with weights summing to one is not zero. -/
theorem sub_smul_add_smul_stepVector_ne_zero (c : ℝ) (d e : ZMod 4) (hde : e ≠ d + 2) :
    (1 - c) • stepVector d + c • stepVector e ≠ 0 := by
  intro h
  obtain ⟨hx, hz⟩ := Prod.ext_iff.1 h
  have hc : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases hc d with rfl | rfl | rfl | rfl <;> rcases hc e with rfl | rfl | rfl | rfl <;>
    simp +decide [stepVector] at hde hx hz <;> linarith

/-- The steps after consecutive vertices are never opposite in a reduced word. -/
theorem exists_wordStep_eq (hw : IsReducedWord w) (j : ℤ) :
    ∃ d e, e ≠ d + 2 ∧ wordStep w j = stepVector d ∧ wordStep w (j + 1) = stepVector e := by
  refine ⟨_, _, hw (Fin.ofNat (k + 1) (j % (k + 1 : ℤ)).toNat), rfl, ?_⟩
  rw [wordStep]
  congr 2
  have hN : (0 : ℤ) < k + 1 := by omega
  have hr0 := Int.emod_nonneg j hN.ne'
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hr0
  rw [Int.add_emod, hn, ← Fin.val_inj]
  simp only [Fin.val_add, Fin.ofNat, Int.toNat_natCast, Fin.val_one']
  have he : ((1 : ℤ) % (k + 1 : ℤ)) = ((1 % (k + 1) : ℕ) : ℤ) := by push_cast; rfl
  have he' : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [he, he', ← Nat.cast_add, ← Int.natCast_mod, Int.toNat_natCast]
  simp [Nat.add_mod]

/-! ### The rounded curve -/

/-- The rounded curve near the step after the vertex `j`. -/
def roundedArc (j : ℤ) (u : ℝ) : ℝ × ℝ :=
  wordVertex w j + (u - j + turn 1 - turn (u - j)) • wordStep w j +
    turn (u - j) • wordStep w (j + 1)

/-- The rounded curve of a word, with one step in a unit of time. -/
def roundedPath (u : ℝ) : ℝ × ℝ :=
  roundedArc w ⌊u⌋ u

/-- The rounded curve of a word, with one period in a unit of time. -/
def roundedCurve (t : ℝ) : ℝ × ℝ :=
  roundedPath w ((k + 1 : ℝ) * t)

/-- Each piece of the rounded path agrees with the path up to two thirds of the next step. -/
theorem roundedPath_eq_roundedArc {j : ℤ} {u : ℝ}
    (hu : u ∈ Set.Ioo (j : ℝ) (j + 1 + 2 / 3)) : roundedPath w u = roundedArc w j u := by
  obtain ⟨h1, h2⟩ := hu
  rcases lt_or_ge u (j + 1) with h | h
  · rw [roundedPath, Int.floor_eq_iff.2 ⟨h1.le, h⟩]
  · have hf : ⌊u⌋ = j + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [roundedPath, hf, roundedArc, roundedArc]
    rw [show u - (j : ℝ) = 1 + (u - ((j + 1 : ℤ) : ℝ)) by push_cast; ring,
      turn_one_add (by push_cast; linarith), turn_eq_zero (x := u - ((j + 1 : ℤ) : ℝ))
        (by push_cast; linarith), wordVertex_add_one]
    simp only [zero_smul, add_zero, sub_zero, add_smul, sub_smul, one_smul]
    abel

/-- Near every time the rounded path is one of its pieces. -/
theorem exists_eventuallyEq_roundedArc (u : ℝ) :
    ∃ j, roundedPath w =ᶠ[nhds u] roundedArc w j := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, u ∈ Set.Ioo (j : ℝ) (j + 1 + 2 / 3) := by
    refine ⟨⌊u - 1 / 3⌋, ?_, ?_⟩
    · linarith [Int.floor_le (u - 1 / 3)]
    · linarith [Int.lt_floor_add_one (u - 1 / 3)]
  exact ⟨j, Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hj)
    fun v hv => roundedPath_eq_roundedArc w hv⟩

/-- The pieces are smooth. -/
theorem contDiff_roundedArc (j : ℤ) : ContDiff ℝ ∞ (roundedArc w j) := by
  have h : ContDiff ℝ ∞ fun u : ℝ => turn (u - j) := contDiff_turn.comp (by fun_prop)
  unfold roundedArc
  fun_prop

/-- The rounded curve is smooth. -/
theorem contDiff_roundedCurve : ContDiff ℝ ∞ (roundedCurve w) := by
  have h : ContDiff ℝ ∞ (roundedPath w) := contDiff_iff_contDiffAt.2 fun u => by
    obtain ⟨j, hj⟩ := exists_eventuallyEq_roundedArc w u
    exact (contDiff_roundedArc w j).contDiffAt.congr_of_eventuallyEq hj
  exact h.comp (by fun_prop)

/-- The velocity of the rounded curve vanishes nowhere. -/
theorem deriv_roundedCurve_ne_zero (hw : IsReducedWord w) (t : ℝ) :
    deriv (roundedCurve w) t ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_eventuallyEq_roundedArc w ((k + 1 : ℝ) * t)
  have hs : HasDerivAt (fun u : ℝ => u - j) 1 ((k + 1 : ℝ) * t) := (hasDerivAt_id _).sub_const _
  have ht := (hasDerivAt_turn _).comp ((k + 1 : ℝ) * t) hs
  have ha := (((hs.add_const (turn 1)).sub ht).smul_const (wordStep w j)).const_add (wordVertex w j)
  have harc := ha.add (ht.smul_const (wordStep w (j + 1)))
  have hpath : HasDerivAt (roundedPath w) _ ((k + 1 : ℝ) * t) :=
    HasDerivAt.congr_of_eventuallyEq harc hj
  have hcurve : HasDerivAt (roundedCurve w) _ t :=
    hpath.scomp t ((hasDerivAt_id t).const_mul ((k + 1 : ℝ)))
  rw [hcurve.deriv, mul_one, mul_one]
  obtain ⟨d, e, hde, hd, he⟩ := exists_wordStep_eq w hw j
  rw [hd, he]
  exact smul_ne_zero (by positivity) (sub_smul_add_smul_stepVector_ne_zero _ d e hde)

/-- The pieces repeat up to the displacement of the word. -/
theorem roundedArc_add_length (j : ℤ) (u : ℝ) :
    roundedArc w (j + (k + 1 : ℤ)) (u + (k + 1 : ℝ)) =
      roundedArc w j u + latticePoint (∑ i, stepShift (w i)) := by
  have h : u + (k + 1 : ℝ) - ((j + (k + 1 : ℤ) : ℤ) : ℝ) = u - j := by push_cast; ring
  rw [roundedArc, roundedArc, h, wordVertex_add_length, wordStep_add_length,
    show j + (k + 1 : ℤ) + 1 = j + 1 + (k + 1 : ℤ) by ring, wordStep_add_length]
  abel

/-- The rounded curve moves by the displacement of the word over a period. -/
theorem roundedCurve_add_one (t : ℝ) :
    roundedCurve w (t + 1) = roundedCurve w t + latticePoint (∑ i, stepShift (w i)) := by
  have h : ((k + 1 : ℝ)) * (t + 1) = (k + 1 : ℝ) * t + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  rw [roundedCurve, roundedCurve, roundedPath, roundedPath, h, Int.floor_add_intCast]
  push_cast
  exact roundedArc_add_length w _ _

/-- The curve of a word moves by its displacement over a period. -/
theorem wordCurve_add_one (t : ℝ) :
    wordCurve w (t + 1) = wordCurve w t + latticePoint (∑ i, stepShift (w i)) := by
  have h : ((k : ℝ) + 1) * (t + 1) = ((k : ℝ) + 1) * t + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
  simp only [wordCurve, h, Int.floor_add_intCast, Int.fract_add_intCast, wordVertex_add_length,
    Int.add_emod_right]
  abel

/-- The curve of a word, with one step in a unit of time, is continuous. -/
theorem continuous_wordVertex_add_fract_smul :
    Continuous fun u : ℝ => wordVertex w ⌊u⌋ + Int.fract u • wordStep w ⌊u⌋ := by
  have h : ∀ j : ℤ, ContinuousOn (fun u : ℝ => wordVertex w ⌊u⌋ + Int.fract u • wordStep w ⌊u⌋)
      (Set.Icc (j : ℝ) (j + 1)) := fun j => by
    refine ContinuousOn.congr (f := fun u : ℝ => wordVertex w j + (u - j) • wordStep w j)
      (by fun_prop) fun u hu => ?_
    rcases lt_or_eq_of_le hu.2 with hlt | heq
    · have hf : ⌊u⌋ = j := Int.floor_eq_iff.2 ⟨hu.1, hlt⟩
      simp only [Int.fract, hf]
    · have hf : ⌊u⌋ = j + 1 := by rw [heq]; simp
      simp only [Int.fract, hf]
      rw [heq, wordVertex_add_one]
      simp
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hu := (h (⌊u⌋ - 1)).union_of_isClosed (h ⌊u⌋) isClosed_Icc isClosed_Icc
  refine hu.continuousAt ?_
  refine Filter.mem_of_superset (Ioo_mem_nhds
    (show ((⌊u⌋ - 1 : ℤ) : ℝ) < u by push_cast; linarith [Int.floor_le u])
    (Int.lt_floor_add_one u)) fun v hv => ?_
  rcases le_total v (⌊u⌋ : ℝ) with hle | hle
  · exact Or.inl ⟨hv.1.le, by push_cast; linarith⟩
  · exact Or.inr ⟨hle, hv.2.le⟩

/-- The curve of a word is continuous. -/
theorem continuous_wordCurve : Continuous (wordCurve w) :=
  (continuous_wordVertex_add_fract_smul w).comp
    (by fun_prop : Continuous fun t : ℝ => ((k : ℝ) + 1) * t)

/-- No point of a segment between the rounded curve and the curve of the word is a lattice
point. -/
theorem lineMap_rounded_ne_latticePoint (hw : IsReducedWord w) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (q : ℤ × ℤ) :
    (1 - s) • roundedCurve w t + s • wordCurve w t ≠ latticePoint q := by
  have hu : wordCurve w t =
      wordVertex w ⌊(k + 1 : ℝ) * t⌋ +
        Int.fract ((k + 1 : ℝ) * t) • wordStep w ⌊(k + 1 : ℝ) * t⌋ := rfl
  rw [hu, roundedCurve, roundedPath, roundedArc]
  generalize (k + 1 : ℝ) * t = u
  obtain ⟨d, e, hde, hd, he⟩ := exists_wordStep_eq w hw ⌊u⌋
  obtain ⟨p, hp⟩ := exists_wordVertex_eq w ⌊u⌋
  rw [hd, he, hp]
  set y := turn (u - ⌊u⌋)
  have hy : y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
    turn_mem_Icc (by linarith [Int.lt_floor_add_one u])
  have hy' : (1 - s) * y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
    ⟨mul_nonneg (by linarith [hs.2]) hy.1, le_trans (mul_le_of_le_one_left hy.1 (by linarith [hs.1]))
      hy.2⟩
  intro h
  refine center_add_smul_stepVector_ne p q
    ((1 - s) * (u - ⌊u⌋ + turn 1 - y) + s * Int.fract u) hy' d e hde (Eq.trans ?_ h)
  module

/-- The rounded curve of a reduced word is an immersed closed curve. -/
theorem isImmersedCurve_roundedCurve (hw : IsReducedWord w) : IsImmersedCurve (roundedCurve w) := by
  refine ⟨⟨(contDiff_roundedCurve w).continuous, ⟨_, roundedCurve_add_one w⟩, fun t q => ?_⟩,
    contDiff_roundedCurve w, deriv_roundedCurve_ne_zero w hw⟩
  simpa using lineMap_rounded_ne_latticePoint w hw (Set.left_mem_Icc.2 zero_le_one) t q

/-- The rounded curve of a reduced word is freely homotopic to the curve of the word. -/
theorem isFreelyHomotopic_roundedCurve (hw : IsReducedWord w) :
    IsFreelyHomotopic (roundedCurve w) (wordCurve w) := by
  refine ⟨fun s t => (1 - s) • roundedCurve w t + s • wordCurve w t, 0, ?_, fun s hs =>
    ⟨⟨∑ i, stepShift (w i), fun t => ?_⟩, lineMap_rounded_ne_latticePoint w hw hs⟩,
    funext fun t => by simp, fun t => by simp [latticePoint, Prod.ext_iff]⟩
  · have h1 := (contDiff_roundedCurve w).continuous
    have h2 := continuous_wordCurve w
    fun_prop
  · simp only [roundedCurve_add_one, wordCurve_add_one]
    module

/-- The curve of a reduced word is freely homotopic to an immersed curve. -/
theorem exists_isImmersedCurve_isFreelyHomotopic_wordCurve (hw : IsReducedWord w) :
    ∃ γ, IsImmersedCurve γ ∧ IsFreelyHomotopic γ (wordCurve w) :=
  ⟨roundedCurve w, isImmersedCurve_roundedCurve w hw, isFreelyHomotopic_roundedCurve w hw⟩

end BorderedFloer.CurveClassification
