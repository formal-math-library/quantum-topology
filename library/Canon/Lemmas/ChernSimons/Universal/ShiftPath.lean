/-
An isometric map into `ℓ²` is joined to its doubled shift.
-/
import Canon.Lemmas.ChernSimons.Universal.HomotopyPath
import Canon.Lemmas.ChernSimons.Universal.Shift
import Canon.Lemmas.Manifold.RapidTailSeries

/-!
# The path to the doubled shift

For a subsequence `k` the shifts `S_{k (j+1)}` and `S_{k j}` are joined on the time interval
`[1/(j+2), 1/(j+1)]` by two turns.  Composed with a smooth isometric map `f` these stages form a
homotopy from `f` to `S_0 f` which is a series of tails of `f`; for a subsequence that increases
fast enough for `f` it is smooth up to time zero, and it has no component in time.

## Main definitions and results

* `shiftStage k j`: the stage joining two shifts.
* `frameJoined_coordShift_evenShift`: `f` is joined to its doubled shift.
-/

open ContinuousLinearMap Filter Set
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.Universal

/-- A smooth function that is constant on either side of an interval has bounded derivatives. -/
theorem exists_bound_iteratedFDeriv_of_eventually_const {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {a b A B : ℝ} (ha : ∀ t ≤ a, g t = A) (hb : ∀ t, b ≤ t → g t = B) (i : ℕ) :
    ∃ C, ∀ t, ‖iteratedFDeriv ℝ i g t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hg.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
  have hconst : ∀ (c t : ℝ), ‖iteratedFDeriv ℝ i (fun _ : ℝ => c) t‖ ≤ |c| := by
    intro c t
    rcases i.eq_zero_or_pos with rfl | hi
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    · rw [iteratedFDeriv_const_of_ne hi.ne', Pi.zero_apply, norm_zero]
      exact abs_nonneg c
  refine ⟨max C (max |A| |B|), fun t => ?_⟩
  by_cases hta : t < a
  · have h : g =ᶠ[𝓝 t] fun _ => A := eventually_of_mem (Iio_mem_nhds hta) fun s hs => ha s (le_of_lt hs)
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h i).eq_of_nhds]
    exact (hconst A t).trans ((le_max_left _ _).trans (le_max_right _ _))
  · by_cases htb : b < t
    · have h : g =ᶠ[𝓝 t] fun _ => B := eventually_of_mem (Ioi_mem_nhds htb) fun s hs => hb s (le_of_lt hs)
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h i).eq_of_nhds]
      exact (hconst B t).trans ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hC t ⟨not_lt.1 hta, not_lt.1 htb⟩).trans (le_max_left _ _)

/-- The position of a time in the interval `[1/(j+2), 1/(j+1)]`. -/
def stageTime (j : ℕ) (t : ℝ) : ℝ :=
  ((j : ℝ) + 1) * (((j : ℝ) + 2) * t - 1)

/-- The angle of the first turn of a stage. -/
def firstAngle (j : ℕ) (t : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (3 * stageTime j t)

/-- The angle of the second turn of a stage. -/
def secondAngle (j : ℕ) (t : ℝ) : ℝ :=
  Real.pi / 2 * Real.smoothTransition (3 * stageTime j t - 2)

/-- The time of a stage is not positive before the interval. -/
theorem stageTime_nonpos {j : ℕ} {t : ℝ} (ht : t ≤ 1 / ((j : ℝ) + 2)) : stageTime j t ≤ 0 := by
  rw [le_div_iff₀ (by positivity)] at ht
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- The time of a stage is at least one after the interval. -/
theorem one_le_stageTime {j : ℕ} {t : ℝ} (ht : 1 / ((j : ℝ) + 1) ≤ t) : 1 ≤ stageTime j t := by
  rw [div_le_iff₀ (by positivity)] at ht
  have h0 : (0 : ℝ) ≤ (j : ℝ) := j.cast_nonneg
  simp only [stageTime]
  nlinarith

/-- The first angle is smooth. -/
theorem contDiff_firstAngle (j : ℕ) : ContDiff ℝ ∞ (firstAngle j) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))))

/-- The second angle is smooth. -/
theorem contDiff_secondAngle (j : ℕ) : ContDiff ℝ ∞ (secondAngle j) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_const.mul ((contDiff_const.mul contDiff_id).sub contDiff_const))).sub
      contDiff_const))

/-- The first angle is zero before a third of the interval. -/
theorem firstAngle_eq_zero {j : ℕ} {t : ℝ} (h : stageTime j t ≤ 0) : firstAngle j t = 0 := by
  rw [firstAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The first angle is a right angle after a third of the interval. -/
theorem firstAngle_eq_right {j : ℕ} {t : ℝ} (h : 1 / 3 ≤ stageTime j t) :
    firstAngle j t = Real.pi / 2 := by
  rw [firstAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The second angle is zero before two thirds of the interval. -/
theorem secondAngle_eq_zero {j : ℕ} {t : ℝ} (h : stageTime j t ≤ 2 / 3) : secondAngle j t = 0 := by
  rw [secondAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The second angle is a right angle after the interval. -/
theorem secondAngle_eq_right {j : ℕ} {t : ℝ} (h : 1 ≤ stageTime j t) :
    secondAngle j t = Real.pi / 2 := by
  rw [secondAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- A bound, the same for all subsequences, on the derivatives of the coefficients of a stage. -/
theorem exists_stageBound : ∃ C : ℕ → ℕ → ℝ, ∀ i j t,
    ‖iteratedFDeriv ℝ i (fun s => Real.cos (firstAngle j s) - 1) t‖ +
        ‖iteratedFDeriv ℝ i (fun s => Real.sin (firstAngle j s)) t‖ +
      (‖iteratedFDeriv ℝ i (fun s => Real.sin (secondAngle j s)) t‖ +
        ‖iteratedFDeriv ℝ i (fun s => Real.cos (secondAngle j s) - 1) t‖) ≤ C i j := by
  have key : ∀ (j : ℕ) {φ : ℝ → ℝ} {g : ℝ → ℝ} {c d : ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ g →
      (∀ t ≤ 1 / ((j : ℝ) + 2), φ t = c) → (∀ t, 1 / ((j : ℝ) + 1) ≤ t → φ t = d) →
      ∀ i, ∃ C, ∀ t, ‖iteratedFDeriv ℝ i (fun s => g (φ s)) t‖ ≤ C :=
    fun j φ g c d hφ hg hc hd i => exists_bound_iteratedFDeriv_of_eventually_const (hg.comp hφ)
      (fun t ht => congrArg g (hc t ht)) (fun t ht => congrArg g (hd t ht)) i
  have c₁ : ∀ (j : ℕ) (t : ℝ), t ≤ 1 / ((j : ℝ) + 2) → firstAngle j t = 0 :=
    fun j t ht => firstAngle_eq_zero (stageTime_nonpos ht)
  have d₁ : ∀ (j : ℕ) (t : ℝ), 1 / ((j : ℝ) + 1) ≤ t → firstAngle j t = Real.pi / 2 :=
    fun j t ht => firstAngle_eq_right (le_trans (by norm_num) (one_le_stageTime ht))
  have c₂ : ∀ (j : ℕ) (t : ℝ), t ≤ 1 / ((j : ℝ) + 2) → secondAngle j t = 0 :=
    fun j t ht => secondAngle_eq_zero (le_trans (stageTime_nonpos ht) (by norm_num))
  have d₂ : ∀ (j : ℕ) (t : ℝ), 1 / ((j : ℝ) + 1) ≤ t → secondAngle j t = Real.pi / 2 :=
    fun j t ht => secondAngle_eq_right (one_le_stageTime ht)
  choose a ha using fun (i : ℕ) (j : ℕ) => key j (contDiff_firstAngle j)
    (Real.contDiff_cos.sub contDiff_const) (c₁ j) (d₁ j) i (g := fun x => Real.cos x - 1)
  choose b hb using fun (i : ℕ) (j : ℕ) => key j (contDiff_firstAngle j) Real.contDiff_sin (c₁ j) (d₁ j) i
  choose c hc using fun (i : ℕ) (j : ℕ) => key j (contDiff_secondAngle j) Real.contDiff_sin (c₂ j) (d₂ j) i
  choose d hd using fun (i : ℕ) (j : ℕ) => key j (contDiff_secondAngle j)
    (Real.contDiff_cos.sub contDiff_const) (c₂ j) (d₂ j) i (g := fun x => Real.cos x - 1)
  exact ⟨fun i j => a i j + b i j + (c i j + d i j), fun i j t =>
    add_le_add (add_le_add (ha i j t) (hb i j t)) (add_le_add (hc i j t) (hd i j t))⟩

variable (k : ℕ → ℕ)

/-- The stage joining `S_{k (j+1)}` to `S_{k j}` through an odd shift. -/
def shiftStage (j : ℕ) (t : ℝ) : EllTwo →L[ℂ] EllTwo :=
  shiftTurn (k j) (evenShift (k (j + 1))) (oddShift (k j) (k (j + 1))) (firstAngle j t) +
    (shiftTurn (k j) (evenShift (k j)) (oddShift (k j) (k (j + 1)))
        (Real.pi / 2 - secondAngle j t) -
      coordShift (oddShift (k j) (k (j + 1))))

/-- The change of a stage from its first shift is a combination of tail shifts. -/
theorem shiftStage_sub (j : ℕ) (t : ℝ) :
    shiftStage k j t - coordShift (evenShift (k (j + 1))) =
      ((Real.cos (firstAngle j t) - 1) • (coordShift (evenShift (k (j + 1))) ∘L tailProj (k j)) +
        Real.sin (firstAngle j t) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j))) +
      (Real.sin (secondAngle j t) • (coordShift (evenShift (k j)) ∘L tailProj (k j)) +
        (Real.cos (secondAngle j t) - 1) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j))) := by
  have h₁ := shiftTurn_zero (k j) (evenShift (k (j + 1))) (oddShift (k j) (k (j + 1)))
  have h₂ := shiftTurn_pi_div_two (k := k j) (σ := evenShift (k j))
    (τ := oddShift (k j) (k (j + 1))) (oddShift_turnable le_rfl (le_max_left _ _)).1
  have h₃ : shiftStage k j t - coordShift (evenShift (k (j + 1))) =
      (shiftTurn (k j) (evenShift (k (j + 1))) (oddShift (k j) (k (j + 1))) (firstAngle j t) -
          shiftTurn (k j) (evenShift (k (j + 1))) (oddShift (k j) (k (j + 1))) 0) +
        (shiftTurn (k j) (evenShift (k j)) (oddShift (k j) (k (j + 1)))
            (Real.pi / 2 - secondAngle j t) -
          shiftTurn (k j) (evenShift (k j)) (oddShift (k j) (k (j + 1))) (Real.pi / 2)) := by
    rw [shiftStage, h₁, h₂]
    abel
  rw [h₃]
  simp only [shiftTurn, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  module

/-- A stage is locally a single turn, which is isometric and orthogonal to its velocity. -/
theorem shiftStage_turn (hk : Monotone k) (j : ℕ) (t : ℝ) :
    adjoint (shiftStage k j t) ∘L shiftStage k j t = 1 ∧
      ∃ B, HasDerivAt (shiftStage k j) B t ∧ adjoint (shiftStage k j t) ∘L B = 0 := by
  have e₁ := oddShift_turnable (hk (j.le_succ)) (le_max_right (k j) (k (j + 1)))
  have e₂ := oddShift_turnable (k := k j) (k' := k (j + 1)) le_rfl (le_max_left _ _)
  have hcont : Continuous fun s => stageTime j s :=
    continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)
  rcases lt_or_ge (stageTime j t) (2 / 3) with h | h
  · have he : shiftStage k j =ᶠ[𝓝 t] fun s => shiftTurn (k j) (evenShift (k (j + 1)))
        (oddShift (k j) (k (j + 1))) (firstAngle j s) := by
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds h] with s hs
      rw [shiftStage, secondAngle_eq_zero (le_of_lt hs), sub_zero, shiftTurn_pi_div_two e₂.1,
        sub_self, add_zero]
    have hd := (hasDerivAt_shiftTurn (k j) (evenShift (k (j + 1))) (oddShift (k j) (k (j + 1)))
      (firstAngle j t)).scomp t ((contDiff_firstAngle j).differentiable (by simp) t).hasDerivAt
    rw [he.eq_of_nhds]
    refine ⟨adjoint_shiftTurn_comp_self e₁.2 _, _, hd.congr_of_eventuallyEq he, ?_⟩
    rw [comp_smul, adjoint_shiftTurn_comp_deriv e₁.2, smul_zero]
  · have he : shiftStage k j =ᶠ[𝓝 t] fun s => shiftTurn (k j) (evenShift (k j))
        (oddShift (k j) (k (j + 1))) (Real.pi / 2 - secondAngle j s) := by
      filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds
        (show (1 : ℝ) / 3 < stageTime j t by linarith)] with s hs
      rw [shiftStage, firstAngle_eq_right (le_of_lt hs), shiftTurn_pi_div_two e₁.1]
      abel
    have hd := (hasDerivAt_shiftTurn (k j) (evenShift (k j)) (oddShift (k j) (k (j + 1)))
      (Real.pi / 2 - secondAngle j t)).scomp t
        (((contDiff_secondAngle j).differentiable (by simp) t).hasDerivAt.const_sub (Real.pi / 2))
    rw [he.eq_of_nhds]
    refine ⟨adjoint_shiftTurn_comp_self e₂.2 _, _, hd.congr_of_eventuallyEq he, ?_⟩
    rw [comp_smul, adjoint_shiftTurn_comp_deriv e₂.2, smul_zero]

/-- Before its interval a stage is its first shift. -/
theorem shiftStage_of_le {j : ℕ} {t : ℝ} (ht : t ≤ 1 / ((j : ℝ) + 2)) :
    shiftStage k j t = coordShift (evenShift (k (j + 1))) := by
  have h := stageTime_nonpos ht
  rw [← sub_eq_zero, shiftStage_sub k, firstAngle_eq_zero h,
    secondAngle_eq_zero (le_trans h (by norm_num))]
  simp

/-- After its interval a stage is its second shift. -/
theorem shiftStage_of_ge (hk : Monotone k) {j : ℕ} {t : ℝ} (ht : 1 / ((j : ℝ) + 1) ≤ t) :
    shiftStage k j t = coordShift (evenShift (k j)) := by
  have h := one_le_stageTime ht
  have e₁ := oddShift_turnable (hk (j.le_succ)) (le_max_right (k j) (k (j + 1)))
  rw [shiftStage, firstAngle_eq_right (le_trans (by norm_num) h), secondAngle_eq_right h,
    sub_self, shiftTurn_zero, shiftTurn_pi_div_two e₁.1]
  abel

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

variable (V) in
/-- Composition on the left with the operators of `ℓ²`. -/
def leftComp : (EllTwo →L[ℂ] EllTwo) →L[ℝ] (V →L[ℂ] EllTwo) →L[ℝ] (V →L[ℂ] EllTwo) :=
  (ContinuousLinearMap.compL ℂ V EllTwo EllTwo).bilinearRestrictScalars ℝ

omit [FiniteDimensional ℂ V] in
/-- The value of `leftComp`. -/
theorem leftComp_apply (A : EllTwo →L[ℂ] EllTwo) (F : V →L[ℂ] EllTwo) :
    leftComp V A F = A ∘L F :=
  rfl

omit [FiniteDimensional ℂ V] in
/-- Left composition does not increase norms. -/
theorem norm_leftComp_le (A : EllTwo →L[ℂ] EllTwo) : ‖leftComp V A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun F => opNorm_comp_le A F

/-- The tails of a map of a finite-dimensional space tend to zero in norm. -/
theorem tendsto_tailProj_comp (F : V →L[ℂ] EllTwo) :
    Tendsto (fun n => tailProj n ∘L F) atTop (𝓝 0) := by
  let b := Module.finBasis ℂ V
  let c : Fin (Module.finrank ℂ V) → V →L[ℂ] ℂ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have he : ∀ n, tailProj n ∘L F = ∑ i, (c i).smulRight (tailProj n (F (b i))) := fun n => by
    refine ContinuousLinearMap.ext fun x => ?_
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [c]
  simp only [he]
  rw [show (0 : V →L[ℂ] EllTwo) = ∑ i, smulRightL ℂ V EllTwo (c i) 0 by simp]
  exact tendsto_finsetSum _ fun i _ =>
    ((smulRightL ℂ V EllTwo (c i)).continuous.tendsto 0).comp (tendsto_tailProj (F (b i)))

variable {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [SigmaCompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : (V →L[ℂ] V) →L[ℝ] E}
  {r : M → M → (V →L[ℂ] V) → Prop} {θ : M → EM → E}

/-- **A smooth isometric map into `ℓ²` is joined to its doubled shift.** -/
theorem frameJoined_coordShift_evenShift {f : M → V →L[ℂ] EllTwo}
    (hf : ContMDiff IM 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ f) (hf1 : ∀ m, gram (f m) = 1)
    (hr : ∀ m m' u, r m m' u → f m' = f m ∘L u)
    (hθ : ∀ m v, p (adjointComp V EllTwo (f m) (@id (V →L[ℂ] EllTwo)
      (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f m v))) = θ m v) :
    FrameJoined IM p r θ f fun m => coordShift (evenShift 0) ∘L f m := by
  obtain ⟨C, hC⟩ := exists_stageBound
  obtain ⟨k, hk, hk0, hktop, hser⟩ :=
    exists_monotone_zero_contMDiff_tsum (G := V →L[ℂ] EllTwo) hf
      (Q := fun n => leftComp V (tailProj n)) (B := 1)
      (fun n => (norm_leftComp_le _).trans (norm_tailProj_le n))
      (fun F => tendsto_tailProj_comp F) C
  let S : ℕ → EllTwo →L[ℂ] EllTwo := fun n => coordShift (evenShift n)
  let T : ℕ → ℝ → (V →L[ℂ] EllTwo) →L[ℝ] (V →L[ℂ] EllTwo) := fun j t =>
    leftComp V (shiftStage k j t - S (k (j + 1)))
  have hstage : ∀ j, (fun t => shiftStage k j t - S (k (j + 1))) =
      (fun t => (Real.cos (firstAngle j t) - 1) •
          (coordShift (evenShift (k (j + 1))) ∘L tailProj (k j)) +
        Real.sin (firstAngle j t) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j))) +
      (fun t => Real.sin (secondAngle j t) • (coordShift (evenShift (k j)) ∘L tailProj (k j)) +
        (Real.cos (secondAngle j t) - 1) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j))) := fun j =>
    funext fun t => shiftStage_sub k j t
  have hc : ∀ j, ContDiff ℝ ∞ (fun s => Real.cos (firstAngle j s) - 1) ∧
      ContDiff ℝ ∞ (fun s => Real.sin (firstAngle j s)) ∧
      ContDiff ℝ ∞ (fun s => Real.sin (secondAngle j s)) ∧
      ContDiff ℝ ∞ (fun s => Real.cos (secondAngle j s) - 1) := fun j =>
    ⟨(Real.contDiff_cos.comp (contDiff_firstAngle j)).sub contDiff_const,
      Real.contDiff_sin.comp (contDiff_firstAngle j),
      Real.contDiff_sin.comp (contDiff_secondAngle j),
      (Real.contDiff_cos.comp (contDiff_secondAngle j)).sub contDiff_const⟩
  have hsd : ∀ j, ContDiff ℝ ∞ fun t => shiftStage k j t - S (k (j + 1)) := fun j => by
    obtain ⟨h1, h2, h3, h4⟩ := hc j
    rw [hstage j]
    exact ((h1.smul contDiff_const).add (h2.smul contDiff_const)).add
      ((h3.smul contDiff_const).add (h4.smul contDiff_const))
  have hT : ∀ j, ContDiff ℝ ∞ (T j) := fun j => (leftComp V).contDiff.comp (hsd j)
  have hTC : ∀ i j t, ‖iteratedFDeriv ℝ i (T j) t‖ ≤ C i j := by
    intro i j t
    have hi : (i : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    rw [show T j = leftComp V ∘ fun s => shiftStage k j s - S (k (j + 1)) from rfl,
      (leftComp V).iteratedFDeriv_comp_left (hsd j).contDiffAt hi]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun A =>
      (norm_leftComp_le A).trans (one_mul _).ge)).trans ?_
    obtain ⟨h1, h2, h3, h4⟩ := hc j
    rw [hstage j]
    have hu : ContDiff ℝ ∞ fun s => (Real.cos (firstAngle j s) - 1) •
          (coordShift (evenShift (k (j + 1))) ∘L tailProj (k j)) +
        Real.sin (firstAngle j s) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j)) :=
      (h1.smul contDiff_const).add (h2.smul contDiff_const)
    have hw : ContDiff ℝ ∞ fun s => Real.sin (secondAngle j s) •
          (coordShift (evenShift (k j)) ∘L tailProj (k j)) +
        (Real.cos (secondAngle j s) - 1) •
          (coordShift (oddShift (k j) (k (j + 1))) ∘L tailProj (k j)) :=
      (h3.smul contDiff_const).add (h4.smul contDiff_const)
    rw [iteratedFDeriv_add_apply (hu.of_le hi).contDiffAt (hw.of_le hi).contDiffAt]
    exact ((norm_add_le _ _).trans (add_le_add
      (norm_iteratedFDeriv_tailShifts_le _ _ _ h1 h2 i t)
      (norm_iteratedFDeriv_tailShifts_le _ _ _ h3 h4 i t))).trans (hC i j t)
  obtain ⟨hsmooth, hsum⟩ := hser T hT hTC
  -- the terms see only the tail, so the series is that of `T j t (f m)`
  have htail : ∀ j t, (shiftStage k j t - S (k (j + 1))) ∘L tailProj (k j) =
      shiftStage k j t - S (k (j + 1)) := fun j t => by
    simp only [S, shiftStage_sub k, add_comp, smul_comp, ContinuousLinearMap.comp_assoc,
      tailProj_comp_self]
  have hterm : ∀ j t m, T j t (leftComp V (tailProj (k j)) (f m)) = T j t (f m) := fun j t m => by
    show (shiftStage k j t - S (k (j + 1))) ∘L (tailProj (k j) ∘L f m) =
      (shiftStage k j t - S (k (j + 1))) ∘L f m
    rw [← ContinuousLinearMap.comp_assoc, htail]
  simp only [hterm] at hsmooth hsum
  let K : ℝ × M → V →L[ℂ] EllTwo := fun z => f z.2 + ∑' j, T j z.1 (f z.2)
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, V →L[ℂ] EllTwo) ∞ K :=
    (hf.comp contMDiff_snd).add hsmooth
  -- before time zero nothing moves
  have hneg : ∀ (t : ℝ), t ≤ 0 → ∀ m, K (t, m) = f m := fun t ht m => by
    have h0 : ∀ j, T j t (f m) = 0 := fun j => by
      show (shiftStage k j t - S (k (j + 1))) ∘L f m = 0
      rw [shiftStage_of_le k (le_trans ht (by positivity)), sub_self, zero_comp]
    simp [K, h0]
  -- on the interval of a stage the homotopy is that stage
  have hpos : ∀ (J : ℕ) (t : ℝ), 1 / ((J : ℝ) + 2) ≤ t → (J = 0 ∨ t ≤ 1 / ((J : ℝ) + 1)) →
      ∀ m, K (t, m) = shiftStage k J t ∘L f m := by
    intro J t hlo hhi m
    let a : ℕ → V →L[ℂ] EllTwo := fun i => S (k (i + (J + 1))) ∘L f m
    have ha : Tendsto a atTop (𝓝 (f m)) := by
      have h1 : Tendsto (fun n => S n ∘L f m) atTop (𝓝 (f m)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
          (fun n => ?_) (by simpa using (tendsto_tailProj_comp (f m)).norm.const_mul 2))
        have h := congrArg (fun A : EllTwo →L[ℂ] EllTwo => A ∘L f m)
          (coordShift_evenShift_sub_one n)
        simp only [sub_comp, one_def, id_comp, ContinuousLinearMap.comp_assoc] at h
        rw [h, two_mul]
        refine (norm_sub_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) ?_)) le_rfl)
        exact opNorm_le_bound _ zero_le_one fun x => by
          rw [one_mul, (norm_map_iff_adjoint_comp_self _).2 (adjoint_coordShift_comp_self _)]
      exact h1.comp (hktop.comp (tendsto_add_atTop_nat (J + 1)))
    have hhead : ∀ j < J, T j t (f m) = 0 := fun j hj => by
      have htj : t ≤ 1 / ((j : ℝ) + 2) := by
        refine (hhi.resolve_left (by omega)).trans (one_div_le_one_div_of_le (by positivity) ?_)
        have : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
        linarith
      show (shiftStage k j t - S (k (j + 1))) ∘L f m = 0
      rw [shiftStage_of_le k htj, sub_self, zero_comp]
    have htail' : ∀ i, T (i + (J + 1)) t (f m) = a i - a (i + 1) := fun i => by
      have hti : 1 / (((i + (J + 1) : ℕ) : ℝ) + 1) ≤ t := by
        refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hlo
        push_cast
        linarith [(i.cast_nonneg : (0 : ℝ) ≤ (i : ℝ))]
      show (shiftStage k (i + (J + 1)) t - S (k (i + (J + 1) + 1))) ∘L f m = _
      show _ = S (k (i + (J + 1))) ∘L f m - S (k (i + 1 + (J + 1))) ∘L f m
      rw [shiftStage_of_ge k hk hti, sub_comp, show i + 1 + (J + 1) = i + (J + 1) + 1 by omega]
    have hs : Summable fun j => T j t (f m) := hsum t m
    have hsa : HasSum (fun i => T (i + (J + 1)) t (f m)) (a 0 - f m) := by
      have h2 := ((summable_nat_add_iff (J + 1)).2 hs).hasSum
      suffices he : ∑' i, T (i + (J + 1)) t (f m) = a 0 - f m by rwa [he] at h2
      refine tendsto_nhds_unique h2.tendsto_sum_nat ?_
      simp only [htail', Finset.sum_range_sub']
      exact tendsto_const_nhds.sub ha
    show f m + ∑' j, T j t (f m) = _
    rw [← hs.sum_add_tsum_nat_add (J + 1), hsa.tsum_eq, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj => hhead j (Finset.mem_range.1 hj), zero_add]
    show f m + ((shiftStage k J t - S (k (J + 1))) ∘L f m + (S (k (0 + (J + 1))) ∘L f m - f m)) = _
    rw [zero_add, sub_comp]
    abel
  have hJ : ∀ t : ℝ, 0 < t → ∃ J : ℕ, 1 / ((J : ℝ) + 2) ≤ t ∧
      ∃ b, t < b ∧ ∀ s ∈ Ico t b, J = 0 ∨ s ≤ 1 / ((J : ℝ) + 1) := fun t ht => by
    classical
    have hex : ∃ J : ℕ, 1 / ((J : ℝ) + 2) ≤ t := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
      exact ⟨N, le_trans (by gcongr; linarith) hN.le⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hJ : Nat.find hex with
    | zero => exact ⟨t + 1, by linarith, fun _ _ => Or.inl rfl⟩
    | succ J =>
      have h := not_le.1 (Nat.find_min hex (m := J) (by omega))
      refine ⟨1 / (((J + 1 : ℕ) : ℝ) + 1), ?_, fun s hs => Or.inr hs.2.le⟩
      push_cast
      rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
      exact h
  -- every slice is `f` followed by an isometry
  have hslice : ∀ t, ∃ A : EllTwo →L[ℂ] EllTwo, adjoint A ∘L A = 1 ∧
      ∀ m, K (t, m) = A ∘L f m := fun t => by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, by rw [one_def, adjoint_id, id_comp],
        fun m => by rw [hneg t ht m, one_def, id_comp]⟩
    · obtain ⟨J, hlo, b, hb, hhi⟩ := hJ t ht
      exact ⟨shiftStage k J t, (shiftStage_turn k hk J t).1,
        hpos J t hlo (hhi t ⟨le_rfl, hb⟩)⟩
  refine FrameJoined.of_isometric hK (fun z => ?_) (fun m => hneg 0 le_rfl m) (fun m => ?_)
    (fun u _ m m' h t => ?_) (fun t m => ?_) (fun t m v => ?_)
  · obtain ⟨A, hA, hAf⟩ := hslice z.1
    rw [show K z = A ∘L f z.2 from hAf z.2, gram_isometry_comp A hA, hf1]
  · rw [hpos 0 1 (by norm_num) (Or.inl rfl) m, shiftStage_of_ge k hk (by norm_num), hk0]
  · obtain ⟨A, -, hAf⟩ := hslice t
    rw [hAf m', hAf m, hr m m' u h, ContinuousLinearMap.comp_assoc]
  · have hd : DifferentiableAt ℝ (fun τ => K (τ, m)) t :=
      ((hK.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
    rcases le_or_gt t 0 with ht | ht
    · have h : HasDerivWithinAt (fun τ => K (τ, m)) 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) (f m)).congr (fun s hs => hneg s (le_trans hs ht) m)
          (hneg t ht m)
      have e := (uniqueDiffWithinAt_Iic t).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h
      exact (congrArg (fun w => p (adjointComp V EllTwo (K (t, m)) w)) e).trans (by simp)
    · obtain ⟨J, hlo, b, hb, hhi⟩ := hJ t ht
      obtain ⟨-, B, hB, hAB⟩ := shiftStage_turn k hk J t
      have h : HasDerivWithinAt (fun τ => K (τ, m)) (B ∘L f m) (Ici t) t := by
        refine ((((leftComp V).flip (f m)).hasFDerivAt.comp_hasDerivAt t hB).hasDerivWithinAt
          ).congr_of_eventuallyEq ?_ (hpos J t hlo (hhi t ⟨le_rfl, hb⟩) m)
        filter_upwards [Ico_mem_nhdsGE hb] with s hs
        exact hpos J s (le_trans hlo hs.1) (hhi s hs) m
      have e := (uniqueDiffWithinAt_Ici t).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h
      refine (congrArg (fun w => p (adjointComp V EllTwo (K (t, m)) w)) e).trans ?_
      rw [hpos J t hlo (hhi t ⟨le_rfl, hb⟩) m, adjointComp_apply, adjoint_comp,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (adjoint (shiftStage k J t)), hAB,
        zero_comp, comp_zero, map_zero]
  · obtain ⟨A, hA, hAf⟩ := hslice t
    have h : mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) (fun y => K (t, y)) m v =
        A ∘L @id (V →L[ℂ] EllTwo) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) f m v) := by
      rw [show (fun y => K (t, y)) = leftComp V A ∘ f from funext hAf]
      exact congr($(((leftComp V A).hasMFDerivAt.comp m
        (hf.mdifferentiableAt (x := m) (by simp)).hasMFDerivAt).mfderiv) v)
    refine Eq.trans ?_ (hθ m v)
    show p (adjointComp V EllTwo (K (t, m))
      (@id (V →L[ℂ] EllTwo) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) (fun y => K (t, y)) m v))) = _
    rw [show @id (V →L[ℂ] EllTwo) (mfderiv IM 𝓘(ℝ, V →L[ℂ] EllTwo) (fun y => K (t, y)) m v) = _
      from h, hAf m, adjointComp_apply, adjointComp_apply, adjoint_comp,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (adjoint A), hA, one_def,
      id_comp]

end ChernSimons.Universal
