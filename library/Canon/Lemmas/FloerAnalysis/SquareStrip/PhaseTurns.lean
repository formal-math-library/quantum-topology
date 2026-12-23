/-
Rotations of the values of functions on an interval.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Symmetries
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareRealisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting

/-!
# Rotations over an interval

The coordinates of the values of functions on an interval are rotated with given speeds by a phase
that depends on the place.  If the phase is a full turn at the ends, then the rotation commutes with
the derivative with real boundary values up to a bounded term.

## Main definitions

* `FloerAnalysis.Orientation.phaseTurn ω φ`: the rotation with the speeds `ω` and the phase `φ`.
* `FloerAnalysis.Orientation.phaseTerm ω φ φ'`: its term.

## Main results

* `FloerAnalysis.Orientation.isTurn_phaseTurn`: **the rotations are turns.**
* `FloerAnalysis.Orientation.IsSliceTerm.turnedLimit`: the terms of turned potentials.
-/

open scoped Topology BoundedContinuousFunction NNReal
open Set Filter MeasureTheory HeegaardFloer
open FurtherProofs.InstantonKnot

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The rotations depend Lipschitz continuously on the phase. -/
private theorem exists_lipschitzWith (ω : Fin d → ℝ) : ∃ C : ℝ≥0, LipschitzWith C fun u : ℝ =>
    (hermitian d).conjContinuousAlgEquiv (TR.endRotation ω u) := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, LipschitzWith C (TR.endRotation ω) := by
    refine ⟨‖CR.diagTerm (fun k _ => ω k) (0, 0)‖₊, lipschitzWith_of_nnnorm_deriv_le
      (fun u => (TR.hasDerivAt_endRotation ω u).differentiableAt) fun u => ?_⟩
    rw [(TR.hasDerivAt_endRotation ω u).deriv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [TR.endRotation_apply, norm_mul, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) zero_le_one
  let e : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →L[ℝ] EuclideanSpace ℂ (Fin d) →L[ℝ]
    EuclideanSpace ℂ (Fin d) := (hermitian d).conjContinuousAlgEquiv
  exact ⟨‖e‖₊ * C, e.lipschitz.comp hC⟩

/-- The rotations of the coordinates with the speeds `ω` and the phase `φ`, for hermitian vectors.
-/
def phaseField (ω : Fin d → ℝ) (φ : ℝ →ᵇ ℝ) :
    ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  φ.comp _ (exists_lipschitzWith ω).choose_spec

/-- Multiplication by the speeds `ω` and by the derivative `φ'` of a phase. -/
def speedField (ω : Fin d → ℝ) :
    (ℝ →ᵇ ℝ) →L[ℝ] ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (ContinuousLinearMap.toSpanSingleton ℝ ((hermitian d).conjContinuousAlgEquiv
    (-(Gauge.mulI d * diagI ω)))).compLeftContinuousBounded ℝ

variable {ω : Fin d → ℝ} {φ φ' : ℝ →ᵇ ℝ}

theorem phaseField_apply (s : ℝ) (v : Fin d → ℂ) :
    phaseField ω φ s (hermitian d v) = hermitian d (TR.endRotation ω (φ s) v) := by
  change hermitian d (TR.endRotation ω (φ s) ((hermitian d).symm (hermitian d v))) = _
  rw [(hermitian d).symm_apply_apply]

theorem speedField_apply (s : ℝ) (v : Fin d → ℂ) : speedField ω φ' s (hermitian d v) =
    hermitian d (-(φ' s • Complex.I • diagI ω v)) := by
  change φ' s • hermitian d (-(Complex.I • diagI ω ((hermitian d).symm (hermitian d v)))) = _
  rw [(hermitian d).symm_apply_apply, ← map_smul, smul_neg]

section Interval

variable {α β a b : ℝ}

/-- Multiplication of functions on an interval. -/
private theorem fibreMul_fibreMul
    (M N : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (f : IntervalFunctions d α β) : fibreMul (volume.restrict (Icc α β)) 2 M
      (fibreMul (volume.restrict (Icc α β)) 2 N f) =
        fibreMul (volume.restrict (Icc α β)) 2 (M * N) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul M (fibreMul (volume.restrict (Icc α β)) 2 N f),
    coeFn_fibreMul N f, coeFn_fibreMul (M * N) f] with s h1 h2 h3
  rw [h1, h2, h3]
  rfl

private theorem fibreMul_one_apply (f : IntervalFunctions d α β) :
    fibreMul (volume.restrict (Icc α β)) 2
      (1 : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul
    (1 : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) f] with s h1
  rw [h1]
  rfl

/-- Multiplication by smooth linear maps commutes with the derivative on an interval up to a term.
-/
private theorem intervalInverse_fibreMul (hab : a < b) (hI : Icc a b ⊆ Icc α β)
    {M N : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hM : ∀ {u : ℝ → EuclideanSpace ℂ (Fin d)} {u' s}, HasDerivAt u u' s →
      HasDerivAt (fun s => M s (u s)) (Complex.I • N s (u s) + M s u') s)
    (hMI : ∀ s (z : ℂ) v, M s (z • v) = z • M s v) (ha : M a = 1) (hb : M b = 1)
    (f : IntervalFunctions d α β) :
    intervalInverse a b (fibreMul (volume.restrict (Icc α β)) 2 M f +
      fibreMul (volume.restrict (Icc α β)) 2 N (intervalInverse a b f)) =
        fibreMul (volume.restrict (Icc α β)) 2 M (intervalInverse a b f) := by
  refine (BoundedContinuousFunction.toLp_denseRange (EuclideanSpace ℂ (Fin d))
    (volume.restrict (Icc α β)) ℝ (p := 2) (by simp)).induction_on (p := fun f =>
      intervalInverse a b (fibreMul (volume.restrict (Icc α β)) 2 M f +
        fibreMul (volume.restrict (Icc α β)) 2 N (intervalInverse a b f)) =
          fibreMul (volume.restrict (Icc α β)) 2 M (intervalInverse a b f)) f
      (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  have hg := BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ := volume.restrict (Icc α β)) g
  set f := BoundedContinuousFunction.toLp (p := 2) (E := EuclideanSpace ℂ (Fin d))
    (μ := volume.restrict (Icc α β)) ℝ g
  obtain ⟨u, hu, hua, hub, hfu⟩ := exists_intervalInverse_eq hab hI g.continuous hg
  have huc : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have h1 := intervalInverse_eq (u := fun s => M s (u s))
    (u' := fun s => Complex.I • N s (u s) + M s (Complex.I • (g s - (intervalMass a b : ℂ) • u s)))
    (f := fibreMul (volume.restrict (Icc α β)) 2 M f +
      fibreMul (volume.restrict (Icc α β)) 2 N (intervalInverse a b f)) hab hI
    (M.continuous.clm_apply huc).continuousOn
    (((N.continuous.clm_apply huc).const_smul Complex.I).add
      (M.continuous.clm_apply (by fun_prop))).continuousOn
    (fun s _ => hM (hu s)) (by rw [ha]; exact hua) (by rw [hb]; exact hub) ?_
  · refine Lp.ext (h1.trans ?_)
    filter_upwards [coeFn_fibreMul M (intervalInverse a b f), hfu] with s h2 h3
    rw [h2, h3]
    by_cases hs : s ∈ Icc a b
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, map_zero]
  · have h2 : ∀ᵐ s ∂volume.restrict (Icc α β), s ∈ Icc a b →
        (fibreMul (volume.restrict (Icc α β)) 2 M f +
          fibreMul (volume.restrict (Icc α β)) 2 N (intervalInverse a b f) :
            IntervalFunctions d α β) s = M s (g s) + N s (u s) := by
      filter_upwards [Lp.coeFn_add (fibreMul (volume.restrict (Icc α β)) 2 M f)
        (fibreMul (volume.restrict (Icc α β)) 2 N (intervalInverse a b f)), coeFn_fibreMul M f,
        coeFn_fibreMul N (intervalInverse a b f), hg, hfu] with s h2 h3 h4 h5 h6 hs
      rw [h2, Pi.add_apply, h3, h4, h5, h6, indicator_of_mem hs]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1 h2] with s h3 hs
    rw [h3 (hI hs) hs, hMI, map_sub, hMI, smul_add, smul_smul, smul_smul, Complex.I_mul_I]
    module

/-- Opposite phases. -/
private theorem phaseField_mul_neg (ω : Fin d → ℝ) (φ : ℝ →ᵇ ℝ) :
    phaseField ω φ * phaseField ω (-φ) = 1 := by
  ext s v : 2
  obtain ⟨v, rfl⟩ := (hermitian d).surjective v
  change phaseField ω φ s (phaseField ω (-φ) s (hermitian d v)) = hermitian d v
  have h1 := TR.endRotation_neg_apply ω (-φ s) v
  rw [neg_neg] at h1
  rw [phaseField_apply, phaseField_apply]
  exact congrArg (hermitian d) h1

/-- **The rotation** of functions on an interval, with the speeds `ω` and the phase `φ`. -/
def phaseTurn (ω : Fin d → ℝ) (φ : ℝ →ᵇ ℝ) :
    (IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β)ˣ where
  val := fibreMul (volume.restrict (Icc α β)) 2 (phaseField ω φ)
  inv := fibreMul (volume.restrict (Icc α β)) 2 (phaseField ω (-φ))
  val_inv := by
    refine ContinuousLinearMap.ext fun f => (fibreMul_fibreMul _ _ f).trans ?_
    rw [phaseField_mul_neg]
    exact fibreMul_one_apply f
  inv_val := by
    refine ContinuousLinearMap.ext fun f => (fibreMul_fibreMul _ _ f).trans ?_
    have h1 := phaseField_mul_neg ω (-φ)
    rw [neg_neg] at h1
    rw [h1]
    exact fibreMul_one_apply f

/-- **The term** of a rotation whose phase has the derivative `φ'`. -/
def phaseTerm (ω : Fin d → ℝ) (φ φ' : ℝ →ᵇ ℝ) :
    IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  fibreMul (volume.restrict (Icc α β)) 2 (speedField ω φ' * phaseField ω φ)

/-- Rotations with a moving phase. -/
private theorem hasDerivAt_phaseField (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    {u : ℝ → EuclideanSpace ℂ (Fin d)} {u' : EuclideanSpace ℂ (Fin d)} {s : ℝ}
    (hu : HasDerivAt u u' s) : HasDerivAt (fun s => phaseField ω φ s (u s))
      (Complex.I • (speedField ω φ' * phaseField ω φ) s (u s) + phaseField ω φ s u') s := by
  have h1 := (TR.hasDerivAt_endRotation ω (φ s)).scomp s (hφ s)
  have h2 := (hermitian d).hasFDerivAt.comp_hasDerivAt s (h1.clm_apply
    ((hermitian d).symm.hasFDerivAt.comp_hasDerivAt s hu))
  refine h2.congr_deriv ?_
  obtain ⟨v, hv⟩ := (hermitian d).surjective (u s)
  obtain ⟨v', rfl⟩ := (hermitian d).surjective u'
  change hermitian d (_ + _) = Complex.I • speedField ω φ' s (phaseField ω φ s (u s)) + _
  rw [← hv, phaseField_apply, phaseField_apply, speedField_apply, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · change hermitian d (φ' s • TR.endRotation ω (φ s) (diagI ω ((hermitian d).symm (u s)))) = _
    rw [← hv, (hermitian d).symm_apply_apply]
    ext k
    simp only [hermitian_apply, PiLp.smul_apply, Pi.smul_apply, Pi.neg_apply, TR.endRotation_apply,
      diagI, CR.diagTerm_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (φ' s * ω k * Complex.I * Complex.exp (ω k * Complex.I * φ s) * v k) *
      Complex.I_mul_I
  · exact congrArg (fun w => hermitian d (TR.endRotation ω (φ s) w))
      ((hermitian d).symm_apply_apply v')

private theorem speedField_mul_phaseField (ω : Fin d → ℝ) (φ φ' : ℝ →ᵇ ℝ) :
    speedField ω φ' * phaseField ω φ = phaseField ω φ * speedField ω φ' := by
  ext s v : 2
  obtain ⟨v, rfl⟩ := (hermitian d).surjective v
  change speedField ω φ' s (phaseField ω φ s (hermitian d v)) =
    phaseField ω φ s (speedField ω φ' s (hermitian d v))
  rw [phaseField_apply, speedField_apply, speedField_apply, phaseField_apply]
  ext k
  simp only [hermitian_apply, Pi.smul_apply, Pi.neg_apply, TR.endRotation_apply, diagI,
    CR.diagTerm_apply, smul_eq_mul, Complex.real_smul]
  ring

/-- **The rotations are turns** if the phase is a full turn at the ends. -/
theorem isTurn_phaseTurn (hab : a < b) (hI : Icc a b ⊆ Icc α β) (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (ha : TR.endRotation ω (φ a) = 1) (hb : TR.endRotation ω (φ b) = 1) :
    FurtherProofs.InstantonKnot.IsTurn (timeGreen (intervalInverse a b))
      (constTurn (phaseTurn (α := α) (β := β) ω φ)).1 (.const ℝ (phaseTerm ω φ φ')) := by
  have h0 {φ : ℝ →ᵇ ℝ} {s : ℝ} (h : TR.endRotation ω (φ s) = 1) : phaseField ω φ s = 1 := by
    ext v : 1
    obtain ⟨v, rfl⟩ := (hermitian d).surjective v
    rw [phaseField_apply, h]
    rfl
  have h1 {φ φ' : ℝ →ᵇ ℝ} (hφ : ∀ s, HasDerivAt φ (φ' s) s) (ha : TR.endRotation ω (φ a) = 1)
      (hb : TR.endRotation ω (φ b) = 1) : CommutesUpTo (timeGreen (intervalInverse a b))
        (.const ℝ (phaseTurn (α := α) (β := β) ω φ).1) (.const ℝ (phaseTerm ω φ φ')) :=
    commutesUpTo_timeGreen (isSymmetric_intervalInverse hab hI) fun f =>
      intervalInverse_fibreMul hab hI (hasDerivAt_phaseField hφ) (fun s z v => by
        obtain ⟨v, rfl⟩ := (hermitian d).surjective v
        have h2 : z • hermitian d v = hermitian d (z • v) := rfl
        rw [h2, phaseField_apply, phaseField_apply]
        ext k
        simp only [hermitian_apply, PiLp.smul_apply, Pi.smul_apply, TR.endRotation_apply,
          smul_eq_mul]
        ring) (h0 ha) (h0 hb) f
  have h2 {u : ℝ} (h : TR.endRotation ω u = 1) : TR.endRotation ω (-u) = 1 := by
    ext v : 1
    have h3 := TR.endRotation_neg_apply ω u v
    rwa [h] at h3
  have h3 := h1 (φ := -φ) (φ' := -φ') (fun s => (hφ s).neg) (h2 ha) (h2 hb)
  have h4 : -((phaseTurn (α := α) (β := β) ω φ)⁻¹.1 * phaseTerm ω φ φ' * (phaseTurn ω φ)⁻¹.1) =
      phaseTerm ω (-φ) (-φ') := by
    refine ContinuousLinearMap.ext fun f => ?_
    change -(fibreMul _ 2 (phaseField ω (-φ)) (fibreMul _ 2 (speedField ω φ' * phaseField ω φ)
      (fibreMul _ 2 (phaseField ω (-φ)) f))) =
        fibreMul _ 2 (speedField ω (-φ') * phaseField ω (-φ)) f
    rw [fibreMul_fibreMul, fibreMul_fibreMul, mul_assoc, mul_assoc, phaseField_mul_neg, mul_one,
      ← speedField_mul_phaseField, map_neg (speedField ω), neg_mul, map_neg, neg_apply]
  have h5 : -((constTurn (phaseTurn (α := α) (β := β) ω φ))⁻¹.1 * .const ℝ (phaseTerm ω φ φ') *
      (constTurn (phaseTurn ω φ))⁻¹.1) = .const ℝ (phaseTerm ω (-φ) (-φ')) := by
    rw [← h4]
    rfl
  have h6 (U : (ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β)ˣ)
      (B : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β)
      (hU : CommutesUpTo (timeGreen (intervalInverse a b)) U.1 B)
      (hU' : CommutesUpTo (timeGreen (intervalInverse a b)) U⁻¹.1 (-(U⁻¹.1 * B * U⁻¹.1))) :
      FurtherProofs.InstantonKnot.IsTurn (timeGreen (intervalInverse a b)) U.1 B := by
    have k1 : U.1 * -(U⁻¹.1 * B * U⁻¹.1) + B * U⁻¹.1 = 0 := by
      rw [mul_neg, mul_assoc, Units.mul_inv_cancel_left, neg_add_cancel]
    have k2 (t : ℝ) := DFunLike.congr_fun U.mul_inv t
    have k3 (t : ℝ) := DFunLike.congr_fun U.inv_mul t
    have k4 (t : ℝ) := DFunLike.congr_fun k1 t
    exact ⟨fun f => (hU f).symm,
      ⟨U⁻¹.1, -(U⁻¹.1 * B * U⁻¹.1), k2, k3, k4, fun f => (hU' f).symm⟩⟩
  refine h6 (constTurn (phaseTurn ω φ)) (.const ℝ (phaseTerm ω φ φ')) (h1 hφ ha hb) ?_
  rw [h5]
  exact h3

private theorem continuous_phaseField (ω : Fin d → ℝ) : Continuous (phaseField ω) :=
  BoundedContinuousFunction.continuous_comp (exists_lipschitzWith ω).choose_spec

theorem continuous_phaseTurn (ω : Fin d → ℝ) :
    Continuous fun φ : ℝ →ᵇ ℝ => phaseTurn (α := α) (β := β) ω φ := by
  have h1 : Continuous fun φ : ℝ →ᵇ ℝ =>
      fibreMul (volume.restrict (Icc α β)) 2 (phaseField ω φ) :=
    (fibreMul (volume.restrict (Icc α β)) 2).continuous.comp (continuous_phaseField ω)
  exact Units.continuous_iff.2 ⟨h1, h1.comp continuous_neg⟩

theorem continuous_phaseTerm (ω : Fin d → ℝ) :
    Continuous fun φ : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) => phaseTerm (α := α) (β := β) ω φ.1 φ.2 :=
  (fibreMul (volume.restrict (Icc α β)) 2).continuous.comp
    (((speedField ω).continuous.comp continuous_snd).mul
      ((continuous_phaseField ω).comp continuous_fst))

end Interval

/-- **The terms of turned potentials.** -/
theorem IsSliceTerm.turnedLimit {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1} (h : IsSliceTerm A β)
    (ω : Fin d → ℝ) (φ φ' : ℝ →ᵇ ℝ) :
    IsSliceTerm (fun s => TR.endRotation ω (φ s) * A s * TR.endRotation ω (-φ s) - φ' s • diagI ω)
      (FurtherProofs.InstantonKnot.turnedLimit (phaseTurn ω φ) (phaseTerm ω φ φ') β) := by
  intro f g hf
  set v := phaseTurn (α := 0) (β := 1) ω φ
  have h1 : v⁻¹.1 f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun s => hermitian d (TR.endRotation ω (-φ s) (g s)) := by
    filter_upwards [coeFn_fibreMul (phaseField ω (-φ)) f, hf] with s h1 h2
    refine h1.trans ?_
    rw [h2, phaseField_apply]
    rfl
  have h2 := h h1
  have h3 : FurtherProofs.InstantonKnot.turnedLimit v (phaseTerm ω φ φ') β f =
      fibreMul _ 2 (phaseField ω φ) (β (v⁻¹.1 f)) - phaseTerm ω φ φ' (v⁻¹.1 f) := rfl
  filter_upwards [Lp.coeFn_sub (fibreMul _ 2 (phaseField ω φ) (β (v⁻¹.1 f)))
    (phaseTerm ω φ φ' (v⁻¹.1 f)), coeFn_fibreMul (phaseField ω φ) (β (v⁻¹.1 f)),
    coeFn_fibreMul (speedField ω φ' * phaseField ω φ) (v⁻¹.1 f), h1, h2] with s k1 k2 k3 k4 k5
  have k6 : phaseTerm ω φ φ' (v⁻¹.1 f) s = (speedField ω φ' * phaseField ω φ) s (v⁻¹.1 f s) := k3
  rw [h3, k1, Pi.sub_apply, k2, k6, k4, k5]
  change phaseField ω φ s _ - speedField ω φ' s (phaseField ω φ s _) = _
  rw [phaseField_apply, phaseField_apply, speedField_apply, ← map_sub]
  refine congrArg (hermitian d) ?_
  have h4 : TR.endRotation ω (φ s) (TR.endRotation ω (-φ s) (g s)) = g s := by
    have h4 := TR.endRotation_neg_apply ω (-φ s) (g s)
    rwa [neg_neg] at h4
  rw [h4, map_neg, TR.endRotation_smul_I, map_sub, squarePotential_apply, squarePotential_apply,
    ← smul_assoc, ← smul_assoc]
  have h5 (z : ℂ) (v : Fin d → ℂ) : TR.endRotation ω (φ s) (z • v) =
      z • TR.endRotation ω (φ s) v := by
    ext k
    simp only [TR.endRotation_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h5, h4]
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, ← Complex.coe_smul (φ' s)]
  module

end FloerAnalysis.Orientation
