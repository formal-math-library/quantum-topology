/-
A regular homotopy read along a zigzag is immersive where the zigzag is fast.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Immersive
import Canon.Lemmas.Analysis.PuncturedTorus.Zigzag
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spreading a regular homotopy over a collar

In polar coordinates around a puncture the point at distance `s` and height `0` is moved to the
position of the zigzag at time `s`.  A homotopy of immersions read there, with the homotopy time
a slow function of `s`, is an immersion.

## Main definitions

* `PuncturedTorus.collarMove A K c`.

## Main results

* `PuncturedTorus.isImmersiveAt_collar`.
-/

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace PuncturedTorus

variable {n : ℕ}

/-- The position of the zigzag, with its normal, in polar coordinates around `c`. -/
def collarMove (A : ℝ → ℝ) (K : ℝ) (c : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × ℝ) : EuclideanSpace ℝ (Fin n) × ℝ :=
  (c + (((zigzag A K ‖p.1 - c‖).1 - p.2 * (zigzagDeriv A K ‖p.1 - c‖).2) * ‖p.1 - c‖⁻¹) •
      (p.1 - c),
    (zigzag A K ‖p.1 - c‖).2 + p.2 * (zigzagDeriv A K ‖p.1 - c‖).1)

/-- The collar move is the identity where the amplitude vanishes. -/
theorem collarMove_eq_self {A : ℝ → ℝ} {K : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hA : A =ᶠ[𝓝 ‖p.1 - c‖] fun _ => 0) (hp : p.1 ≠ c) :
    collarMove A K c p = p := by
  obtain ⟨h1, h2⟩ := zigzag_of_eventually_zero (K := K) hA
  have h : ‖p.1 - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hp)
  simp [collarMove, h1, h2, h]

theorem contDiffAt_collarMove {A : ℝ → ℝ} (K : ℝ) (hA : ContDiff ℝ ∞ A)
    {c : EuclideanSpace ℝ (Fin n)} {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p.1 ≠ c) :
    ContDiffAt ℝ ∞ (collarMove A K c) p := by
  have hσ : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ => ‖q.1 - c‖) p :=
    (contDiffAt_fst.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hp)
  have hz := (contDiff_zigzag (K := K) hA).contDiffAt.comp p hσ
  have hd := (contDiff_zigzagDeriv (K := K) hA).contDiffAt.comp p hσ
  exact (contDiffAt_const.add (((hz.fst.sub (contDiffAt_snd.mul hd.snd)).mul
    (hσ.inv (norm_ne_zero_iff.2 (sub_ne_zero.2 hp)))).smul
      (contDiffAt_fst.sub contDiffAt_const))).prodMk (hz.snd.add (contDiffAt_snd.mul hd.fst))

/-- **Immersion along the collar.** The homotopy `Φ` read along the zigzag at the time `θ` is
immersive at a point of height zero if the zigzag is fast compared with the speed of `θ`. -/
theorem isImmersiveAt_collar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Φ : ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) → W} {A θ : ℝ → ℝ} {K L : ℝ}
    (hA : ContDiff ℝ ∞ A) (hθ : ContDiff ℝ ∞ θ) {c x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ c)
    (hA0 : 0 ≤ A ‖x - c‖) (hK : 0 ≤ K) (hz : 0 < (zigzag A K ‖x - c‖).1)
    (hΦ : ∀ᶠ q in 𝓝 (θ ‖x - c‖, collarMove A K c (x, 0)), ContDiffAt ℝ ∞ Φ q)
    (hinj : ∀ v, fderiv ℝ Φ (θ ‖x - c‖, collarMove A K c (x, 0)) (0, v) = 0 → v = 0)
    (hbound : ∀ s v, fderiv ℝ Φ (θ ‖x - c‖, collarMove A K c (x, 0)) (s, v) = 0 →
      ‖v‖ ≤ L * |s|)
    (hfast : deriv θ ‖x - c‖ = 0 ∨ 2 * (L * |deriv θ ‖x - c‖|) <
      |(zigzagDeriv A K ‖x - c‖).1| + |(zigzagDeriv A K ‖x - c‖).2|) :
    IsImmersiveAt (fun p => Φ (θ ‖p.1 - c‖, collarMove A K c p)) (x, 0) := by
  set σ : ℝ := ‖x - c‖ with hσdef
  have hσ0 : 0 < σ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  set γ' := zigzagDeriv A K σ with hγ'
  let S : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p => ‖p.1 - c‖
  let Z : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p =>
    (zigzag A K (S p)).1 - p.2 * (zigzagDeriv A K (S p)).2
  let T : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p =>
    (zigzag A K (S p)).2 + p.2 * (zigzagDeriv A K (S p)).1
  let P : EuclideanSpace ℝ (Fin n) × ℝ → ℝ × (EuclideanSpace ℝ (Fin n) × ℝ) := fun p =>
    (θ (S p), collarMove A K c p)
  have hPd : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContDiffAt ℝ ∞ P p := by
    filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds
      (show (x, (0 : ℝ)).1 ≠ c from hx)] with p hp
    exact (hθ.contDiffAt.comp p ((contDiffAt_fst.sub contDiffAt_const).norm ℝ
      (sub_ne_zero.2 hp))).prodMk (contDiffAt_collarMove K hA hp)
  refine ⟨(hPd.and (hPd.self_of_nhds.continuousAt.eventually hΦ)).mono
    fun p hp => hp.2.comp p hp.1, ?_⟩
  -- the derivatives of the parts
  have hS : HasFDerivAt S (fderiv ℝ S (x, 0)) (x, 0) :=
    ((differentiableAt_fst.sub_const c).norm ℝ (sub_ne_zero.2 hx)).hasFDerivAt
  set dS := fderiv ℝ S (x, 0)
  have hA' : Differentiable ℝ A := hA.differentiable (by simp)
  have hz' : HasDerivAt (zigzag A K) γ' (S (x, 0)) := hasDerivAt_zigzag hA' σ
  have hd' : HasDerivAt (zigzagDeriv A K) (deriv (zigzagDeriv A K) σ) (S (x, 0)) :=
    ((contDiff_zigzagDeriv hA).differentiable (by simp) σ).hasDerivAt
  have hzc := hz'.hasFDerivAt.comp (x, (0 : ℝ)) hS
  have hdc := hd'.hasFDerivAt.comp (x, (0 : ℝ)) hS
  have hZ : HasFDerivAt Z _ (x, 0) :=
    hzc.fst.sub (hasFDerivAt_snd.mul hdc.snd)
  have hT : HasFDerivAt T _ (x, 0) :=
    hzc.snd.add (hasFDerivAt_snd.mul hdc.fst)
  have hq : HasFDerivAt (fun p => Z p * (S p)⁻¹) (fderiv ℝ (fun p => Z p * (S p)⁻¹) (x, 0))
      (x, 0) :=
    (hZ.differentiableAt.mul (hS.differentiableAt.inv hσ0.ne')).hasFDerivAt
  set dq := fderiv ℝ (fun p => Z p * (S p)⁻¹) (x, 0)
  have hM : HasFDerivAt (collarMove A K c) _ (x, 0) :=
    ((hq.smul ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))).sub_const c)).const_add c).prodMk hT
  have hP : HasFDerivAt P _ (x, 0) :=
    ((hθ.differentiable (by simp) (S (x, 0))).hasDerivAt.comp_hasFDerivAt (x, (0 : ℝ)) hS).prodMk
      hM
  have hF := (hΦ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (x, (0 : ℝ))
    (f := P) hP
  show Function.Injective (fderiv ℝ (Φ ∘ P) (x, 0))
  rw [hF.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨u, b⟩ := v
  simp only [ContinuousLinearMap.comp_apply] at hv
  -- the identities between the derivatives
  have hsq : σ * dS (u, b) = ⟪x - c, u⟫ := by
    have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, (0 : ℝ)))).sub_const c).norm_sq).unique
      (hS.pow 2)
    have h2 := DFunLike.congr_fun h1 (u, b)
    simp [S, ← hσdef] at h2
    rw [inner_sub_left]
    linarith
  set a := dS (u, b)
  have hZq : γ'.1 * a - γ'.2 * b =
      (zigzag A K σ).1 * σ⁻¹ * a + σ * dq (u, b) := by
    have h1 := hZ.unique ((hq.mul hS).congr_of_eventuallyEq (by
      filter_upwards [hS.continuousAt.eventually_ne hσ0.ne'] with p hp
      exact (inv_mul_cancel_right₀ hp (Z p)).symm))
    have h2 := DFunLike.congr_fun h1 (u, b)
    simp [S, Z, ← hσdef, ← hγ'] at h2
    linarith
  set q₀ : ℝ := (zigzag A K σ).1 * σ⁻¹ with hq₀
  set w : EuclideanSpace ℝ (Fin n) × ℝ :=
    (q₀ • u + dq (u, b) • (x - c), γ'.2 * a + b * γ'.1) with hw
  have hv' : fderiv ℝ Φ (θ σ, collarMove A K c (x, 0)) (deriv θ σ * a, w) = 0 := by
    refine Eq.trans (congrArg _ ?_) hv
    simp [S, Z, hw, hq₀, ← hσdef, ← hγ', a, mul_comm]
  have hwle : ‖w‖ ≤ L * |deriv θ σ| * |a| := by
    simpa [abs_mul, mul_assoc] using hbound _ _ hv'
  have hrad : |γ'.1 * a - γ'.2 * b| ≤ ‖w‖ := by
    have h1 : ⟪x - c, w.1⟫ = σ * (γ'.1 * a - γ'.2 * b) := by
      rw [hw]
      simp only [inner_add_right, real_inner_smul_right, ← hsq, real_inner_self_eq_norm_sq,
        ← hσdef, hZq, hq₀]
      ring
    have h2 := (abs_real_inner_le_norm (x - c) w.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _))
    rw [h1, abs_mul, abs_of_pos hσ0] at h2
    exact le_of_mul_le_mul_left h2 hσ0
  have hvert : |γ'.2 * a + b * γ'.1| ≤ ‖w‖ := by
    exact norm_snd_le w
  have hne : γ' ≠ 0 := zigzagDeriv_ne_zero hA0 hK
  have hzero : deriv θ σ * a = 0 := by
    rcases hfast with h | h
    · simp [h]
    · by_contra hne'
      have ha : a ≠ 0 := fun ha => hne' (by simp [ha])
      have h3 : |a| * (γ'.1 ^ 2 + γ'.2 ^ 2) ≤ (|γ'.1| + |γ'.2|) * (L * |deriv θ σ| * |a|) := by
        have h4 : a * (γ'.1 ^ 2 + γ'.2 ^ 2) =
            γ'.1 * (γ'.1 * a - γ'.2 * b) + γ'.2 * (γ'.2 * a + b * γ'.1) := by ring
        rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ γ'.1 ^ 2 + γ'.2 ^ 2), ← abs_mul, h4]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, add_mul]
        gcongr
        · exact hrad.trans hwle
        · exact hvert.trans hwle
      have h5 : (|γ'.1| + |γ'.2|) ^ 2 ≤ 2 * (γ'.1 ^ 2 + γ'.2 ^ 2) := by
        nlinarith [sq_nonneg (|γ'.1| - |γ'.2|), sq_abs γ'.1, sq_abs γ'.2]
      have ha' : 0 < |a| := abs_pos.2 ha
      have hS0 : 0 < |γ'.1| + |γ'.2| := by
        have := abs_nonneg (deriv θ σ)
        by_contra hle
        apply hne
        obtain ⟨i, j⟩ : γ'.1 = 0 ∧ γ'.2 = 0 := ⟨abs_eq_zero.1 (le_antisymm
          (by linarith [abs_nonneg γ'.2]) (abs_nonneg _)), abs_eq_zero.1 (le_antisymm
          (by linarith [abs_nonneg γ'.1]) (abs_nonneg _))⟩
        exact Prod.ext i j
      nlinarith [mul_lt_mul_of_pos_left h (mul_pos ha' hS0), mul_le_mul_of_nonneg_left h5 ha'.le]
  rw [hzero] at hv'
  have hw0 : w = 0 := hinj w hv'
  have e1 : γ'.1 * a - γ'.2 * b = 0 := abs_nonpos_iff.1 (hrad.trans (by simp [hw0]))
  have e2 : γ'.2 * a + b * γ'.1 = 0 := abs_nonpos_iff.1 (hvert.trans (by simp [hw0]))
  have hpos : 0 < γ'.1 ^ 2 + γ'.2 ^ 2 := by
    rcases eq_or_ne γ'.1 0 with h | h
    · have : γ'.2 ≠ 0 := fun h' => hne (Prod.ext h h')
      positivity
    · positivity
  have ha : a = 0 := (mul_eq_zero.1 (by linear_combination γ'.1 * e1 + γ'.2 * e2 :
    (γ'.1 ^ 2 + γ'.2 ^ 2) * a = 0)).resolve_left hpos.ne'
  have hb : b = 0 := (mul_eq_zero.1 (by linear_combination γ'.1 * e2 - γ'.2 * e1 :
    (γ'.1 ^ 2 + γ'.2 ^ 2) * b = 0)).resolve_left hpos.ne'
  have hdq : dq (u, b) = 0 := by
    simpa [ha, hb, hσ0.ne'] using hZq.symm
  have hu : q₀ • u = 0 := by
    have := congrArg Prod.fst hw0
    simpa [hw, hdq] using this
  exact Prod.ext ((smul_eq_zero.1 hu).resolve_left (mul_pos hz (inv_pos.2 hσ0)).ne') hb

end PuncturedTorus

end
