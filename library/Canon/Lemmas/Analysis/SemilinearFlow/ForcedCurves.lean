/-
Curves of solutions with a right side, near a regular flow line.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AsymptoticSolutions
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyFlowLines
import Canon.Lemmas.Analysis.SemilinearFlow.NearbyTerm
import Canon.Lemmas.Analysis.SemilinearFlow.SolutionFamily
import Canon.Lemmas.Analysis.SemilinearFlow.TurnedConvergence

/-!
# Curves of solutions with a right side

The circle acts on a semilinear equation.  Let the linearised equation along a flow line `y` between
hyperbolic points be onto.  Then every bounded solution of the linearised equation with a right side
of compact support is the velocity of a smooth curve of solutions of the equation with multiples of
this right side, where the solutions are turned such that they approach `y` at both ends.

## Main results

* `SemilinearFlow.IsFlowLine.exists_forcedCurve`: the curve.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder (IsBddSmooth IsSolution)
open FurtherProofs.InstantonKnot (IsEigenvalueAt)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {J : H →L[ℝ] H} {N : H → H} {x x' : H}

omit [CompleteSpace H] in
/-- The operators of the linearised equation depend continuously on the point. -/
theorem IsCircleAction.continuousAt_linearTerm (hJ : IsCircleAction b lam J) {U : Set H}
    (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) (hx : x ∈ U) : ContinuousAt (linearTerm J N) x := by
  rw [show linearTerm J N = fun x => turnDeriv J N (J x) x from
    funext fun x => hJ.turnDeriv_self.symm]
  exact (continuousAt_turnDeriv hU hN hx).comp (f := fun x => (J x, x)) (by fun_prop)

/-- **Curves of solutions with a right side**, with a given velocity. -/
theorem IsFlowLine.exists_forcedCurve (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (hJ : IsCircleAction b lam J) {U : Set H} (hU : IsOpen U) (hN : ContDiffOn ℝ ∞ N U) {y : ℝ →ᵇ H}
    (hy : IsFlowLine b lam N x x' y) (hyj : ∀ j, IsBddSmooth j y) (hyU : ∀ t, y t ∈ U) (hx : x ∈ U)
    (hx' : x' ∈ U) (h : IsHyperbolicAt b lam J N x) (h' : IsHyperbolicAt b lam J N x')
    (hs : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsLinearSolution b lam J N y f v) {w v : ℝ →ᵇ H}
    (hw : ∀ j, IsBddSmooth j w) (hw₀ : ∀ᶠ t in atBot, w t = 0) (hw₁ : ∀ᶠ t in atTop, w t = 0)
    (hv : IsLinearSolution b lam J N y w v) :
    ∃ δ > 0, ∃ (σ : ℝ → ℝ) (Z : ℝ → ℝ →ᵇ H), ContDiff ℝ ∞ σ ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => Z p.1 p.2) ∧ Z 0 = y ∧ HasDerivAt Z v 0 ∧
      ∀ s, (∀ t, Z s t ∈ U) ∧
        IsSolution b lam (fun t => σ s • w t - turnTerm J N (J (y t)) (Z s t)) (Z s) ∧
        ((fun t => Z s t - y t) =O[atTop] fun t => Real.exp (-δ * t)) ∧
        (fun t => Z s t - y t) =O[atBot] fun t => Real.exp (δ * t) := by
  set f : H × H → H := fun p => turnTerm J N (J p.1) p.2
  have hO : IsOpen (univ ×ˢ U : Set (H × H)) := isOpen_univ.prod hU
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) := by
    refine (hN.comp contDiffOn_snd fun p hp => hp.2).add (ContDiff.contDiffOn ?_)
    exact ((J.contDiff.comp contDiff_fst).inner ℝ contDiff_snd).smul (J.contDiff.comp contDiff_snd)
  have hfa {p : H × H} (hp : p.2 ∈ U) : ContDiffAt ℝ ∞ f p :=
    hf.contDiffAt (hO.mem_nhds ⟨mem_univ _, hp⟩)
  have hfd {z : H} (hz : z ∈ U) (u : H) : fderiv ℝ f (z, z) (0, u) = linearTerm J N z u := by
    rw [fderiv_pair (f := fun e => turnTerm J N (J e)) ((hfa hz).differentiableAt (by simp)),
      map_zero, zero_add, (hasFDerivAt_turnTerm _ ((hN.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds hz))).fderiv, hJ.turnDeriv_self]
  have hE {z : H} (hz : z ∈ U) (hh : IsHyperbolicAt b lam J N z) (τ : ℝ) :
      ¬ IsEigenvalueAt b lam (fderiv ℝ f (z, z) ∘L .inr ℝ H H) 0 τ := by
    have h1 : fderiv ℝ f (z, z) ∘L .inr ℝ H H = linearTerm J N z :=
      ContinuousLinearMap.ext fun u => hfd hz u
    rw [h1]
    exact hh.2.2 τ
  have hfy (z : H) : f (z, z) = N z := by
    simp [f, turnTerm, hJ.inner_self]
  have hfc {z : ℝ → H} (hz : Continuous z) (hzU : ∀ t, z t ∈ U) :
      Continuous fun t => f (y t, z t) := continuous_iff_continuousAt.2 fun t =>
    (hfa (p := (y t, z t)) (hzU t)).continuousAt.comp (f := fun t => (y t, z t)) (by fun_prop)
  obtain ⟨r₁, hr₁, δ₁, hδ₁, h₁⟩ := exists_isBigO_sub_of_near hfin ((hfa (p := (x', x')) hx').of_le
    (by simp)) (hE hx' h')
  obtain ⟨r₀, hr₀, δ₀, hδ₀, h₀⟩ := exists_isBigO_sub_of_near_atBot hfin
    ((hfa (p := (x, x)) hx).of_le (by simp)) (hE hx h)
  obtain ⟨K, hKU, hK, hyK⟩ := hy.exists_isCompact hyU hx hx'
  -- solutions near the flow line approach it
  have hlim : ∀ᶠ z : ℝ →ᵇ H in 𝓝 y, ∀ r : ℝ,
      IsSolution b lam (fun t => r • w t - f (y t, z t)) z → (∀ t, z t ∈ U) ∧
        ((fun t => z t - y t) =O[atTop] fun t => Real.exp (-min δ₀ δ₁ * t)) ∧
          (fun t => z t - y t) =O[atBot] fun t => Real.exp (min δ₀ δ₁ * t) := by
    filter_upwards [eventually_superpose_apply hU hN hK hKU hyK,
      Metric.closedBall_mem_nhds y (lt_min hr₀ hr₁)] with z hzU hz r hzs
    have h1 (t : ℝ) : ‖z t - y t‖ ≤ min r₀ r₁ := by
      rw [← dist_eq_norm]
      exact (BoundedContinuousFunction.dist_coe_le_dist t).trans hz
    have h2 (t : ℝ) : z t ∈ U := (hzU t).1
    have h3 : Continuous fun t => r • w t - f (y t, z t) :=
      (w.continuous.const_smul r).sub (hfc z.continuous h2)
    have h4 : Continuous fun t => -N (y t) := by
      simpa only [← hfy] using (hfc y.continuous hyU).fun_neg
    have h5 {t : ℝ} (ht : w t = 0) :
        r • w t - f (y t, z t) - -N (y t) = f (y t, y t) - f (y t, z t) := by
      rw [ht, smul_zero, hfy]
      abel
    refine ⟨h2, ?_, ?_⟩
    · exact (h₁ h4 h3 y.continuous z.continuous hy.isSolution hzs
        (hy.tendsto_atTop.prodMk_nhds hy.tendsto_atTop) (hw₁.mono fun t => h5)
        (.of_forall fun t => (h1 t).trans (min_le_right _ _))).trans
          (isBigO_exp_of_le (min_le_right _ _))
    · refine (h₀ h4 h3 y.continuous z.continuous hy.isSolution hzs
        (hy.tendsto_atBot.prodMk_nhds hy.tendsto_atBot) (hw₀.mono fun t => h5)
        (.of_forall fun t => (h1 t).trans (min_le_left _ _))).trans ?_
      simpa [Function.comp_def] using
        (isBigO_exp_of_le (min_le_left δ₀ δ₁)).comp_tendsto tendsto_neg_atBot_atTop
  -- the linearised equation
  have hL {z : H} (hz : z ∈ U) := hJ.continuousAt_linearTerm hU hN hz
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := linearTerm J N)
    fun z hz => (hL (hKU hz)).continuousWithinAt
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      translate (ContinuousLinearMap.toSpanSingleton ℝ w p.1) p.2 :=
    contDiff_fst.smul ((contDiff_translate hw).comp contDiff_snd)
  obtain ⟨k, Z, ℓ, hZ₀, -, hZs⟩ := exists_forcedFamily hfin hO hf hyj hg
    (by simpa only [hfy] using hy.isSolution) hy.tendsto_atBot hy.tendsto_atTop (hK.prod hK)
    (fun p hp => ⟨mem_univ _, hKU hp.2⟩) (fun t => ⟨hyK t, hyK t⟩) (B := .ofNormedAddCommGroup
      (fun t => linearTerm J N (y t)) (continuous_iff_continuousAt.2 fun t =>
        (hL (hyU t)).comp y.continuous.continuousAt) C fun t => hC _ (hyK t))
    (fun t u => (hfd (hyU t) u).symm) ((hL hx).tendsto.comp hy.tendsto_atBot)
    ((hL hx').tendsto.comp hy.tendsto_atTop) h.2.2 h'.2.2 hs
  have hZ' : HasFDerivAt Z (fderiv ℝ Z 0) 0 :=
    (hZs.self_of_nhds.2.2.1.differentiableAt (by simp)).hasFDerivAt
  set q : EuclideanSpace ℝ (Fin k) × ℝ := (ℓ v, 1)
  have hq : fderiv ℝ Z 0 q = v := hZs.self_of_nhds.2.2.2.2 1 v (by
    simpa [hZ₀, hfd (hyU _), IsLinearSolution] using hv)
  -- a curve of parameters in a small ball
  have hZc := hZ'.continuousAt.tendsto
  rw [hZ₀] at hZc
  obtain ⟨r, hr, hrZ⟩ := Metric.eventually_nhds_iff.1 (hZs.and (hZc.eventually hlim))
  obtain ⟨ε, hε, hεr⟩ := exists_pos_mul_lt hr ‖q‖
  set σ : ℝ → ℝ := fun s => ε * Real.sin (s / ε)
  have hσ : ContDiff ℝ ∞ σ := by fun_prop
  have hσ0 : σ 0 • q = 0 := by simp [σ]
  have hσ' : HasDerivAt σ 1 0 :=
    (((hasDerivAt_id 0).div_const ε).sin.const_mul ε).congr_deriv (by simp [hε.ne'])
  have hσr (s : ℝ) : dist (σ s • q) 0 < r := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε, mul_comm]
    refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _))
      (norm_nonneg q)).trans_lt hεr
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, σ, fun s => Z (σ s • q), hσ, ?_, ?_, ?_, fun s => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun p => ((hrZ (hσr p.1)).1.2.2.2.1 p.2).comp
      (f := fun p : ℝ × ℝ => (σ p.1 • q, p.2)) p (by fun_prop)
  · show Z (σ 0 • q) = y
    rw [hσ0, hZ₀]
  · have h1 := hσ'.smul_const q
    rw [one_smul] at h1
    rw [← hσ0] at hZ'
    exact (hZ'.comp_hasDerivAt 0 h1).congr_deriv (by rw [hσ0, hq])
  · obtain ⟨⟨h1, -⟩, h2⟩ := hrZ (hσr s)
    have h3 : (σ s • q).2 = σ s := mul_one _
    rw [h3] at h1
    obtain ⟨h4, h5, h6⟩ := h2 _ h1
    exact ⟨h4, h1, h5, h6⟩

end SemilinearFlow
