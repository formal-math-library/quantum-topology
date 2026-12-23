/-
The Dirichlet integral of a function on the strip that is real on one edge and imaginary on the
other.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Functions with real and imaginary edges

Let `F` be bounded and continuous on the strip, real at `s = 0` and imaginary at `s = 1`, of class
`C²` off finitely many interior points, and of finite Dirichlet integral.  The integral of its
Jacobian vanishes, so the Dirichlet integral is the square integral of `∂F/∂s + i ∂F/∂t`.  In the
stabilisation of the minus complex `F` is the sum of the torus coordinates of the points of a
disc, so that it is small.

## Main results

* `FloerAnalysis.Pinch.integral_cutoff_jacobian`: Stokes' formula with a cut-off.
* `FloerAnalysis.Pinch.integral_jacobian_eq_zero`: the integral of the Jacobian.
* `FloerAnalysis.Pinch.dirichlet_eq`: the Dirichlet integral.
* `FloerAnalysis.Pinch.lintegral_norm_sq_le`: the bound on the square integral.
-/

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.Pinch

/-- The open strip. -/
abbrev openStrip : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ

/-- The derivative in the first variable. -/
abbrev partialS (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ F q (1, 0)

/-- The derivative in the second variable. -/
abbrev partialT (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ F q (0, 1)

/-- The Jacobian. -/
def jacobian (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ :=
  (partialS F q).re * (partialT F q).im - (partialT F q).re * (partialS F q).im

/-- The sum of the squared lengths of the two derivatives. -/
def sqLength (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℝ := ‖partialS F q‖ ^ 2 + ‖partialT F q‖ ^ 2

variable {F : ℝ × ℝ → ℂ} {E : Set (ℝ × ℝ)}

/-- **Stokes' formula with a cut-off.**  For a cut-off that vanishes near the exceptional points
and for large times the edges give nothing. -/
theorem integral_cutoff_jacobian (hEf : E.Finite) (hEO : E ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ))
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0)
    {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {R : ℝ} (hR : 0 ≤ R)
    (hfar : ∀ q : ℝ × ℝ, R < |q.2| → ρ =ᶠ[𝓝 q] 0)
    (hρE : ∀ e ∈ E, ρ =ᶠ[𝓝 e] 0) :
    ∫ q in openStrip, (ρ q * jacobian F q + (fderiv ℝ ρ q (1, 0) * (F q).re * (partialT F q).im -
      fderiv ℝ ρ q (0, 1) * (F q).re * (partialS F q).im)) = 0 := by
  set S' : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ with hS'
  have hu : UniqueDiffOn ℝ S' :=
    (UniqueDiffOn.prod (uniqueDiffOn_Icc one_pos) uniqueDiffOn_univ).inter hEf.isClosed.isOpen_compl
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℂ) := fderivWithin ℝ F S' with hD
  have hDc : ContinuousOn D S' := hsm.continuousOn_fderivWithin hu (by norm_num)
  set K : Set (ℝ × ℝ) := Icc ((0, -(R + 1)) : ℝ × ℝ) (1, R + 1) with hK
  have hKS : K ⊆ Icc (0 : ℝ) 1 ×ˢ univ := fun q hq => ⟨⟨hq.1.1, hq.2.1⟩, mem_univ _⟩
  have hdρ : ∀ v : ℝ × ℝ, Continuous fun q => fderiv ℝ ρ q v := fun v =>
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- a function that has the cut-off as a factor is continuous on the rectangle
  have hcont : ∀ h : ℝ × ℝ → ℝ, ContinuousOn h (K ∩ Eᶜ) →
      (∀ q, ρ =ᶠ[𝓝 q] 0 → h q = 0) → ContinuousOn h K := by
    intro h hh hz q hq
    by_cases hqE : q ∈ E
    · have : h =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [(hρE q hqE).eventuallyEq_nhds] with y hy using hz y hy
      exact (continuousAt_const.congr this.symm).continuousWithinAt
    · exact (hh q ⟨hq, hqE⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (hEf.isClosed.isOpen_compl.mem_nhds hqE)))
  have hsub : K ∩ Eᶜ ⊆ S' := inter_subset_inter_left _ hKS
  have hre : ContinuousOn (fun q => (F q).re) K :=
    Complex.continuous_re.comp_continuousOn (hc.mono hKS)
  have him : ∀ v : ℝ × ℝ, ContinuousOn (fun q => (D q v).im) (K ∩ Eᶜ) := fun v =>
    Complex.continuous_im.comp_continuousOn ((hDc.mono hsub).clm_apply continuousOn_const)
  have hreD : ∀ v : ℝ × ℝ, ContinuousOn (fun q => (D q v).re) (K ∩ Eᶜ) := fun v =>
    Complex.continuous_re.comp_continuousOn ((hDc.mono hsub).clm_apply continuousOn_const)
  set f : ℝ × ℝ → ℝ := fun q => ρ q * (F q).re * (D q (0, 1)).im with hf
  set g : ℝ × ℝ → ℝ := fun q => -(ρ q * (F q).re * (D q (1, 0)).im) with hg
  set H : ℝ × ℝ → ℝ := fun q => ρ q * ((D q (1, 0)).re * (D q (0, 1)).im -
    (D q (0, 1)).re * (D q (1, 0)).im) + (fderiv ℝ ρ q (1, 0) * (F q).re * (D q (0, 1)).im -
      fderiv ℝ ρ q (0, 1) * (F q).re * (D q (1, 0)).im) with hH
  have hfc : ContinuousOn f K := hcont f (((hρ.continuous.continuousOn).mul
    (hre.mono inter_subset_left)).mul (him _)) fun q hq => by simp [hf, hq.eq_of_nhds]
  have hgc : ContinuousOn g K := hcont g (((hρ.continuous.continuousOn).mul
    (hre.mono inter_subset_left)).mul (him _)).neg fun q hq => by simp [hg, hq.eq_of_nhds]
  have hHc : ContinuousOn H K := hcont H (((hρ.continuous.continuousOn).mul
    (((hreD _).mul (him _)).sub ((hreD _).mul (him _)))).add
      ((((hdρ _).continuousOn).mul (hre.mono inter_subset_left)).mul (him _) |>.sub
        ((((hdρ _).continuousOn).mul (hre.mono inter_subset_left)).mul (him _)))) fun q hq => by
    simp [hH, hq.eq_of_nhds, hq.fderiv_eq (𝕜 := ℝ)]
  -- the divergence at an interior point
  have hint : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) \ E,
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ g q ∧ D q = fderiv ℝ F q ∧
        fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) = H q := by
    rintro q ⟨hq, hqE⟩
    have hn : S' ∈ 𝓝 q := inter_mem (prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) univ_mem)
      (hEf.isClosed.isOpen_compl.mem_nhds hqE)
    have h2 : ContDiffAt ℝ 2 F q := hsm.contDiffAt hn
    have hev : D =ᶠ[𝓝 q] fderiv ℝ F := by
      filter_upwards [eventually_mem_nhds_iff.2 hn] with y hy using fderivWithin_of_mem_nhds hy
    have hF : HasFDerivAt F (fderiv ℝ F q) q := (h2.differentiableAt (by norm_num)).hasFDerivAt
    have hF2 : HasFDerivAt D (fderiv ℝ (fderiv ℝ F) q) q :=
      ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        |>.congr_of_eventuallyEq hev
    have hcomp : ∀ v : ℝ × ℝ, HasFDerivAt (fun y => (D y v).im)
        (Complex.imCLM.comp ((fderiv ℝ (fderiv ℝ F) q).flip v)) q := fun v =>
      Complex.imCLM.hasFDerivAt.comp q (by simpa using hF2.clm_apply (hasFDerivAt_const v q))
    have hρd : HasFDerivAt ρ (fderiv ℝ ρ q) q := (hρ.differentiable one_ne_zero q).hasFDerivAt
    have hf' := (hρd.mul (Complex.reCLM.hasFDerivAt.comp q hF)).mul (hcomp (0, 1))
    have hg' := ((hρd.mul (Complex.reCLM.hasFDerivAt.comp q hF)).mul (hcomp (1, 0))).neg
    refine ⟨hf'.differentiableAt, hg'.differentiableAt, hev.eq_of_nhds, ?_⟩
    rw [show fderiv ℝ f q = _ from hf'.fderiv, show fderiv ℝ g q = _ from hg'.fderiv]
    have hsym : fderiv ℝ (fderiv ℝ F) q (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ F) q (0, 1) (1, 0) :=
      h2.isSymmSndFDerivAt (by simp) _ _
    simp only [hH, hev.eq_of_nhds, add_apply, smul_apply,
      neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, Function.comp_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, smul_eq_mul, hsym, Pi.mul_apply]
    ring
  -- the edges and the far sides
  have hedge : ∀ a : ℝ, a = 0 ∨ a = 1 → ∀ t : ℝ, f (a, t) = 0 := by
    intro a ha t
    have hmem : ∀ r : ℝ, ((a, r) : ℝ × ℝ) ∈ S' := fun r =>
      ⟨⟨by rcases ha with rfl | rfl <;> simp, mem_univ _⟩, fun h => by
        rcases ha with rfl | rfl <;> simpa using (hEO h).1⟩
    rcases ha with rfl | rfl
    · have hd : HasDerivAt (fun r : ℝ => (F (0, r)).im) ((D (0, t) (0, 1)).im) t := by
        have h := ((hsm.differentiableOn (by norm_num)) _
          (hmem t)).hasFDerivWithinAt.comp_hasDerivWithinAt
          (f := fun r : ℝ => ((0, r) : ℝ × ℝ)) t (s := univ)
          ((hasDerivWithinAt_const t univ (0 : ℝ)).prodMk (hasDerivWithinAt_id t univ))
          fun r _ => hmem r
        exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivWithinAt_univ.1 h)
      have := hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall h₀))
      simp [hf, this]
    · simp [hf, h₁ t]
  have hae : ∀ᵐ q : ℝ × ℝ, q ∈ K → q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) \ E := by
    have h1 : (Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) : Set (ℝ × ℝ)) =ᵐ[volume] K := by
      rw [hK, ← Icc_prod_Icc, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    have h2 : volume E = 0 := Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
    filter_upwards [h1.mem_iff, measure_eq_zero_iff_ae_notMem.1 h2]
      with q hq hqE hqK using ⟨hq.2 hqK, hqE⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) ((0, -(R + 1)) : ℝ × ℝ) (1, R + 1)
    ⟨zero_le_one, by linarith⟩ E hEf.countable hfc hgc
    (fun q hq => (hint q hq).1.hasFDerivAt) (fun q hq => (hint q hq).2.1.hasFDerivAt)
    ((hHc.integrableOn_compact isCompact_Icc).congr ((ae_restrict_iff' measurableSet_Icc).2
      (hae.mono fun q hq hqK => (hint q (hq hqK)).2.2.2.symm)))
  have hzero : ∫ q in K, H q = 0 := by
    rw [← setIntegral_congr_ae measurableSet_Icc
      (hae.mono fun q hq hqK => (hint q (hq hqK)).2.2.2), hdiv]
    have hRt : ∀ s r : ℝ, R < |r| → g (s, r) = 0 := fun s r hr => by
      simp [hg, (hfar (s, r) hr).eq_of_nhds]
    have hR1 : R < |R + 1| := (lt_add_one R).trans_le (le_abs_self _)
    have hg₁ := fun s => hRt s _ hR1
    have hg₂ := fun s => hRt s (-(R + 1)) (by rwa [abs_neg])
    simp [hg₁, hg₂, hedge 0 (Or.inl rfl), hedge 1 (Or.inr rfl), -neg_add_rev]
  refine Eq.trans ?_ hzero
  have hbox : Ioo (0 : ℝ) 1 ×ˢ Ioo (-(R + 1)) (R + 1) ⊆ openStrip :=
    prod_mono subset_rfl (subset_univ _)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioo.prod MeasurableSet.univ) hbox fun q hq => ?_]
  · refine (setIntegral_congr_set ?_).trans (setIntegral_congr_ae measurableSet_Icc
      (hae.mono fun q hq hqK => ?_))
    · rw [hK, ← Icc_prod_Icc, Measure.volume_eq_prod]
      exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
    · simp [hH, jacobian, partialS, partialT, (hint q (hq hqK)).2.2.1]
  · have hlt : R < |q.2| := by
      refine lt_of_lt_of_le (lt_add_one R) (not_lt.1 fun h => hq.2 ⟨hq.1.1, ?_⟩)
      exact ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩
    simp [(hfar q hlt).eq_of_nhds, (hfar q hlt).fderiv_eq (𝕜 := ℝ),
]

/-- The sum of squared lengths is not negative. -/
theorem sqLength_nonneg (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : 0 ≤ sqLength F q := by
  unfold sqLength; positivity

/-- The derivatives of a function are measurable. -/
theorem measurable_partial (F : ℝ × ℝ → ℂ) (v : ℝ × ℝ) :
    Measurable fun q => fderiv ℝ F q v :=
  measurable_fderiv_apply_const ℝ F v

/-- The Jacobian is at most the sum of squared lengths. -/
theorem abs_jacobian_le (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : |jacobian F q| ≤ sqLength F q := by
  rw [jacobian, sqLength, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, abs_le]
  constructor <;>
    nlinarith [sq_nonneg ((partialS F q).re - (partialT F q).im),
      sq_nonneg ((partialS F q).re + (partialT F q).im),
      sq_nonneg ((partialT F q).re - (partialS F q).im),
      sq_nonneg ((partialT F q).re + (partialS F q).im)]

/-- A finite Dirichlet integral is integrable. -/
theorem integrableOn_sqLength
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    IntegrableOn (sqLength F) openStrip := by
  refine ⟨(((measurable_partial F _).norm.pow_const 2).add
    ((measurable_partial F _).norm.pow_const 2)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (sqLength_nonneg F))]
  exact hfin.lt_top

set_option maxHeartbeats 1000000 in -- the discs around the points are compared
/-- **The integral of the Jacobian vanishes.** -/
theorem integral_jacobian_eq_zero (hEf : E.Finite) (hEO : E ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ))
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0)
    {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    ∫ q in openStrip, jacobian F q = 0 := by
  classical
  set φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφsm : ContDiff ℝ 1 φ := φ.contDiff
  obtain ⟨L, hL⟩ := (φ.hasCompactSupport.deriv).exists_bound_of_continuous
    (hφsm.continuous_deriv le_rfl)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hφz : ∀ r : ℝ, 2 < |r| → φ r = 0 ∧ deriv φ r = 0 := fun r hr => by
    have h : φ =ᶠ[𝓝 r] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 (by
      rw [φ.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs]; exact not_le.2 hr)
    exact ⟨h.eq_of_nhds, h.deriv_eq.trans (deriv_const r 0)⟩
  -- the cut-off about one point, and in time
  set P : ℕ → ℝ × ℝ → ℝ × ℝ → ℝ := fun n e q =>
    φ ((n + 1 : ℝ) * (q.1 - e.1)) * φ ((n + 1 : ℝ) * (q.2 - e.2)) with hP
  set s := hEf.toFinset with hs
  set ρ : ℕ → ℝ × ℝ → ℝ := fun n q =>
    (1 - ∑ e ∈ s, P n e q) * φ (q.2 / (n + 1 : ℝ)) with hρdef
  have hPb : ∀ n e q, |P n e q| ≤ 1 := fun n e q => by
    rw [hP, abs_mul, abs_of_nonneg φ.nonneg, abs_of_nonneg φ.nonneg]
    exact mul_le_one₀ φ.le_one φ.nonneg φ.le_one
  set C : ℝ := 1 + s.card with hC
  have hfac : ∀ n q, |1 - ∑ e ∈ s, P n e q| ≤ C := fun n q => by
    refine (abs_sub _ _).trans (add_le_add (le_of_eq abs_one) ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => hPb n e q).trans
      (by simp))
  have hρb : ∀ n q, |ρ n q| ≤ C := fun n q => by
    rw [hρdef, abs_mul, abs_of_nonneg (φ.nonneg' _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) φ.le_one).trans (hfac n q)
  have hρsm : ∀ n, ContDiff ℝ 1 (ρ n) := fun n => by
    simp only [hρdef, hP]
    fun_prop
  -- the derivative in a direction of unit length
  set A : ℕ → Set (ℝ × ℝ) := fun n => {q | ∃ e ∈ s, dist q e ≤ 2 / (n + 1 : ℝ)} ∪
    {q | (n + 1 : ℝ) ≤ |q.2|} with hA
  set w : ℕ → ℝ × ℝ → ℝ := fun n q =>
    (∑ e ∈ s, (closedBall e (2 / (n + 1 : ℝ))).indicator (fun _ => 2 * L * (n + 1 : ℝ)) q) +
      {q : ℝ × ℝ | (n + 1 : ℝ) ≤ |q.2| ∧ |q.2| ≤ 2 * (n + 1 : ℝ)}.indicator
        (fun _ => C * L / (n + 1 : ℝ)) q with hw
  have hN : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hdle : ∀ n q (v : ℝ × ℝ), ‖v‖ ≤ 1 → |fderiv ℝ (ρ n) q v| ≤ w n q := by
    intro n q v hv
    have hv1 : |v.1| ≤ 1 := (norm_fst_le v).trans hv
    have hv2 : |v.2| ≤ 1 := (norm_snd_le v).trans hv
    have hd : ∀ r, HasDerivAt φ (deriv φ r) r := fun r =>
      (hφsm.differentiable one_ne_zero r).hasDerivAt
    have hx : ∀ e : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => φ ((n + 1 : ℝ) * (q.1 - e.1)))
        (deriv φ ((n + 1 : ℝ) * (q.1 - e.1)) • ((n + 1 : ℝ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ)) q := fun e =>
      (hd _).comp_hasFDerivAt q ((hasFDerivAt_fst.sub_const e.1).const_mul _)
    have hy : ∀ e : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => φ ((n + 1 : ℝ) * (q.2 - e.2)))
        (deriv φ ((n + 1 : ℝ) * (q.2 - e.2)) • ((n + 1 : ℝ) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun e =>
      (hd _).comp_hasFDerivAt q ((hasFDerivAt_snd.sub_const e.2).const_mul _)
    have ht : HasFDerivAt (fun q : ℝ × ℝ => φ (q.2 / (n + 1 : ℝ)))
        (deriv φ (q.2 / (n + 1 : ℝ)) • ((n + 1 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      refine ((hd _).comp_hasFDerivAt q ?_)
      simpa only [div_eq_inv_mul] using (hasFDerivAt_snd (p := q)).const_mul (n + 1 : ℝ)⁻¹
    have hall := ((HasFDerivAt.fun_sum fun e (_ : e ∈ s) => (hx e).mul (hy e)).const_sub 1).mul ht
    rw [show fderiv ℝ (ρ n) q = _ from hall.fderiv]
    simp only [add_apply, smul_apply, neg_apply, sum_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    refine (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add ?_ ?_))
    · rw [abs_mul, abs_neg, abs_of_nonneg φ.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) φ.le_one).trans
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_))
      by_cases hq : q ∈ closedBall e (2 / (n + 1 : ℝ))
      · rw [indicator_of_mem hq]
        have h1 : ∀ a b r v : ℝ, |a| ≤ 1 → |v| ≤ 1 → |r| ≤ L →
            |a * (r * ((n + 1 : ℝ) * v))| ≤ L * (n + 1 : ℝ) := fun a b r v ha hv hr => by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hN n)]
          exact (mul_le_of_le_one_left (by positivity) ha).trans (mul_le_mul hr
            (mul_le_of_le_one_right (hN n).le hv) (by positivity) hL0)
        refine (abs_add_le _ _).trans ((add_le_add (h1 _ 0 _ _ ?_ hv2 ?_)
          (h1 _ 0 _ _ ?_ hv1 ?_)).trans (le_of_eq (by ring))) <;>
          first
            | exact hL _
            | exact (abs_of_nonneg φ.nonneg).trans_le φ.le_one
      · rw [indicator_of_notMem hq]
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or] at hq
        have hz : ∀ a : ℝ, ¬ dist a 0 ≤ 2 / (n + 1 : ℝ) → 2 < |(n + 1 : ℝ) * a| := fun a ha => by
          rw [Real.dist_0_eq_abs, not_le, div_lt_iff₀ (hN n)] at ha
          rwa [abs_mul, abs_of_pos (hN n), mul_comm]
        rcases hq with hq | hq
        · have := hφz _ (hz (q.1 - e.1) (by simpa [Real.dist_eq] using hq))
          simp [this.1, this.2]
        · have := hφz _ (hz (q.2 - e.2) (by simpa [Real.dist_eq] using hq))
          simp [this.1, this.2]
    · by_cases hq : (n + 1 : ℝ) ≤ |q.2| ∧ |q.2| ≤ 2 * (n + 1 : ℝ)
      · rw [indicator_of_mem (show q ∈ {q : ℝ × ℝ | (n + 1 : ℝ) ≤ |q.2| ∧ |q.2| ≤ 2 * (n + 1 : ℝ)}
          from hq)]
        simp only [abs_mul, abs_inv, abs_of_pos (hN n)]
        refine (mul_le_mul (hfac n q) (mul_le_mul (hL _) (mul_le_of_le_one_right
          (inv_nonneg.2 (hN n).le) hv2) (by positivity) hL0) (by positivity)
          (by positivity)).trans_eq (by ring)
      · rw [indicator_of_notMem (show q ∉ {q : ℝ × ℝ |
          (n + 1 : ℝ) ≤ |q.2| ∧ |q.2| ≤ 2 * (n + 1 : ℝ)} from hq)]
        have hz : deriv φ (q.2 / (n + 1 : ℝ)) = 0 := by
          rcases lt_or_ge (|q.2|) (n + 1 : ℝ) with h | h
          · have hev : φ =ᶠ[𝓝 (q.2 / (n + 1 : ℝ))] fun _ => (1 : ℝ) :=
              φ.eventuallyEq_one_of_mem_ball (by
                rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos (hN n),
                  div_lt_one (hN n)]
                exact h)
            exact hev.deriv_eq.trans (deriv_const _ 1)
          · refine (hφz _ ?_).2
            rw [abs_div, abs_of_pos (hN n), lt_div_iff₀ (hN n)]
            exact not_le.1 fun h' => hq ⟨h, h'⟩
        simp [hz]
  have hwA : ∀ n q, q ∉ A n → w n q = 0 := fun n q hq => by
    simp only [hA, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hq
    simp only [hw]
    rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (fun h => (hq.1 e he).not_ge
      (mem_closedBall.1 h)) _, indicator_of_notMem (fun h => hq.2.not_ge h.1), add_zero]
  -- the sets shrink to the exceptional points
  have hAm : ∀ n, MeasurableSet (A n) := fun n => by
    refine MeasurableSet.union ?_
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
    rw [show {q : ℝ × ℝ | ∃ e ∈ s, dist q e ≤ 2 / (n + 1 : ℝ)} =
      ⋃ e ∈ s, closedBall e (2 / (n + 1 : ℝ)) by ext; simp]
    exact Finset.measurableSet_biUnion s fun e _ => measurableSet_closedBall
  have hEnull : volume E = 0 :=
    Measure.volume_eq_prod ℝ ℝ ▸ hEf.measure_zero (volume.prod volume)
  have hAev : ∀ q ∉ E, ∀ᶠ n in atTop, q ∉ A n := by
    intro q hq
    have h1 : ∀ e ∈ s, ∀ᶠ n : ℕ in atTop, 2 / (n + 1 : ℝ) < dist q e := fun e he => by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at this
      exact (this.eventually_lt_const ((dist_pos (x := q) (y := e)).2
        fun h => hq (h.symm ▸ hEf.mem_toFinset.1 he))).mono
        fun n hn => by rwa [← mul_one_div]
    have h2 : ∀ᶠ n : ℕ in atTop, |q.2| < (n + 1 : ℝ) := by
      filter_upwards [eventually_ge_atTop ⌈|q.2|⌉₊] with n hn
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hn)
    filter_upwards [(Finset.eventually_all s).2 h1, h2] with n hn hn'
    simp only [hA, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le]
    exact ⟨hn, hn'⟩
  have hG := integrableOn_sqLength hfin
  have hlim : Tendsto (fun n => ∫ q in openStrip, (A n).indicator (sqLength F) q) atTop (𝓝 0) := by
    have h : Tendsto (fun n => ∫ q in openStrip, (A n).indicator (sqLength F) q) atTop
        (𝓝 (∫ q in openStrip, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (sqLength F)
        (fun n => hG.aestronglyMeasurable.indicator (hAm n)) hG
        (fun n => Eventually.of_forall fun q => ?_) ?_
      · exact (norm_indicator_le_norm_self _ _).trans_eq
          (Real.norm_of_nonneg (sqLength_nonneg F q))
      · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hEnull)] with q hq
        exact tendsto_const_nhds.congr' ((hAev q hq).mono fun n hn =>
          (indicator_of_notMem hn _).symm)
    simpa using h
  have hlim' : ∀ᶠ n : ℕ in atTop, ∀ e ∈ s, ∀ e' ∈ s, e ≠ e' → 4 / (n + 1 : ℝ) < dist e e' := by
    refine (Finset.eventually_all s).2 fun e _ => (Finset.eventually_all s).2 fun e' _ => ?_
    rcases eq_or_ne e e' with h | h
    · exact Eventually.of_forall fun n hne => absurd h hne
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 4
      rw [mul_zero] at this
      exact (this.eventually_lt_const (dist_pos.2 h)).mono fun n hn _ => by rwa [← mul_one_div]
  -- near an exceptional point the cut-off vanishes
  have hfar : ∀ᶠ n : ℕ in atTop, ∀ e ∈ E, ρ n =ᶠ[𝓝 e] 0 := by
    filter_upwards [hlim'] with n hn e he
    have hes : e ∈ s := hEf.mem_toFinset.2 he
    filter_upwards [ball_mem_nhds e (inv_pos.2 (hN n))] with q hq
    have hin : ∀ a : ℝ, dist a 0 < (n + 1 : ℝ)⁻¹ → φ ((n + 1 : ℝ) * a) = 1 := fun a ha =>
      φ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_mul, Real.norm_of_nonneg (hN n).le, ← dist_zero_right]
        exact ((mul_lt_mul_of_pos_left ha (hN n)).trans_eq (mul_inv_cancel₀ (hN n).ne')).le)
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq
    have hone : P n e q = 1 := by
      simp only [hP]
      rw [hin _ (by simpa [Real.dist_eq] using hq.1), hin _ (by simpa [Real.dist_eq] using hq.2),
        one_mul]
    have hzero : ∀ e' ∈ s, e' ≠ e → P n e' q = 0 := fun e' he' hne => by
      have h4 := hn e hes e' he' (Ne.symm hne)
      rw [Prod.dist_eq, lt_max_iff, div_lt_iff₀ (hN n), div_lt_iff₀ (hN n), Real.dist_eq,
        Real.dist_eq] at h4
      have hfar : ∀ a b c : ℝ, |a - b| < (n + 1 : ℝ)⁻¹ → 4 < |b - c| * (n + 1 : ℝ) →
          φ ((n + 1 : ℝ) * (a - c)) = 0 := fun a b c hab hbc => by
        refine (hφz _ ?_).1
        rw [abs_mul, abs_of_pos (hN n)]
        have h1 := (mul_lt_mul_of_pos_right hab (hN n)).trans_eq (inv_mul_cancel₀ (hN n).ne')
        have h2 := mul_le_mul_of_nonneg_right (abs_sub_le b a c) (hN n).le
        rw [abs_sub_comm b a] at h2
        linarith
      simp only [hP]
      rcases h4 with h4 | h4
      · rw [hfar _ _ _ hq.1 h4, zero_mul]
      · rw [hfar _ _ _ hq.2 h4, mul_zero]
    simp [hρdef, Finset.sum_eq_single_of_mem e hes hzero, hone]
  -- Stokes and the bound
  obtain ⟨K, hK0, hK⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      IntegrableOn (fun q => w n q ^ 2) openStrip ∧ ∫ q in openStrip, w n q ^ 2 ≤ K := by
    refine ⟨2 * s.card * (s.card * (64 * L ^ 2)) + 2 * (4 * (C * L) ^ 2), by positivity,
      fun n => ?_⟩
    set a := (2 * L * (n + 1 : ℝ)) ^ 2 with ha
    set b := (C * L / (n + 1 : ℝ)) ^ 2 with hb
    set T : Set (ℝ × ℝ) := {q | (n + 1 : ℝ) ≤ |q.2| ∧ |q.2| ≤ 2 * (n + 1 : ℝ)} with hT
    set W : ℝ × ℝ → ℝ := fun q =>
      2 * s.card * (∑ e ∈ s, (closedBall e (2 / (n + 1 : ℝ))).indicator (fun _ => a) q) +
        2 * T.indicator (fun _ => b) q with hW
    have hTm : MeasurableSet T := by
      have h : Measurable fun q : ℝ × ℝ => |q.2| := continuous_abs.measurable.comp measurable_snd
      exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)
    have hle : ∀ q, w n q ^ 2 ≤ W q := fun q => by
      have hind : ∀ (X : Set (ℝ × ℝ)) (c : ℝ), X.indicator (fun _ => c) q ^ 2 =
          X.indicator (fun _ => c ^ 2) q := fun X c => by
        by_cases hq : q ∈ X <;> simp [hq]
      have h := sq_sum_le_card_mul_sum_sq (s := s)
        (f := fun e => (closedBall e (2 / (n + 1 : ℝ))).indicator
          (fun _ => 2 * L * (n + 1 : ℝ)) q)
      simp only [hind] at h
      simp only [hw, hW, ha, hb]
      have h2 := hind T (C * L / (n + 1 : ℝ))
      nlinarith [add_sq_le (a := ∑ e ∈ s, (closedBall e (2 / (n + 1 : ℝ))).indicator
        (fun _ => 2 * L * (n + 1 : ℝ)) q) (b := T.indicator (fun _ => C * L / (n + 1 : ℝ)) q)]
    have hset : ∀ (X : Set (ℝ × ℝ)) (Y : Set ℝ × Set ℝ) (c m : ℝ), MeasurableSet X → 0 ≤ c →
        openStrip ∩ X ⊆ Y.1 ×ˢ Y.2 → volume (Y.1 ×ˢ Y.2) ≤ ENNReal.ofReal m → 0 ≤ m →
        IntegrableOn (X.indicator fun _ => c) openStrip ∧
          ∫ q in openStrip, X.indicator (fun _ => c) q ≤ c * m := by
      intro X Y c m hX hc hsub hvol hm
      have hlt : volume (openStrip ∩ X) ≤ ENNReal.ofReal m := (measure_mono hsub).trans hvol
      refine ⟨?_, ?_⟩
      · rw [IntegrableOn, integrable_indicator_iff hX, IntegrableOn,
          Measure.restrict_restrict hX]
        exact integrableOn_const (by
          rw [inter_comm]; exact (hlt.trans_lt ENNReal.ofReal_lt_top).ne)
      · rw [setIntegral_indicator hX, setIntegral_const, smul_eq_mul, mul_comm c]
        exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hm hlt) hc
    have hball : ∀ e : ℝ × ℝ,
        IntegrableOn ((closedBall e (2 / (n + 1 : ℝ))).indicator fun _ => a) openStrip ∧
          ∫ q in openStrip, (closedBall e (2 / (n + 1 : ℝ))).indicator (fun _ => a) q ≤
            a * (4 / (n + 1 : ℝ)) ^ 2 := fun e =>
      hset _ (closedBall e.1 (2 / (n + 1 : ℝ)), closedBall e.2 (2 / (n + 1 : ℝ))) a _
        measurableSet_closedBall (sq_nonneg _) (by
          rw [closedBall_prod_same]; exact inter_subset_right) (by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
            Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) (sq_nonneg _)
    have hband := hset T (Icc 0 1, Icc (-(2 * (n + 1 : ℝ))) (2 * (n + 1 : ℝ))) b
      (4 * (n + 1 : ℝ)) hTm (sq_nonneg _)
      (fun q hq => ⟨Ioo_subset_Icc_self hq.1.1, abs_le.1 hq.2.2⟩) (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))) (by positivity)
    have hsum : IntegrableOn
        (fun q => ∑ e ∈ s, (closedBall e (2 / (n + 1 : ℝ))).indicator (fun _ => a) q) openStrip :=
      integrable_finsetSum s fun e _ => (hball e).1
    have hWi : IntegrableOn W openStrip := (hsum.const_mul _).add (hband.1.const_mul 2)
    have hwm : Measurable (w n) := by
      simp only [hw]
      exact (Finset.measurable_sum s fun e _ =>
        measurable_const.indicator measurableSet_closedBall).add (measurable_const.indicator hTm)
    have hwi : IntegrableOn (fun q => w n q ^ 2) openStrip :=
      hWi.mono' (hwm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle q)
    refine ⟨hwi, (integral_mono hwi hWi hle).trans ?_⟩
    simp only [hW]
    rw [integral_add (hsum.const_mul _) (hband.1.const_mul 2), integral_const_mul,
      integral_const_mul, integral_finsetSum s fun e _ => (hball e).1]
    gcongr
    · refine (Finset.sum_le_sum fun e _ => (hball e).2).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ha]
      have := hN n
      field_simp
      ring
    · refine hband.2.trans ?_
      rw [hb, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (hN n) 2)]
      have h1 : (n + 1 : ℝ) ≤ (n + 1 : ℝ) ^ 2 := le_self_pow₀ (by linarith [n.cast_nonneg (α := ℝ)])
        two_ne_zero
      nlinarith [mul_nonneg (sq_nonneg (C * L)) (sub_nonneg.2 h1)]
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hjac : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  have hbig : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, |∫ q in openStrip, ρ n q * jacobian F q| ≤
      M * (ε * K + 1 / ε * ∫ q in openStrip, (A n).indicator (sqLength F) q) := by
    intro ε hε
    filter_upwards [hfar] with n hn
    set G : ℝ × ℝ → ℝ := fun q => fderiv ℝ (ρ n) q (1, 0) * (F q).re * (partialT F q).im -
      fderiv ℝ (ρ n) q (0, 1) * (F q).re * (partialS F q).im with hGdef
    set H : ℝ × ℝ → ℝ := fun q =>
      M * (ε * w n q ^ 2 + 1 / ε * (A n).indicator (sqLength F) q) with hHdef
    have hH : IntegrableOn H openStrip :=
      ((((hK n).1.const_mul ε)).add ((hG.indicator (hAm n)).const_mul (1 / ε))).const_mul M
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨by simp, mem_univ _⟩)
    have hle : ∀ q ∈ openStrip, |G q| ≤ H q := by
      intro q hq
      have hFq : |(F q).re| ≤ M :=
        (Complex.abs_re_le_norm _).trans (hM q ⟨Ioo_subset_Icc_self hq.1, hq.2⟩)
      have h1 := hdle n q (1, 0) (by simp [Prod.norm_def])
      have h2 := hdle n q (0, 1) (by simp [Prod.norm_def])
      have hw0 : 0 ≤ w n q := (abs_nonneg _).trans h1
      have hS := Complex.abs_im_le_norm (partialS F q)
      have hT := Complex.abs_im_le_norm (partialT F q)
      have hG' : |G q| ≤ M * (w n q * (‖partialT F q‖ + ‖partialS F q‖)) := by
        refine (abs_sub _ _).trans ((add_le_add ?_ ?_).trans_eq
          (show w n q * M * ‖partialT F q‖ + w n q * M * ‖partialS F q‖ = _ by ring)) <;>
          rw [abs_mul, abs_mul] <;> gcongr
      refine hG'.trans ?_
      simp only [hHdef]
      refine mul_le_mul_of_nonneg_left ?_ hM0
      by_cases hA' : q ∈ A n
      · rw [indicator_of_mem hA', sqLength, one_div_mul_eq_div, ← sub_le_iff_le_add',
          le_div_iff₀ hε]
        nlinarith [sq_nonneg (ε * w n q - ‖partialT F q‖ - ‖partialS F q‖),
          sq_nonneg (‖partialT F q‖ - ‖partialS F q‖),
          sq_nonneg (ε * w n q - ‖partialT F q‖), sq_nonneg (ε * w n q - ‖partialS F q‖),
          mul_nonneg (sq_nonneg ε) (sq_nonneg (w n q))]
      · rw [indicator_of_notMem hA', hwA n q hA']
        simp
    have hGi : IntegrableOn G openStrip := hH.mono' (by
      refine AEStronglyMeasurable.sub ?_ ?_ <;>
        exact ((((hρsm n).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable.mul
            ((Complex.continuous_re.comp_continuousOn (hc.mono (prod_mono Ioo_subset_Icc_self
              subset_rfl))).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ))).mul
            (him _).aestronglyMeasurable)
      ((ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).2
        (Eventually.of_forall hle))
    have hρj : IntegrableOn (fun q => ρ n q * jacobian F q) openStrip :=
      hjac.bdd_mul (hρsm n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hρb n q)
    have hst := integral_cutoff_jacobian hEf hEO hc hsm h₀ h₁ (hρsm n)
      (R := 2 * (n + 1 : ℝ)) (by positivity) (fun q hq => by
        have hopen : IsOpen {y : ℝ × ℝ | 2 * (n + 1 : ℝ) < |y.2|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
        filter_upwards [hopen.mem_nhds hq] with y hy
        have h := (hφz (y.2 / (n + 1 : ℝ)) (by
          rw [abs_div, abs_of_pos (hN n), lt_div_iff₀ (hN n)]; exact hy)).1
        simp [hρdef, h]) hn
    rw [integral_add hρj hGi, add_eq_zero_iff_eq_neg] at hst
    rw [hst, abs_neg]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hGi.abs hH
      (measurableSet_Ioo.prod MeasurableSet.univ) hle).trans ?_)
    simp only [hHdef]
    rw [integral_const_mul, integral_add ((hK n).1.const_mul ε)
      ((hG.indicator (hAm n)).const_mul (1 / ε)), integral_const_mul, integral_const_mul]
    gcongr
    exact (hK n).2
  have hconv : Tendsto (fun n => ∫ q in openStrip, ρ n q * jacobian F q) atTop
      (𝓝 (∫ q in openStrip, jacobian F q)) := by
    refine tendsto_integral_of_dominated_convergence (fun q => C * sqLength F q)
      (fun n => ((hρsm n).continuous.aestronglyMeasurable.mul hjac.aestronglyMeasurable))
      (hG.const_mul C) (fun n => Eventually.of_forall fun q => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hρb n q) (abs_jacobian_le F q) (abs_nonneg _) (by positivity)
    · filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hEnull)] with q hq
      refine tendsto_const_nhds.congr' ((hAev q hq).mono fun n hn => ?_)
      simp only [hA, mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hn
      have hP0 : ∀ e ∈ s, P n e q = 0 := fun e he => by
        have h := hn.1 e he
        rw [Prod.dist_eq, lt_max_iff, div_lt_iff₀ (hN n), div_lt_iff₀ (hN n)] at h
        simp only [hP]
        rcases h with h | h
        · rw [(hφz ((n + 1 : ℝ) * (q.1 - e.1)) (by
            rwa [abs_mul, abs_of_pos (hN n), mul_comm, ← Real.dist_eq])).1, zero_mul]
        · rw [(hφz ((n + 1 : ℝ) * (q.2 - e.2)) (by
            rwa [abs_mul, abs_of_pos (hN n), mul_comm, ← Real.dist_eq])).1, mul_zero]
      have hone : φ (q.2 / (n + 1 : ℝ)) = 1 := φ.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (hN n)]
        exact ((div_lt_one (hN n)).2 hn.2).le)
      simp only [hρdef]
      rw [Finset.sum_eq_zero hP0, hone]
      ring
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (abs_nonneg _))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 0) ⟨by simp, mem_univ _⟩)
  set ε := δ / (2 * (M + 1) * (K + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hle : |∫ q in openStrip, jacobian F q| ≤ M * (ε * K + 1 / ε * 0) :=
    le_of_tendsto_of_tendsto hconv.abs ((hlim.const_mul (1 / ε)).const_add (ε * K) |>.const_mul M)
      (hbig ε hε0)
  refine hle.trans ?_
  rw [mul_zero, add_zero, zero_add, hε, mul_comm M, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hδ.le hM0, mul_nonneg hδ.le hK0, mul_nonneg (mul_nonneg hδ.le hM0) hK0]

/-- The square of `∂F/∂s + i ∂F/∂t`. -/
theorem norm_sq_dbar (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    ‖partialS F q + Complex.I * partialT F q‖ ^ 2 = sqLength F q - 2 * jacobian F q := by
  simp only [jacobian, sqLength, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- **The Dirichlet integral** of a function with real and imaginary edges is the square integral
of `∂F/∂s + i ∂F/∂t`. -/
theorem dirichlet_eq (hEf : E.Finite) (hEO : E ⊆ openStrip)
    (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hsm : ContDiffOn ℝ 2 F (Icc (0 : ℝ) 1 ×ˢ univ ∩ Eᶜ))
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0)
    {M : ℝ} (hM : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖F q‖ ≤ M)
    (hfin : ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) ≠ ⊤) :
    ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) =
      ∫⁻ q in openStrip, ENNReal.ofReal (‖partialS F q + Complex.I * partialT F q‖ ^ 2) := by
  have hG := integrableOn_sqLength hfin
  have hre := fun v => Complex.measurable_re.comp (measurable_partial F v)
  have him := fun v => Complex.measurable_im.comp (measurable_partial F v)
  have hJ : IntegrableOn (jacobian F) openStrip := hG.mono'
    (((hre _).mul (him _)).sub ((hre _).mul (him _))).aestronglyMeasurable
    (Eventually.of_forall (abs_jacobian_le F))
  simp only [norm_sq_dbar]
  have hd : IntegrableOn (fun q => sqLength F q - 2 * jacobian F q) openStrip :=
    hG.sub (hJ.const_mul 2)
  rw [← ofReal_integral_eq_lintegral_ofReal hG (Eventually.of_forall (sqLength_nonneg F)),
    ← ofReal_integral_eq_lintegral_ofReal hd (Eventually.of_forall fun q =>
      (sq_nonneg _).trans_eq (norm_sq_dbar F q))]
  rw [integral_sub hG (hJ.const_mul 2), integral_const_mul,
    integral_jacobian_eq_zero hEf hEO hc hsm h₀ h₁ hM hfin, mul_zero, sub_zero]

/-- The square of an integral over an interval inside `(0, 1)`. -/
theorem sq_setIntegral_le {g : ℝ → ℝ} {a b : ℝ} (hab : Ioo a b ⊆ Ioo 0 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1)) (hg2 : IntegrableOn (fun r => g r ^ 2) (Ioo (0 : ℝ) 1)) :
    (∫ r in Ioo a b, g r) ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, g r ^ 2 := by
  set m := ∫ r in Ioo a b, g r with hm
  rcases le_or_gt b a with h | h
  · rw [hm, Ioo_eq_empty h.not_gt, Measure.restrict_empty, integral_zero_measure]
    simpa using integral_nonneg fun r => sq_nonneg (g r)
  have hsub : b - a ≤ 1 := by
    have := (Ioo_subset_Ioo_iff h).1 hab
    linarith [this.1, this.2]
  have hgi := hg.mono_set hab
  have hg2i := hg2.mono_set hab
  have hci : IntegrableOn (fun _ => m ^ 2) (Ioo a b) := integrableOn_const (by simp)
  have h1 : 0 ≤ ∫ r in Ioo a b, (g r ^ 2 - (2 * m) * g r + m ^ 2) :=
    integral_nonneg fun r => by
      show 0 ≤ g r ^ 2 - 2 * m * g r + m ^ 2
      nlinarith [sq_nonneg (g r - m)]
  have h2 : ∫ r in Ioo a b, g r ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, g r ^ 2 :=
    setIntegral_mono_set hg2 (Eventually.of_forall fun r => sq_nonneg _) hab.eventuallyLE
  have h3 : IntegrableOn (fun r => g r ^ 2 - 2 * m * g r) (Ioo a b) :=
    hg2i.sub (hgi.const_mul _)
  rw [integral_add h3 hci, integral_sub hg2i (hgi.const_mul _),
    integral_const_mul, setIntegral_const, Real.volume_real_Ioo_of_le h.le, smul_eq_mul, ← hm] at h1
  nlinarith [mul_le_mul_of_nonneg_right hsub (sq_nonneg m)]

/-- A function with real and imaginary edges is bounded along a segment by the square of its
derivative. -/
theorem norm_sq_le_of_edges {γ γ' : ℝ → ℂ} (hc : ContinuousOn γ (Icc 0 1))
    (hd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' r) r) (hi : IntegrableOn γ' (Ioo (0 : ℝ) 1))
    (hi2 : IntegrableOn (fun r => ‖γ' r‖ ^ 2) (Ioo (0 : ℝ) 1)) (h₀ : (γ 0).im = 0)
    (h₁ : (γ 1).re = 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖γ s‖ ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, ‖γ' r‖ ^ 2 := by
  have hsq : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) →
      IntegrableOn (fun r => L (γ' r) ^ 2) (Ioo (0 : ℝ) 1) := fun L hL =>
    hi2.mono' ((L.continuous.comp_aestronglyMeasurable hi.aestronglyMeasurable).pow 2)
      (Eventually.of_forall fun r => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2)
  have key : ∀ (L : ℂ →L[ℝ] ℝ), (∀ z, |L z| ≤ ‖z‖) → ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      (L (γ b) - L (γ a)) ^ 2 ≤ ∫ r in Ioo (0 : ℝ) 1, L (γ' r) ^ 2 := by
    intro L hL a b ha hab hb
    have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
    have hLi : IntegrableOn (fun r => L (γ' r)) (Ioo (0 : ℝ) 1) := L.integrable_comp hi
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => L (γ r)) hab
      (L.continuous.comp_continuousOn (hc.mono (Icc_subset_Icc ha hb)))
      (fun r hr => L.hasFDerivAt.comp_hasDerivAt r (hd r (hsub hr)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hLi.mono_set hsub)),
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
    exact sq_setIntegral_le hsub hLi (hsq L hL)
  have hre := key Complex.reCLM Complex.abs_re_le_norm s 1 hs.1 hs.2 le_rfl
  have him := key Complex.imCLM Complex.abs_im_le_norm 0 s le_rfl hs.1 hs.2
  simp only [Complex.reCLM_apply, h₁, zero_sub, neg_sq] at hre
  simp only [Complex.imCLM_apply, h₀, sub_zero] at him
  calc ‖γ s‖ ^ 2 = (γ s).re ^ 2 + (γ s).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    _ ≤ _ := add_le_add hre him
    _ = ∫ r in Ioo (0 : ℝ) 1, ‖γ' r‖ ^ 2 := by
      refine (integral_add (hsq Complex.reCLM Complex.abs_re_le_norm)
        (hsq Complex.imCLM Complex.abs_im_le_norm)).symm.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring

/-- **The square integral** of a function with real and imaginary edges is at most its Dirichlet
integral, over every set of times. -/
theorem lintegral_norm_sq_le (hEf : E.Finite) (hc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hd : ∀ q ∈ openStrip \ E, DifferentiableAt ℝ F q)
    (h₀ : ∀ t : ℝ, (F (0, t)).im = 0) (h₁ : ∀ t : ℝ, (F (1, t)).re = 0) :
    ∫⁻ q in openStrip, ENNReal.ofReal (‖F q‖ ^ 2) ≤
      ∫⁻ q in openStrip, ENNReal.ofReal (sqLength F q) := by
  have hm : Measurable fun q => ENNReal.ofReal (sqLength F q) :=
    (((measurable_partial F _).norm.pow_const 2).add
      ((measurable_partial F _).norm.pow_const 2)).ennreal_ofReal
  have hmF : AEMeasurable (fun q => ENNReal.ofReal (‖F q‖ ^ 2))
      ((volume.prod volume).restrict openStrip) :=
    (((hc.mono (prod_mono Ioo_subset_Icc_self subset_rfl)).norm.pow 2).aemeasurable
      (measurableSet_Ioo.prod MeasurableSet.univ)).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at *
  rw [lintegral_prod_symm _ hmF, lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_mono_ae ?_
  have hnull : volume (Prod.snd '' E) = 0 := (hEf.image _).measure_zero volume
  rw [Measure.restrict_univ]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht
  rcases eq_or_ne (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (sqLength F (r, t))) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hγd : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun r => F (r, t)) (partialS F (r, t)) r :=
    fun r hr => (hd (r, t) ⟨⟨hr, mem_univ _⟩, fun h => ht ⟨_, h, rfl⟩⟩).hasFDerivAt.comp_hasDerivAt
      r ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))
  have hγm : Measurable fun r => partialS F (r, t) :=
    (measurable_partial F (1, 0)).comp measurable_prodMk_right
  have hle : ∀ r, ‖partialS F (r, t)‖ ^ 2 ≤ sqLength F (r, t) := fun r =>
    le_add_of_nonneg_right (sq_nonneg _)
  have hi2 : IntegrableOn (fun r => ‖partialS F (r, t)‖ ^ 2) (Ioo (0 : ℝ) 1) := by
    refine ⟨(hγm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => sq_nonneg _)]
    exact (lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hle r)).trans_lt htop.lt_top
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hi : IntegrableOn (fun r => partialS F (r, t)) (Ioo (0 : ℝ) 1) :=
    (hconst.add hi2).mono' hγm.aestronglyMeasurable (Eventually.of_forall fun r => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (‖partialS F (r, t)‖ - 1), norm_nonneg (partialS F (r, t))])
  have hbound := fun s (hs : s ∈ Icc (0 : ℝ) 1) => norm_sq_le_of_edges
    (γ := fun r => F (r, t)) (hc.comp (by fun_prop) fun r hr => ⟨hr, mem_univ _⟩) hγd hi hi2
    (h₀ t) (h₁ t) hs
  calc ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖F (s, t)‖ ^ 2)
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, ‖partialS F (r, t)‖ ^ 2) :=
        setLIntegral_mono measurable_const fun s hs =>
          ENNReal.ofReal_le_ofReal (hbound s (Ioo_subset_Icc_self hs))
    _ = ENNReal.ofReal (∫ r in Ioo (0 : ℝ) 1, ‖partialS F (r, t)‖ ^ 2) := by simp
    _ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖partialS F (r, t)‖ ^ 2) :=
        ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun r => sq_nonneg _)
    _ ≤ _ := lintegral_mono fun r => ENNReal.ofReal_le_ofReal (hle r)

end FloerAnalysis.Pinch
