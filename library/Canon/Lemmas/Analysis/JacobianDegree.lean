/-
The integral of the pullback of a bump form under a map with large values near infinity.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.VectorSpaceStokes
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The degree of a map over a ball, as an integral

Let `F` be a map of class `C²` on an open set `U` of a finite-dimensional space, whose values off
a compact subset of `U` have norm at least `r`.  For functions `h` supported in the open ball of
radius `r` the integral of `det DF · h ∘ F` over `U` is then a fixed integer, the degree of `F`
over the ball, times the integral of `h`.

The integral vanishes on the derivatives of such functions, because the pullback of an exact form
is exact; so it is unchanged when `h` is translated inside the ball, and it is proportional to the
integral.  Near a regular value it is a signed count of preimages.

## Main results

* `Degree.setIntegral_det_fderiv_mul_fderiv_comp`: the integral vanishes on derivatives.
* `Degree.exists_int_setIntegral_det_fderiv_mul_comp`: it is an integer times the integral.
-/

open MeasureTheory Metric Set Filter Module
open scoped Topology ContDiff

noncomputable section

namespace Degree

/-- Smooth maps are of class two. -/
theorem two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integrand `det DF · h ∘ F`, continued by zero off `U`. -/
def density (U : Set E) (F : E → E) (h : E → ℝ) : E → ℝ :=
  U.indicator fun x => (fderiv ℝ F x).det * h (F x)

/-- A function on an open set `U` which vanishes off a closed subset, continued by zero, is
continuous. -/
theorem continuous_indicator_of_eq_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Zero Y] {U K : Set X} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) {f : X → Y}
    (hf : ContinuousOn f U) (h0 : ∀ x ∈ U, x ∉ K → f x = 0) : Continuous (U.indicator f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).congr
      ((hU.eventually_mem hx).mono fun y hy => (indicator_of_mem hy f).symm)
  · have hxK : x ∉ K := fun h => hx (hKU h)
    refine (continuousAt_const (y := (0 : Y))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hyU : y ∈ U
    · rw [indicator_of_mem hyU, h0 y hyU hy]
    · rw [indicator_of_notMem hyU]

variable {U K : Set E} {F : E → E} {h : E → ℝ}

/-- The density vanishes off the compact set. -/
theorem density_eq_zero {r : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    (hs : tsupport h ⊆ ball 0 r) {x : E} (hx : x ∉ K) : density U F h x = 0 := by
  by_cases hxU : x ∈ U
  · have hh : h (F x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
      not_lt.2 (hbig x hxU hx) (mem_ball_zero_iff.1 (hs hmem))
    simp [density, hxU, hh]
  · simp [density, hxU]

/-- The Jacobian determinant of a map of class two is continuous. -/
theorem continuousOn_det (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) :
    ContinuousOn (fun x => (fderiv ℝ F x).det) U :=
  ContinuousLinearMap.continuous_det.comp_continuousOn
    (hF.continuousOn_fderiv_of_isOpen hU one_le_two)

/-- The density is continuous and has compact support. -/
theorem continuous_density (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ 2 F U) {r : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    (hh : Continuous h) (hs : tsupport h ⊆ ball 0 r) :
    Continuous (density U F h) ∧ HasCompactSupport (density U F h) := by
  refine ⟨continuous_indicator_of_eq_zero hU hK.isClosed hKU
    ((continuousOn_det hU hF).mul (hh.comp_continuousOn hF.continuousOn)) fun x hx hxK => ?_,
    HasCompactSupport.intro hK fun x hx => density_eq_zero hbig hs hx⟩
  have := density_eq_zero (U := U) hbig hs hxK
  rwa [density, indicator_of_mem hx] at this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Pullbacks of exact forms are exact**: the integral of `det DF · (∂ᵥ h) ∘ F` vanishes. -/
theorem setIntegral_det_fderiv_mul_fderiv_comp (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) {r : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ ball 0 r) (v : E) :
    ∫ x, density U F (fun y => fderiv ℝ h y v) x ∂μ = 0 := by
  obtain hn | hn := Nat.eq_zero_or_pos (finrank ℝ E)
  · have : Subsingleton E := finrank_zero_iff.1 hn
    simp [density, Subsingleton.elim v 0]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 hn
  set b : Basis (Fin (m + 1)) ℝ E := finBasisOfFinrankEq ℝ E hm
  have hdc : Continuous b.det := by
    show Continuous fun w : Fin (m + 1) → E => b.det w
    simp only [Basis.det_apply]
    refine (continuous_matrix fun i j => ?_).matrix_det
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      (continuous_apply (A := fun _ : Fin (m + 1) => E) j)
  obtain ⟨D, hD⟩ : ∃ D : E [⋀^Fin (m + 1)]→L[ℝ] ℝ, ∀ w, D w = b.det w :=
    ⟨{ b.det with cont := hdc }, fun w => rfl⟩
  set ξ : E → E [⋀^Fin m]→L[ℝ] ℝ := fun y => h y • D.curryLeft v
  have hω : ∀ y, DifferentiableAt ℝ ξ y := fun y =>
    ((hh.differentiable (by simp)) y).smul_const _
  -- the derivative of the form is the derivative of the function times the volume
  have hdω : ∀ y, extDeriv ξ y b = fderiv ℝ h y v := fun y => by
    rw [extDeriv_apply (hω y)]
    have hterm : ∀ i : Fin (m + 1), D.curryLeft v (i.removeNth ⇑b) =
        (-1 : ℤ) ^ (i : ℕ) • b.repr v i := fun i => by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]
      have := D.map_insertNth i v (i.removeNth ⇑b)
      have e : Fin.insertNth i v (i.removeNth ⇑b) = Function.update (⇑b) i v := by
        rw [Fin.insertNth_removeNth]
      have hup : D (Function.update (⇑b) i v) = b.repr v i := by
        rw [hD]
        conv_lhs => rw [← b.sum_repr v]
        rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i]
        · simp [AlternatingMap.map_update_smul, Function.update_eq_self, b.det_self]
        · intro j _ hj
          rw [AlternatingMap.map_update_smul, AlternatingMap.map_update_self _ _ hj.symm,
            smul_zero]
        · simp
      rw [e, hup] at this
      rw [this, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    have hd : ∀ i : Fin (m + 1), fderiv ℝ (fun z => ξ z (i.removeNth ⇑b)) y (b i) =
        fderiv ℝ h y (b i) * ((-1 : ℤ) ^ (i : ℕ) • b.repr v i) := fun i => by
      simp only [ξ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hterm]
      rw [fderiv_mul_const (hh.differentiable (by simp) y)]
      simp [mul_comm]
    simp only [hd]
    conv_rhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with e | e <;> simp [e, mul_comm]
  -- the pullback, continued by zero
  set γ : E → E [⋀^Fin m]→L[ℝ] ℝ :=
    U.indicator fun x => (ξ (F x)).compContinuousLinearMap (fderiv ℝ F x)
  have hγ0 : ∀ x ∈ U, x ∉ K → (ξ (F x)).compContinuousLinearMap (fderiv ℝ F x) = 0 := by
    intro x hxU hxK
    have : h (F x) = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
      not_lt.2 (hbig x hxU hxK) (mem_ball_zero_iff.1 (hs hmem))
    ext w
    simp [ξ, this]
  have hloc : ∀ x ∈ U, γ =ᶠ[𝓝 x] fun x => (ξ (F x)).compContinuousLinearMap (fderiv ℝ F x) :=
    fun x hx => (hU.eventually_mem hx).mono fun y hy => indicator_of_mem hy _
  have hout : ∀ x ∉ K, γ =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    (hK.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => by
      by_cases hyU : y ∈ U
      · rw [show γ y = _ from indicator_of_mem hyU _]; exact hγ0 y hyU hy
      · exact indicator_of_notMem hyU _
  have hγ : ContDiff ℝ 1 γ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hloc x hx)
      have hFx := hF.contDiffAt (hU.mem_nhds hx)
      have hξF : ContDiffAt ℝ ∞ (fun z => ξ (F z)) x :=
        (hh.smul (contDiff_const (c := D.curryLeft v))).contDiffAt.comp x hFx
      refine ContDiffAt.of_le (n := ∞) ?_ (WithTop.coe_le_coe.2 le_top)
      exact Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp x
        (hξF.prodMk (hFx.fderiv_right (m := ∞) le_rfl))
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x fun h => hx (hKU h))
  have hγs : HasCompactSupport γ := HasCompactSupport.intro hK fun x hx =>
    (hout x hx).self_of_nhds
  rw [← Manifold.integral_extDeriv_apply_eq_zero (μ := μ) hγ hγs b]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  by_cases hx : x ∈ U
  · rw [(hloc x hx).extDeriv_eq, extDeriv_pullback (hω _)
      ((hF.contDiffAt (hU.mem_nhds hx)).of_le (two_le_smooth)) (by simp),
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have key : ∀ G : E [⋀^Fin (m + 1)]→L[ℝ] ℝ,
        G (fderiv ℝ F x ∘ b) = (fderiv ℝ F x).det * G b := fun G => by
      have h1 := G.toAlternatingMap.eq_smul_basis_det b
      have h2 : ∀ w, G w = G.toAlternatingMap b * b.det w := fun w => by
        have := DFunLike.congr_fun h1 w
        simpa using this
      rw [h2, show (⇑(fderiv ℝ F x) ∘ ⇑b) = (fderiv ℝ F x).toLinearMap ∘ b from rfl,
        Basis.det_comp, b.det_self, mul_one, mul_comm]
      rfl
    simp only [density, indicator_of_mem hx]
    rw [key, hdω]
  · rw [(hout x fun h => hx (hKU h)).extDeriv_eq]
    simp [density, hx, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-- The integral is unchanged when the function is translated inside the ball. -/
theorem integral_density_translate (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) {r ρ : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ closedBall 0 ρ) {a : E} (ha : ρ + ‖a‖ < r) :
    ∫ x, density U F (fun y => h (y - a)) x ∂μ = ∫ x, density U F h x ∂μ := by
  have hF2 : ContDiffOn ℝ 2 F U := hF.of_le two_le_smooth
  have hsub : ∀ f : E → ℝ, tsupport f ⊆ closedBall 0 ρ → ∀ t : ℝ, |t| * ‖a‖ < r - ρ →
      tsupport (fun y => f (y - t • a)) ⊆ ball 0 r := by
    intro f hf t ht y hy
    have hmem : y - t • a ∈ tsupport f :=
      tsupport_comp_subset_preimage f (continuous_id.sub continuous_const) hy
    have hle := norm_le_norm_add_norm_sub' y (t • a)
    have := mem_closedBall_zero_iff.1 (hf hmem)
    rw [norm_smul, Real.norm_eq_abs] at hle
    exact mem_ball_zero_iff.2 (by linarith)
  have hfd : ∀ t : ℝ, ContDiff ℝ ∞ fun y => h (y - t • a) := fun t =>
    hh.comp (contDiff_id.sub contDiff_const)
  set ψ : E → ℝ := fun y => fderiv ℝ h y a
  have hψ : Continuous ψ := (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψs : tsupport ψ ⊆ closedBall 0 ρ := (tsupport_fderiv_apply_subset ℝ a).trans hs
  -- a slightly larger interval of parameters
  obtain ⟨η, hη, hηa⟩ : ∃ η > (0 : ℝ), (1 + η) * ‖a‖ < r - ρ := by
    refine ⟨(r - ρ - ‖a‖) / (2 * (‖a‖ + 1)), div_pos (by linarith) (by positivity), ?_⟩
    have h1 : 0 < r - ρ - ‖a‖ := by linarith
    rw [add_mul, one_mul, div_mul_eq_mul_div, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg a]
  have hmem : ∀ t ∈ Ioo (-η) (1 + η), |t| * ‖a‖ < r - ρ := fun t ht =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩) (norm_nonneg a)) hηa
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖ψ y‖ ≤ M :=
    hψ.bounded_above_of_compact_support
      ((isCompact_closedBall (0 : E) ρ).of_isClosed_subset (isClosed_tsupport _) hψs)
  set bound : E → ℝ := K.indicator fun x => |(fderiv ℝ F x).det| * M
  have hbi : Integrable bound μ :=
    ((((continuousOn_det hU hF2).abs.mul continuousOn_const).mono hKU).integrableOn_compact
      hK).integrable_indicator hK.measurableSet
  have hderiv : ∀ t ∈ Ioo (-η) (1 + η),
      HasDerivAt (fun s => ∫ x, density U F (fun y => h (y - s • a)) x ∂μ) 0 t := by
    intro t ht
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (bound := bound)
      (F := fun s x => density U F (fun y => h (y - s • a)) x)
      (F' := fun s x => density U F (fun y => -ψ (y - s • a)) x) (isOpen_Ioo.mem_nhds ht)
      ((isOpen_Ioo.eventually_mem ht).mono fun s hs' =>
        (continuous_density hU hK hKU hF2 hbig (hfd s).continuous
          (hsub h hs s (hmem s hs'))).1.aestronglyMeasurable)
      ((continuous_density hU hK hKU hF2 hbig (hfd t).continuous
          (hsub h hs t (hmem t ht))).1.integrable_of_hasCompactSupport
        (continuous_density hU hK hKU hF2 hbig (hfd t).continuous (hsub h hs t (hmem t ht))).2)
      (continuous_density hU hK hKU hF2 hbig
        ((hψ.comp (continuous_id.sub continuous_const)).neg)
        ((tsupport_neg _).le.trans
          (hsub ψ hψs t (hmem t ht)))).1.aestronglyMeasurable
      (Eventually.of_forall fun x s hs' => ?_) hbi (Eventually.of_forall fun x s hs' => ?_)
    · refine hres.2.congr_deriv ?_
      have h0 := setIntegral_det_fderiv_mul_fderiv_comp μ hU hK hKU hF hbig (hfd t)
        (hsub h hs t (hmem t ht)) a
      refine Eq.trans ?_ ((congrArg Neg.neg h0).trans neg_zero)
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ U
      · simp [density, hx, ψ, fderiv_comp_sub]
      · simp [density, hx]
    · by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx, density, indicator_of_mem (hKU hx), norm_mul,
          norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
      · rw [density_eq_zero (h := fun y => -ψ (y - s • a)) hbig
          ((tsupport_neg _).le.trans (hsub ψ hψs s (hmem s hs'))) hx]
        simp [bound, hx]
    · by_cases hx : x ∈ U
      · simp only [density, indicator_of_mem hx]
        refine HasDerivAt.const_mul _ ?_
        have := (hh.differentiable (by simp) (F x - s • a)).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const a).const_sub (F x))
        simpa [ψ, Function.comp_def] using this
      · simp only [density, indicator_of_notMem hx]
        exact hasDerivAt_const _ _
  have hI : Icc (0 : ℝ) 1 ⊆ Ioo (-η) (1 + η) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := constant_of_has_deriv_right_zero
    (fun t ht => (hderiv t (hI ht)).continuousAt.continuousWithinAt)
    (fun t ht => (hderiv t (hI ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  simpa using this

/-- The integral of a translated bump, averaged, in two ways. -/
theorem integral_density_mul_integral (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) {r ρ σ : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    {φ : E → ℝ} (hh : ContDiff ℝ ∞ h) (hφ : ContDiff ℝ ∞ φ)
    (hhs : tsupport h ⊆ closedBall 0 ρ) (hφs : tsupport φ ⊆ closedBall 0 σ) (hρσ : ρ + σ < r) :
    (∫ x, density U F φ x ∂μ) * (∫ y, h y ∂μ) =
      (∫ x, density U F h x ∂μ) * (∫ y, φ y ∂μ) := by
  have avg : ∀ (f g : E → ℝ) (α β : ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      tsupport f ⊆ closedBall 0 α → tsupport g ⊆ closedBall 0 β → α + β < r →
      (∫ x, density U F g x ∂μ) * (∫ y, f y ∂μ) =
        ∫ x, U.indicator (fun x => (fderiv ℝ F x).det) x * (∫ y, f y * g (F x - y) ∂μ) ∂μ := by
    intro f g α β hf hg hfs hgs hlt
    set G : E × E → ℝ := (U ×ˢ (univ : Set E)).indicator
      fun p => (fderiv ℝ F p.1).det * (f p.2 * g (F p.1 - p.2))
    have hG0 : ∀ p ∈ U ×ˢ (univ : Set E), p ∉ K ×ˢ closedBall (0 : E) α →
        (fderiv ℝ F p.1).det * (f p.2 * g (F p.1 - p.2)) = 0 := by
      rintro ⟨x, y⟩ ⟨hxU, -⟩ hp
      by_contra hne
      obtain ⟨-, hfy, hgy⟩ := by simpa only [mul_ne_zero_iff] using hne
      have h1 := mem_closedBall_zero_iff.1 (hfs (subset_tsupport _ hfy))
      have h2 := mem_closedBall_zero_iff.1 (hgs (subset_tsupport _ hgy))
      refine hp ⟨?_, mem_closedBall_zero_iff.2 h1⟩
      by_contra hxK
      linarith [hbig x hxU hxK, norm_le_norm_add_norm_sub' (F x) y]
    have hGc : Continuous G := by
      refine continuous_indicator_of_eq_zero (hU.prod isOpen_univ)
        (hK.isClosed.prod isClosed_closedBall) (prod_mono hKU (subset_univ _)) ?_ hG0
      have hfst : MapsTo Prod.fst (U ×ˢ (univ : Set E)) U := fun p hp => hp.1
      exact ((continuousOn_det hU (hF.of_le two_le_smooth)).comp continuousOn_fst hfst).mul
        ((hf.continuous.comp_continuousOn continuousOn_snd).mul (hg.continuous.comp_continuousOn
          ((hF.continuousOn.comp continuousOn_fst hfst).sub continuousOn_snd)))
    have hGs : HasCompactSupport G := HasCompactSupport.intro
      (hK.prod (isCompact_closedBall _ _)) fun p hp => by
        by_cases hp' : p ∈ U ×ˢ (univ : Set E)
        · rw [show G p = _ from indicator_of_mem hp' _]; exact hG0 p hp' hp
        · exact indicator_of_notMem hp' _
    have hint : Integrable (Function.uncurry fun x y => G (x, y)) (μ.prod μ) :=
      hGc.integrable_of_hasCompactSupport hGs
    have hswap := integral_integral_swap hint
    have hx : ∀ x y, G (x, y) =
        U.indicator (fun x => (fderiv ℝ F x).det) x * (f y * g (F x - y)) := fun x y => by
      by_cases hx : x ∈ U <;> simp [G, hx]
    have hy : ∀ y, ∫ x, G (x, y) ∂μ = (∫ x, density U F g x ∂μ) * f y := fun y => by
      by_cases hy : f y = 0
      · simp [hx, hy]
      have hyn := mem_closedBall_zero_iff.1 (hfs (subset_tsupport _ hy))
      rw [← integral_density_translate μ hU hK hKU hF hbig hg hgs (a := y) (by linarith),
        ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hxU : x ∈ U
      · simp [hx, density, hxU]; ring
      · simp [hx, density, hxU]
    simp only [hy, integral_const_mul] at hswap
    rw [← hswap]
    simp only [hx, integral_const_mul]
  rw [avg h φ ρ σ hh hφ hhs hφs hρσ, avg φ h σ ρ hφ hh hφs hhs (by linarith)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  congr 1
  rw [← integral_sub_left_eq_self (fun y => h y * φ (F x - y)) μ (F x)]
  simp [mul_comm]

/-- **Near a regular value the integral is the signed count of the preimages**: some bump
function supported in a small ball has integral equal to this count times its own integral. -/
theorem exists_bump_sum_sign (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) {r : ℝ} (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖)
    {y₀ : E} (hy₀ : y₀ ∈ ball (0 : E) (r / 8))
    (hreg : ∀ x ∈ K ∩ F ⁻¹' {y₀}, (fderiv ℝ F x).det ≠ 0) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ closedBall 0 (r / 4) ∧ 0 < ∫ y, φ y ∂μ ∧
      ∫ x, density U F φ x ∂μ =
        ((∑ᶠ x ∈ K ∩ F ⁻¹' {y₀}, (SignType.sign (fderiv ℝ F x).det : ℤ) : ℤ) : ℝ) *
          ∫ y, φ y ∂μ := by
  classical
  have hr : 0 < r := by linarith [norm_nonneg y₀, mem_ball_zero_iff.1 hy₀]
  have hd : ∀ x ∈ U, HasStrictFDerivAt F (fderiv ℝ F x) x := fun x hx =>
    (hF.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt (by simp)
  set S := K ∩ F ⁻¹' {y₀}
  have hFc : ContinuousOn F K := hF.continuousOn.mono hKU
  have hSc : IsCompact S := hK.of_isClosed_subset
    (hFc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) inter_subset_left
  have hdetc := continuousOn_det hU (hF.of_le two_le_smooth)
  have hchart : ∀ x ∈ S, ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧ InjOn F N ∧
      (∀ z ∈ N, |(fderiv ℝ F z).det| =
        (SignType.sign (fderiv ℝ F x).det : ℝ) * (fderiv ℝ F z).det) ∧
      ∀ O ⊆ N, IsOpen O → x ∈ O → F '' O ∈ 𝓝 (F x) := by
    intro x hx
    set e := (fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero (hreg x hx)
    have hs : HasStrictFDerivAt F (e : E →L[ℝ] E) x := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hd x (hKU hx.1)
    set s : ℝ := (SignType.sign (fderiv ℝ F x).det : ℝ)
    have hpos : 0 < s * (fderiv ℝ F x).det := by
      rcases (hreg x hx).lt_or_gt with h' | h'
      · simp [s, sign_neg h', h']
      · simp [s, sign_pos h', h']
    obtain ⟨O₁, hO₁, hO₁o, hxO₁⟩ := _root_.eventually_nhds_iff.1
      ((continuous_const_mul s |>.comp_continuousOn hdetc).continuousAt
        (hU.mem_nhds (hKU hx.1)) |>.eventually (lt_mem_nhds hpos))
    refine ⟨(hs.toOpenPartialHomeomorph F).source ∩ (O₁ ∩ U),
      (hs.toOpenPartialHomeomorph F).open_source.inter (hO₁o.inter hU),
      ⟨hs.mem_toOpenPartialHomeomorph_source, hxO₁, hKU hx.1⟩, fun z hz => hz.2.2, ?_,
      fun z hz => ?_, fun O _ hO hxO => ?_⟩
    · simpa using (hs.toOpenPartialHomeomorph F).injOn.mono inter_subset_left
    · have hz' : 0 < s * (fderiv ℝ F z).det := hO₁ z hz.2.1
      rw [← abs_of_pos hz', abs_mul]
      rcases (hreg x hx).lt_or_gt with h' | h'
      · simp [s, sign_neg h']
      · simp [s, sign_pos h']
    · rw [← hs.map_nhds_eq_of_equiv]
      exact image_mem_map (hO.mem_nhds hxO)
  choose! N hNo hxN hNU hinj hsign himg using hchart
  have hSf : S.Finite := by
    refine hSc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ⟨N x, hNo x hx, ?_⟩)
    exact Subset.antisymm (fun z hz => hinj x hx hz.1 (hxN x hx) (hz.2.2.trans hx.2.symm))
      (singleton_subset_iff.2 ⟨hxN x hx, hx⟩)
  obtain ⟨W, hW, hWd⟩ := hSf.t2_separation
  set O := fun x => N x ∩ W x
  have hOo : ∀ x ∈ S, IsOpen (O x) := fun x hx => (hNo x hx).inter (hW x).2
  have hxO : ∀ x ∈ S, x ∈ O x := fun x hx => ⟨hxN x hx, (hW x).1⟩
  have hrest : IsCompact (F '' (K \ ⋃ x ∈ S, O x)) :=
    (hK.diff (isOpen_biUnion hOo)).image_of_continuousOn (hFc.mono sdiff_subset)
  have hgood : ∀ᶠ y in 𝓝 y₀, y ∉ F '' (K \ ⋃ x ∈ S, O x) ∧ (∀ x ∈ S, y ∈ F '' O x) ∧
      y ∈ ball (0 : E) (r / 4) := by
    refine (hrest.isClosed.isOpen_compl.eventually_mem ?_).and
      (((eventually_all_finite hSf).2 fun x hx => ?_).and
        (isOpen_ball.eventually_mem (ball_subset_ball (by linarith) hy₀)))
    · rintro ⟨x, ⟨hxK, hxO'⟩, hxy⟩
      exact hxO' (mem_biUnion (show x ∈ S from ⟨hxK, hxy⟩) (hxO x ⟨hxK, hxy⟩))
    · have := himg x hx (O x) inter_subset_left (hOo x hx) (hxO x hx)
      rwa [show F x = y₀ from hx.2] at this
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  let φ : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  have hts : tsupport (φ : E → ℝ) ⊆ ball y₀ ε := by
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by simp [φ]; linarith)
  have hts' : tsupport (φ : E → ℝ) ⊆ ball 0 r := fun y hy =>
    ball_subset_ball (by linarith) (hball y (hts hy)).2.2
  have hzero : ∀ y ∉ ball y₀ ε, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hts h)
  rw [finsum_mem_eq_finite_toFinset_sum _ hSf]
  refine ⟨φ, φ.contDiff,
    fun y hy => ball_subset_closedBall (hball y (hts hy)).2.2, φ.integral_pos, ?_⟩
  obtain ⟨hc, hcs⟩ := continuous_density hU hK hKU (hF.of_le two_le_smooth) hbig φ.continuous hts'
  have hdens : density U F φ = (⋃ x ∈ hSf.toFinset, O x).indicator (density U F φ) := by
    funext z
    by_cases hz : z ∈ ⋃ x ∈ hSf.toFinset, O x
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz]
    by_cases hzK : z ∈ K
    · have hzU := hKU hzK
      have : φ (F z) = 0 := hzero _ fun hmem => (hball _ hmem).1
        ⟨z, ⟨hzK, by simpa using hz⟩, rfl⟩
      simp [density, hzU, this]
    · exact density_eq_zero hbig hts' hzK
  have hone : ∀ x ∈ S, ∫ z in O x, density U F φ z ∂μ =
      (SignType.sign (fderiv ℝ F x).det : ℝ) * ∫ y, φ y ∂μ := by
    intro x hx
    have hcv := integral_image_eq_integral_abs_det_fderiv_smul μ (hOo x hx).measurableSet
      (fun z hz => (hd z (hNU x hx hz.1)).hasFDerivAt.hasFDerivWithinAt)
      ((hinj x hx).mono inter_subset_left) φ
    have himage : ∫ y in F '' O x, φ y ∂μ = ∫ y, φ y ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        hzero y fun hmem => hy ((hball y hmem).2.1 x hx)
    rw [← himage, hcv, ← integral_const_mul]
    refine setIntegral_congr_fun (hOo x hx).measurableSet fun z hz => ?_
    simp only [density, indicator_of_mem (hNU x hx hz.1), smul_eq_mul, hsign x hx z hz.1]
    have hsq : (SignType.sign (fderiv ℝ F x).det : ℝ) *
        (SignType.sign (fderiv ℝ F x).det : ℝ) = 1 := by
      rcases (hreg x hx).lt_or_gt with h' | h'
      · simp [sign_neg h']
      · simp [sign_pos h']
    linear_combination -((fderiv ℝ F z).det * φ (F z)) * hsq
  conv_lhs => rw [hdens]
  rw [integral_indicator (Finset.measurableSet_biUnion _ fun x hx =>
      (hOo x (hSf.mem_toFinset.1 hx)).measurableSet),
    integral_biUnion_finset _ (fun x hx => (hOo x (hSf.mem_toFinset.1 hx)).measurableSet)
      (fun x hx y hy hxy => ((hWd (hSf.mem_toFinset.1 hx) (hSf.mem_toFinset.1 hy) hxy).mono
        inter_subset_right inter_subset_right))
      fun x _ => (hc.integrable_of_hasCompactSupport hcs).integrableOn,
    Finset.sum_congr rfl fun x hx => hone x (hSf.mem_toFinset.1 hx), ← Finset.sum_mul]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  cases SignType.sign (fderiv ℝ F x).det <;> simp

/-- Near some regular value the integral is an integer times that of a bump function. -/
theorem exists_bump_int (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) {r : ℝ} (hr : 0 < r) (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖) :
    ∃ (φ : E → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ closedBall 0 (r / 4) ∧
      0 < ∫ y, φ y ∂μ ∧ ∫ x, density U F φ x ∂μ = k * ∫ y, φ y ∂μ := by
  have hnull : μ (F '' {x ∈ U | (fderiv ℝ F x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (fun x hx =>
      ((hF.contDiffAt (hU.mem_nhds hx.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt)
      fun x hx => hx.2
  obtain ⟨y₀, hy₀, hyC⟩ :
      ∃ y ∈ ball (0 : E) (r / 8), y ∉ F '' {x ∈ U | (fderiv ℝ F x).det = 0} := by
    by_contra hall
    push Not at hall
    exact (measure_ball_pos μ (0 : E) (by linarith)).ne' (measure_mono_null hall hnull)
  obtain ⟨φ, hφ, hφs, hφpos, hφk⟩ := exists_bump_sum_sign μ hU hK hKU hF hbig hy₀
    fun x hx h0 => hyC ⟨x, ⟨hKU hx.1, h0⟩, hx.2⟩
  exact ⟨φ, _, hφ, hφs, hφpos, hφk⟩

/-- **The degree over the ball**: the integral of `det DF · h ∘ F` is an integer, the same for all
`h`, times the integral of `h`. -/
theorem exists_int_setIntegral_det_fderiv_mul_comp (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F U) {r : ℝ} (hr : 0 < r)
    (hbig : ∀ x ∈ U, x ∉ K → r ≤ ‖F x‖) :
    ∃ k : ℤ, ∀ h : E → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 r →
      ∫ x in U, (fderiv ℝ F x).det * h (F x) ∂μ = k * ∫ y, h y ∂μ := by
  obtain ⟨φ, k, hφ, hφs, hφpos, hφk⟩ := exists_bump_int μ hU hK hKU hF hr hbig
  refine ⟨k, fun h hh hhc hhs => ?_⟩
  obtain ⟨ρ, hρr, hρ⟩ : ∃ ρ < r, tsupport h ⊆ closedBall 0 ρ := by
    obtain ⟨ρ, hρ, hsub⟩ := exists_lt_subset_ball (isClosed_tsupport h) hhs
    exact ⟨ρ, hρ, hsub.trans ball_subset_closedBall⟩
  set σ := min (r / 4) ((r - ρ) / 2)
  have hσ : 0 < σ := lt_min (by linarith) (by linarith)
  let ψ : ContDiffBump (0 : E) := ⟨σ / 2, σ, by linarith, by linarith⟩
  have hψs : tsupport (ψ : E → ℝ) ⊆ closedBall 0 σ := by rw [ψ.tsupport_eq]
  have h1 := integral_density_mul_integral μ hU hK hKU hF hbig hh ψ.contDiff hρ hψs
    (by linarith [min_le_right (r / 4) ((r - ρ) / 2)])
  have h2 := integral_density_mul_integral μ hU hK hKU hF hbig hφ ψ.contDiff hφs hψs
    (by linarith [min_le_left (r / 4) ((r - ρ) / 2)])
  rw [hφk] at h2
  have hψk : ∫ x, density U F ψ x ∂μ = k * ∫ y, ψ y ∂μ :=
    mul_right_cancel₀ hφpos.ne' (h2.trans (by ring))
  rw [hψk] at h1
  rw [← integral_indicator hU.measurableSet]
  exact mul_right_cancel₀ (ψ.integral_pos (μ := μ)).ne' (h1.symm.trans (by ring))

end Degree
