/-
Smoothing a curve in a manifold with boundary under open conditions on its jets.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smoothing curves under open conditions on the jets

A continuously differentiable curve inside a manifold with boundary, smooth outside a compact
interval, can be changed near that interval into a smooth one whose jets still satisfy a given
open condition.  The change is made chart after chart: in a chart a smooth approximation of the
curve is blended in.

## Main definitions

* `FieldTheoryResults.Orbifold.Dual.jet`: the time, point and velocity of a curve.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_contDiff_close`: smooth approximation with derivatives.
* `FieldTheoryResults.Orbifold.Dual.exists_smooth_curve`: smoothing in a manifold.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuously differentiable curve in a finite-dimensional space is near smooth ones, with
its derivative, on a compact interval. -/
theorem exists_contDiff_close {g g' : ℝ → E} {c d ε : ℝ} (hcd : c ≤ d) (hε : 0 < ε)
    (hg : ∀ u ∈ Icc c d, HasDerivAt g (g' u) u) (hg' : ContinuousOn g' (Icc c d)) :
    ∃ p p' : ℝ → E, ContDiff ℝ ∞ p ∧ ∀ u ∈ Icc c d,
      HasDerivAt p (p' u) u ∧ ‖p u - g u‖ ≤ ε * (d - c) ∧ ‖p' u - g' u‖ ≤ ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set φ : ℝ → E := IccExtend hcd ((Icc c d).domRestrict g')
  have hφ : Continuous φ := (continuousOn_iff_continuous_domRestrict.1 hg').Icc_extend'
  have hφe : EqOn φ g' (Icc c d) := fun u hu => by
    show IccExtend hcd _ u = g' u
    rw [IccExtend_of_mem _ _ hu]
    rfl
  obtain ⟨h, hh, hd, -⟩ := hφ.exists_contDiff_approx (⊤ : ℕ∞) (continuous_const (y := ε))
    fun _ => hε
  set p : ℝ → E := fun x => g c + ∫ t in c..x, h t
  have hp : ∀ x, HasDerivAt p (h x) x := fun x =>
    (intervalIntegral.integral_hasDerivAt_right (hh.continuous.intervalIntegrable _ _)
      hh.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      hh.continuous.continuousAt).const_add (g c)
  refine ⟨p, h, contDiff_infty_iff_deriv.2 ⟨fun x => (hp x).differentiableAt,
    by rw [show deriv p = h from funext fun x => (hp x).deriv]; exact hh⟩,
    fun u hu => ⟨hp u, ?_, ?_⟩⟩
  · have hsub : ∀ x ∈ Icc c d, HasDerivWithinAt (fun x => p x - g x) (h x - g' x) (Icc c d) x :=
      fun x hx => ((hp x).sub (hg x hx)).hasDerivWithinAt
    have hb := (convex_Icc c d).norm_image_sub_le_of_norm_hasDerivWithin_le hsub
      (fun x hx => by rw [← hφe hx, ← dist_eq_norm]; exact (hd x).le) (left_mem_Icc.2 hcd) hu
    have h0 : p c - g c = 0 := by simp [p]
    rw [h0, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u - c)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hu.2]) hε.le)
  · rw [← hφe hu, ← dist_eq_norm]
    exact (hd u).le

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The time, point and velocity of a curve. -/
def jet (I : ModelWithCorners ℝ E H) (γ : ℝ → M) (u : ℝ) : ℝ × TangentBundle I M :=
  (u, tangentMap 𝓘(ℝ, ℝ) I γ ⟨u, (1 : ℝ)⟩)

omit [FiniteDimensional ℝ E] in
/-- Curves that agree near a time have one jet there. -/
theorem jet_congr {γ γ' : ℝ → M} {u : ℝ} (h : γ =ᶠ[𝓝 u] γ') : jet I γ u = jet I γ' u := by
  refine Prod.ext rfl ?_
  have hp := h.eq_of_nhds
  have hm := h.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := I)
  exact Bundle.TotalSpace.ext hp (heq_of_eq (DFunLike.congr_fun hm (1 : ℝ)))

omit [FiniteDimensional ℝ E] in
/-- The jet of a chart curve carried into the manifold. -/
theorem jet_comp {ψ : E → M} {g : ℝ → E} {g' : E} {u : ℝ}
    (hψ : MDifferentiableAt 𝓘(ℝ, E) I ψ (g u)) (hg : HasDerivAt g g' u) :
    jet I (ψ ∘ g) u = (u, tangentMap 𝓘(ℝ, E) I ψ ⟨g u, g'⟩) := by
  refine Prod.ext rfl ?_
  refine (tangentMap_comp_at ⟨u, (1 : ℝ)⟩ hψ hg.differentiableAt.mdifferentiableAt).trans ?_
  refine congrArg (tangentMap 𝓘(ℝ, E) I ψ) (congrArg (Bundle.TotalSpace.mk (g u)) ?_)
  show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) g u (1 : ℝ) = g'
  rw [hg.hasFDerivAt.hasMFDerivAt.mfderiv]
  exact one_smul ℝ g'

variable [IsManifold I ∞ M]

/-- **Blending a smooth curve in within one chart.** A curve that is `C¹` near `[l, r]` and runs
there among the interior points of one chart can be changed inside `(l, r)` into one that is
smooth near the middle part `[l', r']` and wherever it was, keeping an open condition on jets. -/
theorem exists_blend {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U) {l l' r' r : ℝ} (hl : l < l') (hlr : l' ≤ r') (hr : r' < r)
    (hJ : Icc l r ⊆ U) {x₀ : M}
    (hsrc : ∀ u ∈ Icc l r, γ u ∈ (extChartAt I x₀).source ∧ I.IsInteriorPoint (γ u))
    {Ω : Set (ℝ × TangentBundle I M)} (hΩ : IsOpen Ω) (hjet : ∀ u ∈ Icc l r, jet I γ u ∈ Ω) :
    ∃ γ' : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ' U ∧ (∀ u, u ∉ Ioo l r → γ' u = γ u) ∧
      (∀ u ∈ Icc l r, jet I γ' u ∈ Ω) ∧
      (∀ u ∈ U, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ u → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' u) ∧
      ∀ u ∈ Icc l' r', ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' u := by
  classical
  set e := extChartAt I x₀
  set O := interior e.target
  have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm O :=
    (contMDiffOn_extChartAt_symm x₀).mono interior_subset
  -- the curve in the chart
  have he : ∀ u ∈ Icc l r, e (γ u) ∈ O := fun u hu => by
    obtain ⟨hs, hi⟩ := hsrc u hu
    rw [extChartAt_source] at hs
    have h₁ := (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x₀) hs).1 hi
    exact h₁
  have hev : ∀ u ∈ Icc l r, ∀ᶠ w in 𝓝 u, w ∈ U ∧ γ w ∈ e.source := fun u hu =>
    (hU.eventually_mem (hJ hu)).and
      ((hγ.continuousOn.continuousAt (hU.mem_nhds (hJ hu))).eventually_mem
        ((isOpen_extChartAt_source x₀).mem_nhds (hsrc u hu).1))
  set g : ℝ → E := e ∘ γ
  have hgC : ∀ u ∈ Icc l r, ContDiffAt ℝ 1 g u := fun u hu =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp u (contMDiffAt_extChartAt' (n := 1)
      (by simpa [e] using (hsrc u hu).1)) (hγ.contMDiffAt (hU.mem_nhds (hJ hu))))
  have hgd : ∀ u ∈ Icc l r, HasDerivAt g (deriv g u) u := fun u hu =>
    ((hgC u hu).differentiableAt one_ne_zero).hasDerivAt
  have hg'c : ContinuousOn (deriv g) (Icc l r) := fun u hu => by
    exact (((hgC u hu).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  -- the open condition in the chart
  set Ψ : ℝ × E × E → ℝ × TangentBundle I M := fun z =>
    (z.1, tangentMap 𝓘(ℝ, E) I e.symm ⟨z.2.1, z.2.2⟩)
  have hΨ : ContinuousOn Ψ (univ ×ˢ O ×ˢ univ) := by
    refine continuous_fst.continuousOn.prodMk ?_
    have h := hsymm.continuousOn_tangentMapWithin (by simp) isOpen_interior.uniqueMDiffOn
    have hi : Continuous fun z : ℝ × E × E =>
        (⟨z.2.1, z.2.2⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp continuous_snd
    refine (h.comp hi.continuousOn fun z hz => hz.2.1).congr fun z hz => ?_
    exact (tangentMapWithin_eq_tangentMap (isOpen_interior.uniqueMDiffWithinAt hz.2.1)
      ((hsymm.contMDiffAt (isOpen_interior.mem_nhds hz.2.1)).mdifferentiableAt (by simp))).symm
  have hopen : IsOpen ((univ ×ˢ O ×ˢ univ) ∩ Ψ ⁻¹' Ω) :=
    hΨ.isOpen_inter_preimage (isOpen_univ.prod (isOpen_interior.prod isOpen_univ)) hΩ
  have hΨjet : ∀ (f : ℝ → E) (f' : E) (u : ℝ), f u ∈ O → HasDerivAt f f' u →
      jet I (e.symm ∘ f) u = Ψ (u, f u, f') := fun f f' u hf hf' =>
    jet_comp ((hsymm.contMDiffAt (isOpen_interior.mem_nhds hf)).mdifferentiableAt (by simp)) hf'
  have hsub : (fun u => (u, g u, deriv g u)) '' Icc l r ⊆
      (univ ×ˢ O ×ˢ univ) ∩ Ψ ⁻¹' Ω := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨⟨trivial, he u hu, trivial⟩, ?_⟩
    show Ψ (u, g u, deriv g u) ∈ Ω
    rw [← hΨjet g _ u (he u hu) (hgd u hu), jet_congr (γ := e.symm ∘ g) (γ' := γ)
      ((hev u hu).mono fun w hw => e.left_inv hw.2)]
    exact hjet u hu
  have hcpt : IsCompact ((fun u => (u, g u, deriv g u)) '' Icc l r) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk
      (ContinuousOn.prodMk (f := g) (fun u hu => (hgC u hu).continuousAt.continuousWithinAt) hg'c))
  obtain ⟨δ, hδ, hδsub⟩ := hcpt.exists_thickening_subset_open hopen hsub
  -- the cut-off
  obtain ⟨l₁, hl₁, hl₁'⟩ := exists_between hl
  obtain ⟨r₁, hr₁, hr₁'⟩ := exists_between hr
  obtain ⟨χ, hχs, hχsupp, hχ1⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ u, u ∉ Ioo l r → χ =ᶠ[𝓝 u] 0) ∧ ∀ u ∈ Icc l' r', χ =ᶠ[𝓝 u] 1 := by
    let f : ℝ → ℝ := fun u => Real.smoothTransition ((u - l₁) / (l' - l₁) * 2) *
      Real.smoothTransition ((r₁ - u) / (r₁ - r') * 2)
    refine ⟨f, ?_, fun u hu => ?_, fun u hu => ?_⟩
    · exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))
    · rcases not_and_or.1 hu with h | h
      · filter_upwards [gt_mem_nhds (show u < l₁ by linarith [not_lt.1 h])] with w hw
        show _ * _ = (0 : ℝ)
        rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) zero_le_two), zero_mul]
      · filter_upwards [lt_mem_nhds (show r₁ < u by linarith [not_lt.1 h])] with w hw
        show _ * _ = (0 : ℝ)
        rw [Real.smoothTransition.zero_of_nonpos (x := (r₁ - w) / (r₁ - r') * 2)
          (mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) zero_le_two), mul_zero]
    · filter_upwards [Ioo_mem_nhds (show (l₁ + l') / 2 < u by linarith [hu.1])
        (show u < (r₁ + r') / 2 by linarith [hu.2])] with w hw
      show _ * _ = (1 : ℝ)
      have h1 : 1 ≤ (w - l₁) / (l' - l₁) * 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        linarith [hw.1]
      have h2 : 1 ≤ (r₁ - w) / (r₁ - r') * 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        linarith [hw.2]
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ u ∈ Icc l r, |χ u| ≤ B ∧ |deriv χ u| ≤ B := by
    obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hχs.continuous.continuousOn (s := Icc l r))
    obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hχs.continuous_deriv (by simp)).continuousOn (s := Icc l r))
    refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun u hu => ⟨?_, ?_⟩⟩
    · exact (hB₁ u hu).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB₂ u hu).trans ((le_max_right B₁ _).trans (le_max_left _ _))
  -- the approximation
  set C := B * (r - l) + B + B * (r - l) + 1
  have hC : 0 < C := by
    have : 0 ≤ B * (r - l) := mul_nonneg hB0 (by linarith)
    positivity
  obtain ⟨p, p', hps, hp⟩ := exists_contDiff_close (by linarith : l ≤ r)
    (div_pos (half_pos hδ) hC) hgd hg'c
  set ε := δ / 2 / C
  set G : ℝ → E := fun u => g u + χ u • (p u - g u)
  set G' : ℝ → E := fun u =>
    deriv g u + (χ u • (p' u - deriv g u) + deriv χ u • (p u - g u))
  have hG : ∀ u ∈ Icc l r, HasDerivAt G (G' u) u ∧ (u, G u, G' u) ∈
      (univ ×ˢ O ×ˢ univ) ∩ Ψ ⁻¹' Ω := fun u hu => by
    obtain ⟨hpd, hp0, hp1⟩ := hp u hu
    refine ⟨(hgd u hu).fun_add (((hχs.differentiable (by simp) u).hasDerivAt).fun_smul
      (hpd.fun_sub (hgd u hu))), hδsub (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hu, ?_⟩)⟩
    have hε : 0 ≤ ε := by positivity
    have hεC : ε * C < δ := by
      rw [div_mul_cancel₀ _ hC.ne']
      linarith
    obtain ⟨hb1, hb2⟩ := hB u hu
    have e0 : ‖G u - g u‖ ≤ ε * C := by
      simp only [G, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul hb1 hp0 (norm_nonneg _) hB0).trans ?_
      nlinarith [mul_nonneg hε hB0, mul_nonneg (mul_nonneg hε hB0) (by linarith : 0 ≤ r - l)]
    have e1 : ‖G' u - deriv g u‖ ≤ ε * C := by
      simp only [G', add_sub_cancel_left]
      refine (norm_add_le _ _).trans ?_
      simp only [norm_smul, Real.norm_eq_abs]
      refine (add_le_add (mul_le_mul hb1 hp1 (norm_nonneg _) hB0)
        (mul_le_mul hb2 hp0 (norm_nonneg _) hB0)).trans ?_
      nlinarith [mul_nonneg hε hB0, mul_nonneg (mul_nonneg hε hB0) (by linarith : 0 ≤ r - l)]
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_eq_norm, dist_eq_norm]
    exact max_lt hδ (max_lt (lt_of_le_of_lt e0 hεC) (lt_of_le_of_lt e1 hεC))
  set γ' : ℝ → M := fun u => if u ∈ Ioo l r then e.symm (G u) else γ u
  have hin : ∀ u ∈ Ioo l r, γ' =ᶠ[𝓝 u] e.symm ∘ G := fun u hu =>
    eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun w hw => if_pos hw
  have hout : ∀ u, u ∉ Ioo l r → u ∈ U → γ' =ᶠ[𝓝 u] γ := fun u hu huU => by
    by_cases h : u ∈ Icc l r
    · filter_upwards [hχsupp u hu, hev u h] with w hw hw'
      by_cases hwI : w ∈ Ioo l r
      · show (if w ∈ Ioo l r then e.symm (G w) else γ w) = γ w
        rw [if_pos hwI]
        simp only [G, hw, Pi.zero_apply, zero_smul, add_zero]
        exact e.left_inv hw'.2
      · exact if_neg hwI
    · filter_upwards [(isClosed_Icc.isOpen_compl.mem_nhds h)] with w hw
      exact if_neg fun hwI => hw (Ioo_subset_Icc_self hwI)
  have hGin : ∀ u ∈ Ioo l r, ∀ {n : WithTop ℕ∞}, n ≤ ∞ → ContDiffAt ℝ n G u →
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ' u := fun u hu n hn hGu => by
    refine (ContMDiffAt.comp u ((hsymm.of_le hn).contMDiffAt (isOpen_interior.mem_nhds
      (hG u (Ioo_subset_Icc_self hu)).2.1.2.1)) hGu.contMDiffAt).congr_of_eventuallyEq (hin u hu)
  have hsmooth : ∀ u ∈ U, ∀ {n : WithTop ℕ∞}, n ≤ ∞ → ContMDiffAt 𝓘(ℝ, ℝ) I n γ u →
      ContMDiffAt 𝓘(ℝ, ℝ) I n γ' u := fun u huU n hn hγu => by
    by_cases hu : u ∈ Ioo l r
    · have : IsManifold I n M := IsManifold.of_le hn
      have hgu : ContDiffAt ℝ n g u := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp u
        (contMDiffAt_extChartAt' (n := n)
          (by simpa [e] using (hsrc u (Ioo_subset_Icc_self hu)).1)) hγu)
      exact hGin u hu hn (hgu.add ((hχs.of_le hn).contDiffAt.smul
        ((hps.of_le hn).contDiffAt.sub hgu)))
    · exact hγu.congr_of_eventuallyEq (hout u hu huU)
  refine ⟨γ', fun u hu => (hsmooth u hu (by simp) (hγ.contMDiffAt (hU.mem_nhds hu))).contMDiffWithinAt,
    fun u hu => if_neg hu, fun u hu => ?_, fun u hu => hsmooth u hu le_rfl, fun u hu => ?_⟩
  · by_cases h : u ∈ Ioo l r
    · rw [jet_congr (hin u h), hΨjet G _ u (hG u hu).2.1.2.1 (hG u hu).1]
      exact (hG u hu).2.2
    · rw [jet_congr (hout u h (hJ hu))]
      exact hjet u hu
  · have hu' : u ∈ Ioo l r := ⟨hl.trans_le hu.1, hu.2.trans_lt hr⟩
    refine hGin u hu' le_rfl (hps.contDiffAt.congr_of_eventuallyEq ?_)
    filter_upwards [hχ1 u hu] with w hw
    simp [G, hw]

/-- **Smoothing under open conditions.** A `C¹` curve through interior points, smooth outside
`[a', b']`, can be changed inside `(a, b)` into a smooth one, keeping an open condition on its
jets over `[a, b]`. -/
theorem exists_smooth_curve {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U) {a a' b' b : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b)
    (hsub : Icc a b ⊆ U) (hint : ∀ u ∈ Icc a b, I.IsInteriorPoint (γ u))
    {Ω : Set (ℝ × TangentBundle I M)} (hΩ : IsOpen Ω) (hjet : ∀ u ∈ Icc a b, jet I γ u ∈ Ω)
    (hends : ∀ u ∈ U \ Icc a' b', ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ u) :
    ∃ γ' : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ' U ∧ (∀ u, u ∉ Ioo a b → γ' u = γ u) ∧
      ∀ u ∈ Icc a b, jet I γ' u ∈ Ω := by
  classical
  have hproj : Continuous fun z : ℝ × TangentBundle I M => z.2.proj :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).comp continuous_snd
  -- steps inside single charts
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > (0 : ℝ), ∀ u ∈ Icc a b, ∃ x : M,
      MapsTo γ (ball u δ ∩ Icc a b) (extChartAt I x).source := by
    obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
      (c := fun x : M => (U ∩ γ ⁻¹' (extChartAt I x).source))
      (fun x => hγ.continuousOn.isOpen_inter_preimage hU (isOpen_extChartAt_source x))
      fun u hu => mem_iUnion.2 ⟨γ u, hsub hu, mem_extChartAt_source _⟩
    exact ⟨δ, hδ, fun u hu => (h u hu).imp fun x hx w hw => (hx hw.1).2⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (δ / 4))
  set η := min (δ / 4) (min (a' - a) (b - b'))
  have hη : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hη₁ : η ≤ δ / 4 := min_le_left _ _
  have hη₂ : η ≤ a' - a := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ b - b' := (min_le_right _ _).trans (min_le_right _ _)
  set t : ℕ → ℝ := fun k => min (a' + k * (δ / 4)) b'
  have ht : ∀ k, t k ∈ Icc a b := fun k => by
    have : (0 : ℝ) ≤ k * (δ / 4) := by positivity
    exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans hb.le⟩
  choose x hx using fun k => hδb (t k) (ht k)
  -- the strengthened condition
  set Ω' : Set (ℝ × TangentBundle I M) :=
    Ω ∩ {z | z.2.proj ∈ I.interior M} ∩
      ⋂ k : Fin (N + 1), ({z | z.1 ∉ Icc (t k - η) (t (k + 1) + η)} ∪
        {z | z.2.proj ∈ (extChartAt I (x k)).source})
  have hΩ' : IsOpen Ω' :=
    (hΩ.inter ((I.isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0)).preimage hproj)).inter
      (isOpen_iInter_of_finite fun k => (isClosed_Icc.isOpen_compl.preimage continuous_fst).union
        ((isOpen_extChartAt_source _).preimage hproj))
  have hstep : ∀ k, t k ≤ t (k + 1) ∧ t (k + 1) ≤ t k + δ / 4 := fun k => by
    simp only [t, Nat.cast_add, Nat.cast_one]
    constructor
    · exact min_le_min (by nlinarith) le_rfl
    · rw [← min_add_add_right]
      exact min_le_min (by linarith) (by linarith)
  have hjet' : ∀ u ∈ Icc a b, jet I γ u ∈ Ω' := fun u hu =>
    ⟨⟨hjet u hu, hint u hu⟩, mem_iInter.2 fun k => (em _).symm.imp id fun huk =>
      hx k ⟨by
        rw [mem_ball, Real.dist_eq, abs_lt]
        have := (hstep k).2
        have h1 : t k - η ≤ u := huk.1
        have h2 : u ≤ t (k + 1) + η := huk.2
        show -δ < u - t k ∧ u - t k < δ
        constructor <;> linarith, hu⟩⟩
  -- the induction
  have key : ∀ k ≤ N + 1, ∃ γ' : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ' U ∧
      (∀ u, u ∉ Ioo a b → γ' u = γ u) ∧ (∀ u ∈ Icc a b, jet I γ' u ∈ Ω') ∧
      ∀ u ∈ U, (u ∉ Icc a' b' ∨ u < t k ∨ (0 < k ∧ u ≤ t k)) → ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ' u := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨γ, hγ, fun _ _ => rfl, hjet', fun u hu h => hends u ⟨hu, ?_⟩⟩
      rcases h with h | h | h
      · exact h
      · exact fun hI => (h.trans_le (by simp [t, hab] : t 0 ≤ a')).not_ge hI.1
      · exact absurd h.1 (lt_irrefl 0)
    | succ k ih =>
      obtain ⟨γ₁, h₁, heq₁, hj₁, hs₁⟩ := ih (by omega)
      have htk := hstep k
      have hl : a ≤ t k - η := by
        have : a' ≤ t k := le_min (le_add_of_nonneg_right (by positivity)) hab
        linarith
      have hr : t (k + 1) + η ≤ b := by
        have : t (k + 1) ≤ b' := min_le_right _ _
        linarith
      have hsrc : ∀ u ∈ Icc (t k - η) (t (k + 1) + η),
          γ₁ u ∈ (extChartAt I (x k)).source ∧ I.IsInteriorPoint (γ₁ u) := fun u hu => by
        obtain ⟨⟨-, hi⟩, hk'⟩ := hj₁ u ⟨hl.trans hu.1, hu.2.trans hr⟩
        have h := mem_iInter.1 hk' ⟨k, by omega⟩
        exact ⟨h.resolve_left fun h' => h' hu, hi⟩
      obtain ⟨γ₂, h₂, heq₂, hj₂, hk₂, hnew⟩ := exists_blend hU h₁ (by linarith : t k - η < t k)
        htk.1 (by linarith : t (k + 1) < t (k + 1) + η)
        ((Icc_subset_Icc hl hr).trans hsub) hsrc hΩ'
        fun u hu => hj₁ u ⟨hl.trans hu.1, hu.2.trans hr⟩
      refine ⟨γ₂, h₂, fun u hu => (heq₂ u fun h => hu ⟨hl.trans_lt h.1, h.2.trans_le hr⟩).trans
        (heq₁ u hu), fun u hu => ?_, fun u hu h => ?_⟩
      · by_cases hui : u ∈ Icc (t k - η) (t (k + 1) + η)
        · exact hj₂ u hui
        · rw [jet_congr (γ' := γ₁) (eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hui)
            fun w hw => heq₂ w fun hwI => hw (Ioo_subset_Icc_self hwI))]
          exact hj₁ u hu
      · by_cases hui : u ∈ Icc (t k) (t (k + 1))
        · exact hnew u hui
        · refine hk₂ u hu (hs₁ u hu (h.imp_right fun h' => Or.inl ?_))
          by_contra hlt
          exact hui ⟨not_lt.1 hlt, h'.elim le_of_lt fun h'' => h''.2⟩
  obtain ⟨γ', -, heq, hj, hs⟩ := key (N + 1) le_rfl
  refine ⟨γ', fun u hu => (hs u hu ?_).contMDiffWithinAt, heq, fun u hu => (hj u hu).1.1⟩
  by_cases huI : u ∈ Icc a' b'
  · refine Or.inr (Or.inr ⟨Nat.succ_pos N, huI.2.trans (le_min ?_ le_rfl)⟩)
    rw [div_lt_iff₀ (by linarith)] at hN
    push_cast
    linarith
  · exact Or.inl huI

end FieldTheoryResults.Orbifold.Dual

end
