/-
The coefficients of the equation of a triangle along families whose paths at the vertices move.
-/
import Canon.Lemmas.FloerAnalysis.TR.CoefficientContinuity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCoefficients

/-!
# Convergence of the coefficients with moving ends

Families over the triangle that converge with all derivatives on compact sets need not agree on
the ends.  There the coefficients at a point are those at a point of a compact set, and deep in
the end at the puncture those of the path there in the chart family along a curve across that
end, where the transformed term of order zero does not see the structure.  So when the path at
the puncture converges as well, the coefficients, the term of order zero times the scale, and
their derivatives in the fibre converge uniformly on the whole strip without the origin.

## Main results

* `FloerAnalysis.IsEndReduction.eventually_deep_close`: the convergence deep in the end.
* `FloerAnalysis.IsEndReduction.eventually_coefficients_close_of_tendsto`: the convergence.
* `FloerAnalysis.MultiAnalyticData.exists_coefficients_near_complexStructure`: coefficients with
  common ends that converge, for families tending to the complex structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
open ContinuousLinearMap (inr inl)
open Complex (equivRealProdCLM)

noncomputable section

namespace FloerAnalysis

open FamilySpace (familyDomain familyCoefficients)
open GLUB (chartA chartB fibreDeriv baseDeriv flatDeriv)

/-- Derivatives within a set are as close as the first iterated derivatives. -/
theorem norm_fderivWithin_sub_eq_dist {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {S : Set E} {x : E}
    (hS : UniqueDiffWithinAt ℝ S x) :
    ‖fderivWithin ℝ f S x - fderivWithin ℝ g S x‖ =
      dist (iteratedFDerivWithin ℝ 1 f S x) (iteratedFDerivWithin ℝ 1 g S x) := by
  rw [dist_eq_norm, ← (continuousMultilinearCurryFin1 ℝ E F).norm_map]
  refine congrArg norm (ContinuousLinearMap.ext fun v => ?_)
  simp only [map_sub, sub_apply, continuousMultilinearCurryFin1_apply]
  rw [iteratedFDerivWithin_one_apply hS, iteratedFDerivWithin_one_apply hS]
  rfl

/-- The derivative along a fibre of a function on a part of an open set over the strip. -/
theorem fderiv_slice_overStrip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V)
    {g : (ℝ × ℝ) × E → F} (hg : ContDiffOn ℝ ∞ g (TR.overStrip V)) {p : ℝ × ℝ} {w : E}
    (hq : (p, w) ∈ TR.overStrip V) :
    fderiv ℝ (fun v => g (p, v)) w =
      (fderivWithin ℝ g (TR.overStrip V) (p, w)).comp (inr ℝ (ℝ × ℝ) E) :=
  ((((hg.differentiableOn (by simp)) _ hq).hasFDerivWithinAt.comp w
    ((hasFDerivAt_prodMk_right (𝕜 := ℝ) p w).hasFDerivWithinAt (s := {v | (p, v) ∈ V}))
    fun _ hv => ⟨hv, hq.2⟩).hasFDerivAt ((hV.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hq.1)).fderiv

/-- Functions that converge with one derivative on a compact set over the strip are eventually
close there, with their derivatives along the fibre. -/
theorem eventually_slice_close {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι}
    {V : Set ((ℝ × ℝ) × E)} (hV : IsOpen V) {g : ι → (ℝ × ℝ) × E → F} {g₀ : (ℝ × ℝ) × E → F}
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (TR.overStrip V)) (hg₀ : ContDiffOn ℝ ∞ g₀ (TR.overStrip V))
    {K : Set ((ℝ × ℝ) × E)} (hKV : K ⊆ TR.overStrip V)
    (hconv : ∀ k : ℕ, TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (g i) (TR.overStrip V))
      (iteratedFDerivWithin ℝ k g₀ (TR.overStrip V)) l K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ K, IsCloseAt ε (fun v => g i (q.1, v)) (fun v => g₀ (q.1, v)) q.2 := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconv 0) ε hε,
    Metric.tendstoUniformlyOn_iff.1 (hconv 1) ε hε] with i h0 h1 q hq
  have hu := TR.uniqueDiffOn_overStrip hV q (hKV hq)
  constructor
  · refine le_trans (le_of_eq ?_) (h0 q hq).le
    rw [dist_comm, dist_eq_norm, iteratedFDerivWithin_zero_eq_comp,
      iteratedFDerivWithin_zero_eq_comp,
      Function.comp_apply, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map]
  · rw [fderiv_slice_overStrip hV (hg i) (hKV hq), fderiv_slice_overStrip hV hg₀ (hKV hq),
      ← ContinuousLinearMap.sub_comp]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inr_le_one ℝ _ _)).trans ?_)
    rw [norm_fderivWithin_sub_eq_dist hu, dist_comm]
    exact (h1 q hq).le

/-- Let two functions arise from a common one by taking away the same multiple of two others.  If
the product of `σ` with that number is of absolute value at most one, then `σ` times the two
functions differ, with one derivative, by no more than the two others. -/
theorem norm_smul_sub_smul_le_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {η κ σ : ℝ} {a f f' g g' : E → F} {w : E}
    (hg : DifferentiableAt ℝ g w) (hg' : DifferentiableAt ℝ g' w)
    (hga : g =ᶠ[𝓝 w] fun u => a u - κ • f u) (hga' : g' =ᶠ[𝓝 w] fun u => a u - κ • f' u)
    (hσ : |σ * κ| ≤ 1) (h : ‖f w - f' w‖ ≤ η) (h' : ‖fderiv ℝ (fun u => f u - f' u) w‖ ≤ η) :
    ‖σ • g w - σ • g' w‖ ≤ η ∧ ‖σ • fderiv ℝ g w - σ • fderiv ℝ g' w‖ ≤ η := by
  have hd : (fun u => g' u - g u) =ᶠ[𝓝 w] fun u => κ • (f u - f' u) := by
    filter_upwards [hga, hga'] with u hu hu'
    rw [hu, hu', sub_sub_sub_cancel_left, smul_sub]
  have hd' : fderiv ℝ g' w - fderiv ℝ g w = κ • fderiv ℝ (fun u => f u - f' u) w :=
    (hg'.hasFDerivAt.fun_sub hg.hasFDerivAt).fderiv.symm.trans
      (hd.fderiv_eq.trans (congrFun (fderiv_const_smul_field (𝕜 := ℝ) κ) w))
  rw [norm_sub_rev, ← smul_sub, hd.eq_of_nhds, norm_sub_rev, ← smul_sub, hd', smul_smul, smul_smul,
    norm_smul, norm_smul]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) hσ).trans h,
    (mul_le_of_le_one_left (norm_nonneg _) hσ).trans h'⟩

/-- The scaled derivative of the coordinate at the puncture has imaginary part at most one. -/
theorem abs_scale_mul_cornerDeriv_im_le (p : ℝ × ℝ) :
    |Punctured.scale {0} p * (cornerDeriv 0 (equivRealProdCLM.symm p)).im| ≤ 1 := by
  have hpos : 0 < Punctured.unscale {0} p :=
    zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity _ p))
  have h : ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≤ Punctured.unscale {0} p :=
    Real.le_sqrt_of_sq_le (by simp [puncturedDensity])
  rw [abs_mul, abs_of_pos (Punctured.scale_spec _ p).1, Punctured.scale, inv_mul_le_one₀ hpos]
  exact (Complex.abs_im_le_norm _).trans h

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Tα Tβ Tγ : Set X} {x y v : X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R T M : ℝ} {γ : ℝ → ℝ × ℝ} {Z : Set (ℝ × ℝ)} {ι : Type*} {l : Filter ι}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A chart family along a curve, the parameter of the curve as the time: its coefficients for a
path are those of the structure at the abscissa at the point of the curve. -/
theorem chart_coefficients_along_curve (hγ : ContDiff ℝ ∞ γ) {σ s : ℝ} {w : Fin d → ℂ}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (γ s, w))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    fibreDeriv (fun q => Φ (γ q.1.2, q.2)) ((σ, s), w) = fibreDeriv Φ (γ s, w) ∧
      chartA (fun q => Φ (γ q.1.2, q.2)) J ((σ, s), w) = chartA Φ (fun _ => J σ) (γ s, w) ∧
      chartB (fun q => Φ (γ q.1.2, q.2)) J ((σ, s), w) =
        (fibreDeriv Φ (γ s, w)).inverse (J σ (Φ (γ s, w))
          (baseDeriv Φ (γ s, w) (deriv γ s))) := by
  set π : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (γ q.1.2, q.2) with hπ
  set D : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (ℝ × ℝ) × (Fin d → ℂ) :=
    ((ContinuousLinearMap.toSpanSingleton ℝ (deriv γ s)).comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin d → ℂ))
  have hd : HasFDerivAt π D ((σ, s), w) :=
    (((hγ.differentiable (by simp) s).hasDerivAt.hasFDerivAt).comp ((σ, s), w)
      (hasFDerivAt_snd.comp ((σ, s), w) hasFDerivAt_fst)).prodMk hasFDerivAt_snd
  have hc : ∀ u, flatDeriv (fun q => Φ (γ q.1.2, q.2)) ((σ, s), w) u =
      flatDeriv Φ (γ s, w) (D u) := fun u => by
    have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) ((σ, s), w) (g := Φ) (f := π)
      hΦ hd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hd.fderiv] at h
    exact congrArg (fun L : (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L u) h
  have hfib : fibreDeriv (fun q => Φ (γ q.1.2, q.2)) ((σ, s), w) = fibreDeriv Φ (γ s, w) := by
    refine ContinuousLinearMap.ext fun u => (hc _).trans ?_
    simp [fibreDeriv, D]
  have hbase : ∀ u : ℝ × ℝ, baseDeriv (fun q => Φ (γ q.1.2, q.2)) ((σ, s), w) u =
      u.2 • baseDeriv Φ (γ s, w) (deriv γ s) := fun u => by
    refine (hc _).trans ?_
    show flatDeriv Φ (γ s, w) (D (u, 0)) = _
    rw [show D (u, 0) = u.2 • (deriv γ s, (0 : Fin d → ℂ)) by simp [D], map_smul]
    rfl
  refine ⟨hfib, ?_, ?_⟩
  · simp only [chartA, hfib]
    rfl
  · simp only [chartB, hfib, hbase, zero_smul, zero_add, one_smul]
    rfl

/-- **Convergence deep in the end at the puncture.**  When the paths there converge, their
coefficients along the curve across the end are uniformly close, with the derivatives along the
fibre, and so is the structure applied to the transformed term of order zero. -/
theorem IsEndReduction.eventually_deep_close (hE : IsEndReduction Φ ρ R T M γ Z)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    {Jbc : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {Jbc₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hJbc : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (Jbc i))
    (hJbc₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc₀) (ht : Tendsto Jbc l (𝓝 Jbc₀))
    {r : ℝ} (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      IsCloseAt ε (fun w => chartA Φ (fun _ => Jbc i σ) (γ s, w))
        (fun w => chartA Φ (fun _ => Jbc₀ σ) (γ s, w)) w ∧
      ‖chartB (fun q => Φ (γ q.1.2, q.2)) (Jbc i) ((σ, s), w) -
        chartB (fun q => Φ (γ q.1.2, q.2)) Jbc₀ ((σ, s), w)‖ ≤ ε ∧
      ‖fderiv ℝ (fun w => chartB (fun q => Φ (γ q.1.2, q.2)) (Jbc i) ((σ, s), w) -
        chartB (fun q => Φ (γ q.1.2, q.2)) Jbc₀ ((σ, s), w)) w‖ ≤ ε := by
  set π : (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun q => (γ q.1.2, q.2)
  have hπ : ContDiff ℝ ∞ π :=
    (hE.contDiff_curve.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  set V' : Set ((ℝ × ℝ) × (Fin d → ℂ)) := π ⁻¹' V
  have hV' : IsOpen V' := h.isOpen_source.preimage hπ.continuous
  have hΦ' : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q => Φ (γ q.1.2, q.2)) V' :=
    h.contMDiffOn.comp (f := π) hπ.contMDiff.contMDiffOn fun q hq => hq
  have hmd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ q :=
    fun q hq => (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have hinv : ∀ q ∈ V', (fibreDeriv (fun q => Φ (γ q.1.2, q.2)) q).IsInvertible := fun q hq => by
    obtain ⟨⟨σ, s⟩, w⟩ := q
    rw [(chart_coefficients_along_curve hE.contDiff_curve (hmd _ hq) Jbc₀).1]
    exact h.isInvertible _ hq
  set K : Set ((ℝ × ℝ) × (Fin d → ℂ)) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ closedBall 0 r
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  have hKV : K ⊆ TR.overStrip V' := fun q hq =>
    ⟨h.subset_source ⟨(hE.curve_mem _ hq.1.2).1, closedBall_subset_ball hr hq.2⟩, hq.1.1⟩
  have hsm := fun J (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) =>
    GLUB.contDiffOn_chartA_and_chartB hV' hΦ' hinv hJ
  filter_upwards [eventually_slice_close hV' (fun i => (hsm _ (hJbc i)).1) (hsm _ hJbc₀).1 hKV
      (fun k => TR.tendstoUniformlyOn_iteratedFDerivWithin_chartA hV' hΦ' hinv hJbc hJbc₀ ht hK
        hKV k) hε,
    eventually_slice_close hV' (fun i => (hsm _ (hJbc i)).2) (hsm _ hJbc₀).2 hKV
      (fun k => TR.tendstoUniformlyOn_iteratedFDerivWithin_chartB hV' hΦ' hinv hJbc hJbc₀ ht hK
        hKV k) hε] with i hA hB σ hσ s hs w hw
  have hq : ((σ, s), w) ∈ K := ⟨⟨hσ, hs⟩, hw⟩
  have he : ∀ J, (fun u => chartA (fun q => Φ (γ q.1.2, q.2)) J ((σ, s), u)) =ᶠ[𝓝 w]
      fun u => chartA Φ (fun _ => J σ) (γ s, u) := fun J => by
    filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.eventually_mem
      (hV'.mem_nhds (hKV hq).1) : ∀ᶠ u in 𝓝 w, ((σ, s), u) ∈ V')] with u hu
    exact (chart_coefficients_along_curve hE.contDiff_curve (hmd _ hu) J).2.1
  refine ⟨(hA _ hq).congr (he (Jbc i)).symm (he Jbc₀).symm, (hB _ hq).1, ?_⟩
  have hd := fun J hJ => (((hsm J hJ).2.differentiableOn (by simp)) _ (hKV hq)).comp w
    ((differentiableAt_const (σ, s)).prodMk differentiableAt_id).differentiableWithinAt
    (s := {u | ((σ, s), u) ∈ V'}) fun u hu => ⟨hu, hσ⟩
  have hnb : {u | ((σ, s), u) ∈ V'} ∈ 𝓝 w :=
    (hV'.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hKV hq).1
  exact le_of_eq_of_le (congrArg norm
    (((hd _ (hJbc i)).differentiableAt hnb).hasFDerivAt.sub
      ((hd _ hJbc₀).differentiableAt hnb).hasFDerivAt).fderiv) (hB _ hq).2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Deep in the end at the puncture the coefficients of a family are read along the curve from
its path there. -/
theorem IsEndReduction.coefficients_deep {P : Type*} (hE : IsEndReduction Φ ρ R T M γ Z)
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    {Jp : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hF : ∀ z ∈ puncturedTriangle, ∀ (q : X) (u : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      F z q (F z q u) = -u)
    (hFbc : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      F z = Jp (stripCoordinate (Complex.I * z)))
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hlt : (cornerCoord p).2 < -M) (c : P) {u : Fin d → ℂ}
    (hu : u ∈ ball (0 : Fin d → ℂ) ρ) :
    triangleLead Φ (fun _ : P => F) p (c, u) =
        chartA Φ (fun _ => Jp (stripCoordinate (Complex.I * trianglePoint p)))
          (γ (cornerCoord p).1, u) ∧
      triangleZero Φ (fun _ : P => F) p (c, u) =
        (cornerDeriv 0 (equivRealProdCLM.symm p)).re •
          (fibreDeriv Φ (γ (cornerCoord p).1, u)).inverse
            (baseDeriv Φ (γ (cornerCoord p).1, u) (deriv γ (cornerCoord p).1)) -
          (cornerDeriv 0 (equivRealProdCLM.symm p)).im • chartB (fun q => Φ (γ q.1.2, q.2)) Jp
            ((stripCoordinate (Complex.I * trianglePoint p), (cornerCoord p).1), u) := by
  obtain ⟨hend, -, -⟩ := hE.deep p hp hlt
  obtain ⟨hγm, -⟩ := hE.curve_mem _ (cornerCoord_fst_mem hp)
  set σ := stripCoordinate (Complex.I * trianglePoint p)
  set s := (cornerCoord p).1
  set κ := cornerDeriv 0 (equivRealProdCLM.symm p)
  have hne : κ ≠ 0 := div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e =>
    (equivRealProd_symm_mem hp).2 (by simp [cornerSize, ← e]))
  obtain ⟨hΦe, hGe⟩ := hE.slice p hp hlt u hu
  have hz := trianglePoint_mem hp
  have ha : triangleLead Φ (fun _ : P => F) p (c, u) = chartA Φ (fun _ => Jp σ) (γ s, u) := by
    simp only [triangleLead, hFbc _ hz hend]
    simp only [GLUB.chartA, hGe, hΦe]
    rfl
  refine ⟨ha, ?_⟩
  have hinv := h.isInvertible (p, u) (h.subset_source ⟨hp, hu⟩)
  have hsqu : ∀ e, triangleLead Φ (fun _ : P => F) p (c, u)
      (triangleLead Φ (fun _ : P => F) p (c, u) e) = -e := fun e => by
    show chartA Φ (fun _ => F (trianglePoint p)) (p, u)
      (chartA Φ (fun _ => F (trianglePoint p)) (p, u) e) = -e
    simp only [GLUB.chartA, ContinuousLinearMap.comp_apply, hinv.self_apply_inverse]
    rw [show GLUB.flatPath (fun _ => F (trianglePoint p)) p.1 (Φ (p, u))
        (GLUB.flatPath (fun _ => F (trianglePoint p)) p.1 (Φ (p, u))
          (GLUB.fibreDeriv Φ (p, u) e)) = -GLUB.fibreDeriv Φ (p, u) e from hF _ hz _ _,
      map_neg, hinv.inverse_apply_self]
  have hmd : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (γ s, u) :=
    (h.contMDiffOn.contMDiffAt (x := (γ s, u)) (h.isOpen_source.mem_nhds
      (h.subset_source ⟨hγm, hu⟩))).mdifferentiableAt (by simp)
  have hcz : Punctured.cornerFactor (triangleLead Φ (fun _ : P => F) p (c, u)) κ⁻¹
      (triangleZero Φ (fun _ : P => F) p (c, u)) =
      (fibreDeriv Φ (γ s, u)).inverse (baseDeriv Φ (γ s, u) (deriv γ s)) :=
    hE.corner p hp hlt u hu _ fun e => hF _ hz _ e
  have hb : triangleZero Φ (fun _ : P => F) p (c, u) =
      Punctured.cornerFactor (triangleLead Φ (fun _ : P => F) p (c, u)) κ
        ((fibreDeriv Φ (γ s, u)).inverse (baseDeriv Φ (γ s, u) (deriv γ s))) := by
    rw [← hcz, Punctured.cornerFactor_cornerFactor hsqu, mul_inv_cancel₀ hne]
    simp [Punctured.cornerFactor_apply]
  have hA : chartA Φ (fun _ => Jp σ) (γ s, u)
      ((fibreDeriv Φ (γ s, u)).inverse (baseDeriv Φ (γ s, u) (deriv γ s))) =
      chartB (fun q => Φ (γ q.1.2, q.2)) Jp ((σ, s), u) := by
    refine Eq.trans ?_ (chart_coefficients_along_curve hE.contDiff_curve hmd Jp).2.2.symm
    show (fibreDeriv Φ (γ s, u)).inverse (Jp σ (Φ (γ s, u)) (fibreDeriv Φ (γ s, u)
      ((fibreDeriv Φ (γ s, u)).inverse (baseDeriv Φ (γ s, u) (deriv γ s))))) = _
    rw [(h.isInvertible (γ s, u) (h.subset_source ⟨hγm, hu⟩)).self_apply_inverse]
  rw [hb, ha, Punctured.cornerFactor_apply, hA]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Elsewhere the coefficients of a family that is paths on the outer ends are those at the
clamped point. -/
theorem IsEndReduction.coefficients_clamp {P : Type*} (hE : IsEndReduction Φ ρ R T M γ Z)
    {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jp Jq : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hp' : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → F z = Jp (stripCoordinate z))
    (hq' : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → F z = Jq (stripCoordinate z))
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (hge : -M ≤ (cornerCoord p).2) (c : P) {u : Fin d → ℂ}
    (hu : u ∈ ball (0 : Fin d → ℂ) ρ) :
    triangleLead Φ (fun _ : P => F) p (c, u) =
        chartA Φ (fun _ => F (trianglePoint (GLUB.clampTime (M + 1) p)))
          (GLUB.clampTime (M + 1) p, u) ∧
      triangleZero Φ (fun _ : P => F) p (c, u) =
        chartB Φ (fun _ => F (trianglePoint (GLUB.clampTime (M + 1) p)))
          (GLUB.clampTime (M + 1) p, u) := by
  rw [← hE.family p hp hge F Jp Jq hp' hq']
  exact hE.clamp p hp hge u hu _

/-- In a chart family the term of order zero of a smooth family is differentiable in the fibre. -/
theorem IsTriangleChart.differentiableAt_triangleZero {P : Type*}
    (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) {F : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hF : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients F x₀) (familyDomain (Fin d → ℂ) x₀))
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (c : P) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) :
    DifferentiableAt ℝ (fun u => triangleZero Φ (fun _ : P => F) p (c, u)) w :=
  (((contDiffOn_chartA_chartB_family (π := fun u : Fin d → ℂ => (p, u))
    h.isOpen_source h.contMDiffOn h.isInvertible
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun u hu => h.subset_source ⟨hp, hu⟩)
    (S := ball (0 : Fin d → ℂ) ρ) (fun _ => F (trianglePoint p)) fun x₀ =>
      (hF x₀).comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        fun e he => ⟨trianglePoint_mem hp, he.2⟩).2).differentiableOn (by simp) w hw
    ).differentiableAt (isOpen_ball.mem_nhds hw)

variable {J : ι → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Jab Jbc Jac : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Jab₀ Jbc₀ Jac₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **Closeness of the coefficients along converging families with moving ends.**  When families
that are paths on the three ends converge, and their paths at the puncture converge too, the
coefficient of `∂ξ/∂t`, the scaled term of order zero and their derivatives in the fibre converge
uniformly on the strip without the origin times a smaller ball. -/
theorem IsEndReduction.eventually_coefficients_close_of_tendsto {P : Type*}
    (hE : IsEndReduction Φ ρ R T M γ Z) (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hJ : ∀ i x₀, ContDiffOn ℝ ∞ (familyCoefficients (J i) x₀) (familyDomain (Fin d → ℂ) x₀))
    (hJ₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J₀ x₀) (familyDomain (Fin d → ℂ) x₀))
    (hsq : ∀ i, ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J i z q (J i z q w) = -w)
    (hsq₀ : ∀ z ∈ puncturedTriangle, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      J₀ z q (J₀ z q w) = -w)
    (hab : ∀ i, ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J i z = Jab i (stripCoordinate z))
    (hab₀ : ∀ z ∈ puncturedTriangle, z ∈ incomingEnd T → J₀ z = Jab₀ (stripCoordinate z))
    (hbc : ∀ i, ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J i z = Jbc i (stripCoordinate (Complex.I * z)))
    (hbc₀ : ∀ z ∈ puncturedTriangle, Complex.I * z ∈ incomingEnd T →
      J₀ z = Jbc₀ (stripCoordinate (Complex.I * z)))
    (hac : ∀ i, ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J i z = Jac i (stripCoordinate z))
    (hac₀ : ∀ z ∈ puncturedTriangle, z ∈ outgoingEnd T → J₀ z = Jac₀ (stripCoordinate z))
    (hJbc : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (Jbc i))
    (hJbc₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc₀)
    (ht : Tendsto J l (𝓝 J₀)) (htbc : Tendsto Jbc l (𝓝 Jbc₀))
    (c : P) {r : ℝ} (hr : r < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
        ‖triangleLead Φ (fun _ : P => J i) q (c, w) -
          triangleLead Φ (fun _ : P => J₀) q (c, w)‖ ≤ ε ∧
        ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : P => J i) q (c, w) -
          Punctured.scaledZero {0} (triangleZero Φ fun _ : P => J₀) q (c, w)‖ ≤ ε ∧
        ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : P => J i) q (c, w)) w -
          fderiv ℝ (fun w => triangleLead Φ (fun _ : P => J₀) q (c, w)) w‖ ≤ ε ∧
        ‖Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => J i) q (c, w)) w -
          Punctured.scale {0} q •
            fderiv ℝ (fun w => triangleZero Φ (fun _ : P => J₀) q (c, w)) w‖ ≤ ε := by
  filter_upwards [eventually_chart_close h.isOpen_source h.contMDiffOn h.isInvertible hJ hJ₀ ht
      (hE.isCompact.prod (isCompact_closedBall (0 : Fin d → ℂ) r)) (fun q hq =>
        h.subset_source ⟨hE.subset hq.1, closedBall_subset_ball hr hq.2⟩)
      (fun q hq => hE.subset hq.1) hε,
    hE.eventually_deep_close h hJbc hJbc₀ htbc hr hε] with i hA hD p hp w hw
  rw [puncturedStrip_zero] at hp
  have hwρ : w ∈ ball (0 : Fin d → ℂ) ρ := closedBall_subset_ball hr hw
  have hnhds : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 w := isOpen_ball.mem_nhds hwρ
  rcases lt_or_ge (cornerCoord p).2 (-M) with hlt | hge
  · -- deep in the end at the puncture
    obtain ⟨h₁, h₂, h₃⟩ := hD _ (hE.deep p hp hlt).2.2 _ (cornerCoord_fst_mem hp) w hw
    have ki := fun u hu => hE.coefficients_deep h (hsq i) (hbc i) hp hlt c (u := u) hu
    have k₀ := fun u hu => hE.coefficients_deep h hsq₀ hbc₀ hp hlt c (u := u) hu
    have h₁ := h₁.congr (eventually_of_mem hnhds fun u hu => (ki u hu).1)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).1)
    obtain ⟨h₂, h₃⟩ := norm_smul_sub_smul_le_of_eventuallyEq
      (h.differentiableAt_triangleZero (hJ i) hp c hwρ)
      (h.differentiableAt_triangleZero hJ₀ hp c hwρ)
      (eventually_of_mem hnhds fun u hu => (ki u hu).2)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).2) (abs_scale_mul_cornerDeriv_im_le p) h₂ h₃
    exact ⟨h₁.1, h₂, h₁.2, h₃⟩
  · -- elsewhere
    obtain ⟨h₁, h₂⟩ := hA (GLUB.clampTime (M + 1) p, w) ⟨hE.clamp_mem p hp hge, hw⟩
    have ki := fun u hu => hE.coefficients_clamp (hab i) (hac i) hp hge c (u := u) hu
    have k₀ := fun u hu => hE.coefficients_clamp hab₀ hac₀ hp hge c (u := u) hu
    have h₁ := h₁.congr (eventually_of_mem hnhds fun u hu => (ki u hu).1)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).1)
    obtain ⟨hσ, hσ₁, -⟩ := Punctured.scale_spec ({0} : Finset ℝ) p
    obtain ⟨h₂, h₃⟩ := (h₂.congr (eventually_of_mem hnhds fun u hu => (ki u hu).2)
      (eventually_of_mem hnhds fun u hu => (k₀ u hu).2)).smul_le ((abs_of_pos hσ).le.trans hσ₁)
    exact ⟨h₁.1, h₂, h₁.2, h₃⟩

/-- **Coefficients near the complex structure.**  In a chart family along a triangle the families
of a multi-diagram that tend to the constant family at the complex structure, with their paths at
the puncture, have coefficients with common ends, and these converge uniformly to its own. -/
theorem MultiAnalyticData.exists_coefficients_near_complexStructure {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) {f : Filter ι}
    {Jv : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJv : ∀ n k,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Jv n k))
    (hlim : Tendsto (fun n => Jv n 1) f
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    {F : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (Jv n 0) (Jv n 1) (Jv n 2) T (F n))
    (hF : Tendsto F f (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    {x y v : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ R) :
    ∃ R₀, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
          fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
          fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) ∧
      (∀ n, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R₀
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)) ∧
      ∀ r < ρ, ∀ ε > 0, ∀ᶠ n in f, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
        ∀ w ∈ closedBall (0 : Fin D.d → ℂ) r,
          ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w) -
            triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) =>
              fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
              q (0, w)‖ ≤ ε ∧
          ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
            fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) =>
              fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
              q (0, w)) w‖ ≤ ε ∧
          ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n) q
              (0, w) -
            Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
              fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
              q (0, w)‖ ≤ ε ∧
          ‖Punctured.scale {0} q • fderiv ℝ
              (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, w)) w -
            Punctured.scale {0} q • fderiv ℝ
              (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) =>
                fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))
                q (0, w)) w‖ ≤ ε := by
  obtain ⟨M, γ, Z, hE⟩ := h.exists_isEndReduction T
  have hdab := (Δ.exists_isNearlySymmetric.choose_spec i j).1
  have hdbc := (Δ.exists_isNearlySymmetric.choose_spec j l).1
  have hP₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (complexStructurePath (SymmetricProductSpace D.Surface D.d)) :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdab.2.2.2.1 Δ.metric
  set J₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)
  have hsm : ∀ n x₀, ContDiffOn ℝ ∞ (familyCoefficients (F n) x₀)
      (familyDomain (Fin D.d → ℂ) x₀) := fun n =>
    ((isTriangleFamily_iff hdab hdbc).1 (hfam n)).1.1
  have hsm₀ : ∀ x₀, ContDiffOn ℝ ∞ (familyCoefficients J₀ x₀)
      (familyDomain (Fin D.d → ℂ) x₀) := fun x₀ =>
    (contDiffOn_coefficients hP₀.1.2 x₀).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_snd).contDiffOn
      fun _ hq => ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
  have hsq : ∀ n, ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F n z q (F n z q w) = -w := fun n z hz q w =>
    ((hfam n).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩ q w
  have hsq₀ : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), J₀ z q (J₀ z q w) = -w := fun _ _ q w =>
    hP₀.1.1 0 ⟨le_rfl, zero_le_one⟩ q w
  have hstr : ∀ (G : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal
        Δ.metric fun _ => G z) →
      ∀ Tk ∈ ({torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l)} :
          Set (Set (SymmetricProductSpace D.Surface D.d))),
        ∀ c ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))), ∀ z ∈ puncturedTriangle, ∀ q ∈ Tk,
          ∃ G', TorusChart.IsStraightening (fun _ => G z) q Tk (TorusChart.coordIm D.d) G' := by
    rintro G hG Tk (rfl | rfl | rfl) c - z hz q hq
    · exact TorusChart.exists_straightening_lower (Δ.pairData i j hij).toNearlySymmetricData
        (hG z hz) hq
    · exact TorusChart.exists_straightening_upper (Δ.pairData i j hij).toNearlySymmetricData
        (hG z hz) hq
    · exact TorusChart.exists_straightening_upper (Δ.pairData j l hjl).toNearlySymmetricData
        (hG z hz) hq
  refine ⟨M + 1, hE.isPuncturedCoeff h isOpen_univ
      (fun x₀ => (hsm₀ x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)
      (fun _ _ => hsq₀) (Jab := complexStructurePath _) (Jbc := complexStructurePath _)
      (Jac := complexStructurePath _)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (hstr J₀ fun _ _ => hP₀),
    fun n => hE.isPuncturedCoeff h isOpen_univ
      (fun x₀ => (hsm n x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2)
      (fun _ _ => hsq n) (fun _ _ => (hfam n).2.2.1) (fun _ _ => (hfam n).2.2.2.1)
      (fun _ _ => (hfam n).2.2.2.2) (hstr (F n) fun z hz => ((hfam n).2.1 z hz).1.2),
    fun r hr ε hε => ?_⟩
  exact (hE.eventually_coefficients_close_of_tendsto h hsm hsm₀ hsq hsq₀
    (Jab₀ := complexStructurePath _) (Jac₀ := complexStructurePath _)
    (fun n => (hfam n).2.2.1) (fun _ _ _ => rfl) (fun n => (hfam n).2.2.2.1) (fun _ _ _ => rfl)
    (fun n => (hfam n).2.2.2.2) (fun _ _ _ => rfl) (fun n => (hJv n 1).1) hP₀.1 hF hlim
    (0 : EuclideanSpace ℝ (Fin 0)) hr hε).mono fun n hn q hq w hw =>
      ⟨(hn q hq w hw).1, (hn q hq w hw).2.2.1, (hn q hq w hw).2.1, (hn q hq w hw).2.2.2⟩

end FloerAnalysis

end
