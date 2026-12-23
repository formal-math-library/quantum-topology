/-
Straightening the structures of nearby curves on a branch disc.
-/
import Canon.Lemmas.Analysis.Complex.BeltramiStructure
import Canon.Lemmas.MeasurableRiemannMapping.ContinuousFamily
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Straightening near a power

In a chart of the surface read in the coordinate `ϑ`, the structures of a path at the real part of a
function near `c₀ + z ^ m` are near the standard one, if along the power they are standard, and so
are those of nearby paths.  So they have smooth coordinates of the plane near the identity that
make their curves holomorphic.

## Main results

* `CauchyTransform.IsSurfaceCurveOn.fderiv_chartAt_apply_I`: the equation in any chart.
* `BorderedFloer.Strips.exists_straightening`: the coordinates.
-/

open Set Filter Metric HeegaardFloer
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace CauchyTransform

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
  {U : ℂ → S} {W : ℂ → ℂ} {s : Set ℂ}

/-- In every chart containing the value a curve satisfies the equation of the coefficients. -/
theorem IsSurfaceCurveOn.fderiv_chartAt_apply_I (h : IsSurfaceCurveOn J U W s) {z : ℂ}
    (hz : z ∈ s) {a₀ : S} (ha : U z ∈ (chartAt ℂ a₀).source) :
    fderiv ℝ (chartAt ℂ a₀ ∘ U) z Complex.I =
      PathCoefficients.coefficients J a₀ ((W z).re, chartAt ℂ a₀ (U z))
        (fderiv ℝ (chartAt ℂ a₀ ∘ U) z 1) := by
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set φ := extChartAt 𝓘(ℝ, ℂ) a₀ with hφ
  have hφc : ⇑φ = ⇑(chartAt ℂ a₀) := by simp [hφ]
  have hzφ : U z ∈ φ.source := by rwa [hφ, extChartAt_source]
  have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, ℂ)) hzφ
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB
  have hd : ∀ e, fderiv ℝ (chartAt ℂ a₀ ∘ U) z e =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z e) := fun e => by
    rw [← hφc, ← mfderiv_eq_fderiv, mfderiv_comp z (mdifferentiableAt_extChartAt ha)
      (((h.smooth z hz).contMDiffAt (h.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))]
    rfl
  rw [hd, hd, h.equation z hz]
  show _ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm ((chartAt ℂ a₀) (U z))) (J (W z).re
    (φ.symm ((chartAt ℂ a₀) (U z))) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm ((chartAt ℂ a₀) (U z))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)))))
  have key : ∀ (b : S), b = U z → ∀ w : ℂ,
      w = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (U z) (J (W z).re (U z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ))) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ b (J (W z).re b w) := by
    rintro b rfl w rfl
    rfl
  rw [← hφc]
  exact key _ (φ.left_inv hzφ) _ (ContinuousLinearMap.ext_iff.1 hB _)

end CauchyTransform

namespace BorderedFloer.Strips

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}

/-- **Straightening.** Functions converging uniformly to the power and paths converging to the
path give structures with coordinates converging with their inverses to the identity. -/
theorem exists_straightening (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    {Jn : ℕ → ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
    (hJn : ∀ n, IsAlmostComplexPath 𝓘(ℝ, ℂ) (Jn n))
    (hlimJ : Tendsto (β := EndomorphismPath 𝓘(ℝ, ℂ) S) Jn atTop (𝓝 J)) {a₀ : S}
    {ϑ : OpenPartialHomeomorph ℂ ℂ} (hs : ContDiffOn ℝ ∞ ϑ ϑ.source)
    (hs' : ContDiffOn ℝ ∞ ϑ.symm ϑ.target) (ht : ϑ.target ⊆ (chartAt ℂ a₀).target) {c₀ : ℂ}
    {m : ℕ} {R : ℝ} (hR : 0 < R) (hRs : closedBall (0 : ℂ) R ⊆ ϑ.source)
    (heq : ∀ z ∈ ϑ.source, (c₀ + z ^ m).re ∈ Ioo (0 : ℝ) 1 ∧
      fderiv ℝ ϑ z Complex.I =
        PathCoefficients.coefficients J a₀ ((c₀ + z ^ m).re, ϑ z) (fderiv ℝ ϑ z 1))
    {G : ℕ → ℂ → ℂ} (hGs : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G n) (ball 0 R))
    (hGlim : ∀ δ > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, ‖G n z - (c₀ + z ^ m)‖ < δ) :
    ∃ r, 0 < r ∧ r < R ∧ ∃ e : ℕ → ℂ ≃ₜ ℂ,
      TendstoUniformlyOn (fun n => ⇑(e n).symm) id atTop (closedBall 0 R) ∧
      ∀ᶠ n in atTop, ContDiff ℝ ∞ (e n) ∧ (∀ z, Function.Bijective (fderiv ℝ (e n) z)) ∧
        ∀ (F : ℂ → ℂ) (a : ℂ), DifferentiableAt ℝ F a → F a ∈ ball (0 : ℂ) r →
          fderiv ℝ ϑ (F a) (fderiv ℝ F a Complex.I) =
            PathCoefficients.coefficients (Jn n) a₀ ((G n (F a)).re, ϑ (F a))
              (fderiv ℝ ϑ (F a) (fderiv ℝ F a 1)) →
          DifferentiableAt ℂ (e n ∘ F) a := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set A : ℝ × ℂ → ℂ →L[ℝ] ℂ := PathCoefficients.coefficients J a₀
  set An : ℕ → ℝ × ℂ → ℂ →L[ℝ] ℂ := fun n => PathCoefficients.coefficients (Jn n) a₀
  set T := Ioo (0 : ℝ) 1 ×ˢ (chartAt ℂ a₀).target
  have hTo : IsOpen T := isOpen_Ioo.prod (chartAt ℂ a₀).open_target
  have hAs : ∀ {P : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a},
      IsAlmostComplexPath 𝓘(ℝ, ℂ) P → ContDiffOn ℝ ∞ (PathCoefficients.coefficients P a₀) T :=
    fun hP => (PathCoefficients.contDiffOn_coefficients hP.2 a₀).mono fun p hp =>
      ⟨Ioo_subset_Icc_self hp.1, by simpa using hp.2⟩
  -- the derivatives of the coordinate
  have hd : ∀ z ∈ ϑ.source, (∀ v, fderiv ℝ ϑ.symm (ϑ z) (fderiv ℝ ϑ z v) = v) ∧
      ∀ v, fderiv ℝ ϑ z (fderiv ℝ ϑ.symm (ϑ z) v) = v := fun z hz => by
    have h1 : DifferentiableAt ℝ ϑ z :=
      (hs.differentiableOn (by simp)).differentiableAt (ϑ.open_source.mem_nhds hz)
    have h2 : DifferentiableAt ℝ ϑ.symm (ϑ z) :=
      (hs'.differentiableOn (by simp)).differentiableAt (ϑ.open_target.mem_nhds (ϑ.map_source hz))
    have e1 : (ϑ.symm ∘ ϑ) =ᶠ[𝓝 z] id :=
      eventually_of_mem (ϑ.open_source.mem_nhds hz) fun w hw => ϑ.left_inv hw
    have e2 : (ϑ ∘ ϑ.symm) =ᶠ[𝓝 (ϑ z)] id :=
      eventually_of_mem (ϑ.open_target.mem_nhds (ϑ.map_source hz)) fun w hw => ϑ.right_inv hw
    have f1 := e1.fderiv_eq (𝕜 := ℝ)
    have f2 := e2.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z h2 h1, fderiv_id] at f1
    rw [fderiv_comp (ϑ z) (by rw [ϑ.left_inv hz]; exact h1) h2, fderiv_id, ϑ.left_inv hz] at f2
    exact ⟨fun v => ContinuousLinearMap.ext_iff.1 f1 v, fun v => ContinuousLinearMap.ext_iff.1 f2 v⟩
  set M' : (ℝ × ℂ → ℂ →L[ℝ] ℂ) → ℂ × ℂ → ℂ →L[ℝ] ℂ := fun B p =>
    (fderiv ℝ ϑ.symm (ϑ p.2)).comp ((B (p.1.re, ϑ p.2)).comp (fderiv ℝ ϑ p.2)) with hM'
  set M := M' A
  set Mn : ℕ → ℂ × ℂ → ℂ →L[ℝ] ℂ := fun n => M' (An n)
  set Ω := {p : ℂ × ℂ | p.1.re ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ ϑ.source}
  have hΩo : IsOpen Ω := (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
    (ϑ.open_source.preimage continuous_snd)
  have hmem : ∀ p ∈ Ω, ((p.1.re, ϑ p.2) : ℝ × ℂ) ∈ T :=
    fun p hp => ⟨hp.1, ht (ϑ.map_source hp.2)⟩
  have hMs : ∀ B, ContDiffOn ℝ ∞ B T → ∀ p ∈ Ω, ContDiffAt ℝ ∞ (M' B) p := fun B hB p hp => by
    have hϑ : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ϑ q.2) p :=
      (hs.contDiffAt (ϑ.open_source.mem_nhds hp.2)).comp p contDiffAt_snd
    have hA' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => B (q.1.re, ϑ q.2)) p :=
      ContDiffAt.comp (g := B) (f := fun q : ℂ × ℂ => ((q.1.re, ϑ q.2) : ℝ × ℂ)) p
        (hB.contDiffAt (hTo.mem_nhds (hmem p hp)))
        ((Complex.reCLM.contDiff.contDiffAt.comp p contDiffAt_fst).prodMk hϑ)
    have hD : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ ϑ q.2) p :=
      ((hs.fderiv_of_isOpen ϑ.open_source (m := ∞) le_rfl).contDiffAt
        (ϑ.open_source.mem_nhds hp.2)).comp p contDiffAt_snd
    have hD' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => fderiv ℝ ϑ.symm (ϑ q.2)) p :=
      ((hs'.fderiv_of_isOpen ϑ.open_target (m := ∞) le_rfl).contDiffAt
        (ϑ.open_target.mem_nhds (ϑ.map_source hp.2))).comp p hϑ
    exact hD'.clm_comp (hA'.clm_comp hD)
  have hsqA : ∀ {P : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a},
      IsAlmostComplexPath 𝓘(ℝ, ℂ) P → ∀ q ∈ T, ∀ v,
        PathCoefficients.coefficients P a₀ q (PathCoefficients.coefficients P a₀ q v) = -v :=
      fun {P} hP q hq v => by
    have hq2 : q.2 ∈ (extChartAt 𝓘(ℝ, ℂ) a₀).target := by simpa using hq.2
    refine (ContinuousLinearMap.ext_iff.1 (PathCoefficients.coefficients_comp P P a₀ hq2)
      v).symm.trans ?_
    have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hq2
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a₀) ((extChartAt 𝓘(ℝ, ℂ) a₀).symm q.2)
      (P q.1 _ (P q.1 _ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) a₀).symm q.2 v))) = -v
    rw [hP.1 _ (Ioo_subset_Icc_self hq.1), map_neg]
    exact congrArg (-·) (ContinuousLinearMap.ext_iff.1 h1 v)
  have hsqM : ∀ {P : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a},
      IsAlmostComplexPath 𝓘(ℝ, ℂ) P → ∀ p ∈ Ω, ∀ v, M' (PathCoefficients.coefficients P a₀) p
        (M' (PathCoefficients.coefficients P a₀) p v) = -v := fun hP p hp v => by
    simp only [M', ContinuousLinearMap.comp_apply, (hd p.2 hp.2).2, hsqA hP _ (hmem p hp), map_neg,
      (hd p.2 hp.2).1]
  have hM0 : ∀ z ∈ ϑ.source, ∀ v, M (c₀ + z ^ m, z) v = Complex.I * v := fun z hz v => by
    have hΩ : (c₀ + z ^ m, z) ∈ Ω := ⟨(heq z hz).1, hz⟩
    have h1 : M (c₀ + z ^ m, z) 1 = Complex.I := by
      show fderiv ℝ ϑ.symm (ϑ z) (A ((c₀ + z ^ m).re, ϑ z) (fderiv ℝ ϑ z 1)) = _
      rw [← (heq z hz).2, (hd z hz).1]
    have h2 : M (c₀ + z ^ m, z) Complex.I = -1 := by
      have := hsqM hJ _ hΩ 1
      rwa [h1] at this
    conv_lhs => rw [← Complex.re_add_im v]
    rw [show ((v.re : ℂ) + v.im * Complex.I) = v.re • (1 : ℂ) + v.im • Complex.I by
      simp [Complex.real_smul], map_add, map_smul, map_smul, h1, h2]
    conv_rhs => rw [← Complex.re_add_im v]
    simp only [Complex.real_smul]
    linear_combination (-(v.im : ℂ)) * Complex.I_mul_I
  have hpos0 : ∀ T' : ℂ →L[ℝ] ℂ, ‖T' - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < 1 →
      ∀ v ≠ 0, 0 < (conj v * T' v).im := fun T' hT' v hv => by
    have hsplit : (conj v * T' v).im =
        Complex.normSq v + (conj v * (T' v - Complex.I * v)).im := by
      simp [Complex.normSq_apply, Complex.mul_im]
      ring
    have h2 : ‖T' v - Complex.I * v‖ < 1 * ‖v‖ :=
      lt_of_le_of_lt ((T' - Complex.I • ContinuousLinearMap.id ℝ ℂ).le_opNorm v)
        (mul_lt_mul_of_pos_right hT' (norm_pos_iff.2 hv))
    have h3 := (Complex.abs_im_le_norm (conj v * (T' v - Complex.I * v))).trans_eq
      ((norm_mul _ _).trans (by rw [Complex.norm_conj]))
    rw [hsplit, Complex.normSq_eq_norm_sq]
    have hv0 := norm_pos_iff.2 hv
    nlinarith [neg_abs_le (conj v * (T' v - Complex.I * v)).im]
  have hM0' : ∀ z ∈ ϑ.source, M (c₀ + z ^ m, z) = Complex.I • ContinuousLinearMap.id ℝ ℂ :=
    fun z hz => ContinuousLinearMap.ext fun v => by simp [hM0 z hz v]
  -- the coefficients of late functions are small
  set R₁ := 2 * R / 3
  have hR₁ : R₁ < R := by simp only [R₁]; linarith
  set K := closedBall (0 : ℂ) R₁
  have hKR : K ⊆ ball 0 R := closedBall_subset_ball hR₁
  have hKs : K ⊆ ϑ.source := (closedBall_subset_closedBall hR₁.le).trans hRs
  set μ₀ : ℕ → ℂ × ℂ → ℂ := fun n p => Complex.beltrami (Mn n p)
  have hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ K, (G n z, z) ∈ Ω ∧
      ‖Mn n (G n z, z) - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < η := by
    intro η hη
    have hz0 : ∀ z ∈ K, ∀ᶠ p : ℂ × ℂ in 𝓝 (z, (0 : ℂ)), (c₀ + p.1 ^ m + p.2, p.1) ∈ Ω ∧
        ‖M (c₀ + p.1 ^ m + p.2, p.1) - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < η / 2 :=
      fun z hz => by
      have hc : Continuous fun p : ℂ × ℂ => ((c₀ + p.1 ^ m + p.2, p.1) : ℂ × ℂ) := by fun_prop
      have hΩ : (c₀ + z ^ m + 0, z) ∈ Ω := by
        rw [add_zero]
        exact ⟨(heq z (hKs hz)).1, hKs hz⟩
      have hc' := hc.tendsto (z, (0 : ℂ))
      have hMc : ContinuousAt M (c₀ + z ^ m + 0, z) := (hMs A (hAs hJ) _ hΩ).continuousAt
      refine (hc'.eventually (hΩo.mem_nhds hΩ)).and (hc'.eventually
        (p := fun q => ‖M q - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < η / 2) ?_)
      refine Tendsto.eventually_lt_const ?_ ((hMc.sub continuousAt_const).norm.tendsto)
      show ‖M _ - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < η / 2
      rw [add_zero, hM0' z (hKs hz), sub_self, norm_zero]
      exact half_pos hη
    have hu := (isCompact_closedBall (0 : ℂ) R₁).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℂ)) (P := fun d z => (c₀ + z ^ m + d, z) ∈ Ω ∧
        ‖M (c₀ + z ^ m + d, z) - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < η / 2) fun z hz => by
          have hsw : Tendsto (fun p : ℂ × ℂ => (p.2, p.1)) (𝓝 ((0 : ℂ), z)) (𝓝 (z, (0 : ℂ))) :=
            continuous_swap.tendsto _
          exact hsw.eventually (hz0 z hz)
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.1 hu
    have hϑc : ContinuousOn ϑ K := ϑ.continuousOn.mono hKs
    obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      ((hs'.continuousOn_fderiv_of_isOpen ϑ.open_target (by simp)).comp hϑc
        fun z hz => ϑ.map_source (hKs hz))
    obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      ((hs.continuousOn_fderiv_of_isOpen ϑ.open_source (by simp)).mono hKs)
    have hL : IsCompact (Icc (0 : ℝ) 1 ×ˢ (ϑ '' K)) :=
      isCompact_Icc.prod ((isCompact_closedBall _ _).image_of_continuousOn hϑc)
    have hLs : Icc (0 : ℝ) 1 ×ˢ (ϑ '' K) ⊆ FloerAnalysis.PathSpace.chartDomain ℂ a₀ := by
      refine prod_mono Subset.rfl ?_
      rintro _ ⟨z, hz, rfl⟩
      simpa using ht (ϑ.map_source (hKs hz))
    have hK0 : 0 ∈ K := mem_closedBall_self (by simp only [R₁]; linarith)
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 hK0)
    have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ 0 hK0)
    set C := C₁ * C₂ + 1
    have hC : 0 < C := by positivity
    filter_upwards [hGlim δ hδ, FloerAnalysis.PathSpace.tendstoUniformlyOn_deriv_iff.1
      (FloerAnalysis.PathSpace.tendsto_nhds_iff.1 hlimJ a₀ 0 _ hL hLs) (η / 2 / C)
        (by positivity)] with n hn hJn' z hz
    obtain ⟨hΩ, hMlt⟩ := hδu (y := G n z - (c₀ + z ^ m)) (by simpa using hn z (hKR hz)) z hz
    rw [add_sub_cancel] at hΩ hMlt
    refine ⟨hΩ, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (M (G n z, z)) _) ?_⟩
    have hq : ((G n z).re, ϑ z) ∈ Icc (0 : ℝ) 1 ×ˢ (ϑ '' K) :=
      ⟨Ioo_subset_Icc_self hΩ.1, mem_image_of_mem _ hz⟩
    have hd' : ‖An n ((G n z).re, ϑ z) - A ((G n z).re, ϑ z)‖ < η / 2 / C := by
      have h1 := hJn' _ hq
      rw [dist_comm] at h1
      simp only [FloerAnalysis.PathSpace.coeffDeriv, iteratedFDerivWithin_zero_eq_comp,
        Function.comp_apply, LinearIsometryEquiv.dist_map, dist_eq_norm] at h1
      exact h1
    have hdiff : Mn n (G n z, z) - M (G n z, z) = (fderiv ℝ ϑ.symm (ϑ z)).comp
        ((An n ((G n z).re, ϑ z) - A ((G n z).re, ϑ z)).comp (fderiv ℝ ϑ z)) := by
      simp [Mn, M, M', ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    have hbound : ‖Mn n (G n z, z) - M (G n z, z)‖ < η / 2 := by
      rw [hdiff]
      refine lt_of_le_of_lt (((fderiv ℝ ϑ.symm (ϑ z)).opNorm_comp_le _).trans
        (mul_le_mul (hC₁ z hz) (((An n ((G n z).re, ϑ z) - A ((G n z).re, ϑ z)).opNorm_comp_le
          _).trans (mul_le_mul_of_nonneg_left (hC₂ z hz) (norm_nonneg _)))
          (norm_nonneg _) hC₁0)) ?_
      calc C₁ * (‖An n ((G n z).re, ϑ z) - A ((G n z).re, ϑ z)‖ * C₂)
          ≤ C₁ * (η / 2 / C * C₂) := by gcongr
        _ = (C₁ * C₂) / C * (η / 2) := by ring
        _ < 1 * (η / 2) := mul_lt_mul_of_pos_right
            ((div_lt_one hC).2 (lt_add_one _)) (half_pos hη)
        _ = η / 2 := one_mul _
    linarith
  have hsmall : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, (G n z, z) ∈ Ω ∧
      ‖Mn n (G n z, z) - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < 1 ∧
        ‖μ₀ n (G n z, z)‖ < ε := by
    intro ε hε
    have hI2 : ∀ v : ℂ, (Complex.I • ContinuousLinearMap.id ℝ ℂ)
        ((Complex.I • ContinuousLinearMap.id ℝ ℂ) v) = -v := fun v => by
      simp [← mul_assoc, Complex.I_mul_I]
    have hβ : ContinuousAt Complex.beltrami (Complex.I • ContinuousLinearMap.id ℝ ℂ) :=
      (Complex.contDiffAt_beltrami hI2 (hpos0 _ (by rw [sub_self, norm_zero]; exact one_pos))
        ).continuousAt
    have hβ0 : Complex.beltrami (Complex.I • ContinuousLinearMap.id ℝ ℂ) = 0 :=
      Complex.beltrami_of_forall_eq fun v => by simp
    obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1 hβ ε hε
    filter_upwards [hnear (min η 1) (lt_min hη one_pos)] with n hn z hz
    obtain ⟨hΩ, hlt⟩ := hn z hz
    refine ⟨hΩ, hlt.trans_le (min_le_right _ _), ?_⟩
    have := hηε (x := Mn n (G n z, z)) (by
      rw [dist_eq_norm]; exact hlt.trans_le (min_le_left _ _))
    rwa [hβ0, dist_zero_right] at this
  -- cut off
  set χ : ContDiffBump (0 : ℂ) :=
    ⟨R / 3, R₁, by positivity, by simp only [R₁]; linarith⟩
  set good := fun n => ContDiffOn ℝ ∞ (G n) (ball 0 R) ∧ ∀ z ∈ K, (G n z, z) ∈ Ω ∧
      ‖Mn n (G n z, z) - Complex.I • ContinuousLinearMap.id ℝ ℂ‖ < 1 ∧
      ‖μ₀ n (G n z, z)‖ < 1 / 2
  have hgood : ∀ᶠ n in atTop, good n := hGs.and (hsmall (1 / 2) (by norm_num))
  set μ : ℕ → ℂ → ℂ := fun n z => if good n then (χ z : ℂ) * μ₀ n (G n z, z) else 0
  have hχ0 : ∀ z : ℂ, R₁ ≤ ‖z‖ → χ z = 0 := fun z hz =>
    χ.zero_of_le_dist (by simpa using hz)
  have hμs : ∀ n, ContDiff ℝ ∞ (μ n) := fun n => by
    by_cases hn : good n
    · rw [show μ n = fun z => (χ z : ℂ) * μ₀ n (G n z, z) from funext fun z => if_pos hn]
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : ‖z‖ ≤ R₁
      · have hzK : z ∈ K := mem_closedBall_zero_iff.2 hz
        obtain ⟨hΩ, hlt, -⟩ := hn.2 z hzK
        have hG : ContDiffAt ℝ ∞ (G n) z :=
          hn.1.contDiffAt (isOpen_ball.mem_nhds (hKR hzK))
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z χ.contDiff.contDiffAt).mul
          (ContDiffAt.comp (g := Complex.beltrami) (f := fun w => Mn n (G n w, w)) z
            (Complex.contDiffAt_beltrami (hsqM (hJn n) _ hΩ) (hpos0 _ hlt))
            (ContDiffAt.comp (g := Mn n) (f := fun w => (G n w, w)) z
              (hMs _ (hAs (hJn n)) _ hΩ)
              (hG.prodMk contDiffAt_id)))
      · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) contDiffAt_const ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hz)]
          with w hw
        simp [hχ0 w hw.le]
    · rw [show μ n = fun _ => 0 from funext fun z => if_neg hn]
      exact contDiff_const
  have hμb : ∀ n z, ‖μ n z‖ ≤ 1 / 2 := fun n z => by
    simp only [μ]
    split_ifs with hn
    · rcases le_or_gt ‖z‖ R₁ with hz | hz
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg χ.nonneg]
        calc χ z * ‖μ₀ n (G n z, z)‖ ≤ 1 * (1 / 2) :=
              mul_le_mul χ.le_one (hn.2 z (mem_closedBall_zero_iff.2 hz)).2.2.le (norm_nonneg _)
                zero_le_one
          _ = 1 / 2 := one_mul _
      · simp [hχ0 z hz.le]
    · simp
  have hμout : ∀ n z, R₁ < ‖z‖ → μ n z = 0 := fun n z hz => by
    simp only [μ]
    split_ifs <;> simp [hχ0 z hz.le]
  choose e he hes hes' hbel using fun n =>
    MeasurableRiemann.exists_normalised_smooth (hμs n) (hμb n) (by norm_num) (hμout n)
  have hid : ∀ z : ℂ, StableMappingClass.Moduli.wirtinger (id : ℂ → ℂ) z = 1 ∧
      StableMappingClass.Moduli.wirtingerBar (id : ℂ → ℂ) z = 0 := fun z => by
    obtain ⟨h1, h2⟩ := StableMappingClass.Moduli.wirtinger_of_differentiableAt
      (f := (id : ℂ → ℂ)) (z := z) differentiableAt_id
    rw [deriv_id] at h1
    exact ⟨h1, h2⟩
  have hrefl : MeasurableRiemann.IsNormalised (1 / 2) (Homeomorph.refl ℂ) :=
    { contDiff := contDiff_id
      norm_wirtingerBar_le := fun z => by simp [(hid z).1, (hid z).2]
      wirtinger_ne_zero := fun z => by simp [(hid z).1]
      map_zero := rfl
      map_one := rfl }
  have hμlim : ∀ z, Tendsto (μ · z) atTop (𝓝 0) := fun z => by
    rcases le_or_gt ‖z‖ R₁ with hz | hz
    · refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hsmall ε hε, hgood] with n hn hg
      simp only [μ, if_pos hg, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg χ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) χ.le_one)
        (hn z (mem_closedBall_zero_iff.2 hz)).2.2
    · exact tendsto_const_nhds.congr fun n => (hμout n z hz).symm
  refine ⟨R / 3, by positivity, by linarith, e, ?_, ?_⟩
  · exact MeasurableRiemann.tendstoUniformlyOn_symm (k := 1 / 2) (by norm_num) (by norm_num)
      (fun n => (hμs n).continuous) continuous_const hμb (fun z => by simp)
      hμlim he hes hbel hrefl (fun z => by simp [(hid z).2]) R
  · filter_upwards [hgood] with n hn
    refine ⟨hes n, fun z => (LinearMap.equivOfDetNeZero (fderiv ℝ (e n) z : ℂ →ₗ[ℝ] ℂ)
      ((he n).det_pos (by norm_num) z).ne').bijective, fun F a hF hFa heqF => ?_⟩
    have hzK : F a ∈ K := closedBall_subset_closedBall (by simp only [R₁]; linarith)
      (ball_subset_closedBall hFa)
    obtain ⟨hΩ, hlt, -⟩ := hn.2 _ hzK
    refine Complex.differentiableAt_comp_curve (T := Mn n (G n (F a), F a)) (hsqM (hJn n) _ hΩ)
      (hpos0 _ hlt)
      hF ((hes n).differentiable (by simp) _) ?_ ?_
    · rw [hbel n]
      simp only [μ, if_pos hn]
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hFa), Complex.ofReal_one, one_mul]
    · show fderiv ℝ F a Complex.I = fderiv ℝ ϑ.symm (ϑ (F a))
        (An n ((G n (F a)).re, ϑ (F a)) (fderiv ℝ ϑ (F a) (fderiv ℝ F a 1)))
      rw [← heqF, (hd _ (hKs hzK)).1]

end BorderedFloer.Strips
