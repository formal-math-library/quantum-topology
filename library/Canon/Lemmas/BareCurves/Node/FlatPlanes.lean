/-
Lemmas only: complex tangent planes and holomorphic patches in flat coordinates.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.BareCurves.Patch
import Canon.Lemmas.FurtherProofs.SkeinCount.BorderedOrientation

/-!
# Surfaces in flat coordinates

In flat coordinates a surface is a map to `ℂ³`.  Its tangent planes are complex lines if this is a
holomorphic function of an oriented coordinate of the surface.

## Main results

* `BareCurves.IsFlatChart.hasComplexPlaneAt`: the tangent planes.
* `BareCurves.IsFlatChart.det_pos`: the orientation.
* `BareCurves.IsFlatChart.isPatch`: the holomorphic patches.
* `BareCurves.IsPatch.exists_restrict`: smaller patches.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

theorem im_conj_apply_mul (A : ℂ →L[ℝ] ℂ) (v w : ℂ) :
    (conj (A v) * A w).im = A.det * (conj v * w).im := by
  have h (v : ℂ) : A v = v.re * A 1 + v.im * A Complex.I := by
    have h1 : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    simp
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, h v,
    h w]
  simp [LinearMap.toMatrix_apply]
  ring

theorem im_conj_mul_I_mul (z : ℂ) : (conj z * (Complex.I * z)).im = Complex.normSq z := by
  simp [Complex.normSq_apply]

theorem im_conj_planeEquiv_mul (v v' : EuclideanSpace ℝ (Fin 2)) :
    (conj (planeEquiv v) * planeEquiv v').im = v 1 * v' 0 - v 0 * v' 1 := by
  simp [planeEquiv_apply]
  ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)}

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Complex tangent planes.**  In flat coordinates the derivative of the surface is a complex
multiple of an oriented coordinate. -/
theorem IsFlatChart.hasComplexPlaneAt (h : IsFlatChart J' i φ U) {t : ℝ} {f : S → X} {p : S}
    (hp : (t, f p) ∈ U) {A : ℂ →L[ℝ] ℂ} (hA : 0 < A.det) {c : Fin 3 → ℂ} (hc : c ≠ 0)
    (hd : ∀ v, (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f p)
      (curveDeriv (E := E) f p v)) = A (planeEquiv v) • c) : HasComplexPlaneAt (J' t) f p := by
  have hA' : Function.Bijective A := by
    have h1 : IsUnit A.toLinearMap := (LinearMap.isUnit_iff_isUnit_det _).2 hA.ne'.isUnit
    exact (Module.End.isUnit_iff _).1 h1
  have hφ := h.injective_mfderiv (t, f p) hp
  refine ⟨fun v w hvw => planeEquiv.injective (hA'.1 (smul_left_injective ℂ hc ?_)), fun v hv => ?_⟩
  · simp only
    rw [← hd, hvw, hd]
  obtain ⟨v', hv'⟩ := hA'.2 (Complex.I * A (planeEquiv v))
  refine ⟨planeEquiv.symm v', hφ ?_, ?_⟩
  · refine (h.mfderiv_structure (t, f p) hp _).trans ?_
    rw [hd]
    refine Eq.trans ?_ (hd _).symm
    rw [planeEquiv.apply_symm_apply, hv', smul_smul]
  · have h1 := im_conj_apply_mul A (planeEquiv v) v'
    rw [hv', im_conj_mul_I_mul] at h1
    have h2 : 0 < Complex.normSq (A (planeEquiv v)) := Complex.normSq_pos.2 fun h =>
      hv (planeEquiv.injective (hA'.1 (by rw [h, map_zero, map_zero])))
    rw [← im_conj_planeEquiv_mul, planeEquiv.apply_symm_apply]
    exact (mul_pos_iff_of_pos_left hA).1 (h1 ▸ h2)

/-- A coordinate of a surface with complex tangent planes, if it is a coordinate, is oriented. -/
theorem IsFlatChart.det_pos (h : IsFlatChart J' i φ U) {t : ℝ} {f : S → X} {p : S}
    (hp : (t, f p) ∈ U) (hf : HasComplexPlaneAt (J' t) f p) {A : ℂ →L[ℝ] ℂ} (hA : A ≠ 0) {j : Fin 3}
    (hd : ∀ v, (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f p)
      (curveDeriv (E := E) f p v)) j = A (planeEquiv v)) : 0 < A.det := by
  obtain ⟨z, hz⟩ : ∃ z, A z ≠ 0 := by
    by_contra! h0
    exact hA (ContinuousLinearMap.ext h0)
  obtain ⟨v, rfl⟩ := planeEquiv.surjective z
  obtain ⟨v', h1, h2⟩ := hf.2 v fun h0 => hz (by rw [h0, map_zero, map_zero])
  have h3 : A (planeEquiv v') = Complex.I * A (planeEquiv v) := by
    rw [← hd, ← hd, ← h1]
    exact congrFun (h.mfderiv_structure (t, f p) hp (curveDeriv (E := E) f p v)) j
  have h4 := im_conj_apply_mul A (planeEquiv v) (planeEquiv v')
  rw [h3, im_conj_mul_I_mul, im_conj_planeEquiv_mul] at h4
  exact (pos_iff_pos_of_mul_pos (h4 ▸ Complex.normSq_pos.2 hz)).2 h2

end Surface

/-- **Holomorphic patches.**  In flat coordinates the surface is a holomorphic curve. -/
theorem IsFlatChart.isPatch (h : IsFlatChart J' i φ U) {t : ℝ} {Z : Type} [TopologicalSpace Z]
    {f : Z → X} {B : Set Z} {a : ℂ} {δ : ℝ} {θ : ℂ → Z} (hδ : 0 < δ) (ha : 0 ≤ a.im)
    (hθ : IsOpenEmbedding fun ζ : halfBall a δ => θ ζ)
    (hB : ∀ ζ ∈ halfBall a δ, θ ζ ∈ B ↔ ζ.im = 0)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun ζ => f (θ ζ)) (halfBall a δ)) {H : ℂ → Fin 3 → ℂ}
    (hH : ∀ ζ ∈ halfBall a δ, (t, f (θ ζ)) ∈ U ∧ φ t (f (θ ζ)) = H ζ)
    (hH' : ∀ ζ ∈ halfBall a δ, 0 < ζ.im → ∃ c ≠ 0, HasDerivAt H c ζ) :
    IsPatch (J' t) f B a δ θ := by
  have h1 (ζ : ℂ) (hζ : ζ ∈ halfBall a δ) (h0 : 0 < ζ.im) : ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ ∀ v : ℂ,
      (show Fin 3 → ℂ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f (θ ζ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ => f (θ ζ)) ζ v)) = v • c := by
    obtain ⟨c, hc, hd⟩ := hH' ζ hζ h0
    have hn : halfBall a δ ∈ 𝓝 ζ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h0,
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hζ.2]
        with w hw hw' using ⟨le_of_lt hw, hw'⟩
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f (θ ζ)) :=
      ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds (hH ζ hζ).1)).comp (f (θ ζ))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have h3 := h2.hasMFDerivAt.comp ζ ((hf.contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := (hd.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.congr_of_eventuallyEq
      (eventually_of_mem hn fun w hw => (hH w hw).2)
    exact ⟨c, hc, fun v => DFunLike.congr_fun (hasMFDerivAt_unique h3 h4) v⟩
  refine ⟨hδ, ha, hθ, hB, hf, fun ζ hζ h0 v w hvw => ?_, fun ζ hζ h0 => ?_⟩
  · obtain ⟨c, hc, hd⟩ := h1 ζ hζ h0
    exact smul_left_injective ℂ hc ((hd v).symm.trans ((congrArg (fun e : E => (show Fin 3 → ℂ from
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f (θ ζ)) e)) hvw).trans (hd w)))
  · obtain ⟨c, hc, hd⟩ := h1 ζ hζ h0
    refine h.injective_mfderiv (t, f (θ ζ)) (hH ζ hζ).1 ?_
    refine (hd _).trans (Eq.trans ?_ (h.mfderiv_structure (t, f (θ ζ)) (hH ζ hζ).1 _).symm)
    rw [hd, one_smul]

/-- A smaller part of a patch is a patch, also for a surface that agrees there. -/
theorem IsPatch.exists_restrict {J : EndoField E X} {Z : Type} [TopologicalSpace Z] {f f' : Z → X}
    {B : Set Z} {δ : ℝ} {κ : ℂ → Z} (h : IsPatch J f B 0 δ κ) {V : Set Z} (hV : V ∈ 𝓝 (κ 0))
    (hf : EqOn f' f V) : ∃ δ', halfBall 0 δ' ⊆ halfBall 0 δ ∧
      halfBall 0 δ' =ᶠ[𝓝 0] halfBall 0 δ ∧ MapsTo κ (halfBall 0 δ') V ∧ IsPatch J f' B 0 δ' κ := by
  have h0 : (0 : ℂ) ∈ halfBall 0 δ := by simpa [halfBall] using h.pos
  have h1 : ∀ᶠ ζ in 𝓝[halfBall 0 δ] 0, κ ζ ∈ V := by
    rw [nhdsWithin_eq_map_subtype_coe h0, eventually_map]
    exact h.isOpenEmbedding.continuous.continuousAt.eventually_mem hV
  obtain ⟨δ₁, hδ₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
  have hsub : halfBall 0 (min δ₁ δ) ⊆ halfBall 0 δ := fun ζ hζ =>
    ⟨hζ.1, hζ.2.trans_le (min_le_right _ _)⟩
  have hm : MapsTo κ (halfBall 0 (min δ₁ δ)) V := fun ζ hζ => h2 ζ
    (mem_ball_iff_norm.2 (hζ.2.trans_le (min_le_left _ _))) (hsub hζ)
  have heq (ζ : ℂ) (hζ : ζ ∈ halfBall 0 (min δ₁ δ)) (h0 : 0 < ζ.im) :
      (fun ζ => f' (κ ζ)) =ᶠ[𝓝 ζ] fun ζ => f (κ ζ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h0,
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds hζ.2]
      with w hw hw' using hf (hm ⟨le_of_lt hw, hw'⟩)
  refine ⟨min δ₁ δ, hsub, eventuallyEq_set.2 ?_, hm, lt_min hδ₁ h.pos, h.im_nonneg,
    ?_, fun ζ hζ => h.mem_iff ζ (hsub hζ), (h.contMDiffOn.mono hsub).congr fun ζ hζ => hf (hm hζ),
    fun ζ hζ h0 => ?_, fun ζ hζ h0 => ?_⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ₁ h.pos)] with ζ hζ
    rw [mem_ball_iff_norm] at hζ
    exact ⟨fun h => hsub h, fun h => ⟨h.1, hζ⟩⟩
  · refine h.isOpenEmbedding.comp (.inclusion hsub ?_)
    have h3 : Subtype.val ⁻¹' halfBall 0 (min δ₁ δ) =
        (Subtype.val ⁻¹' ball 0 (min δ₁ δ) : Set (halfBall 0 δ)) := by
      ext ζ
      simp only [mem_preimage, mem_ball_iff_norm]
      exact ⟨fun h => h.2, fun h => ⟨ζ.2.1, h⟩⟩
    rw [h3]
    exact isOpen_ball.preimage continuous_subtype_val
  · rw [(heq ζ hζ h0).mfderiv_eq]
    exact h.injective ζ (hsub hζ) h0
  · rw [(heq ζ hζ h0).mfderiv_eq, hf (hm hζ)]
    exact h.mfderiv_eq ζ (hsub hζ) h0

end BareCurves
