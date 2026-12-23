/-
A smooth circle in the sphere is the equator up to a diffeomorphism of the sphere.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.ChartImplant
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Torus.Covering
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc
import Canon.Other.Proofs.Manifold.SphereOrientation
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Smooth circles in the two-sphere

The smooth Schoenflies theorem on the sphere: a smoothly embedded circle is carried into the
equator by a diffeomorphism of the sphere.  The circle is the unit circle of a plane chart, the
chart misses a point, which a reflection makes the north pole, and in the stereographic plane the
disc theorem makes the chart the identity on the closed disc.

## Main results

* `Sutured.exists_diffeomorph_curve_equator`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module

noncomputable section

namespace Sutured

private local instance fact_finrank_three :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1

/-- The inverse of the stereographic projection from the north pole, in space. -/
def poleChartVec (z : ℂ) : E3 :=
  (‖z‖ ^ 2 + 1)⁻¹ • !₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1]

theorem contDiff_poleChartVec : ContDiff ℝ ∞ poleChartVec := by
  refine ContDiff.smul (((contDiff_norm_sq ℝ).add contDiff_const).inv fun z => by positivity) ?_
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul Complex.reCLM.contDiff
  · exact contDiff_const.mul Complex.imCLM.contDiff
  · exact (contDiff_norm_sq ℝ).sub contDiff_const

theorem norm_poleChartVec (z : ℂ) : ‖poleChartVec z‖ = 1 := by
  have h : 0 < ‖z‖ ^ 2 + 1 := by positivity
  rw [poleChartVec, norm_smul, norm_inv, Real.norm_of_nonneg h.le, EuclideanSpace.norm_eq]
  have e : ∑ i : Fin 3, ‖(!₂[2 * z.re, 2 * z.im, ‖z‖ ^ 2 - 1] : E3) i‖ ^ 2 =
      (‖z‖ ^ 2 + 1) ^ 2 := by
    have hz : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    simp [Fin.sum_univ_three]
    linear_combination (4 : ℝ) * hz
  rw [e, Real.sqrt_sq h.le, inv_mul_cancel₀ h.ne']

/-- The inverse of the stereographic projection from the north pole. -/
def poleChart (z : ℂ) : S2 := ⟨poleChartVec z, mem_sphere_zero_iff_norm.2 (norm_poleChartVec z)⟩

/-- The stereographic projection from the north pole. -/
def poleProj (u : E3) : ℂ := ⟨u 0 / (1 - u 2), u 1 / (1 - u 2)⟩

theorem poleChart_apply_two_ne_one (z : ℂ) : (poleChart z : E3) 2 ≠ 1 := fun h => by
  have hp : 0 < ‖z‖ ^ 2 + 1 := by positivity
  simp [poleChart, poleChartVec] at h
  field_simp at h
  linarith

theorem poleProj_poleChart (z : ℂ) : poleProj (poleChart z) = z := by
  have hp : 0 < ‖z‖ ^ 2 + 1 := by positivity
  have h2 : 1 - (poleChart z : E3) 2 = 2 / (‖z‖ ^ 2 + 1) := by
    simp [poleChart, poleChartVec]
    field_simp
    ring
  apply Complex.ext <;> simp only [poleProj, h2] <;> simp [poleChart, poleChartVec] <;> field_simp

theorem poleChart_poleProj {u : S2} (hu : (u : E3) 2 ≠ 1) : poleChart (poleProj u) = u := by
  have hn : (u : E3) 0 ^ 2 + (u : E3) 1 ^ 2 + (u : E3) 2 ^ 2 = 1 := by
    have h : ‖(u : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere u, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa using h
  have hd : 1 - (u : E3) 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have hz : ‖poleProj u‖ ^ 2 + 1 = 2 / (1 - (u : E3) 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [poleProj]
    field_simp
    linarith
  apply Subtype.ext
  show poleChartVec (poleProj u) = u
  have hz' : ‖poleProj u‖ ^ 2 = 2 / (1 - (u : E3) 2) - 1 := by linarith
  simp only [poleChartVec, hz']
  ext i
  fin_cases i <;> simp [poleProj] <;> field_simp <;> ring

/-- The stereographic projection is smooth off the pole. -/
theorem contMDiffAt_poleProj {u : S2} (hu : (u : E3) 2 ≠ 1) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun v : S2 => poleProj v) u := by
  have hp : ∀ i, ContDiff ℝ ∞ fun v : E3 => v i := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff
  have h : ContDiffAt ℝ ∞ poleProj (u : E3) := by
    have hd : ContDiffAt ℝ ∞ (fun v : E3 => 1 - v 2) (u : E3) :=
      (contDiff_const.sub (hp 2)).contDiffAt
    exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _
      (((hp 0).contDiffAt.div hd (sub_ne_zero.2 (Ne.symm hu))).prodMk
        ((hp 1).contDiffAt.div hd (sub_ne_zero.2 (Ne.symm hu))))
  exact h.contMDiffAt.comp u contMDiff_coe_sphere.contMDiffAt

theorem contMDiff_poleChart : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ poleChart :=
  contDiff_poleChartVec.contMDiff.codRestrict_sphere (n := 2) _

theorem range_poleChart : range poleChart = {u : S2 | (u : E3) 2 ≠ 1} :=
  ext fun u => ⟨fun ⟨z, hz⟩ => hz ▸ poleChart_apply_two_ne_one z,
    fun hu => ⟨_, poleChart_poleProj hu⟩⟩

/-- The diffeomorphism of the sphere of a linear isometry of space. -/
def sphereIso (A : E3 ≃ₗᵢ[ℝ] E3) : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 where
  toEquiv := (Manifold.sphereDiffeomorph (n := 2) A).toEquiv
  contMDiff_toFun := (Manifold.sphereDiffeomorph (n := 2) A).contMDiff.of_le le_top
  contMDiff_invFun := (Manifold.sphereDiffeomorph (n := 2) A).symm.contMDiff.of_le le_top

@[simp] theorem coe_sphereIso (A : E3 ≃ₗᵢ[ℝ] E3) (u : S2) : (sphereIso A u : E3) = A u := rfl

/-- **The smooth Schoenflies theorem on the sphere.**  A smoothly embedded circle in the sphere is
carried into the equator by a diffeomorphism of the sphere. -/
theorem exists_diffeomorph_curve_equator {γ : Circle → S2} (hγ : ContMDiff (𝓡 1) (𝓡 2) ∞ γ)
    (hinj : Injective γ) (himm : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 2) γ z)) :
    ∃ Θ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2, ∀ z, (Θ (γ z) : E3) 2 = 0 := by
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  -- a plane chart in which the circle is the unit circle
  obtain ⟨G, -, ⟨hGc, hGi, hGS⟩, -, -⟩ := Canon.exists_two_sphere_discs hγ.continuous hinj
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  set e : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t) with he
  have hes : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ e :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  let C : Canon.SimpleClosedCurve (𝓡 2) S2 :=
    { toFun := γ ∘ e
      contMDiff_toFun := hγ.comp hes
      periodic := fun t => by
        simp [he, comp_apply, mul_add, Circle.exp_add, Circle.exp_two_pi]
      injective_mod := fun s t h => by
        obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hinj h).symm
        exact ⟨k, mul_left_cancel₀ hpi (by linarith)⟩
      immersion := fun t h => by
        have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) e t
            ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * Real.pi * t)).comp
              ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ)) :=
          (SmoothCover.mdifferentiableAt_circleExp _).hasMFDerivAt.comp t
            ((hasFDerivAt_id t).const_mul (2 * Real.pi)).hasMFDerivAt
        rw [mfderiv_comp t (hγ.mdifferentiableAt (by simp)) (hes.mdifferentiableAt (by simp))] at h
        have h1 := himm (e t) (h.trans (map_zero _).symm)
        rw [hd.mfderiv] at h1
        have h2 := (SmoothCover.mfderiv_circleExp_bijective _).1 (h1.trans (map_zero _).symm)
        have h3 : (2 * Real.pi) * (1 : ℝ) = 0 := h2
        exact hpi ((mul_one _).symm.trans h3) }
  have hCr : range γ = C.range := by
    refine Subset.antisymm ?_ (range_comp_subset_range e γ)
    rintro _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ / (2 * Real.pi), by show γ (Circle.exp _) = _; rw [mul_div_cancel₀ θ hpi]⟩
  obtain ⟨g, hg, hgs, hgi, -, hgC⟩ := C.exists_planeChart_of_isDiscMap
    (S := { carrier := S2, orientation := Canon.ManifoldOrientation.sphere 2 })
    ⟨hGc, hGi⟩ (hGS.trans hCr)
  -- a point outside the chart, moved to the pole
  obtain ⟨v, hv⟩ : ∃ v : S2, v ∉ range g := by
    by_contra! h
    let φ : ℂ ≃ₜ S2 := hg.isEmbedding.toHomeomorph.trans
      ((Homeomorph.setCongr (eq_univ_of_forall h)).trans (Homeomorph.Set.univ S2))
    exact noncompact_univ ℂ φ.symm.compactSpace.isCompact_univ
  set N : E3 := !₂[0, 0, 1] with hN
  have hNn : ‖(v : E3)‖ = ‖N‖ := by
    rw [norm_eq_of_mem_sphere v, EuclideanSpace.norm_eq]
    simp [hN, Fin.sum_univ_three]
  set As := sphereIso (Submodule.reflection (ℝ ∙ ((v : E3) - N))ᗮ) with hAs
  have hAv : (As v : E3) = N := Submodule.reflection_sub hNn
  have hne : ∀ z, (As (g z) : E3) 2 ≠ 1 := fun z h => by
    have hn : ‖(As (g z) : E3)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere (As (g z)), one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
    simp only [Real.norm_eq_abs, sq_abs, h, one_pow] at hn
    have h0 : (As (g z) : E3) 0 = 0 := by nlinarith
    have h1 : (As (g z) : E3) 1 = 0 := by nlinarith
    have heq : As (g z) = As v :=
      Subtype.ext (by rw [hAv]; ext i; fin_cases i <;> simp [hN, h, h0, h1])
    exact hv ⟨z, As.injective heq⟩
  -- the chart in the plane
  set f : ℂ → ℂ := fun z => poleProj (As (g z)) with hf
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 fun z =>
    (contMDiffAt_poleProj (hne z)).comp z (As.contMDiff.comp hgs).contMDiffAt
  have hfg : ∀ z, poleChart (f z) = As (g z) := fun z => poleChart_poleProj (hne z)
  have hfinj : Injective f := fun a b h =>
    hg.injective (As.injective ((hfg a).symm.trans ((congrArg poleChart h).trans (hfg b))))
  have hfb : ∀ z, Bijective (fderiv ℝ f z) := fun z => by
    have hi : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (As ∘ g) z) := by
      rw [mfderiv_comp z (As.contMDiff.mdifferentiableAt (by simp))
        (hgs.mdifferentiableAt (by simp))]
      exact ((As.mfderivToContinuousLinearEquiv (by simp) _).injective).comp (hgi z)
    rw [show As ∘ g = poleChart ∘ f from (funext hfg).symm,
      mfderiv_comp z (contMDiff_poleChart.mdifferentiableAt (by simp))
        (hfs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hi
    have hi' : Injective (fderiv ℝ f z) := fun x y hxy =>
      hi (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) poleChart (f z)) hxy)
    exact ⟨hi', LinearMap.injective_iff_surjective.1 hi'⟩
  obtain ⟨J, hJn, hdet⟩ : ∃ J : ℂ ≃L[ℝ] ℂ, (∀ z, ‖J z‖ = ‖z‖) ∧
      0 < (fderiv ℝ (f ∘ J) 0).det := by
    have hne0 : (fderiv ℝ f 0).det ≠ 0 :=
      (LinearMap.isUnit_iff_isUnit_det _).1 ((Module.End.isUnit_iff _).2 (hfb 0)) |>.ne_zero
    rcases hne0.lt_or_gt with h | h
    · refine ⟨Complex.conjCLE, fun z => Complex.norm_conj z, ?_⟩
      rw [fderiv_comp _ (hfs.differentiable (by simp) _) Complex.conjCLE.differentiableAt,
        ContinuousLinearEquiv.fderiv, map_zero, ContinuousLinearMap.det,
        ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ← ContinuousLinearMap.det,
        ← ContinuousLinearMap.det]
      have : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjLIE
      rw [this]
      linarith
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun z => rfl, h⟩
  obtain ⟨Φ, hΦ, hΦf⟩ := Manifold.exists_supportedFamily_eqOn_ball isOpen_univ (subset_univ _)
    (hfs.comp J.contDiff).contDiffOn (hfinj.comp J.injective).injOn
    (fun z _ => by
      rw [fderiv_comp _ (hfs.differentiable (by simp) _) J.differentiableAt,
        ContinuousLinearEquiv.fderiv]
      exact (hfb _).comp J.bijective) hdet
  obtain ⟨hΦs, -, ⟨Φ', hΦ's, hΦΦ'⟩, K, hK, -, hΦK⟩ := hΦ
  obtain ⟨T, -, hT⟩ := Manifold.exists_diffeomorph_implant (V := ℝ) (h := uncurry Φ)
    contMDiff_poleChart
    (range_poleChart ▸ isOpen_ne.preimage
      ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
    poleProj_poleChart
    (fun u hu => contMDiffAt_poleProj (by rwa [range_poleChart] at hu)) hK hΦs hΦK
    fun t => ⟨Φ' t, hΦ's.comp (contDiff_const.prodMk contDiff_id), fun x => (hΦΦ' t x).1,
      fun x => (hΦΦ' t x).2⟩
  refine ⟨As.trans (T 1).symm, fun z => ?_⟩
  obtain ⟨w, hw, hwz⟩ : γ z ∈ g '' sphere 0 1 := by rw [hgC, ← hCr]; exact mem_range_self z
  set w' := J.symm w with hw'
  have hw'n : ‖w'‖ = 1 := by
    rw [← hJn, hw', J.apply_symm_apply, mem_sphere_zero_iff_norm.1 hw]
  have h1 : T 1 (poleChart w') = As (γ z) := by
    rw [hT, Manifold.implant_apply (g := fun v : S2 => poleProj v) poleProj_poleChart]
    show poleChart (Φ 1 w') = _
    rw [hΦf.self_of_nhdsSet w' (mem_closedBall_zero_iff.2 hw'n.le)]
    simp [hw', hfg, hwz]
  show (((T 1).symm (As (γ z))) : E3) 2 = 0
  rw [← h1, (T 1).symm_apply_apply]
  simp [poleChart, poleChartVec, hw'n]

end Sutured
