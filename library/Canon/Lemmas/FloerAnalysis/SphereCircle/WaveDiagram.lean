/-
The diagram of `S² × S¹` with two crossings, with analytic data.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.SphereCircle.Waves
import Canon.Lemmas.HeegaardFloer.SmoothCircle
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Waves on the torus of two angles

The torus of two angles is carried onto the Heegaard torus of `S² × S¹` by
`(u, a) ↦ (equator over a⁻¹ at -u)`.  It has a collar along the axis of the sphere, read on
punctured space as `(x + i y, r) ↦ e^(-y) (-cos x, -sin x, r)`, which carries `1`, `i` and the
direction of the line to a positive frame.  On it the waves are smooth circles, those of `0` and of
`i` being the circles of a diagram with two generators.

## Main results

* `FloerAnalysis.SphereCircleWaves.isSurfaceComplexStructure`: the complex structure.
* `FloerAnalysis.SphereCircleWaves.transverse`: waves at distance one are transverse.
* `FloerAnalysis.SphereCircleWaves.diagram`: the diagram with analytic data.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Module Manifold3.SphereCircle HeegaardFloer
open HeegaardFloer.SphereCircleModel (Space)
open FloerAnalysis.SpinAdmissible (shellMap)

noncomputable section

namespace FloerAnalysis

namespace SphereCircleWaves

open SphereCirclePair

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- Space, in which the collar is read. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The model with corners of the product of the surface and the line. -/
abbrev JS : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) :=
  (modelWithCornersSelf ℝ ℂ).prod (modelWithCornersSelf ℝ ℝ)

/-- The point `-1` of the circle. -/
abbrev half : Circle := Circle.exp π

theorem coe_half : (half : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem half_mul_half : half * half = 1 := Circle.ext (by simp)

theorem half_inv : half⁻¹ = half := inv_eq_of_mul_eq_one_right half_mul_half

/-- The torus of two angles as the Heegaard torus. -/
def inclusion (p : AngleTorus) : Space := equator p.2⁻¹ (p.1 * half)

/-! ### The collar -/

/-- The point of space over a point of the collar, up to a positive factor. -/
def collarVector (q : AngleTorus × ℝ) : E3 := !₂[-(q.1.1 : ℂ).re, -(q.1.1 : ℂ).im, q.2]

/-- The collar of the Heegaard torus along the axis of the sphere. -/
def collar (q : AngleTorus × ℝ) : Space :=
  ((shellMap (collarVector q)).1, q.1.2⁻¹ * (shellMap (collarVector q)).2)

theorem collarVector_ne_zero (q : AngleTorus × ℝ) : collarVector q ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  simp [collarVector] at h0 h1
  exact Circle.coe_ne_zero q.1.1 (Complex.ext (by simpa using h0) (by simpa using h1))

theorem coe_shellMap_fst {y : E3} (hy : y ≠ 0) : ((shellMap y).1 : E3) = ‖y‖⁻¹ • y := by
  rw [shellMap, dif_neg hy]

theorem shellMap_snd {y : E3} (hy : y ≠ 0) : (shellMap y).2 = Circle.exp (Real.log ‖y‖) := by
  rw [shellMap, dif_neg hy]

theorem collar_zero (p : AngleTorus) : collar (p, 0) = inclusion p := by
  have hn : ‖collarVector (p, 0)‖ = 1 := by
    have := Circle.normSq_coe p.1
    rw [Complex.normSq_apply] at this
    simp [collarVector, EuclideanSpace.norm_eq, Fin.sum_univ_three, sq, this]
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((shellMap _).1 : E3) = _
    rw [coe_shellMap_fst (collarVector_ne_zero _), hn, inv_one, one_smul, inclusion,
      coe_equator_fst]
    ext i
    fin_cases i <;> simp [collarVector]
  · show p.2⁻¹ * (shellMap _).2 = _
    rw [shellMap_snd (collarVector_ne_zero _), hn]
    simp [inclusion, equator_snd]

theorem collar_injective : Function.Injective collar := by
  intro q q' h
  have h1 : ‖collarVector q‖⁻¹ • collarVector q = ‖collarVector q'‖⁻¹ • collarVector q' := by
    rw [← coe_shellMap_fst (collarVector_ne_zero q), ← coe_shellMap_fst (collarVector_ne_zero q')]
    have h' : ((collar q).1 : E3) = ((collar q').1 : E3) := by rw [h]
    exact h'
  set a := ‖collarVector q‖⁻¹
  set a' := ‖collarVector q'‖⁻¹
  have ha : 0 < a := inv_pos.2 (norm_pos_iff.2 (collarVector_ne_zero q))
  have ha' : 0 < a' := inv_pos.2 (norm_pos_iff.2 (collarVector_ne_zero q'))
  have e0 := congrArg (fun v : E3 => v 0) h1
  have e1 := congrArg (fun v : E3 => v 1) h1
  have e2 := congrArg (fun v : E3 => v 2) h1
  simp [collarVector] at e0 e1 e2
  have n := Circle.normSq_coe q.1.1
  have n' := Circle.normSq_coe q'.1.1
  rw [Complex.normSq_apply] at n n'
  have haa : a = a' := by
    rw [← sq_eq_sq₀ ha.le ha'.le]
    linear_combination (a * (q.1.1 : ℂ).re + a' * (q'.1.1 : ℂ).re) * e0 +
      (a * (q.1.1 : ℂ).im + a' * (q'.1.1 : ℂ).im) * e1 - a ^ 2 * n + a' ^ 2 * n'
  rw [haa] at e0 e1 e2
  have hu : q.1.1 = q'.1.1 := Circle.ext (Complex.ext (mul_left_cancel₀ ha'.ne' e0)
    (mul_left_cancel₀ ha'.ne' e1))
  have hr : q.2 = q'.2 := mul_left_cancel₀ ha'.ne' e2
  have hv : collarVector q = collarVector q' := by simp [collarVector, hu, hr]
  have h2 : q.1.2⁻¹ * (shellMap (collarVector q)).2 = q'.1.2⁻¹ * (shellMap (collarVector q')).2 :=
    congrArg Prod.snd h
  rw [hv] at h2
  exact Prod.ext (Prod.ext hu (inv_injective (mul_right_cancel h2))) hr

theorem collar_mem_lower (q : AngleTorus × ℝ) : collar q ∈ lower ↔ q.2 ≤ 0 := by
  have ha : 0 < ‖collarVector q‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (collarVector_ne_zero q))
  show ((shellMap (collarVector q)).1 : E3) 2 ≤ 0 ↔ _
  rw [coe_shellMap_fst (collarVector_ne_zero q)]
  show ‖collarVector q‖⁻¹ * q.2 ≤ 0 ↔ _
  exact ⟨fun h => nonpos_of_mul_nonpos_right h ha, fun h => mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

theorem collar_mem_upper (q : AngleTorus × ℝ) : collar q ∈ upper ↔ 0 ≤ q.2 := by
  have ha : 0 < ‖collarVector q‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (collarVector_ne_zero q))
  show 0 ≤ ((shellMap (collarVector q)).1 : E3) 2 ↔ _
  rw [coe_shellMap_fst (collarVector_ne_zero q)]
  show 0 ≤ ‖collarVector q‖⁻¹ * q.2 ↔ _
  exact ⟨fun h => nonneg_of_mul_nonneg_right h ha, fun h => mul_nonneg ha.le h⟩

/-! ### The collar on the plane -/

/-- The collar over the plane, in punctured space. -/
def planeCollar (w : ℂ × ℝ) : E3 :=
  !₂[-(Real.exp (-w.1.im) * Real.cos w.1.re), -(Real.exp (-w.1.im) * Real.sin w.1.re),
    Real.exp (-w.1.im) * w.2]

theorem planeCollar_eq (w : ℂ × ℝ) :
    planeCollar w = Real.exp (-w.1.im) • collarVector (AngleTorus.proj w.1, w.2) := by
  ext i
  fin_cases i <;>
    simp [planeCollar, collarVector, AngleTorus.proj, AngleTorus.mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem planeCollar_ne_zero (w : ℂ × ℝ) : planeCollar w ≠ 0 := by
  rw [planeCollar_eq]
  exact smul_ne_zero (Real.exp_ne_zero _) (collarVector_ne_zero _)

theorem collar_proj (w : ℂ × ℝ) :
    collar (AngleTorus.proj w.1, w.2) = shellMap (planeCollar w) := by
  have hv := collarVector_ne_zero (AngleTorus.proj w.1, w.2)
  have he := Real.exp_pos (-w.1.im)
  have hw := planeCollar_ne_zero w
  rw [planeCollar_eq] at hw ⊢
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ((shellMap _).1 : E3) = _
    rw [coe_shellMap_fst hv, coe_shellMap_fst hw, norm_smul, Real.norm_of_nonneg he.le, smul_smul]
    congr 1
    field_simp
  · show (AngleTorus.proj w.1).2⁻¹ * (shellMap _).2 = _
    rw [shellMap_snd hv, shellMap_snd hw, norm_smul, Real.norm_of_nonneg he.le,
      Real.log_mul he.ne' (norm_ne_zero_iff.2 hv), Real.log_exp, Circle.exp_add, Circle.exp_neg]
    rfl

theorem contDiff_planeCollar : ContDiff ℝ ∞ planeCollar := by
  have hy : ContDiff ℝ ∞ fun w : ℂ × ℝ => Real.exp (-w.1.im) :=
    Real.contDiff_exp.comp (Complex.imCLM.contDiff.comp contDiff_fst).neg
  have hx : ContDiff ℝ ∞ fun w : ℂ × ℝ => w.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [(hy.mul hx.cos).neg, (hy.mul hx.sin).neg, hy.mul contDiff_snd]

/-- The derivative of the collar over the plane. -/
theorem fderiv_planeCollar (w : ℂ × ℝ) (a : ℂ) (c : ℝ) :
    fderiv ℝ planeCollar w (a, c) = Real.exp (-w.1.im) •
      !₂[a.im * Real.cos w.1.re + a.re * Real.sin w.1.re,
        a.im * Real.sin w.1.re - a.re * Real.cos w.1.re, c - a.im * w.2] := by
  have hline : HasDerivAt (fun t : ℝ => w + t • ((a, c) : ℂ × ℝ)) (a, c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, c) : ℂ × ℝ)).const_add w
  have hF : HasFDerivAt planeCollar (fderiv ℝ planeCollar w)
      (w + (0 : ℝ) • ((a, c) : ℂ × ℝ)) := by
    rw [zero_smul, add_zero]
    exact (contDiff_planeCollar.differentiable (by simp) w).hasFDerivAt
  have hd := hF.comp_hasDerivAt (0 : ℝ) hline
  have hcoord : ∀ i : Fin 3, HasDerivAt
      (fun t : ℝ => planeCollar (w + t • ((a, c) : ℂ × ℝ)) i)
      (fderiv ℝ planeCollar w (a, c) i) 0 := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hx : HasDerivAt (fun t : ℝ => w.1.re + t * a.re) a.re 0 :=
    (hasDerivAt_mul_const a.re).const_add _
  have hy : HasDerivAt (fun t : ℝ => Real.exp (-(w.1.im + t * a.im)))
      (Real.exp (-(w.1.im + 0 * a.im)) * -a.im) 0 :=
    ((hasDerivAt_mul_const a.im).const_add w.1.im).neg.exp
  have hr : HasDerivAt (fun t : ℝ => w.2 + t * c) c 0 := (hasDerivAt_mul_const c).const_add _
  ext i
  fin_cases i
  · refine (hcoord 0).unique (((hy.mul hx.cos).neg).congr_deriv ?_ |>.congr_of_eventuallyEq ?_)
    · simp; ring
    · exact Eventually.of_forall fun t => by simp [planeCollar]
  · refine (hcoord 1).unique (((hy.mul hx.sin).neg).congr_deriv ?_ |>.congr_of_eventuallyEq ?_)
    · simp; ring
    · exact Eventually.of_forall fun t => by simp [planeCollar]
  · refine (hcoord 2).unique ((hy.mul hr).congr_deriv ?_ |>.congr_of_eventuallyEq ?_)
    · simp; ring
    · exact Eventually.of_forall fun t => by simp [planeCollar]

/-- The collar over the plane sends a positive pair of the plane and the direction of the line to
a positive triple of space. -/
theorem det_fderiv_planeCollar_pos (w : ℂ × ℝ) {a b : ℂ}
    (h : 0 < a.re * b.im - a.im * b.re) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![fderiv ℝ planeCollar w (a, 0), fderiv ℝ planeCollar w (b, 0),
        fderiv ℝ planeCollar w (0, 1)] := by
  rw [Basis.det_apply, Matrix.det_fin_three, fderiv_planeCollar, fderiv_planeCollar,
    fderiv_planeCollar]
  simp [Basis.toMatrix_apply]
  have hs := Real.sin_sq_add_cos_sq w.1.re
  nlinarith [mul_pos (pow_pos (Real.exp_pos (-w.1.im)) 3) h]

/-! ### Orientations -/

/-- The covering by punctured space carries positive triples to positive triples of the frame. -/
theorem det_frame_pos {t : E3} (ht : t ≠ 0) {w : Fin 3 → E3}
    (hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w) :
    0 < (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (shellMap t))).det
      fun i => mfderiv 𝓘(ℝ, E3) (𝓡 3) shellMap t (w i) := by
  set e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  set b' := SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (shellMap t))
  let bE : Basis (Fin 3) ℝ E3 := b'
  let A : E3 →L[ℝ] E3 := mfderiv 𝓘(ℝ, E3) (𝓡 3) shellMap t
  show 0 < bE.det fun i => A (w i)
  have hc : 0 < ‖t‖ / 2 := by have := norm_pos_iff.2 ht; positivity
  have he : (fun j => A ((‖t‖ / 2) • e j)) = ⇑bE := by
    funext j
    have hej : e j = EuclideanSpace.single j (1 : ℝ) := by simp [e]
    rw [hej]
    exact ((SpinAdmissible.mfderiv_shellMap ht).2 j).symm.trans
      (IsLocalFrameOn.toBasisAt_coe SphereCircleModel.isLocalFrameOn_frame _ j).symm
  set P := bE.det.compLinearMap A.toLinearMap with hP
  have h1 : P (fun j => (‖t‖ / 2) • e j) = 1 := by
    rw [hP, AlternatingMap.compLinearMap_apply]
    exact (congrArg (fun f => bE.det f) he).trans bE.det_self
  rw [AlternatingMap.map_smul_univ] at h1
  have hP0 : 0 < P ⇑e := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    exact pos_of_mul_pos_right (a := (‖t‖ / 2) ^ 3) (h1 ▸ one_pos) (by positivity)
  have h2 := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e P) w
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h2
  show 0 < P w
  rw [h2]
  exact mul_pos hP0 hw

/-- Near a point the collar is the collar over the plane read in the chart. -/
theorem collar_eventuallyEq (q : AngleTorus × ℝ) :
    collar =ᶠ[𝓝 q] (fun w : ℂ × ℝ => shellMap (planeCollar (w +
      ((((q.1.1 : ℂ).arg : ℂ) + ((q.1.2 : ℂ).arg : ℂ) * Complex.I), 0)))) ∘
        extChartAt JS q := by
  have hs : Prod.fst ⁻¹' (chartAt ℂ q.1).source ∈ 𝓝 q :=
    continuous_fst.continuousAt.preimage_mem_nhds
      ((chartAt ℂ q.1).open_source.mem_nhds (mem_chart_source ℂ q.1))
  filter_upwards [hs] with z hz
  have hχ : extChartAt JS q z = (chartAt ℂ q.1 z.1, z.2) := by simp [chartAt_self_eq]
  show collar z = shellMap (planeCollar (extChartAt JS q z + _))
  rw [hχ, ← collar_proj]
  simp only [Prod.mk_add_mk, add_zero]
  rw [← AngleTorus.chart_symm_eq_proj]
  exact congrArg (fun p => collar (p, z.2)) ((chartAt ℂ q.1).left_inv hz).symm

theorem contMDiff_collar : ContMDiff JS (𝓡 3) ∞ collar := fun q => by
  refine ContMDiffAt.congr_of_eventuallyEq ?_ (collar_eventuallyEq q)
  have hp : ContDiff ℝ ∞ fun w : ℂ × ℝ => planeCollar
      (w + ((((q.1.1 : ℂ).arg : ℂ) + ((q.1.2 : ℂ).arg : ℂ) * Complex.I), 0)) :=
    contDiff_planeCollar.comp (contDiff_id.add contDiff_const)
  refine (ContMDiffAt.comp (g := shellMap) (f := fun w : ℂ × ℝ => planeCollar (w +
      ((((q.1.1 : ℂ).arg : ℂ) + ((q.1.2 : ℂ).arg : ℂ) * Complex.I), 0))) (extChartAt JS q q)
    (SpinAdmissible.contMDiffAt_shellMap (planeCollar_ne_zero _))
    hp.contMDiff.contMDiffAt).comp q ?_
  exact contMDiffAt_extChartAt

/-- The derivative of the collar is that of the collar over the plane. -/
theorem exists_hasMFDerivAt_collar (q : AngleTorus × ℝ) :
    ∃ w : ℂ × ℝ, shellMap (planeCollar w) = collar q ∧ HasMFDerivAt JS (𝓡 3) collar q
      ((mfderiv 𝓘(ℝ, E3) (𝓡 3) shellMap (planeCollar w)).comp (fderiv ℝ planeCollar w)) := by
  set d : ℂ × ℝ := ((((q.1.1 : ℂ).arg : ℂ) + ((q.1.2 : ℂ).arg : ℂ) * Complex.I), 0)
  refine ⟨extChartAt JS q q + d, ((collar_eventuallyEq q).self_of_nhds).symm, ?_⟩
  refine HasMFDerivAt.congr_of_eventuallyEq ?_ (collar_eventuallyEq q)
  have hp : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, E3) (fun w : ℂ × ℝ => planeCollar (w + d))
      (extChartAt JS q q) (fderiv ℝ planeCollar (extChartAt JS q q + d)) :=
    ((hasFDerivAt_comp_add_right d).2
      (contDiff_planeCollar.differentiable (by simp) _).hasFDerivAt).hasMFDerivAt
  have hs := ((SpinAdmissible.contMDiffAt_shellMap
    (planeCollar_ne_zero (extChartAt JS q q + d))).mdifferentiableAt (by simp)).hasMFDerivAt
  have hχ : HasMFDerivAt JS 𝓘(ℝ, ℂ × ℝ) (extChartAt JS q) q
      (ContinuousLinearMap.id ℝ (ℂ × ℝ)) := by
    have h := ((contMDiffAt_extChartAt (I := JS) (x := q) (n := ∞)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h
    exact h
  exact (hs.comp (extChartAt JS q q) hp).comp q hχ

/-- The derivative of the collar carries `1`, `i` and the direction of the line to a positive
triple of the frame. -/
theorem det_mfderiv_collar_pos (q : AngleTorus × ℝ) :
    0 < (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (collar q))).det
      fun i => mfderiv JS (𝓡 3) collar q
        (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) i) := by
  obtain ⟨w, hwq, hw⟩ := exists_hasMFDerivAt_collar q
  rw [hw.mfderiv]
  have h := det_frame_pos (planeCollar_ne_zero w)
    (det_fderiv_planeCollar_pos w (a := 1) (b := Complex.I) (by simp))
  have e : (fun i : Fin 3 => fderiv ℝ planeCollar w
      (((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv) i)) =
      ![fderiv ℝ planeCollar w (1, 0), fderiv ℝ planeCollar w (Complex.I, 0),
        fderiv ℝ planeCollar w (0, 1)] := by
    have e0 : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have e1 : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
    have e2 : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
    funext i
    fin_cases i <;>
      simp [Basis.reindex_apply, e0, e1, e2, Basis.prod_apply, Complex.coe_basisOneI]
  rw [← hwq]
  rw [← e] at h
  exact h

theorem isLocalDiffeomorph_collar : IsLocalDiffeomorph JS (𝓡 3) ∞ collar := fun q => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => contMDiff_collar y) ?_
  let L : (ℂ × ℝ) →L[ℝ] E3 := mfderiv JS (𝓡 3) collar q
  have hb := (Manifold.linearEquivOfDetNeZero _ _ L.toLinearMap
    (det_mfderiv_collar_pos q).ne').bijective
  rw [show ⇑(Manifold.linearEquivOfDetNeZero _ _ L.toLinearMap (det_mfderiv_collar_pos q).ne') =
    ⇑L from funext (Manifold.linearEquivOfDetNeZero_apply _ _ L.toLinearMap _)] at hb
  exact hb

theorem preserves_collar {oS : Manifold.Orientation 𝓘(ℝ, ℂ) AngleTorus}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {oR : Manifold.Orientation 𝓘(ℝ) ℝ}
    (hoR : ∀ t, oR.toFun t =
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation) :
    (oS.prod oR).Preserves SphereCircleModel.orientation collar := fun q =>
  Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) (by simp)
    finrank_euclideanSpace_fin
    ((Complex.basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv)
    (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (collar q)))
    (Diag.prod_orientation_eq hoS hoR (by simp) q) rfl (det_mfderiv_collar_pos q)

theorem subset_range_inclusion : lower ∩ upper ⊆ range inclusion := fun p hp =>
  ⟨AngleTorus.mk (angle p * half) p.2⁻¹, by
    show equator p.2⁻¹⁻¹ (angle p * half * half) = p
    rw [inv_inv, mul_assoc, half_mul_half, mul_one, equator_angle hp]⟩

/-- The torus of two angles is a complex structure on the Heegaard torus. -/
theorem isSurfaceComplexStructure :
    IsSurfaceComplexStructure SphereCircleModel.orientation 1 lower upper inclusion := by
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation AngleTorus
  rw [show inclusion = fun p => collar (p, 0) from funext fun p => (collar_zero p).symm]
  exact Diag.isSurfaceComplexStructure_of_collar SphereCircleModel.orientation hoS
    (oR := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) isLocalDiffeomorph_collar collar_injective (preserves_collar hoS fun _ => rfl)
    Manifold3.isHeegaardSplitting_sphereCircle (fun p t => collar_mem_lower (p, t))
    (fun p t => collar_mem_upper (p, t))
    (fun p hp => by
      obtain ⟨x, rfl⟩ := subset_range_inclusion hp
      exact ⟨x, collar_zero x⟩)

/-! ### The circles -/

/-- The wave of `w` on the torus of two angles. -/
def curve (w : ℂ) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk (u * half) (Circle.exp (-(w.re * (u : ℂ).re + w.im * (u : ℂ).im)))

theorem inclusion_comp_curve (w : ℂ) (k : Fin 1) : inclusion ∘ curve w k = wave w k := by
  funext u
  show equator (Circle.exp _)⁻¹ (u * half * half) = _
  rw [mul_assoc, half_mul_half, mul_one, ← Circle.exp_neg, neg_neg]

theorem curve_exp (w : ℂ) (k : Fin 1) (θ : ℝ) : curve w k (Circle.exp θ) =
    AngleTorus.proj (((θ + π : ℝ) : ℂ) +
      ((-(w.re * Real.cos θ + w.im * Real.sin θ) : ℝ) : ℂ) * Complex.I) := by
  rw [AngleTorus.proj_ofReal_add, curve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Circle.exp_add]

theorem contMDiff_curve (w : ℂ) (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => curve w k (Circle.exp θ) := by
  refine AngleTorus.contMDiff_of_eq_proj (curve_exp w k) ?_
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)).add
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Real.contDiff_cos).add
      (contDiff_const.mul Real.contDiff_sin)).neg).mul contDiff_const)

theorem velocity_curve (w : ℂ) (k : Fin 1) (x : ℝ) : velocity (curve w k) (Circle.exp x) =
    1 + ((w.re * Real.sin x - w.im * Real.cos x : ℝ) : ℂ) * Complex.I := by
  refine AngleTorus.deriv_chartAt_of_eq_proj (c := curve w k) (s := Circle.exp x)
    (φ := fun θ : ℝ => ((x + θ + π : ℝ) : ℂ) +
      ((-(w.re * Real.cos (x + θ) + w.im * Real.sin (x + θ)) : ℝ) : ℂ) * Complex.I)
    (fun θ => by rw [← Circle.exp_add, curve_exp]) ?_
  have h1 : HasDerivAt (fun θ : ℝ => x + θ) 1 0 := (hasDerivAt_id 0).const_add x
  have h2 : HasDerivAt (fun θ : ℝ => -(w.re * Real.cos (x + θ) + w.im * Real.sin (x + θ)))
      (w.re * Real.sin x - w.im * Real.cos x) 0 := by
    have h := ((h1.cos.const_mul w.re).add (h1.sin.const_mul w.im)).neg
    simp only [add_zero] at h
    exact h.congr_deriv (by ring)
  simpa [Pi.add_def] using (h1.add_const π).ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)

theorem isSmoothEmbedding_curve (w : ℂ) (k : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (curve w k) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl) (fun u u' h => ?_)
    (contMDiff_curve w k) fun s => ?_
  · exact mul_right_cancel (congrArg Prod.fst h)
  · show velocity (curve w k) s ≠ 0
    rw [← Circle.exp_arg s, velocity_curve]
    exact fun h => by simpa using congrArg Complex.re h

/-- Two waves cross transversally. -/
theorem transverse {w w' : ℂ} (h : ‖w' - w‖ = 1) (i j : Fin 1) (s t : Circle)
    (hst : curve w i s = curve w' j t) :
    ((starRingEnd ℂ) (velocity (curve w i) s) * velocity (curve w' j) t).im ≠ 0 := by
  obtain rfl : s = t := mul_right_cancel (congrArg Prod.fst hst)
  set x := (s : ℂ).arg with hx
  have hs : s = Circle.exp x := (Circle.exp_arg s).symm
  have hc : (s : ℂ).re = Real.cos x ∧ (s : ℂ).im = Real.sin x := by
    rw [hs, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have hsq : (w'.re - w.re) ^ 2 + (w'.im - w.im) ^ 2 = 1 := by
    have := Complex.sq_norm (w' - w)
    rw [h, Complex.normSq_apply] at this
    simp at this
    linarith
  have h2 : w'.re * Real.cos x + w'.im * Real.sin x = w.re * Real.cos x + w.im * Real.sin x := by
    have h2 := congrArg Prod.snd hst
    simp only [curve, AngleTorus.mk, hc] at h2
    have := eq_of_exp_eq h2 (by
      have hb : |(w'.re - w.re) * Real.cos x + (w'.im - w.im) * Real.sin x| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg ((w'.re - w.re) * Real.sin x -
          (w'.im - w.im) * Real.cos x)]
      rw [show -(w.re * Real.cos x + w.im * Real.sin x) -
        -(w'.re * Real.cos x + w'.im * Real.sin x) =
          (w'.re - w.re) * Real.cos x + (w'.im - w.im) * Real.sin x by ring]
      linarith [Real.pi_gt_three])
    linarith
  rw [hs, velocity_curve, velocity_curve]
  simp
  intro h0
  have h3 : (w'.re - w.re) * Real.cos x + (w'.im - w.im) * Real.sin x = 0 := by linarith
  have h4 : (w'.re - w.re) * Real.sin x - (w'.im - w.im) * Real.cos x = 0 := by
    simp only [← Complex.ofReal_sin, ← Complex.ofReal_cos, Complex.ofReal_re] at h0
    linarith
  have h5 := Real.sin_sq_add_cos_sq x
  nlinarith [congrArg (· ^ 2) h3, congrArg (· ^ 2) h4]

theorem isCurveFamily_curve (w : ℂ) : CurveFamily.IsCurveFamily (curve w) where
  injective _ _ _ h := mul_right_cancel (congrArg Prod.fst h)
  disjoint i j h := absurd (Subsingleton.elim i j) h
  contMDiff k := (contMDiff_curve w k).of_le (by simp)
  velocity_ne_zero k s := by
    rw [← Circle.exp_arg s, velocity_curve]
    exact fun h => by simpa using congrArg Complex.re h

theorem isSmoothEmbedding_wave (w : ℂ) (k : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (wave w k) :=
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := inclusion) (a := curve w k)
    isSurfaceComplexStructure.contMDiff isSurfaceComplexStructure.injective_mfderiv
    (congrFun (inclusion_comp_curve w k)) (isEmbedding_wave w k).injective (contMDiff_curve w k)
    ((isCurveFamily_curve w).velocity_ne_zero k)

/-! ### The crossings -/

/-- The line shrunk into a short interval. -/
def shrinkAngle (t : ℝ) : ℝ := Real.arctan t / 4

theorem abs_shrinkAngle_lt (t : ℝ) : |shrinkAngle t| < 1 / 2 := by
  rw [shrinkAngle, abs_lt]
  constructor <;>
    linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t, Real.pi_lt_four]

theorem shrinkAngle_zero : shrinkAngle 0 = 0 := by simp [shrinkAngle]

theorem shrinkAngle_injective : Function.Injective shrinkAngle := fun a b h =>
  Real.arctan_injective (by simpa [shrinkAngle] using h)

theorem mul_shrinkAngle_nonneg (t : ℝ) : 0 ≤ t * shrinkAngle t := by
  unfold shrinkAngle
  rcases le_total 0 t with h | h
  · exact mul_nonneg h (div_nonneg (Real.arctan_nonneg.2 h) (by norm_num))
  · have := Real.arctan_mono h
    rw [Real.arctan_zero] at this
    exact mul_nonneg_of_nonpos_of_nonpos h (div_nonpos_of_nonpos_of_nonneg this (by norm_num))

/-- The chart of a crossing over the plane: the axes go to the meridian and to the sine wave. -/
def crossingPlane (x₀ σ : ℝ) (v : E3) : ℂ × ℝ :=
  (((x₀ + shrinkAngle (v 0) + σ * Real.arcsin (shrinkAngle (v 1)) : ℝ) : ℂ) +
    (shrinkAngle (v 1) : ℂ) * Complex.I, v 2)

/-- The derivative of the chart of a crossing over the plane on the axes. -/
theorem exists_fderiv_crossingPlane (x₀ σ : ℝ) (v : E3) :
    ContDiffAt ℝ ∞ (crossingPlane x₀ σ) v ∧ ∃ a b : ℂ, 0 < a.re * b.im - a.im * b.re ∧
      (fun i => fderiv ℝ (crossingPlane x₀ σ) v (EuclideanSpace.single i 1)) =
        ![(a, (0 : ℝ)), (b, 0), (0, 1)] := by
  have hb := abs_lt.1 (abs_shrinkAngle_lt (v 1))
  have hne : shrinkAngle (v 1) ≠ -1 ∧ shrinkAngle (v 1) ≠ 1 :=
    ⟨by linarith, by linarith⟩
  set g : Fin 3 → ℝ := fun i => 1 / (1 + v i ^ 2) / 4 with hg
  set κ : ℝ := 1 / √(1 - shrinkAngle (v 1) ^ 2)
  have hgi : ∀ i : Fin 3, HasFDerivAt (fun w : E3 => shrinkAngle (w i))
      (g i • (EuclideanSpace.proj i : E3 →L[ℝ] ℝ)) v := fun i =>
    HasDerivAt.comp_hasFDerivAt (h₂ := shrinkAngle) (f := fun w : E3 => w i) v
      ((Real.hasDerivAt_arctan (v i)).div_const 4)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun w : E3 => shrinkAngle (w i) := fun i =>
    (Real.contDiff_arctan.comp (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff).div_const 4
  have hx : HasFDerivAt
      (fun w : E3 => x₀ + shrinkAngle (w 0) + σ * Real.arcsin (shrinkAngle (w 1)))
      (g 0 • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) +
        σ • κ • g 1 • (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ)) v :=
    ((hgi 0).const_add x₀).add ((HasDerivAt.comp_hasFDerivAt (h₂ := Real.arcsin)
      (f := fun w : E3 => shrinkAngle (w 1)) v (Real.hasDerivAt_arcsin hne.1 hne.2)
      (hgi 1)).const_mul σ)
  have hd : HasFDerivAt (crossingPlane x₀ σ) _ v :=
    ((Complex.ofRealCLM.hasFDerivAt.comp v hx).add
      ((Complex.ofRealCLM.hasFDerivAt.comp v (hgi 1)).mul_const Complex.I)).prodMk
      (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt
  refine ⟨?_, (g 0 : ℂ), ((σ * (κ * g 1) : ℝ) : ℂ) + (g 1 : ℂ) * Complex.I, ?_, ?_⟩
  · have hA : ContDiffAt ℝ ∞ (fun w : E3 => Real.arcsin (shrinkAngle (w 1))) v :=
      ContDiffAt.comp (g := Real.arcsin) (f := fun w : E3 => shrinkAngle (w 1)) v
        (Real.contDiffAt_arcsin hne.1 hne.2) (hc 1).contDiffAt
    refine ContDiffAt.prodMk (ContDiffAt.add (Complex.ofRealCLM.contDiff.contDiffAt.comp v
      ((contDiffAt_const.add (hc 0).contDiffAt).add (contDiffAt_const.mul hA)))
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp v (hc 1).contDiffAt).mul contDiffAt_const))
      (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.contDiffAt
  · have hpos : ∀ i, 0 < g i := fun i => by
      simp only [hg]
      positivity
    simpa using mul_pos (hpos 0) (hpos 1)
  · rw [hd.fderiv]
    funext i
    fin_cases i <;> simp [mul_comm]

/-- The circles cross where the second angle vanishes, with the sign of the slope. -/
theorem isHeegaardCrossing_circles {x₀ : ℝ} {ε : ℤˣ}
    (hsin : ∀ a, Real.sin (x₀ + ((ε : ℤ) : ℝ) * a) = Real.sin a) (i j : Fin 1) :
    Manifold3.IsHeegaardCrossing SphereCircleModel.orientation lower upper (lowerCircle i)
      (upperCircle j) (Circle.exp x₀ * half) (Circle.exp x₀ * half) ε := by
  set σ : ℝ := ((ε : ℤ) : ℝ) with hσ
  let H := crossingPlane x₀ σ
  let ψ : E3 → Space := fun v => shellMap (planeCollar (H v))
  have hψ : ∀ v, ψ v = collar (AngleTorus.proj (H v).1, v 2) := fun v => (collar_proj (H v)).symm
  have hxaxis : ∀ x : ℝ, ψ !₂[x, 0, 0] =
      lowerCircle i (Circle.exp x₀ * half * Circle.exp (shrinkAngle x)) := fun x => by
    rw [hψ]
    show collar (AngleTorus.proj (((x₀ + shrinkAngle x + σ * Real.arcsin (shrinkAngle 0) : ℝ) : ℂ)
      + (shrinkAngle 0 : ℂ) * Complex.I), 0) = _
    rw [AngleTorus.proj_ofReal_add, collar_zero, shrinkAngle_zero, Real.arcsin_zero, mul_zero σ,
      add_zero, Circle.exp_zero]
    show equator (1 : Circle)⁻¹ (Circle.exp (x₀ + shrinkAngle x) * half) = equator 1 _
    rw [inv_one, Circle.exp_add, mul_right_comm]
  have hyaxis : ∀ y : ℝ, ψ !₂[0, y, 0] = upperCircle j
      (Circle.exp x₀ * half * Circle.exp (σ * Real.arcsin (shrinkAngle y))) := fun y => by
    have hb := abs_lt.1 (abs_shrinkAngle_lt y)
    have e : Circle.exp x₀ * half * Circle.exp (σ * Real.arcsin (shrinkAngle y)) =
        Circle.exp (x₀ + σ * Real.arcsin (shrinkAngle y)) * half := by
      rw [Circle.exp_add, mul_right_comm]
    have hy : ((Circle.exp (x₀ + σ * Real.arcsin (shrinkAngle y)) * half : Circle) : ℂ).im =
        -shrinkAngle y := by
      rw [Circle.coe_mul, coe_half, mul_neg_one, Complex.neg_im, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, hsin, Real.sin_arcsin (by linarith) (by linarith)]
    show ψ _ = equator (Circle.exp (_ : ℂ).im) _
    rw [e, hy, hψ]
    show collar (AngleTorus.proj (((x₀ + shrinkAngle 0 + σ * Real.arcsin (shrinkAngle y) : ℝ) : ℂ)
      + (shrinkAngle y : ℂ) * Complex.I), 0) = _
    rw [AngleTorus.proj_ofReal_add, collar_zero, shrinkAngle_zero, add_zero, Circle.exp_neg]
    rfl
  refine ⟨⟨inferInstance, 1, Manifold3.isHeegaardSplitting_sphereCircle⟩,
    wave_zero_and_I.1 ▸ isEmbedding_wave 0 i, wave_zero_and_I.2 ▸ isEmbedding_wave Complex.I j,
    range_subset_iff.2 fun u => equator_mem _ _, range_subset_iff.2 fun u => equator_mem _ _,
    ψ, fun v => ?_, fun v v' h => ?_, fun v => ?_, ?_, ?_, fun v => ?_, fun v => ?_,
    fun x => ?_, fun y => ?_⟩
  · exact (SpinAdmissible.contMDiffAt_shellMap (planeCollar_ne_zero (H v))).comp v
      (contDiff_planeCollar.contDiffAt.comp v
        (exists_fderiv_crossingPlane x₀ σ v).1).contMDiffAt
  · rw [hψ, hψ] at h
    obtain ⟨hp, h2⟩ := Prod.ext_iff.1 (collar_injective h)
    have e1 : Circle.exp (shrinkAngle (v 1)) = Circle.exp (shrinkAngle (v' 1)) := by
      simpa [H, crossingPlane, AngleTorus.proj, AngleTorus.mk] using congrArg Prod.snd hp
    have hv1 := abs_lt.1 (abs_shrinkAngle_lt (v 1))
    have hv1' := abs_lt.1 (abs_shrinkAngle_lt (v' 1))
    have h1 : v 1 = v' 1 := shrinkAngle_injective (eq_of_exp_eq e1 (by
      rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three]))
    have e0 : Circle.exp (x₀ + shrinkAngle (v 0) + σ * Real.arcsin (shrinkAngle (v 1))) =
        Circle.exp (x₀ + shrinkAngle (v' 0) + σ * Real.arcsin (shrinkAngle (v' 1))) := by
      simpa [H, crossingPlane, AngleTorus.proj, AngleTorus.mk] using congrArg Prod.fst hp
    have hv0 := abs_lt.1 (abs_shrinkAngle_lt (v 0))
    have hv0' := abs_lt.1 (abs_shrinkAngle_lt (v' 0))
    rw [h1] at e0
    have h0' : v 0 = v' 0 := shrinkAngle_injective (by
      have := eq_of_exp_eq e0 (by rw [abs_lt]; constructor <;> linarith [Real.pi_gt_three])
      linarith)
    ext k
    fin_cases k
    exacts [h0', h1, h2]
  · obtain ⟨hcd, a, b, hab, hH⟩ := exists_fderiv_crossingPlane x₀ σ v
    have hd : HasMFDerivAt (𝓡 3) (𝓡 3) ψ v
        ((mfderiv 𝓘(ℝ, E3) (𝓡 3) shellMap (planeCollar (H v))).comp
          ((fderiv ℝ planeCollar (H v)).comp (fderiv ℝ H v))) :=
      ((SpinAdmissible.contMDiffAt_shellMap (planeCollar_ne_zero (H v))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp v
        (((contDiff_planeCollar.differentiable (by simp) _).hasFDerivAt.comp v
          ((hcd.differentiableAt (by simp)).hasFDerivAt)).hasMFDerivAt)
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (SphereCircleModel.isLocalFrameOn_frame.toBasisAt (mem_univ (ψ v)))
      (Basis.orientation_reindex _ _).symm rfl ?_
    rw [hd.mfderiv]
    have h := det_frame_pos (planeCollar_ne_zero (H v)) (det_fderiv_planeCollar_pos (H v) hab)
    have e : (fun k : Fin 3 => (fderiv ℝ planeCollar (H v)).comp (fderiv ℝ H v)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis k)) =
        ![fderiv ℝ planeCollar (H v) (a, 0), fderiv ℝ planeCollar (H v) (b, 0),
          fderiv ℝ planeCollar (H v) (0, 1)] := by
      funext k
      have hk : fderiv ℝ H v (EuclideanSpace.single k 1) =
          (![(a, (0 : ℝ)), (b, 0), (0, 1)] : Fin 3 → ℂ × ℝ) k := congrFun hH k
      fin_cases k <;> simpa using congrArg (fderiv ℝ planeCollar (H v)) hk
    rw [← e] at h
    exact h
  · rw [show (0 : E3) = !₂[(0 : ℝ), 0, 0] by ext k; fin_cases k <;> simp, hxaxis,
      shrinkAngle_zero, Circle.exp_zero, mul_one]
  · rw [show (0 : E3) = !₂[(0 : ℝ), 0, 0] by ext k; fin_cases k <;> simp, hyaxis,
      shrinkAngle_zero, Real.arcsin_zero, mul_zero, Circle.exp_zero, mul_one]
  · rw [hψ, collar_mem_lower]
  · rw [hψ, collar_mem_upper]
  · refine ⟨shrinkAngle x, ?_, mul_shrinkAngle_nonneg x, hxaxis x⟩
    exact (abs_shrinkAngle_lt x).trans (by linarith [Real.pi_gt_three])
  · refine ⟨σ * Real.arcsin (shrinkAngle y), ?_, ?_, hyaxis y⟩
    · have h1 : |σ| = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [hσ, h]
      rw [abs_mul, h1, one_mul]
      exact (abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩).trans_lt
        (by linarith [Real.pi_pos])
    · have h2 : σ * σ = 1 := by rcases Int.units_eq_one_or ε with h | h <;> simp [hσ, h]
      have h3 : 0 ≤ y * Real.arcsin (shrinkAngle y) := by
        rcases le_total 0 y with h | h
        · exact mul_nonneg h (Real.arcsin_nonneg.2
            (div_nonneg (Real.arctan_nonneg.2 h) (by norm_num)))
        · exact mul_nonneg_of_nonpos_of_nonpos h (Real.arcsin_nonpos.2
            (div_nonpos_of_nonpos_of_nonneg (Real.arctan_zero ▸ Real.arctan_mono h)
              (by norm_num)))
      calc (0 : ℝ) ≤ y * Real.arcsin (shrinkAngle y) := h3
        _ = _ := by linear_combination (-(y * Real.arcsin (shrinkAngle y))) * h2

/-- The two circles meet at the parameters `1` and `-1` alone. -/
theorem parameters_of_eq {s t : Circle} (h : equator 1 s = equator (Circle.exp (t : ℂ).im) t) :
    s = t ∧ (t = half ∨ t = 1) := by
  have hst : s = t := by simpa [angle_equator] using congrArg angle h
  have h2 : (1 : Circle) = Circle.exp (t : ℂ).im := congrArg Prod.snd h
  have him : (t : ℂ).im = 0 := by
    have hb := Complex.abs_im_le_norm (t : ℂ)
    rw [Circle.norm_coe] at hb
    refine eq_of_exp_eq (by rw [← h2, Circle.exp_zero]) ?_
    rw [sub_zero]
    linarith [Real.pi_gt_three]
  have hn := Circle.normSq_coe t
  rw [Complex.normSq_apply, him, mul_zero, add_zero] at hn
  refine ⟨hst, (mul_self_eq_one_iff.1 hn).symm.imp ?_ ?_⟩ <;> intro hre <;>
    refine Circle.ext (Complex.ext ?_ ?_) <;> simp [hre, him]

/-- With a basepoint off the circles the diagram is a pointed Heegaard diagram in general position
with a complex structure. -/
theorem isComplexHeegaardDiagram {z : AngleTorus} (hz : inclusion z ∈ offWaves 0 Complex.I) :
    IsComplexHeegaardDiagram SphereCircleModel.orientation 1 1 lower upper
      (fun i => inclusion ∘ curve 0 i) (fun i => inclusion ∘ curve Complex.I i)
      (fun _ => inclusion z) inclusion := by
  rw [funext (inclusion_comp_curve 0), funext (inclusion_comp_curve Complex.I)]
  refine ⟨isPointedHeegaardDiagram (by simp) hz, isSurfaceComplexStructure,
    isSmoothEmbedding_wave 0, isSmoothEmbedding_wave Complex.I, fun i j s t h => ?_⟩
  rw [wave_zero_and_I.1, wave_zero_and_I.2] at h ⊢
  obtain ⟨rfl, ht | ht⟩ := parameters_of_eq h
  · have e : s = Circle.exp 0 * half := by rw [Circle.exp_zero, one_mul, ht]
    rw [e]
    exact ⟨1, isHeegaardCrossing_circles (fun a => by simp) i j⟩
  · have e : s = Circle.exp π * half := by rw [half_mul_half, ht]
    rw [e]
    exact ⟨-1, isHeegaardCrossing_circles
      (fun a => by simp [← sub_eq_add_neg, Real.sin_pi_sub]) i j⟩

/-- Marked points with the given basepoint among them, an open set and a metric for nearly
symmetric structures. -/
theorem exists_data {z : AngleTorus} (hz : inclusion z ∈ offWaves 0 Complex.I) :
    ∃ (B : Set AngleTorus) (V : Set (SymmetricProductSpace AngleTorus 1))
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p),
      {z} ⊆ B ∧ MeetsEveryRegion (range ∘ curve 0) (range ∘ curve Complex.I) B ∧
        Disjoint (closure V) (torus (range ∘ curve 0) ∪ torus (range ∘ curve Complex.I)) ∧
        ∃ J, IsNearlySymmetric (range ∘ curve 0) (range ∘ curve Complex.I) B V g J := by
  refine Diag.exists_analyticData (isCurveFamily_curve 0) (isCurveFamily_curve Complex.I)
    (fun i j s t h => transverse (by simp) i j s t h) (finite_singleton _)
    (disjoint_singleton_left.2 fun h => ?_)
  obtain ⟨k, ⟨u, hu⟩ | ⟨u, hu⟩⟩ := mem_iUnion.1 h
  · exact hz.2 (Or.inl (mem_iUnion_of_mem k
      ⟨u, (congrFun (inclusion_comp_curve 0 k) u).symm.trans (congrArg inclusion hu)⟩))
  · exact hz.2 (Or.inr (mem_iUnion_of_mem k
      ⟨u, (congrFun (inclusion_comp_curve Complex.I k) u).symm.trans (congrArg inclusion hu)⟩))

/-- For a basepoint off the circles, the genus one diagram of `S² × S¹` with two generators, with
analytic data. -/
def diagram {z : AngleTorus} (hz : inclusion z ∈ offWaves 0 Complex.I) :
    AnalyticDiagram SphereCircleModel.orientation where
  genus := 1
  lowerBody := lower
  upperBody := upper
  Surface := AngleTorus
  nonemptySurface := ⟨z⟩
  inclusion := inclusion
  lower := curve 0
  upper := curve Complex.I
  basepoint := z
  isDiagram := isComplexHeegaardDiagram hz
  sphere_eq_const _ _ hu hv huv _ := TorusSphereMaps.sphere_eq_const hu hv huv
  marked := (exists_data hz).choose
  nearDiagonal := (exists_data hz).choose_spec.choose
  metric := (exists_data hz).choose_spec.choose_spec.choose
  exists_isNearlySymmetric := (exists_data hz).choose_spec.choose_spec.choose_spec.2.2.2
  meetsEveryRegion := (exists_data hz).choose_spec.choose_spec.choose_spec.2.1
  basepoint_mem_marked := (exists_data hz).choose_spec.choose_spec.choose_spec.1 rfl
  disjoint_closure := (exists_data hz).choose_spec.choose_spec.choose_spec.2.2.1

end SphereCircleWaves

end FloerAnalysis
