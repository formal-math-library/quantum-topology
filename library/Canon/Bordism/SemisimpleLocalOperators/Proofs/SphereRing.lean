/-
Polar coordinates about a sphere in the product of a closed 3-manifold with the circle.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SpherePants
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereTube
import Canon.Bordism.SemisimpleLocalOperators.Proofs.Drawn
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Bordism.ProdCollar
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The ring about a band of spheres

A band of spheres in a closed 3-manifold `K` gives in `K × S¹` the band times the circle, which is
`S²` times a plane without its origin.  In this ring the tube about the middle sphere is the
complex exponential.

## Main definitions

* `RefinedNotions.planeExp`: the complex exponential of the plane.
* `RefinedNotions.polar e`, `RefinedNotions.ringBand β e`: the two bands over a copy of `S² × S¹`.
* `RefinedNotions.ringMap β`: the ring.

## Main results

* `RefinedNotions.isBand_polar`, `RefinedNotions.isBand_ringBand`: they are bands.
* `RefinedNotions.ringMap_spec`, `RefinedNotions.ringMap_injOn`: the ring is an embedding off the axis.
* `RefinedNotions.ringMap_planeExp`: the tube in the ring.
-/

open Set Function Filter Topology BordismB BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- The complex exponential as a map of the plane. -/
def planeExp (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (Complex.exp (Complex.orthonormalBasisOneI.repr.symm v))

/-- The complex number of a point of the plane. -/
theorem repr_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    Complex.orthonormalBasisOneI.repr.symm v = v 0 + v 1 * Complex.I := by
  refine Complex.orthonormalBasisOneI.repr.injective ?_
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI]

/-- The exponential in polar coordinates. -/
theorem planeExp_eq (v : EuclideanSpace ℝ (Fin 2)) :
    planeExp v = Real.exp (v 0) • Complex.orthonormalBasisOneI.repr (Circle.exp (v 1) : ℂ) := by
  rw [planeExp, repr_symm_apply, Complex.exp_add, ← map_smul, Circle.coe_exp, Complex.real_smul,
    Complex.ofReal_exp]

/-- The norm of the exponential. -/
theorem norm_planeExp (v : EuclideanSpace ℝ (Fin 2)) : ‖planeExp v‖ = Real.exp (v 0) := by
  rw [planeExp_eq, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
    Real.norm_eq_abs, Real.abs_exp]

/-- The exponential is one-to-one on a strip. -/
theorem planeExp_injOn {v w : EuclideanSpace ℝ (Fin 2)} (hv : |v 1| < Real.pi)
    (hw : |w 1| < Real.pi) (h : planeExp v = planeExp w) : v = w := by
  have e := Complex.orthonormalBasisOneI.repr.injective h
  have him : ∀ u : EuclideanSpace ℝ (Fin 2),
      (Complex.orthonormalBasisOneI.repr.symm u).im = u 1 := fun u => by
    rw [repr_symm_apply]
    simp
  refine Complex.orthonormalBasisOneI.repr.symm.injective
    (Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ e) <;> rw [him]
  exacts [(abs_lt.1 hv).1, (abs_lt.1 hv).2.le, (abs_lt.1 hw).1, (abs_lt.1 hw).2.le]

/-- The exponential of the plane is a local diffeomorphism which preserves orientation. -/
theorem planeExp_spec (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ planeExp v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        planeExp v := by
  set z := Complex.orthonormalBasisOneI.repr.symm v with hz
  let r : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hs : ContDiff ℝ ∞ planeExp :=
    r.contDiff.comp ((Complex.contDiff_exp (𝕜 := ℝ)).comp r.symm.contDiff)
  let L : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp z)).restrictScalars ℝ
  have hd : HasFDerivAt planeExp
      ((r : ℂ →L[ℝ] _).comp (L.comp (r.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))) v :=
    r.hasFDerivAt.comp v (HasFDerivAt.comp v
      ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ) r.symm.hasFDerivAt)
  have hdet : 0 < (fderiv ℝ planeExp v).det := by
    rw [hd.fderiv]
    have e : ((r : ℂ →L[ℝ] _).comp (L.comp (r.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))).det =
        LinearMap.det (Algebra.lmul ℝ ℂ (Complex.exp z)) := by
      rw [← LinearMap.det_conj (Algebra.lmul ℝ ℂ (Complex.exp z)) r.toLinearEquiv]
      refine congrArg LinearMap.det (LinearMap.ext fun w => ?_)
      show r (r.symm w • Complex.exp z) = r (Complex.exp z * r.symm w)
      rw [smul_eq_mul, mul_comm]
    rw [e, ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.2 (Complex.exp_ne_zero z)
  have hp := Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 hdet
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hs.contMDiff.contMDiffAt) ?_, hp⟩
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero (fderiv ℝ planeExp v).toLinearMap hdet.ne').bijective

variable {Y K : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}

/-- Polar coordinates of `S² × ℝ²`, with the logarithm of the radius. -/
def polar (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (p : ℝ × Y.carrier) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  ((e p.2).1, Real.exp p.1 • Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ))

/-- The radius in polar coordinates. -/
theorem norm_polar (p : ℝ × Y.carrier) : ‖(polar e p).2‖ = Real.exp p.1 := by
  show ‖Real.exp p.1 • Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ)‖ = _
  rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    Real.abs_exp]

/-- Polar coordinates cover the points off the axis. -/
theorem exists_polar_eq (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : ∃ p, polar e p = q := by
  have hn : 0 < ‖q.2‖ := norm_pos_iff.2 hq
  set w := Complex.orthonormalBasisOneI.repr.symm q.2 with hw
  have hwn : ‖w‖ = ‖q.2‖ := LinearIsometryEquiv.norm_map _ _
  refine ⟨(Real.log ‖q.2‖, e.symm (q.1, Circle.exp w.arg)), Prod.ext ?_ ?_⟩
  · exact (congrArg Prod.fst (e.apply_symm_apply (q.1, Circle.exp w.arg)) :)
  · show Real.exp (Real.log ‖q.2‖) • Complex.orthonormalBasisOneI.repr
      ((e (e.symm (q.1, Circle.exp w.arg))).2 : ℂ) = q.2
    rw [e.apply_symm_apply, Real.exp_log hn, ← map_smul, Circle.coe_exp, Complex.real_smul, ← hwn,
      Complex.norm_mul_exp_arg_mul_I, hw, LinearIsometryEquiv.apply_symm_apply]

/-- **Polar coordinates form a band.** -/
theorem isBand_polar (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    IsBand ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2))
      (polar e) := by
  have hb : ∀ t₀ : ℝ, polar e = fun q : ℝ × Y.carrier => (tubeModel he).lift
      (hom 0 (Real.exp t₀)) ((tubeModel he).collar (Real.exp (q.1 - t₀) - 1, q.2)) := fun t₀ => by
    funext q
    show _ = Prod.map id (hom 0 (Real.exp t₀)) (tubeBand e (Real.exp (q.1 - t₀) - 1, q.2))
    rw [tubeBand_apply (by linarith [Real.exp_pos (q.1 - t₀)])]
    refine Prod.ext rfl ?_
    show _ = 0 + Real.exp t₀ • ((1 + (Real.exp (q.1 - t₀) - 1)) • _)
    rw [zero_add, smul_smul, add_sub_cancel, ← Real.exp_add, add_sub_cancel]
    rfl
  have hτ : ∀ t₀ : ℝ, HasDerivAt (fun t => Real.exp (t - t₀) - 1) 1 t₀ := fun t₀ => by
    simpa using (((hasDerivAt_id t₀).sub_const t₀).exp).sub_const 1
  have hs : ∀ t₀ : ℝ, ContDiff ℝ ∞ fun t => Real.exp (t - t₀) - 1 := fun t₀ =>
    (Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have h0 : ∀ t₀ : ℝ, |Real.exp (t₀ - t₀) - 1| < 1 / 2 := fun t₀ => by
    rw [sub_self, Real.exp_zero]
    norm_num
  refine ⟨fun p => ?_, fun p q h => ?_, fun p => ?_⟩
  · rw [hb p.1]
    exact (tubeModel he).isLocalDiffeomorphAt_band (isEmb_hom 0 (Real.exp_pos p.1)).1 (hs p.1)
      (hτ p.1) one_ne_zero (h0 p.1)
  · have h1 : p.1 = q.1 := Real.exp_injective (by rw [← norm_polar (e := e), h, norm_polar])
    refine Prod.ext h1 (e.injective (Prod.ext (congrArg Prod.fst h :) (Circle.ext ?_)))
    have h2 : Real.exp p.1 • Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ) =
        Real.exp q.1 • Complex.orthonormalBasisOneI.repr ((e q.2).2 : ℂ) := congrArg Prod.snd h
    rw [h1] at h2
    exact Complex.orthonormalBasisOneI.repr.injective
      (smul_right_injective _ (Real.exp_pos q.1).ne' h2)
  · have h1 := (tubeModel he).preservesAt_band_pos (p := p) (isEmb_hom 0 (Real.exp_pos p.1))
      (hτ p.1) one_pos (h0 p.1)
    rwa [← hb p.1] at h1

/-- The band of a closed 3-manifold times the circle. -/
def ringBand (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (p : ℝ × Y.carrier) :
    K.carrier × Circle :=
  (β (p.1, (e p.2).1), (e p.2).2)

/-- A band times the circle is a band. -/
theorem isBand_ringBand {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}
    (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    IsBand (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation)
      (ringBand β e) := by
  let A := prodAssocDiffeomorph 𝓘(ℝ, ℝ) ℝ (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (𝓡 1) Circle
  let g : (ℝ × Y.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 1))⟯
      (ℝ × (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) :=
    Manifold.prodCongrDiffeomorph (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞) e
  have hg : (Manifold.lineOrientation.prod Y.orientation).Preserves (Manifold.lineOrientation.prod
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation)) g :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) he
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).mdifferentiable (by simp)) (e.mdifferentiable (by simp))
  have hA := Manifold.Orientation.Preserves.diffeomorph_symm (f := A)
    (Manifold.Orientation.preserves_prodAssoc Manifold.lineOrientation
      (Manifold.sphereOrientation 2) Surface.circleOrientation)
  have hgA := hg.diffeomorph_trans hA
  have hm : ∀ q : (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × Circle,
      IsLocalDiffeomorphAt ((𝓘(ℝ, ℝ).prod (𝓡 2)).prod (𝓡 1)) ((𝓡 3).prod (𝓡 1)) ∞
        (Prod.map β (id : Circle → Circle)) q := fun q =>
    IsLocalDiffeomorphAt.prodMap (hβ.1 q.1) ((Diffeomorph.refl (𝓡 1) _ ∞).isLocalDiffeomorph q.2)
  refine ⟨fun p => IsLocalDiffeomorphAt.comp _ _ ((g.trans A.symm).isLocalDiffeomorph p) (hm _),
    fun p q h => ?_, fun p => ?_⟩
  · have h1 := hβ.2.1 (congrArg Prod.fst h)
    exact Prod.ext (congrArg Prod.fst h1 :)
      (e.injective (Prod.ext (congrArg Prod.snd h1) (congrArg Prod.snd h :)))
  · exact Manifold.Orientation.PreservesAt.comp (g := Prod.map β (id : Circle → Circle))
      (f := g.trans A.symm)
      (Manifold.Orientation.PreservesAt.prodMap (hβ.2.2 _)
        (Surface.circleOrientation.preservesAt_id _)
        ((hβ.1 _).mdifferentiableAt (by simp)) mdifferentiableAt_id) (hgA p)
      ((hm _).mdifferentiableAt (by simp)) ((g.trans A.symm).mdifferentiable (by simp) p)

/-- The ring `S² × (ℝ² - 0)` about a band times the circle: the logarithm of the radius is the
height in the band, moved by `4`. -/
def ringMap (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    K.carrier × Circle :=
  (β (Real.log ‖q.2‖ + 4, q.1),
    Circle.exp (Complex.orthonormalBasisOneI.repr.symm q.2).arg)

variable {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- The ring in polar coordinates. -/
theorem ringMap_polar (t : ℝ) (y : Y.carrier) :
    ringMap β (polar e (t, y)) = ringBand β e (t + 4, y) := by
  refine Prod.ext ?_ ?_
  · show β (Real.log ‖(polar e (t, y)).2‖ + 4, (e y).1) = _
    rw [norm_polar, Real.log_exp]
    rfl
  · show Circle.exp (Complex.orthonormalBasisOneI.repr.symm (Real.exp t •
      Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))).arg = (e y).2
    rw [← map_smul, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul,
      Complex.arg_real_mul _ (Real.exp_pos t), Circle.exp_arg]

/-- The tube in the ring is the exponential. -/
theorem ringMap_planeExp (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ringMap β (x, hom 0 (Real.exp (-4)) (planeExp v)) = sphereTube β (x, v) := by
  refine Prod.ext ?_ ?_
  · show β (Real.log ‖hom 0 (Real.exp (-4)) (planeExp v)‖ + 4, x) = β (v 0, x)
    rw [hom, zero_add, norm_smul, norm_planeExp, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add,
      Real.log_exp]
    congr 2
    ring
  · show Circle.exp (Complex.orthonormalBasisOneI.repr.symm
      (hom 0 (Real.exp (-4)) (planeExp v))).arg = Circle.exp (v 1)
    rw [hom, zero_add, planeExp_eq, ← map_smul, ← map_smul, LinearIsometryEquiv.symm_apply_apply,
      Complex.real_smul, Complex.real_smul, Complex.arg_real_mul _ (Real.exp_pos _),
      Complex.arg_real_mul _ (Real.exp_pos _), Circle.exp_arg]

/-- The ring is an orientation-preserving local diffeomorphism off the axis. -/
theorem ringMap_spec (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ (ringMap β) q ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
        (K.orientation.prod Surface.circleOrientation) (ringMap β) q := by
  obtain ⟨p, rfl⟩ := exists_polar_eq e hq
  have hp := isBand_polar he
  have hr := isBand_ringBand hβ he
  have hs : ∀ t, HasDerivAt (fun t : ℝ => t + 4) 1 t := fun t => (hasDerivAt_id t).add_const 4
  have hS : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map (fun t : ℝ => t + 4) (id : Y.carrier → Y.carrier)) p :=
    IsLocalDiffeomorphAt.prodMap (RoundModel.lineMap_spec (contDiff_id.add contDiff_const)
      (hs p.1) one_ne_zero) ((Diffeomorph.refl (𝓡 3) _ ∞).isLocalDiffeomorph p.2)
  have e1 : ringMap β ∘ polar e = ringBand β e ∘ Prod.map (fun t : ℝ => t + 4) id :=
    funext fun p => ringMap_polar p.1 p.2
  have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ (ringMap β)
      (polar e p) := Manifold.isLocalDiffeomorphAt_of_comp_right (j := polar e) (w := p)
    (hp.1 p) (by rw [e1]; exact hS.comp _ _ (hr.1 _))
  refine ⟨h1, Manifold.Orientation.PreservesAt.of_comp_right (j := polar e) (w := p) (hp.2.2 p) ?_
    (h1.mdifferentiableAt (by simp)) ((hp.1 p).mdifferentiableAt (by simp))⟩
  rw [e1]
  exact Manifold.Orientation.PreservesAt.comp (hr.2.2 _) (Manifold.Orientation.PreservesAt.prodMap
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hs p.1) one_pos _)
    (Y.orientation.preservesAt_id p.2) (hs p.1).differentiableAt.mdifferentiableAt
    mdifferentiableAt_id) ((hr.1 _).mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))

/-- The ring is one-to-one off the axis. -/
theorem ringMap_injOn (hβ : IsSphereBand K β) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :
    InjOn (ringMap β) {q | q.2 ≠ 0} := by
  intro q hq q' hq' h
  obtain ⟨p, rfl⟩ := exists_polar_eq e hq
  obtain ⟨p', rfl⟩ := exists_polar_eq e hq'
  rw [show p = (p.1, p.2) from rfl, show p' = (p'.1, p'.2) from rfl, ringMap_polar,
    ringMap_polar] at h
  have h1 := hβ.2.1 (congrArg Prod.fst h)
  have h2 : p.1 = p'.1 := add_right_cancel (congrArg Prod.fst h1 :)
  have h3 : p.2 = p'.2 := e.injective (Prod.ext (congrArg Prod.snd h1 :) (congrArg Prod.snd h :))
  rw [Prod.ext h2 h3]

end RefinedNotions
