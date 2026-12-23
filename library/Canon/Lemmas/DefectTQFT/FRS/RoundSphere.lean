import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.CGP.SphereFrame
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.RibbonGraph.Boundary
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# The round sphere in space written as triples

The radial projection of space without its origin onto the sphere `S²` is smooth, and it sends
two vectors at a point to a positive frame when the determinant of the point and the two vectors is
positive.

## Main definitions

* `DefectTQFT.RoundSphere.toE3`: a triple as a vector of `EuclideanSpace ℝ (Fin 3)`.
* `DefectTQFT.RoundSphere.ofSpace`: the radial projection onto the sphere.
-/

open scoped Manifold ContDiff Topology
open BordismB

noncomputable section

namespace DefectTQFT.RoundSphere

/-- The carrier of the round sphere. -/
abbrev S2 : Type := (ClosedOrientedManifold.sphere 2).carrier

/-- The triple `(x, y, z)` as a vector of `EuclideanSpace ℝ (Fin 3)`. -/
def toE3 : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp }

theorem toE3_apply (p : ℝ × ℝ × ℝ) : toE3 p = WithLp.toLp 2 ![p.1, p.2.1, p.2.2] := rfl

/-- The squared length of a triple. -/
def sqLength (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2

theorem norm_toE3 (p : ℝ × ℝ × ℝ) : ‖toE3 p‖ = Real.sqrt (sqLength p) := by
  simp [EuclideanSpace.norm_eq, toE3_apply, Fin.sum_univ_three, sqLength]

open Classical in
/-- The radial projection onto the sphere, with the origin sent to `(0, 0, 1)`. -/
def ofSpace (p : ℝ × ℝ × ℝ) : S2 :=
  (⟨if 0 < sqLength p then (Real.sqrt (sqLength p))⁻¹ • toE3 p else toE3 (0, 0, 1), by
    rw [mem_sphere_zero_iff_norm]
    split_ifs with h
    · rw [norm_smul, norm_toE3, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
        inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']
    · simp [norm_toE3, sqLength]⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem val_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    (ofSpace p).1 = (Real.sqrt (sqLength p))⁻¹ • toE3 p := if_pos hp

theorem val_ofSpace_of_sqLength {p : ℝ × ℝ × ℝ} (hp : sqLength p = 1) :
    (ofSpace p).1 = toE3 p := by
  rw [val_ofSpace (by rw [hp]; exact one_pos), hp]
  simp

theorem toE3_injective : Function.Injective toE3 := fun p q h => by
  have h' := congrArg WithLp.ofLp h
  simp only [toE3_apply] at h'
  exact Prod.ext (congrFun h' 0) (Prod.ext (congrFun h' 1) (congrFun h' 2))

/-- The radial projection is injective on the unit sphere. -/
theorem ofSpace_injOn {p q : ℝ × ℝ × ℝ} (hp : sqLength p = 1) (hq : sqLength q = 1)
    (h : ofSpace p = ofSpace q) : p = q :=
  toE3_injective (by rw [← val_ofSpace_of_sqLength hp, h, val_ofSpace_of_sqLength hq])

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem isOpen_sqLength_pos : IsOpen {p : ℝ × ℝ × ℝ | 0 < sqLength p} :=
  isOpen_lt continuous_const (by unfold sqLength; fun_prop)

/-- The radial projection is smooth away from the origin. -/
theorem contMDiffAt_ofSpace {p : ℝ × ℝ × ℝ} (hp : 0 < sqLength p) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ ofSpace p := by
  let U : TopologicalSpace.Opens (ℝ × ℝ × ℝ) := ⟨_, isOpen_sqLength_pos⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : U => (Real.sqrt (sqLength q.1))⁻¹ • toE3 q.1) := by
    intro q
    have hq : 0 < sqLength q.1 := q.2
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ × ℝ => (Real.sqrt (sqLength r))⁻¹ • toE3 r) q.1 := by
      refine ContDiffAt.smul ((ContDiffAt.sqrt ?_ hq.ne').inv (Real.sqrt_pos.2 hq).ne')
        toE3.contDiff.contDiffAt
      unfold sqLength
      fun_prop
    exact h1.contMDiffAt.comp q (contMDiff_subtype_val q)
  have hmem : ∀ q : U,
      (Real.sqrt (sqLength q.1))⁻¹ • toE3 q.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun q => val_ofSpace q.2 ▸ (ofSpace q.1).2
  have h : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun q : U => ofSpace q.1) := by
    have he : (fun q : U => ofSpace q.1) = Set.codRestrict _ _ hmem :=
      funext fun q => Subtype.ext (val_ofSpace q.2)
    rw [he]
    exact hg.codRestrict_sphere (n := 2) hmem
  exact contMDiffAt_subtype_iff.1 (h ⟨p, hp⟩)

/-- Away from the origin the differential of the radial projection is the division by the length,
up to a multiple of the point. -/
theorem spaceVector_mfderiv_ofSpace {q v : ℝ × ℝ × ℝ} (hq : 0 < sqLength q) :
    CGP.spaceVector (ofSpace q) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v) =
      toE3 ((Real.sqrt (sqLength q))⁻¹ • v -
        ((q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2) /
          (Real.sqrt (sqLength q) * sqLength q)) • q) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q :=
    (contMDiffAt_ofSpace hq).mdifferentiableAt (by simp)
  refine (Manifold.fderiv_coe_sphere_comp_apply 2 (f := ofSpace) hd v).symm.trans ?_
  obtain ⟨L, hL, hLv⟩ : ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt sqLength L q ∧
      L v = 2 * (q.1 * v.1 + q.2.1 * v.2.1 + q.2.2 * v.2.2) := by
    have h1 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) q :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
      hasFDerivAt_snd.fst
    have h3 : HasFDerivAt (fun r : ℝ × ℝ × ℝ => r.2.2)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
      hasFDerivAt_snd.snd
    refine ⟨_, ((h1.pow 2).add (h2.pow 2)).add (h3.pow 2), ?_⟩
    simp
    ring
  have hinv := (hasDerivAt_inv (Real.sqrt_pos.2 hq).ne').comp_hasFDerivAt q (hL.sqrt hq.ne')
  have hs := hinv.smul toE3.hasFDerivAt
  have he : (fun r => ((ofSpace r).1 : EuclideanSpace ℝ (Fin 3))) =ᶠ[𝓝 q]
      fun r => (Real.sqrt (sqLength r))⁻¹ • toE3 r :=
    (isOpen_sqLength_pos.eventually_mem hq).mono fun r hr => val_ofSpace hr
  rw [he.fderiv_eq, (show HasFDerivAt (fun r => (Real.sqrt (sqLength r))⁻¹ • toE3 r) _ q from
    hs).fderiv, map_sub, map_smul, map_smul]
  simp [hLv]
  rw [Real.sq_sqrt hq.le]
  field_simp
  module

/-- Two vectors at a point of space with positive determinant after the point go to a positive
basis of the oriented sphere. -/
theorem positive_basis_ofSpace {q v w : ℝ × ℝ × ℝ} (hq : 0 < sqLength q)
    (h : 0 < RibbonGraphB.det3 q v w) :
    ∃ (hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)
      (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡 2) (ofSpace q))),
      (∀ i, b i = ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q w] (Fin.cast hn i)) ∧
      b.orientation = (ClosedOrientedManifold.sphere 2).orientation.toFun (ofSpace q) := by
  set r := (Real.sqrt (sqLength q))⁻¹ with hrdef
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hq)
  set dv : TangentSpace (𝓡 2) (ofSpace q) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q v
  set dw : TangentSpace (𝓡 2) (ofSpace q) := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q w
  obtain ⟨a, hsv⟩ : ∃ a : ℝ, CGP.spaceVector _ dv = toE3 (r • v - a • q) :=
    ⟨_, spaceVector_mfderiv_ofSpace hq⟩
  obtain ⟨c, hsw⟩ : ∃ c : ℝ, CGP.spaceVector _ dw = toE3 (r • w - c • q) :=
    ⟨_, spaceVector_mfderiv_ofSpace hq⟩
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hdet : RibbonGraphB.det3 (r • q) (r • v - a • q) (r • w - c • q) =
      r ^ 3 * RibbonGraphB.det3 q v w := by
    simp only [RibbonGraphB.det3, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have hpos : 0 < RibbonGraphB.det3 (r • q) (r • v - a • q) (r • w - c • q) := by
    rw [hdet]; positivity
  have hli : LinearIndependent ℝ ![dv, dw] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h0 := congrArg (CGP.spaceVector _) hst
    rw [map_add, map_smul, map_smul, map_zero, hsv, hsw, ← map_smul, ← map_smul, ← map_add,
      ← map_zero toE3] at h0
    have h1 := toE3_injective h0
    simp only [RibbonGraphB.det3] at hpos
    generalize r • v - a • q = x at h1 hpos
    generalize r • w - c • q = y at h1 hpos
    generalize r • q = z at hpos
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1
    obtain ⟨e1, e2, e3⟩ := h1
    constructor
    · have : s * (z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) - z.2.1 * (x.1 * y.2.2 - x.2.2 * y.1) +
          z.2.2 * (x.1 * y.2.1 - x.2.1 * y.1)) = 0 := by
        linear_combination (z.2.2 * y.2.1 - z.2.1 * y.2.2) * e1 +
          (z.1 * y.2.2 - z.2.2 * y.1) * e2 + (z.2.1 * y.1 - z.1 * y.2.1) * e3
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
    · have : t * (z.1 * (x.2.1 * y.2.2 - x.2.2 * y.2.1) - z.2.1 * (x.1 * y.2.2 - x.2.2 * y.1) +
          z.2.2 * (x.1 * y.2.1 - x.2.1 * y.1)) = 0 := by
        linear_combination (z.2.1 * x.2.2 - z.2.2 * x.2.1) * e1 +
          (z.2.2 * x.1 - z.1 * x.2.2) * e2 + (z.1 * x.2.1 - z.2.1 * x.1) * e3
      exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace (𝓡 2) (ofSpace q)) := by
    rw [Fintype.card_fin]
    exact hn.symm
  let b := (basisOfLinearIndependentOfCardEqFinrank hli hcard).reindex (finCongr hn.symm)
  have hb : ∀ i, b i = ![dv, dw] (Fin.cast hn i) := fun i => by simp [b]
  refine ⟨hn, b, hb, (Manifold.basis_orientation_eq_sphereOrientation_iff 2 _ b).2 ?_⟩
  have hfun : (Fin.cons ((ofSpace q).1 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
      CGP.spaceVector (ofSpace q) (b (finCongr finrank_euclideanSpace_fin.symm j))) =
        ![toE3 (r • q), toE3 (r • v - a • q), toE3 (r • w - c • q)] := by
    refine funext (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0)))
    · exact (val_ofSpace hq).trans (map_smul _ _ _).symm
    · simpa [hb] using hsv
    · change CGP.spaceVector _ (b _) = _
      rw [hb]
      exact hsw
  refine lt_of_lt_of_eq hpos (Eq.trans ?_ (congrArg _ hfun).symm)
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, toE3_apply, RibbonGraphB.det3]
  ring

end DefectTQFT.RoundSphere

end
