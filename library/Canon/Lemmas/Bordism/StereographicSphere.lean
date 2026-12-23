/-
The 2-sphere as the one-point compactification of the oriented plane.
-/
import Canon.Surface.PieceChart
import Canon.Bordism.Extended
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Surface.CircleDomain
import Canon.Lemmas.Topology.OrientationPreserving
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The Riemann sphere as a closed oriented surface

The inverse stereographic projection from the south pole is a homeomorphism of `ℂ ∪ {∞}` onto
the unit sphere of `ℝ³` which preserves orientation at every point of `ℂ`, for the usual
orientation of `ℂ` and the outward normal orientation of the sphere.

## Main results

* `BordismB.StereoSphere.model` and `BordismB.StereoSphere.preservesOrientationAt_model`.
* `BordismB.StereoSphere.extended`: the sphere as an extended surface.
* `Surface.preservesOrientationAt_of_preservesAt`: a criterion by the derivative.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Surface

open CircleDomain (planeEquiv)

/-- A map of the plane, read through the inverse of its derivative, preserves orientation. -/
theorem isOrientationPreservingAt_of_hasFDerivAt
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {z : ℂ}
    {L' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hφ : HasFDerivAt φ L' (planeEquiv z)) (hL : ∀ v, L v = L' v)
    (hcont : ∀ᶠ v in 𝓝 (planeEquiv z), ContinuousAt φ v) :
    IsOrientationPreservingAt
      (fun w => (planeEquiv.toLinearEquiv.trans L).symm (φ (planeEquiv w))) z := by
  set B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    ((planeEquiv.toLinearEquiv.trans L).symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) with hB
  change IsOrientationPreservingAt (fun w => B (φ (planeEquiv w))) z
  have hg : HasFDerivAt (fun w => B (φ (planeEquiv w))) (ContinuousLinearMap.id ℝ ℂ) z := by
    refine (B.hasFDerivAt.comp z (hφ.comp z planeEquiv.hasFDerivAt)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    change (planeEquiv.toLinearEquiv.trans L).symm (L' (planeEquiv u)) = u
    rw [← hL]
    exact (planeEquiv.toLinearEquiv.trans L).symm_apply_apply u
  have hc : ∀ᶠ w in 𝓝 z, ContinuousAt (fun w => B (φ (planeEquiv w))) w := by
    filter_upwards [planeEquiv.continuous.continuousAt.eventually hcont] with w hw
    exact B.continuous.continuousAt.comp (hw.comp planeEquiv.continuous.continuousAt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.and ((hg.isLittleO.def (one_half_pos (α := ℝ)))))
  refine isOrientationPreservingAt_of_segment hε
    (fun w hw => (hball hw).1.continuousWithinAt) fun t ht y hy h0 => ?_
  have h1 := (hball hy.1).2
  simp only [ContinuousLinearMap.id_apply] at h1
  set a := B (φ (planeEquiv y)) - B (φ (planeEquiv z))
  have h2 : y - z = -((1 - t) • (a - (y - z))) := by
    rw [← sub_eq_zero, ← h0, smul_sub, sub_smul 1 t (y - z), one_smul]
    abel
  have h3 := congrArg norm h2
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])] at h3
  have h4 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.2)
  nlinarith [ht.1, norm_nonneg (a - (y - z))]

/-- A map of the oriented Euclidean plane which preserves orientation by its derivative at a
point preserves orientation there as a map of `ℂ`. -/
theorem preservesOrientationAt_of_preservesAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {o : Manifold.Orientation (𝓡 2) M} {f : EuclideanSpace ℝ (Fin 2) → M} (hc : Continuous f)
    {z : ℂ} (hf : MDifferentiableAt (𝓡 2) (𝓡 2) f (planeEquiv z))
    (h : (Manifold.Orientation.euclidean 2).PreservesAt o f (planeEquiv z)) :
    PreservesOrientationAt o (f ∘ planeEquiv) z := by
  obtain ⟨A₀, hA₀, hor⟩ := h
  let A : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (f (planeEquiv z)) :=
    planeEquiv.toLinearEquiv.trans A₀
  refine ⟨A, ?_, ?_⟩
  · refine Eq.trans ?_ hor
    simp only [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel, Complex.orientation,
      ← Basis.orientation_map, ← Basis.orientation_reindex]
    erw [← Basis.orientation_map]
    congr 1
    ext i
    erw [Basis.reindex_apply, Basis.map_apply, Basis.map_apply, Basis.reindex_apply]
    have hP : ∀ j, planeEquiv (Complex.basisOneI j) =
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j := fun j => by
      ext k
      fin_cases j <;> fin_cases k <;>
        simp [planeEquiv, Complex.orthonormalBasisOneI_repr_apply]
    exact congrArg A₀ ((hP _).trans (congrArg _ (Fin.ext rfl)))
  · let p := planeEquiv z
    have hd : HasFDerivAt (fun v => extChartAt (𝓡 2) (f p) (f v))
        (mfderiv (𝓡 2) (𝓡 2) f p) p := by
      have := hf.hasMFDerivAt.2
      refine hasFDerivWithinAt_univ.1 ?_
      simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using this
    refine isOrientationPreservingAt_of_hasFDerivAt (φ := fun v => extChartAt (𝓡 2) (f p) (f v))
      A₀ hd hA₀ ?_
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡 2) (f p))] with v hv
    refine ContinuousAt.comp (g := extChartAt (𝓡 2) (f p)) ?_ hc.continuousAt
    exact continuousAt_extChartAt' hv

end Surface

namespace BordismB.StereoSphere

/-- The vector `(2x, 2y, 1 - x² - y²) / (1 + x² + y²)`. -/
def vec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (1 + v 0 ^ 2 + v 1 ^ 2)⁻¹ • !₂[2 * v 0, 2 * v 1, 1 - v 0 ^ 2 - v 1 ^ 2]

theorem norm_vec (v : EuclideanSpace ℝ (Fin 2)) : ‖vec v‖ = 1 := by
  have h : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp [vec]
  field_simp
  ring

/-- The inverse stereographic projection from the south pole. -/
def proj (v : EuclideanSpace ℝ (Fin 2)) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨vec v, by simp [norm_vec]⟩

theorem contDiff_vec : ContDiff ℝ ∞ vec := by
  unfold vec
  have h1 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => 1 + v 0 ^ 2 + v 1 ^ 2 := by fun_prop
  refine ContDiff.smul (h1.inv fun v => ne_of_gt (by positivity)) ?_
  exact contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop

theorem continuous_proj : Continuous proj :=
  contDiff_vec.continuous.subtype_mk _

theorem contMDiff_proj : ContMDiff (𝓡 2) (𝓡 2) ∞ proj := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact contDiff_vec.contMDiff.codRestrict_sphere _

/-- The south pole. -/
def pole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨!₂[0, 0, -1], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]⟩

theorem proj_ne_pole (v : EuclideanSpace ℝ (Fin 2)) : proj v ≠ pole := fun h => by
  have h2 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
    (p : EuclideanSpace ℝ (Fin 3)) 2) h
  have hp : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  simp [proj, vec, pole] at h2
  field_simp at h2
  linarith

theorem one_add_pos {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ≠ pole) :
    0 < 1 + (p : EuclideanSpace ℝ (Fin 3)) 2 := by
  have hn := (EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))).symm
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_three] at hn
  by_contra h
  refine hp (Subtype.ext ?_)
  have h2 : (p : EuclideanSpace ℝ (Fin 3)) 2 = -1 := by nlinarith
  have h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by nlinarith
  have h1 : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by nlinarith
  ext i
  fin_cases i <;> simp [pole, h0, h1, h2]

/-- The stereographic projection from the south pole. -/
def unproj (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[p 0 / (1 + p 2), p 1 / (1 + p 2)]

theorem unproj_vec (v : EuclideanSpace ℝ (Fin 2)) : unproj (vec v) = v := by
  have hp : 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  ext i
  fin_cases i <;> simp [unproj, vec] <;> field_simp <;> ring

theorem vec_unproj {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ≠ pole) :
    vec (unproj p) = p := by
  have h := one_add_pos hp
  have hn := (EuclideanSpace.real_norm_sq_eq (p : EuclideanSpace ℝ (Fin 3))).symm
  rw [mem_sphere_zero_iff_norm.1 p.2, Fin.sum_univ_three] at hn
  set a := (p : EuclideanSpace ℝ (Fin 3)) 0
  set b := (p : EuclideanSpace ℝ (Fin 3)) 1
  set c := (p : EuclideanSpace ℝ (Fin 3)) 2
  have e : 1 + (a / (1 + c)) ^ 2 + (b / (1 + c)) ^ 2 = 2 / (1 + c) := by
    field_simp
    linarith
  have e' : 1 - (a / (1 + c)) ^ 2 - (b / (1 + c)) ^ 2 = 2 * c / (1 + c) := by
    field_simp
    linarith
  ext i
  fin_cases i <;> simp [unproj, vec, a, b, c, e, e'] <;>
    field_simp [show 1 + (p : EuclideanSpace ℝ (Fin 3)) 2 ≠ 0 from h.ne']

/-- The plane is homeomorphic to the sphere without the south pole. -/
def punctured : EuclideanSpace ℝ (Fin 2) ≃ₜ ({pole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    where
  toFun v := ⟨proj v, proj_ne_pole v⟩
  invFun p := unproj p.1
  left_inv v := unproj_vec v
  right_inv p := Subtype.ext (Subtype.ext (vec_unproj p.2))
  continuous_toFun := continuous_proj.subtype_mk _
  continuous_invFun := by
    have h : ∀ i : Fin 3, Continuous fun p : ({pole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        => (p.1 : EuclideanSpace ℝ (Fin 3)) i := fun i => by fun_prop
    refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
    fin_cases i <;>
      exact (h _).div (continuous_const.add (h 2)) fun p => (one_add_pos p.2).ne'

/-- The map of `ℂ` into the sphere. -/
def finite : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  proj ∘ Surface.CircleDomain.planeEquiv

theorem isEmbedding_finite : Topology.IsEmbedding finite :=
  (Topology.IsEmbedding.subtypeVal.comp punctured.isEmbedding).comp
    Surface.CircleDomain.planeEquiv.toHomeomorph.isEmbedding

theorem range_finite : range finite = {pole}ᶜ := by
  rw [finite, Surface.CircleDomain.planeEquiv.surjective.range_comp]
  ext p
  exact ⟨by rintro ⟨v, rfl⟩; exact proj_ne_pole v,
    fun hp => ⟨unproj p, Subtype.ext (vec_unproj hp)⟩⟩

/-- The sphere as the one-point compactification of `ℂ`. -/
def model : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  OnePoint.equivOfIsEmbeddingOfRangeEq pole finite isEmbedding_finite range_finite

theorem model_coe (z : ℂ) : model (z : OnePoint ℂ) = finite z :=
  rfl

/-- The directional derivative of `vec`. -/
theorem fderiv_vec (v : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    fderiv ℝ vec v (EuclideanSpace.single j 1) =
      ((1 + v 0 ^ 2 + v 1 ^ 2)⁻¹ ^ 2) •
        ![!₂[2 * (1 + v 1 ^ 2 - v 0 ^ 2), -(4 * v 0 * v 1), -(4 * v 0)],
          !₂[-(4 * v 0 * v 1), 2 * (1 + v 0 ^ 2 - v 1 ^ 2), -(4 * v 1)]] j := by
  have hdiff := contDiff_vec.differentiable (by simp) v
  have h1 := HasFDerivAt.hasLineDerivAt hdiff.hasFDerivAt (EuclideanSpace.single j (1 : ℝ))
  refine HasDerivAt.unique h1 ?_
  have hp : 1 + v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hid := hasDerivAt_id (0 : ℝ)
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (f := fun t => EuclideanSpace.equiv (Fin 3) ℝ (vec (v + t • EuclideanSpace.single j 1)))
    (f' := EuclideanSpace.equiv (Fin 3) ℝ _) (hasDerivAt_pi.2 fun i => ?_) |>.congr_deriv
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply _)
  fin_cases j <;> fin_cases i <;> simp [vec]
  · refine ((((((hid.const_add (v 0)).pow 2).const_add 1).add_const (v 1 ^ 2)).inv
      (by simpa using hp)).mul ((hid.const_add (v 0)).const_mul 2)).congr_deriv ?_
    simp; field_simp; ring
  · refine ((((((hid.const_add (v 0)).pow 2).const_add 1).add_const (v 1 ^ 2)).inv
      (by simpa using hp)).mul_const (2 * v 1)).congr_deriv ?_
    simp; field_simp; ring
  · refine ((((((hid.const_add (v 0)).pow 2).const_add 1).add_const (v 1 ^ 2)).inv
      (by simpa using hp)).mul
        ((((hid.const_add (v 0)).pow 2).const_sub 1).sub_const (v 1 ^ 2))).congr_deriv ?_
    simp; field_simp; ring
  · refine (((((hid.const_add (v 1)).pow 2).const_add (1 + v 0 ^ 2)).inv
      (by simpa using hp)).mul_const (2 * v 0)).congr_deriv ?_
    simp; field_simp; ring
  · refine (((((hid.const_add (v 1)).pow 2).const_add (1 + v 0 ^ 2)).inv
      (by simpa using hp)).mul ((hid.const_add (v 1)).const_mul 2)).congr_deriv ?_
    simp; field_simp; ring
  · refine (((((hid.const_add (v 1)).pow 2).const_add (1 + v 0 ^ 2)).inv
      (by simpa using hp)).mul
        (((hid.const_add (v 1)).pow 2).const_sub (1 - v 0 ^ 2))).congr_deriv ?_
    simp; field_simp; ring

theorem preservesAt_proj (v : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.sphereOrientation 2) proj v := by
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 2
    (contMDiff_proj.mdifferentiableAt (by simp))]
  have e : (fun y => (proj y : EuclideanSpace ℝ (Fin 3))) = vec := rfl
  have hfam : (fun j : Fin 2 => fderiv ℝ (fun y => (proj y : EuclideanSpace ℝ (Fin 3))) v
      (EuclideanSpace.single j 1)) = fun j => _ := funext fun j => (congrArg (fun F =>
        fderiv ℝ F v (EuclideanSpace.single j 1)) e).trans (fderiv_vec v j)
  erw [hfam]
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_zero, Fin.cons_succ]
  simp [proj, vec]
  have hp : 0 < 1 + v 0 ^ 2 + v 1 ^ 2 := by positivity
  field_simp
  nlinarith [pow_pos hp 3]

/-- The model preserves orientation at every finite point. -/
theorem preservesOrientationAt_model (z : ℂ) :
    Surface.PreservesOrientationAt (ClosedOrientedManifold.sphere 2).orientation
      (fun w : ℂ => model (w : OnePoint ℂ)) z :=
  Surface.preservesOrientationAt_of_preservesAt continuous_proj
    (contMDiff_proj.mdifferentiableAt (by simp)) (preservesAt_proj _)

/-- The sphere as an extended surface; its first cohomology is zero. -/
def extended : ExtendedSurface where
  surface := ClosedOrientedManifold.sphere 2
  lagrangian := ⊥
  isLagrangian := ClosedOrientedManifold.exists_isIntersectionForm_isLagrangian_sphere ⊥

end BordismB.StereoSphere
