/-
The Chern–Simons functional of the Maurer–Cartan form of the three-sphere.
-/
import Canon.Gauge.ChernSimons
import Canon.Gauge.ChernSimons.Witnesses.Unitary
import Canon.Gauge.GaugeEquivalence.Witnesses.MaurerCartan
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.QuaternionStereographic
import Canon.Lemmas.Analysis.RadialIntegral
import Canon.Manifold.Integral.Sanity
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.LinearAlgebra.Orientation.Congr

/-!
# The Chern–Simons functional of the Maurer–Cartan form of the three-sphere

The unit sphere of the quaternions is the group `SU(2)`, and its Maurer–Cartan form
`θ = x⁻¹ dx` (`Gauge.MaurerCartan.form`) is the gauge transform of the trivial connection by the
identification of the sphere with `SU(2)`, a map of degree one.  Its Chern–Simons form is real
(`Gauge.Connection.csForm` with the coefficient `2 / 3`) and four times the volume form of the
round sphere, so for the standard orientation

`CS(θ) = 4 vol(S³) / (8 π²) = 1`.

The integral is computed through the stereographic parametrization of the sphere minus a
point, in which the density of the Chern–Simons form is `32 / (1 + |y|²)³`.

## Main results

* `Gauge.MaurerCartan.csForm_apply_eq_det`: the Chern–Simons form of `θ` at `x` on three
  tangent vectors is four times the determinant of `x` and these vectors.
* `Gauge.MaurerCartan.det_pos_of_orientation_eq`: this determinant is positive on the bases
  that define the standard orientation.
* `Gauge.MaurerCartan.chernSimons_form_of_det_pos`: `CS(θ) = 1` for an orientation whose bases
  have positive determinant with the position vector.
* `Gauge.MaurerCartan.chernSimons_sphereOrientation_form`: `CS(θ) = 1` for the standard
  orientation.
-/

open Metric Set Matrix Module MeasureTheory
open scoped Quaternion Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.MaurerCartan

open Manifold

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The Chern–Simons form of the Maurer–Cartan form on three tangent vectors of the unit
quaternions at `x`: four times the determinant of `x` and the three vectors, in the coordinates
of quaternions. -/
theorem csForm_apply_eq_det (x : sphere (0 : ℍ[ℝ]) 1)
    (u : Fin 3 → TangentSpace (𝓡 3) x) :
    form.csForm (2 / 3) x u = 4 * (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) fun j =>
        Quaternion.linearIsometryEquivTuple
          (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x (u j))) := by
  have hn : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have h : form.csForm (2 / 3) x = ((2 / 3 : ℝ) - 1) • form.cubicForm x :=
    isFlat_form.csForm_eq (2 / 3) x
  have hu := eq_vecCons_three u
  have key := Quaternion.re_star_mul_mul_commutator (x : ℍ[ℝ])
    (fun j => mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x (u j))
  rw [hn] at key
  beta_reduce at key
  rw [h, ContinuousAlternatingMap.smul_apply, hu, Connection.cubicForm_apply, reTrace_apply,
    form_apply, form_apply, form_apply, ← map_mul, ← map_mul, ← map_sub, ← map_mul,
    Quaternion.trace_toMatrix, Complex.ofReal_re, smul_eq_mul]
  have e : ∀ j, ![u 0, u 1, u 2] j = u j := fun j => congrFun hu.symm j
  simp only [e]
  rw [key]
  ring

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-- The derivative of the coordinates of a unit quaternion, read in the ambient spaces: the
inclusion of the sphere of `ℝ⁴` after the derivative of the coordinate map of the unit
quaternions is the coordinate map of the quaternions after the inclusion. -/
theorem mvfderiv_coe_mfderiv_unitSphereHomeomorph (x : sphere (0 : ℍ[ℝ]) 1)
    (w : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        EuclideanSpace ℝ (Fin 4)) (Quaternion.unitSphereHomeomorph x)
        (mfderiv (𝓡 3) (𝓡 3) Quaternion.unitSphereHomeomorph x w) =
      Quaternion.linearIsometryEquivTuple
        (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x w) := by
  have hh : MDifferentiableAt (𝓡 3) (𝓡 3)
      (Quaternion.unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
    (Quaternion.contMDiff_unitSphereHomeomorph x).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
      (Quaternion.unitSphereHomeomorph x) :=
    ((contMDiff_coe_sphere (m := 1)) _).mdifferentiableAt one_ne_zero
  have h1 := Manifold.mvfderiv_comp_mfderiv hc hh
  have h2 := Manifold.mvfderiv_clm_comp
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ]
      EuclideanSpace ℝ (Fin 4)) (mdifferentiableAt_coe x)
  have h3 : (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) ∘
      (Quaternion.unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      fun y : sphere (0 : ℍ[ℝ]) 1 =>
        (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ]
          EuclideanSpace ℝ (Fin 4)) (y : ℍ[ℝ]) := rfl
  rw [h3, h2] at h1
  exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] EuclideanSpace ℝ (Fin 4) => T w) h1).symm

/-- A basis of the tangent space of the unit quaternions at `x` which defines the standard
orientation: the determinant of `x` and the basis vectors, in the coordinates of quaternions, is
positive. -/
theorem det_pos_of_orientation_eq (x : sphere (0 : ℍ[ℝ]) 1)
    (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x))
    (hv : v.orientation = Quaternion.sphereOrientation.toFun x) :
    0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) fun j : Fin 3 =>
        Quaternion.linearIsometryEquivTuple
          (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x
            (v (finCongr finrank_euclideanSpace_fin.symm j)))) := by
  have hbij : Function.Bijective (mfderiv (𝓡 3) (𝓡 3)
      (Quaternion.unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) := by
    have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ω
        (Quaternion.unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x :=
      (Diffeomorph.isLocalDiffeomorph
        { toEquiv := Quaternion.unitSphereHomeomorph.toEquiv
          contMDiff_toFun := Quaternion.contMDiff_unitSphereHomeomorph
          contMDiff_invFun := Quaternion.contMDiff_unitSphereHomeomorph_symm }) x
    exact h.bijective_mfderiv (by simp)
  set A : TangentSpace (𝓡 3) x ≃ₗ[ℝ]
      TangentSpace (𝓡 3) (Quaternion.unitSphereHomeomorph x) :=
    LinearEquiv.ofBijective (mfderiv (𝓡 3) (𝓡 3)
      (Quaternion.unitSphereHomeomorph : sphere (0 : ℍ[ℝ]) 1 →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x).toLinearMap hbij with hA
  have hv' : v.orientation = (_root_.Orientation.congr A).symm
      ((Manifold.sphereOrientation 3).toFun (Quaternion.unitSphereHomeomorph x)) := hv
  have h1 : _root_.Orientation.congr A v.orientation =
      (Manifold.sphereOrientation 3).toFun (Quaternion.unitSphereHomeomorph x) :=
    (Equiv.eq_symm_apply _).1 hv'
  have h1' : ((v.map A).reindex (finCongr A.finrank_eq)).orientation =
      (Manifold.sphereOrientation 3).toFun (Quaternion.unitSphereHomeomorph x) := by
    rw [Basis.orientation_reindex, Basis.orientation_map]
    exact h1
  have h2 := (Manifold.basis_orientation_eq_sphereOrientation_iff 3
    (Quaternion.unitSphereHomeomorph x) ((v.map A).reindex (finCongr A.finrank_eq))).1 h1'
  convert h2 using 3
  · rfl
  · funext j
    rw [Basis.reindex_apply, Basis.map_apply]
    exact (mvfderiv_coe_mfderiv_unitSphereHomeomorph x _).symm

/-! ### The stereographic parametrization -/

/-- The stereographic parametrization of the unit quaternions: the inverse of the stereographic
projection from the point `1`. -/
def stereo (y : EuclideanSpace ℝ (Fin 3)) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨Quaternion.stereographic y, mem_sphere_zero_iff_norm.2 (Quaternion.norm_stereographic y)⟩

/-- The stereographic parametrization, read in the quaternions. -/
theorem coe_stereo (y : EuclideanSpace ℝ (Fin 3)) :
    (stereo y : ℍ[ℝ]) = Quaternion.stereographic y :=
  rfl

/-- The stereographic parametrization is smooth. -/
theorem contMDiff_stereo : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ stereo :=
  Quaternion.contDiff_stereographic.contMDiff.codRestrict_sphere _

/-- The stereographic parametrization is differentiable. -/
theorem mdifferentiableAt_stereo (z : EuclideanSpace ℝ (Fin 3)) :
    MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z :=
  (contMDiff_stereo z).mdifferentiableAt (by simp)

/-- The derivative of the stereographic parametrization, read in the quaternions. -/
theorem mvfderiv_coe_mfderiv_stereo (z v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (stereo z)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z v) =
      fderiv ℝ Quaternion.stereographic z v := by
  have h1 := Manifold.mvfderiv_comp_mfderiv (mdifferentiableAt_coe (stereo z))
    (mdifferentiableAt_stereo z)
  have h2 : (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) ∘ stereo = Quaternion.stereographic := rfl
  rw [h2] at h1
  have h3 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Quaternion.stereographic z =
      fderiv ℝ Quaternion.stereographic z :=
    show mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℍ[ℝ]) Quaternion.stereographic z = _ from
      mfderiv_eq_fderiv
  rw [h3] at h1
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => T v) h1).symm

/-- The stereographic parametrization is injective. -/
theorem stereo_injective : Function.Injective stereo := fun _ _ h =>
  Quaternion.stereographic_injective (congrArg Subtype.val h)

/-- Every unit quaternion other than `1` is in the image of the stereographic
parametrization. -/
theorem mem_range_stereo {x : sphere (0 : ℍ[ℝ]) 1} (hx : (x : ℍ[ℝ]) ≠ 1) :
    x ∈ range stereo :=
  ⟨_, Subtype.ext (Quaternion.stereographic_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.2) hx)⟩

/-- The Chern–Simons form of the Maurer–Cartan form along the stereographic parametrization, on
the images of the standard basis vectors: `-32 / (1 + |z|²)³`. -/
theorem csForm_stereo (z : EuclideanSpace ℝ (Fin 3)) :
    form.csForm (2 / 3) (stereo z) (fun i : Fin 3 =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z (EuclideanSpace.single i (1 : ℝ))) =
      -(32 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 3) := by
  have h : form.csForm (2 / 3) (stereo z) = ((2 / 3 : ℝ) - 1) • form.cubicForm (stereo z) :=
    isFlat_form.csForm_eq (2 / 3) (stereo z)
  rw [h, ContinuousAlternatingMap.smul_apply,
    eq_vecCons_three (fun i : Fin 3 =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z (EuclideanSpace.single i (1 : ℝ))),
    Connection.cubicForm_apply, reTrace_apply, form_apply, form_apply, form_apply,
    mvfderiv_coe_mfderiv_stereo, mvfderiv_coe_mfderiv_stereo, mvfderiv_coe_mfderiv_stereo,
    coe_stereo, Quaternion.trace_stereographic_triple, smul_eq_mul]
  ring

/-- The complement of the image of the stereographic parametrization is negligible in every
chart: it is the point `1`. -/
theorem volume_target_diff_preimage_range_stereo (x : sphere (0 : ℍ[ℝ]) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      ((extChartAt (𝓡 3) x).target \ (extChartAt (𝓡 3) x).symm ⁻¹' (stereo '' univ)) = 0 := by
  have hone : (1 : ℍ[ℝ]) ∈ sphere (0 : ℍ[ℝ]) 1 := by simp
  refine measure_mono_null ?_
    (measure_singleton (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (extChartAt (𝓡 3) x ⟨1, hone⟩))
  rintro y ⟨hy, hy'⟩
  rw [mem_singleton_iff]
  have h1 : ((extChartAt (𝓡 3) x).symm y : ℍ[ℝ]) = 1 := by
    by_contra hne
    exact hy' (by rw [image_univ]; exact mem_range_stereo hne)
  have h2 : (extChartAt (𝓡 3) x).symm y = ⟨1, hone⟩ := Subtype.ext h1
  rw [← h2, (extChartAt (𝓡 3) x).right_inv hy]

/-- **The Chern–Simons functional of the Maurer–Cartan form of the three-sphere is `1`.**  Let
the unit sphere of the quaternions be oriented so that, for a basis of a tangent space at `x`
which defines the orientation, the determinant of `x` and the basis vectors is positive.  Then
the flat connection `θ = x⁻¹ dx`, which is the gauge transform of the trivial connection by the
identification of the sphere with `SU(2)`, has Chern–Simons functional `1`. -/
theorem chernSimons_form_of_det_pos (o : Manifold.Orientation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1))
    (ho : ∀ (x : sphere (0 : ℍ[ℝ]) 1)
      (v : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) x)),
      v.orientation = o.toFun x →
        0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          (Fin.cons (Quaternion.linearIsometryEquivTuple (x : ℍ[ℝ])) fun j : Fin 3 =>
            Quaternion.linearIsometryEquivTuple
              (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x
                (v (finCongr finrank_euclideanSpace_fin.symm j))))) :
    chernSimons o form = 1 := by
  have hm : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr hm) with hb
  have hvol : b.addHaar = volume := by
    rw [hb, Basis.addHaar_reindex]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume
  have hv : (fun i => b (Fin.cast hm i)) = fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ) := by
    funext i
    rw [hb, Basis.reindex_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  have hint := Manifold.integral_eq_setIntegral_abs_of_parametrization (𝓡 3) o
    (by rw [← hm]; norm_num)
    (isSmoothForm_csForm (2 / 3) form).continuousInCharts isClosed_closure.isCompact hm
    (fun x v hv => by
      rw [csForm_apply_eq_det]
      exact mul_nonneg (by norm_num) (ho x v hv).le)
    b (g := stereo) MeasurableSet.univ (fun z _ => mdifferentiableAt_stereo z)
    stereo_injective.injOn
    (fun x => by rw [hvol]; exact volume_target_diff_preimage_range_stereo x)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) =>
      |form.csForm (2 / 3) (stereo z) (fun i =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z (b (Fin.cast hm i)))|) =
      fun z => 32 * ((1 + ‖z‖ ^ 2)⁻¹) ^ 3 := by
    funext z
    have e : (fun i => mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z
        (b (Fin.cast hm i))) = fun i : Fin 3 =>
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) stereo z
          (EuclideanSpace.single i (1 : ℝ)) := by
      funext i
      exact congrArg _ (congrFun hv i)
    rw [e, csForm_stereo, abs_neg, abs_of_nonneg (by positivity)]
  have hval : 1 / (8 * Real.pi ^ 2) * (32 * (Real.pi ^ 2 / 4)) = (1 : ℝ) := by
    field_simp
    ring
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup o form,
    hint, hfun, hvol, Measure.restrict_univ, integral_const_mul,
    EuclideanSpace.integral_inv_one_add_norm_sq_cube, hval, Complex.ofReal_one]

/-- For the standard orientation of the unit sphere of the quaternions, the Chern–Simons
functional of the Maurer–Cartan form is `1`. -/
theorem chernSimons_sphereOrientation_form :
    chernSimons Quaternion.sphereOrientation form = 1 :=
  chernSimons_form_of_det_pos _ det_pos_of_orientation_eq

end Gauge.MaurerCartan
