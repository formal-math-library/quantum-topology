/-
The Maurer–Cartan form of the unit quaternions and the flat connections it induces on the
quotients of the three-sphere by finite groups.
-/
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Manifold.DifferentialForm.Sanity
import Canon.Lemmas.Gauge.QuaternionMatrix
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold3.SphereQuotientOrientation

/-!
# The Maurer–Cartan connection on quotients of the three-sphere

The unit sphere of the quaternions is the group `SU(2)`.  Its Maurer–Cartan form `θ = x⁻¹ dx`
is a flat `SU(2)`-connection on the three-sphere, gauge equivalent to the trivial connection
through the identification `u` of the sphere with `SU(2)`.  It is invariant under left
multiplication, so for a finite group `G` of unit quaternions it descends to a flat connection
on the orbit space `Manifold3.SphereQuotient G`, a closed three-manifold with fundamental group
`G`; its holonomy is the inclusion of `G` in `SU(2)`.

## Main definitions

* `Gauge.MaurerCartan.sphereGauge`: the gauge transformation `u`, a unit quaternion being sent
  to its matrix.
* `Gauge.MaurerCartan.form`: the connection `θ = u⁻¹ du` on the three-sphere.
* `Gauge.MaurerCartan.quotientForm G`: the connection on the orbit space whose pull-back is `θ`.

## Main results

* `Gauge.MaurerCartan.carries_trivial_form`: `u` carries the trivial connection to `θ`.
* `Gauge.MaurerCartan.isFlat_form`: `θ` is flat.
* `Gauge.MaurerCartan.form_mul_left`: `θ` is invariant under left multiplication.
* `Gauge.MaurerCartan.form_apply_eq`: `θ` is the pull-back of `quotientForm G`.
* `Gauge.MaurerCartan.isFlat_quotientForm`: `quotientForm G` is flat.
-/

open Metric Set Matrix
open scoped Quaternion Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.MaurerCartan

open Manifold

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The inclusion of the unit quaternions in the quaternions is smooth. -/
theorem contMDiff_coe : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
    (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) :=
  contMDiff_coe_sphere

/-- The inclusion of the unit quaternions in the quaternions is differentiable. -/
theorem mdifferentiableAt_coe (x : sphere (0 : ℍ[ℝ]) 1) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x :=
  (contMDiff_coe x).mdifferentiableAt (by simp)

/-- The identification of the unit quaternions with `SU(2)`, as a gauge transformation of the
trivial `SU(2)`-bundle over the three-sphere: a unit quaternion is sent to its matrix. -/
def sphereGauge :
    GaugeTransformation (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (specialUnitaryGroup (Fin 2) ℂ) where
  toFun x := Quaternion.toMatrix (x : ℍ[ℝ])
  smooth' := Quaternion.toMatrixCLM.contMDiff.comp contMDiff_coe
  mem' x := Quaternion.toMatrix_mem_specialUnitaryGroup (mem_sphere_zero_iff_norm.1 x.2)
  isUnit' x := (isUnit_and_inverse_mem_specialUnitaryGroup
    (Quaternion.toMatrix_mem_specialUnitaryGroup (mem_sphere_zero_iff_norm.1 x.2))).1
  inverse_mem' x := (isUnit_and_inverse_mem_specialUnitaryGroup
    (Quaternion.toMatrix_mem_specialUnitaryGroup (mem_sphere_zero_iff_norm.1 x.2))).2

/-- The value of the gauge transformation `sphereGauge` at a unit quaternion is its matrix. -/
theorem sphereGauge_apply (x : sphere (0 : ℍ[ℝ]) 1) :
    sphereGauge x = Quaternion.toMatrix (x : ℍ[ℝ]) :=
  rfl

/-- The gauge transformation `sphereGauge` is multiplicative. -/
theorem sphereGauge_mul (g x : sphere (0 : ℍ[ℝ]) 1) :
    sphereGauge (g * x) = sphereGauge g * sphereGauge x := by
  simp [sphereGauge_apply]

/-- The inverse of the matrix of a unit quaternion is the matrix of its conjugate. -/
theorem inverse_sphereGauge (x : sphere (0 : ℍ[ℝ]) 1) :
    Ring.inverse (sphereGauge x) = Quaternion.toMatrix (star (x : ℍ[ℝ])) := by
  have hn : Quaternion.normSq (x : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 x.2, mul_one]
  have h1 : Quaternion.toMatrix (x : ℍ[ℝ]) * Quaternion.toMatrix (star (x : ℍ[ℝ])) = 1 := by
    rw [← map_mul, Quaternion.self_mul_star, hn]
    simp
  have h2 : Quaternion.toMatrix (star (x : ℍ[ℝ])) * Quaternion.toMatrix (x : ℍ[ℝ]) = 1 := by
    rw [← map_mul, Quaternion.star_mul_self, hn]
    simp
  exact Ring.inverse_unit ⟨_, _, h1, h2⟩

/-- The derivative of the gauge transformation `sphereGauge` is the matrix of the derivative of
the inclusion of the sphere in the quaternions. -/
theorem mfderiv_sphereGauge (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) sphereGauge x v =
      Quaternion.toMatrix (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v) :=
  congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => T v)
    (Manifold.mvfderiv_clm_comp Quaternion.toMatrixCLM (mdifferentiableAt_coe x))

/-- A tangent vector of the unit sphere of the quaternions at `x`, seen in the quaternions, is
orthogonal to `x`: the product of the conjugate of `x` with it has zero real part. -/
theorem re_star_mul_mvfderiv_coe (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v).re = 0 := by
  have h1 : mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v ∈
      (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x).range :=
    LinearMap.mem_range_self _ v
  rw [range_mvfderiv_subtypeVal, Submodule.mem_orthogonal_singleton_iff_inner_right,
    Quaternion.inner_def] at h1
  have e : ∀ a b : ℍ[ℝ], (star a * b).re = (a * star b).re := fun a b => by
    simp [Quaternion.re_mul]
  exact (e _ _).trans h1

/-- The Maurer–Cartan form `x⁻¹ dx` of the unit quaternions, as a family of alternating maps. -/
def formFun : (x : sphere (0 : ℍ[ℝ]) 1) →
    TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip
    (Manifold.extDeriv (𝓡 3) fun x : sphere (0 : ℍ[ℝ]) 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0) (sphereGauge x))
    (fun x : sphere (0 : ℍ[ℝ]) 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0)
        (Quaternion.toMatrix (star (x : ℍ[ℝ]))))

/-- The value of the Maurer–Cartan form: on a tangent vector `v` at `x` it is the matrix of
`x⁻¹ dx (v)`, the conjugate of `x` times the vector `v` seen in the quaternions. -/
theorem formFun_apply (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    formFun x ![v] = Quaternion.toMatrix
      (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v) := by
  rw [map_mul, ← mfderiv_sphereGauge]
  refine (Manifold.wedgeOne_apply_zero _ _ _ x v).trans ?_
  rw [Manifold.extDeriv_constOfIsEmpty_apply _ x
    ((sphereGauge.smooth' x).mdifferentiableAt (by simp))]
  rfl

/-- The Maurer–Cartan form `θ = x⁻¹ dx` of the unit quaternions, a connection on the trivial
`SU(2)`-bundle over the three-sphere. -/
def form : Connection (𝓡 3) (sphere (0 : ℍ[ℝ]) 1) (specialUnitaryGroup (Fin 2) ℂ) where
  toFun := formFun
  smooth' := Manifold.DifferentialFormSanity.isSmoothForm_wedgeOne _
    (Manifold.IsSmoothForm.extDeriv
      ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2 sphereGauge.smooth'))
    ((Manifold.isSmoothForm_constOfIsEmpty_iff _).2
      (Quaternion.toMatrixStarCLM.contMDiff.comp contMDiff_coe))
  mem_lieAlgebra' x w := by
    have hw : w = ![w 0] := by
      funext j
      fin_cases j
      rfl
    rw [hw, formFun_apply]
    exact Quaternion.toMatrix_mem_lieAlgebra (re_star_mul_mvfderiv_coe x _)

/-- The value of the Maurer–Cartan form: on a tangent vector `v` at `x` it is the matrix of
`x⁻¹ dx (v)`, the conjugate of `x` times the vector `v` seen in the quaternions. -/
theorem form_apply (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    form x ![v] = Quaternion.toMatrix
      (star (x : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v) :=
  formFun_apply x v

/-- The Maurer–Cartan form is the gauge transform of the trivial connection by the inclusion of
the unit quaternions in `SU(2)`: `θ = u⁻¹ du`. -/
theorem carries_trivial_form :
    sphereGauge.Carries (Connection.trivial (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)
      (specialUnitaryGroup (Fin 2) ℂ)) form := by
  intro x v
  rw [form_apply, ConnectionSanity.trivial_apply, mul_zero, zero_mul, zero_add,
    inverse_sphereGauge, map_mul, ← mfderiv_sphereGauge]
  rfl

/-- The Maurer–Cartan form of the unit quaternions is gauge equivalent to the trivial
connection. -/
theorem gaugeEquivalent_trivial_form :
    GaugeEquivalent (Connection.trivial (𝓡 3) (sphere (0 : ℍ[ℝ]) 1)
      (specialUnitaryGroup (Fin 2) ℂ)) form :=
  ⟨sphereGauge, carries_trivial_form⟩

/-- The Maurer–Cartan form of the unit quaternions is a flat connection. -/
theorem isFlat_form : form.IsFlat :=
  (GaugeEquivalenceSanity.isFlat_iff_of_gaugeEquivalent_specialUnitaryGroup
    gaugeEquivalent_trivial_form).1 ConnectionSanity.isFlat_trivial

/-! ### Left invariance and quotients of the sphere -/

/-- The derivative of left multiplication by a unit quaternion `g`, seen in the quaternions, is
left multiplication by `g`. -/
theorem mvfderiv_coe_mfderiv_mul_left (g x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) (g * x)
        (mfderiv (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x v) =
      (g : ℍ[ℝ]) * mvfderiv (𝓡 3) (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) x v := by
  have hL : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x :=
    ((Quaternion.contMDiff_mul_left g) x).mdifferentiableAt (by simp)
  have h1 := Manifold.mvfderiv_comp_mfderiv (mdifferentiableAt_coe (g * x)) hL
  have h2 := Manifold.mvfderiv_clm_comp (ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ]))
    (mdifferentiableAt_coe x)
  have h3 : (Subtype.val : sphere (0 : ℍ[ℝ]) 1 → ℍ[ℝ]) ∘
      (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) =
        fun y : sphere (0 : ℍ[ℝ]) 1 =>
          ContinuousLinearMap.mul ℝ ℍ[ℝ] (g : ℍ[ℝ]) (y : ℍ[ℝ]) := rfl
  rw [h3, h2] at h1
  exact (congrArg (fun T : TangentSpace (𝓡 3) x →L[ℝ] ℍ[ℝ] => T v) h1).symm

/-- The Maurer–Cartan form is invariant under left multiplication by a unit quaternion. -/
theorem form_mul_left (g x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    form (g * x) ![mfderiv (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x v] =
      form x ![v] := by
  have hn : star (g : ℍ[ℝ]) * (g : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.1 g.2, mul_one]
    simp
  rw [form_apply, form_apply, mvfderiv_coe_mfderiv_mul_left]
  congr 1
  rw [Metric.unitSphere.coe_mul, star_mul, mul_assoc, ← mul_assoc (star (g : ℍ[ℝ])), hn, one_mul]

section Quotient

open Manifold3

variable (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G]

/-- The Maurer–Cartan form takes the same value at two points of the sphere with the same image
in the orbit space, on tangent vectors with the same image. -/
theorem form_symm_mfderiv_mk {x y : sphere (0 : ℍ[ℝ]) 1}
    (h : SphereQuotient.mk G y = SphereQuotient.mk G x) (v : EuclideanSpace ℝ (Fin 3)) :
    (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from form y)
        ![(((SphereQuotient.isLocalDiffeomorph_mk G) y).mfderivToContinuousLinearEquiv
          (by simp)).symm (mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v)] =
      (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from form x)
        ![v] := by
  obtain ⟨g, hg, rfl⟩ := (SphereQuotient.mk_eq_mk_iff G).1 h.symm
  have hL : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x :=
    ((Quaternion.contMDiff_mul_left g) x).mdifferentiableAt (by simp)
  have hmk : MDifferentiableAt (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (g * x) :=
    ((SphereQuotient.isLocalDiffeomorph_mk G) (g * x)).mdifferentiableAt (by simp)
  have hcomp : SphereQuotient.mk G ∘ (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) =
      SphereQuotient.mk G := by
    funext z
    exact ((SphereQuotient.mk_eq_mk_iff G).2 ⟨g, hg, rfl⟩).symm
  have h1 := mfderiv_comp x hmk hL
  rw [hcomp] at h1
  have h2 : (((SphereQuotient.isLocalDiffeomorph_mk G) (g * x)).mfderivToContinuousLinearEquiv
      (by simp)).symm (mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v) =
      mfderiv (𝓡 3) (𝓡 3) (fun y : sphere (0 : ℍ[ℝ]) 1 => g * y) x v := by
    exact (ContinuousLinearEquiv.symm_apply_eq _).2
      (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h1)
  rw [h2]
  exact form_mul_left g x v

/-- The Maurer–Cartan form pushed down to the orbit space of a finite group of unit quaternions,
as a family of alternating maps: its value at a point is the value of the form at a point of the
sphere above it, on the tangent vectors above the given ones. -/
def quotientFormFun : (q : SphereQuotient G) →
    TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun q =>
  show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
    (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
      form (SphereQuotient.mk_surjective G q).choose).compContinuousLinearMap
        (ContinuousLinearEquiv.toContinuousLinearMap
          (show EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) from
            (((SphereQuotient.isLocalDiffeomorph_mk G)
              (SphereQuotient.mk_surjective G q).choose).mfderivToContinuousLinearEquiv
                (by simp)).symm))

/-- The form on the orbit space pulls back to the Maurer–Cartan form of the sphere. -/
theorem quotientFormFun_mk (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    quotientFormFun G (SphereQuotient.mk G x)
        ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v] = form x ![v] := by
  have h := form_symm_mfderiv_mk G
    (SphereQuotient.mk_surjective G (SphereQuotient.mk G x)).choose_spec v
  refine Eq.trans ?_ h
  show (show EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ from
      form (SphereQuotient.mk_surjective G (SphereQuotient.mk G x)).choose) _ = _
  congr 1
  funext j
  fin_cases j
  rfl

/-- The pull-back of the form on the orbit space along the orbit projection is the
Maurer–Cartan form. -/
theorem pullback_quotientFormFun :
    Manifold.pullback (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (quotientFormFun G) = form.toFun := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0] := by
    funext j
    fin_cases j
    rfl
  rw [hw, Manifold.pullback_apply]
  refine Eq.trans ?_ (quotientFormFun_mk G x (w 0))
  congr 1
  funext j
  fin_cases j
  rfl

/-- The flat `SU(2)`-connection on the orbit space of the three-sphere by a finite group `G` of
unit quaternions whose pull-back to the sphere is the Maurer–Cartan form `x⁻¹ dx`. -/
def quotientForm : Connection (𝓡 3) (SphereQuotient G) (specialUnitaryGroup (Fin 2) ℂ) where
  toFun := quotientFormFun G
  smooth' := Manifold.isSmoothForm_of_pullback (n := ω) (by simp)
    (SphereQuotient.isLocalDiffeomorph_mk G) (SphereQuotient.mk_surjective G) (by
      rw [pullback_quotientFormFun]
      exact form.smooth')
  mem_lieAlgebra' q w := form.mem_lieAlgebra' _ _

/-- The Maurer–Cartan form of the sphere is the pull-back of the connection `quotientForm G`
along the orbit projection. -/
theorem form_apply_eq (x : sphere (0 : ℍ[ℝ]) 1) (v : TangentSpace (𝓡 3) x) :
    form x ![v] = quotientForm G (SphereQuotient.mk G x)
      ![mfderiv (𝓡 3) (𝓡 3) (SphereQuotient.mk G) x v] :=
  (quotientFormFun_mk G x v).symm

/-- The pull-back of the connection `quotientForm G` along the orbit projection is the
Maurer–Cartan form. -/
theorem pullback_quotientForm :
    Manifold.pullback (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (quotientForm G).toFun = form.toFun :=
  pullback_quotientFormFun G

/-- The connection `quotientForm G` on the orbit space is flat. -/
theorem isFlat_quotientForm : (quotientForm G).IsFlat := by
  have hmk : ContMDiff (𝓡 3) (𝓡 3) ∞ (SphereQuotient.mk G) :=
    (SphereQuotient.isLocalDiffeomorph_mk G).contMDiff.of_le le_top
  have h1 : Manifold.pullback (𝓡 3) (𝓡 3) (SphereQuotient.mk G) (quotientForm G).curvature =
      form.curvature := by
    unfold Connection.curvature
    rw [Manifold.pullback_add, ← Manifold.extDeriv_pullback (quotientForm G).smooth' hmk,
      Manifold.pullback_wedgeOne, pullback_quotientForm]
  have h2 : form.curvature = 0 := funext isFlat_form
  have h3 := Manifold.eq_zero_of_pullback_eq_zero (SphereQuotient.mk_surjective G)
    (fun x => (((SphereQuotient.isLocalDiffeomorph_mk G) x).mfderivToContinuousLinearEquiv
      (by simp)).surjective) (h1.trans h2)
  exact fun q => congrFun h3 q

end Quotient

end Gauge.MaurerCartan

end
