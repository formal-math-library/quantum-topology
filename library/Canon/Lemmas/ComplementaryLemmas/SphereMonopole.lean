/-
A reducible connection of degree one on the sphere.
-/
import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.Manifold.Orientation.Sphere.Basic
import Canon.Lemmas.SU2Rep.QuaternionConj

/-!
# A reducible connection of degree one on the sphere

On the unit sphere of Euclidean three-space the position vector gives a function `X` with values in
the Lie algebra of `SU(2)`, with `X² = -1`.  The connection `A = -(1/2) X dX` on the trivial bundle
keeps it parallel, so it is reducible.  The line bundle of an eigenvalue of `X` is not trivial: the
integral of the two-form `tr (X dA)` over the sphere is not zero.

## Main results

* `ComplementaryLemmas.Donaldson.covariantExtDeriv_position`: the position vector is parallel.
* `ComplementaryLemmas.Donaldson.traceForm_apply`: the two-form is twice the area form.
* `ComplementaryLemmas.Donaldson.exists_reducible_sphere`
-/

open Set Module
open scoped Manifold ContDiff EuclideanSpace Matrix.Norms.L2Operator RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas.Donaldson

open Gauge SU2Rep BordismB

/-- The matrix of `su(2)` of a vector of Euclidean three-space. -/
def vectorMatrix : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => su2Mat (v 0) (v 1) (v 2)
      map_add' := fun _ _ => (su2Mat_add _ _ _ _ _ _).symm
      map_smul' := fun c _ => (smul_su2Mat c _ _ _).symm }

theorem vectorMatrix_apply (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    vectorMatrix v = su2Mat (v 0) (v 1) (v 2) :=
  rfl

/-- The form `-(1/2) X dX` on Euclidean three-space, for the matrix `X` of the position vector. -/
def productForm : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
    Matrix (Fin 2) (Fin 2) ℂ :=
  (-(1 / 2) : ℝ) • (ContinuousLinearMap.mul ℝ _).bilinearComp vectorMatrix vectorMatrix

theorem productForm_apply (x v : EuclideanSpace ℝ (Fin (2 + 1))) :
    productForm x v = (-(1 / 2) : ℝ) • (vectorMatrix x * vectorMatrix v) :=
  rfl

/-- The unit sphere of Euclidean three-space. -/
abbrev RoundSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- The derivative of the inclusion of the sphere. -/
abbrev inclDeriv (x : RoundSphere) : TangentSpace (𝓡 2) x →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (Subtype.val : RoundSphere → _) x

/-- Tangent vectors of the sphere are orthogonal to the position vector. -/
theorem inner_inclDeriv (x : RoundSphere) (v : TangentSpace (𝓡 2) x) :
    ⟪(x : EuclideanSpace ℝ (Fin (2 + 1))), inclDeriv x v⟫ = 0 := by
  have h : inclDeriv x v ∈ (ℝ ∙ (x : EuclideanSpace ℝ (Fin (2 + 1))))ᗮ := by
    rw [← range_mvfderiv_subtypeVal (n := 2) x]
    exact ⟨v, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem vectorMatrix_mul (u v : EuclideanSpace ℝ (Fin (2 + 1))) :
    vectorMatrix u * vectorMatrix v = (-⟪u, v⟫) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      su2Mat (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := by
  rw [vectorMatrix_apply, vectorMatrix_apply, su2Mat_mul]
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The matrices of a point of the sphere and of a tangent vector anticommute, and their product
lies in the Lie algebra. -/
theorem vectorMatrix_mul_inclDeriv (x : RoundSphere) (v : TangentSpace (𝓡 2) x) :
    vectorMatrix x * vectorMatrix (inclDeriv x v) ∈
        lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      vectorMatrix (inclDeriv x v) * vectorMatrix x =
        -(vectorMatrix x * vectorMatrix (inclDeriv x v)) := by
  have h := inner_inclDeriv x v
  have h' := (real_inner_comm _ _).trans h
  rw [vectorMatrix_mul, vectorMatrix_mul, h, h', neg_zero, zero_smul, zero_add, zero_add,
    su2Mat_neg]
  refine ⟨su2Mat_mem_lieAlgebra _ _ _, ?_⟩
  congr 1 <;> ring

/-- The form `-(1/2) X dX` as a differential form. -/
def ambientForm (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    EuclideanSpace ℝ (Fin (2 + 1)) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1) (productForm x)

theorem contDiff_ambientForm : ContDiff ℝ ∞ ambientForm :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (2 + 1)))
    (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).contDiff.comp productForm.contDiff

/-- The connection `-(1/2) X dX` on the sphere, for the matrix `X` of the position vector. -/
def monopole : Connection (𝓡 2) RoundSphere (Matrix.specialUnitaryGroup (Fin 2) ℂ) where
  toFun := Manifold.pullback (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) Subtype.val ambientForm
  smooth' := Manifold.IsSmoothForm.pullback ((Manifold.isSmoothForm_self_iff _).2
    contDiff_ambientForm) contMDiff_coe_sphere
  mem_lieAlgebra' := fun x v => by
    have h := (vectorMatrix_mul_inclDeriv x (v 0)).1
    rw [lieAlgebra_specialUnitaryGroup_two] at h ⊢
    exact Submodule.smul_mem _ (-(1 / 2) : ℝ) h

/-- The matrix of the position vector, as a form of degree zero. -/
def position (x : RoundSphere) : TangentSpace (𝓡 2) x [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 2) x) (Fin 0) (vectorMatrix x)

/-- The matrix of the position vector is a smooth function with values in the Lie algebra. -/
theorem position_mem : position ∈
    lieAlgebraForms (𝓡 2) RoundSphere (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0 :=
  ⟨(Manifold.isSmoothForm_constOfIsEmpty_iff _).2
    (vectorMatrix.contMDiff.comp contMDiff_coe_sphere), fun _ _ =>
      Submodule.subset_span (su2Mat_mem_lieAlgebra _ _ _)⟩

theorem monopole_apply (x : RoundSphere) (v : TangentSpace (𝓡 2) x) :
    monopole.toFun x ![v] = (-(1 / 2) : ℝ) • (vectorMatrix x * vectorMatrix (inclDeriv x v)) :=
  rfl

/-- The square of the matrix of a point of the sphere is `-1`. -/
theorem vectorMatrix_mul_self (x : RoundSphere) : vectorMatrix x * vectorMatrix x = -1 := by
  have h : ⟪(x : EuclideanSpace ℝ (Fin (2 + 1))), (x : EuclideanSpace ℝ (Fin (2 + 1)))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  rw [vectorMatrix_mul, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Mat, mul_comm]

/-- The matrix of the position vector is parallel. -/
theorem covariantExtDeriv_position : monopole.covariantExtDeriv position = 0 := by
  funext x
  ext1 v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by funext i; fin_cases i; rfl⟩
  have h0 : Manifold.extDeriv (𝓡 2) position x ![w] = vectorMatrix (inclDeriv x w) := by
    have h := contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin (2 + 1))) (m := ∞) x
    have h' := vectorMatrix.hasMFDerivAt (x := (x : EuclideanSpace ℝ (Fin (2 + 1))))
    refine (Manifold.extDeriv_constOfIsEmpty_apply _ x
      (h'.comp x (h.mdifferentiableAt (by simp)).hasMFDerivAt).mdifferentiableAt w).trans ?_
    rw [(h'.comp x (h.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    rfl
  have h2 := (vectorMatrix_mul_inclDeriv x w).2
  show Manifold.extDeriv (𝓡 2) position x ![w] + Manifold.wedgeOne (𝓡 2)
    (commutator (Matrix (Fin 2) (Fin 2) ℂ)) monopole.toFun position x ![w] = 0
  rw [h0, Manifold.wedgeOne_apply_zero, monopole_apply]
  show vectorMatrix (inclDeriv x w) + ((-(1 / 2) : ℝ) • (vectorMatrix x *
    vectorMatrix (inclDeriv x w)) * vectorMatrix x - vectorMatrix x * ((-(1 / 2) : ℝ) •
      (vectorMatrix x * vectorMatrix (inclDeriv x w)))) = 0
  rw [smul_mul_assoc, mul_smul_comm, mul_assoc, h2, mul_neg, ← mul_assoc, vectorMatrix_mul_self,
    neg_one_mul]
  module

/-- The exterior derivative of the connection form. -/
theorem extDeriv_monopole (x : RoundSphere) (v : Fin 2 → TangentSpace (𝓡 2) x) :
    Manifold.extDeriv (𝓡 2) monopole.toFun x v =
      productForm (inclDeriv x (v 0)) (inclDeriv x (v 1)) -
        productForm (inclDeriv x (v 1)) (inclDeriv x (v 0)) := by
  have h := congrFun (Manifold.extDeriv_pullback ((Manifold.isSmoothForm_self_iff _).2
    contDiff_ambientForm) (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin (2 + 1))))) x
  have h' := Manifold.extDeriv_apply_of_forall_apply_eq_add (η := ambientForm) (L := 0)
    (T := productForm) (fun y z => (zero_add (productForm y z)).symm) (x : EuclideanSpace ℝ _)
    (inclDeriv x (v 0)) (inclDeriv x (v 1))
  rw [← h']
  refine (congrArg (fun a => a v) h).trans ?_
  show Manifold.extDeriv _ ambientForm _ (fun i => inclDeriv x (v i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The trace of the product of three matrices is a determinant. -/
theorem re_trace_vectorMatrix (x v w : EuclideanSpace ℝ (Fin (2 + 1))) :
    (Matrix.trace (vectorMatrix x * (productForm v w - productForm w v))).re =
      2 * (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.det (Fin.cons x ![v, w]) := by
  rw [productForm_apply, productForm_apply, ← smul_sub, vectorMatrix_apply, vectorMatrix_apply,
    vectorMatrix_apply, su2Mat_commutator, mul_smul_comm, Matrix.trace_smul, Complex.smul_re,
    re_trace_su2Mat_mul, Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply]
  ring

/-- The real part of the trace of the product of the position matrix and the exterior derivative of
the connection form. -/
def traceForm (x : RoundSphere) : TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  ((Complex.reCLM ∘L LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin 2) ℝ ℂ)) ∘L
    ContinuousLinearMap.mul ℝ _ (position x ![])).compContinuousAlternatingMap
      (Manifold.extDeriv (𝓡 2) monopole.toFun x)

/-- It is twice the area form. -/
theorem traceForm_apply (x : RoundSphere) (v : Fin 2 → TangentSpace (𝓡 2) x) :
    traceForm x v = 2 * (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.det
      (Fin.cons (x : EuclideanSpace ℝ (Fin (2 + 1))) fun j => inclDeriv x (v j)) := by
  have h : (fun j => inclDeriv x (v j)) = ![inclDeriv x (v 0), inclDeriv x (v 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h, ← re_trace_vectorMatrix, ← extDeriv_monopole]
  rfl

theorem isSmoothForm_traceForm : Manifold.IsSmoothForm (𝓡 2) traceForm := by
  refine Manifold.IsSmoothForm.clm_comp ?_ monopole.smooth'.extDeriv
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ fun x : RoundSphere =>
    vectorMatrix x := vectorMatrix.contMDiff.comp contMDiff_coe_sphere
  exact ((ContinuousLinearMap.compL ℝ _ _ _ (Complex.reCLM ∘L LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Fin 2) ℝ ℂ))).comp (ContinuousLinearMap.mul ℝ _)).contMDiff.comp h

theorem integral_traceForm_ne_zero :
    Manifold.integral (𝓡 2) (Manifold.sphereOrientation 2) traceForm ≠ 0 := by
  intro h0
  have hpos (x : RoundSphere) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) x)) (hb : b.orientation = (Manifold.sphereOrientation 2).toFun x) :
      0 < traceForm x fun i => b (Fin.cast finrank_euclideanSpace_fin.symm i) := by
    rw [traceForm_apply]
    exact mul_pos two_pos ((Manifold.basis_orientation_eq_sphereOrientation_iff 2 x b).1 hb)
  have h := Manifold.eq_zero_of_integral_eq_zero (Manifold.sphereOrientation 2)
    (by simp) finrank_euclideanSpace_fin.symm (fun x b hb => (hpos x b hb).le)
    isSmoothForm_traceForm.continuousInCharts h0
  let x : RoundSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := ⟨0, by simp⟩
  have hx := hpos x _ (((Manifold.sphereOrientation 2).toFun x).someBasis_orientation
    (Fintype.card_fin _))
  rw [h] at hx
  exact lt_irrefl _ hx

/-- **A reducible connection of degree one on the sphere.** -/
theorem exists_reducible_sphere :
    ∃ a : Connection (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier
      (Matrix.specialUnitaryGroup (Fin 2) ℂ),
    ∃ ξ ∈ lieAlgebraForms (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier
      (Matrix.specialUnitaryGroup (Fin 2) ℂ) 0, a.covariantExtDeriv ξ = 0 ∧
        Manifold.integral (𝓡 2) (ClosedOrientedManifold.sphere 2).orientation
          (fun p => ((Complex.reCLM ∘L LinearMap.toContinuousLinearMap
            (Matrix.traceLinearMap (Fin 2) ℝ ℂ)) ∘L
              ContinuousLinearMap.mul ℝ _ (ξ p ![])).compContinuousAlternatingMap
                (Manifold.extDeriv (𝓡 2) a.toFun p)) ≠ 0 :=
  ⟨monopole, position, position_mem, covariantExtDeriv_position, integral_traceForm_ne_zero⟩

end ComplementaryLemmas.Donaldson
