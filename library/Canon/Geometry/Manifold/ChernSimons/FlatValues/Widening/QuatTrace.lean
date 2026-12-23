import Canon.Geometry.Manifold.ChernSimons.FlatValues
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.Trace

namespace ChernSimons.FlatValuesS3

open scoped Quaternion

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The standard representation `ρ : ℍ → M₂(ℂ)`,
`ρ(a + bi + cj + dk) = [[a + bi, c + di], [−c + di, a − bi]]`. -/
noncomputable def quatRep : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] <;> ring
  map_smul' c q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff]

/-- `ρ` is multiplicative. -/
theorem quatRep_mul (p q : ℍ[ℝ]) : quatRep (p * q) = quatRep p * quatRep q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatRep, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    exact ⟨by ring, by ring⟩

/-- `ρ` carries the commutator to the commutator. -/
theorem quatRep_lie (X Y : ℍ[ℝ]) :
    quatRep ⁅X, Y⁆ = quatRep X * quatRep Y - quatRep Y * quatRep X := by
  rw [Ring.lie_def, map_sub, quatRep_mul, quatRep_mul]

/-- `Re Tr ρ(q) = 2 Re q`. -/
theorem re_trace_quatRep (q : ℍ[ℝ]) : (Matrix.trace (quatRep q)).re = 2 * q.re := by
  simp [quatRep, Matrix.trace_fin_two]
  ring

/-- The bilinear form `(X, Y) ↦ Re Tr(ρ X ρ Y)`. -/
noncomputable def quatForm : LinearMap.BilinForm ℝ ℍ[ℝ] :=
  ((LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).compl₁₂ quatRep quatRep).compr₂
    (Complex.reLm ∘ₗ Matrix.traceLinearMap (Fin 2) ℝ ℂ)

/-- `quatForm X Y = Re Tr(ρ X ρ Y)`. -/
theorem quatForm_apply (X Y : ℍ[ℝ]) :
    quatForm X Y = (Matrix.trace (quatRep X * quatRep Y)).re :=
  rfl

/-- `quatForm X Y = 2 Re(XY)`. -/
theorem quatForm_apply_eq (X Y : ℍ[ℝ]) : quatForm X Y = 2 * (X * Y).re := by
  rw [quatForm_apply, ← quatRep_mul, re_trace_quatRep]

/-- `quatRep` as a morphism of real Lie algebras into `gl(2, ℂ)`. -/
noncomputable def quatLieRep : ℍ[ℝ] →ₗ⁅ℝ⁆ Matrix (Fin 2) (Fin 2) ℂ :=
  { quatRep with map_lie' := fun {X Y} ↦ quatRep_lie X Y }

/-- The generators `1, i, j, k`, each divided by `√2`. -/
noncomputable def quatGenerators : Module.Basis (Fin 4) ℝ ℍ[ℝ] :=
  (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)).map
    (LinearEquiv.smulOfNeZero ℝ ℍ[ℝ] (Real.sqrt 2)⁻¹ (by positivity))

/-- The `a`-th generator is the `a`-th of `1, i, j, k` times `1/√2`. -/
theorem quatGenerators_apply (a : Fin 4) :
    quatGenerators a = (Real.sqrt 2)⁻¹ •
      QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) a := rfl

/-- The trace of the fundamental representation on `ℍ` with the generators `1, i, j, k` over
`√2`, orthonormal up to sign. -/
noncomputable def quatGaugeTrace : GaugeTrace ℍ[ℝ] (Fin 4) where
  form := quatForm
  basis := quatGenerators
  exists_realisation := by
    refine ⟨2, quatLieRep, ?_, fun X Y ↦ Complex.ext rfl ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      replace hg : ∑ a, g a • ((Real.sqrt 2)⁻¹ •
          quatRep (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) a)) = 0 :=
        (Finset.sum_congr rfl fun a _ ↦ congrArg (g a • ·) (map_smul quatRep _ _).symm).trans hg
      have h00 := congrFun (congrFun hg 0) 0
      have h01 := congrFun (congrFun hg 0) 1
      have h10 := congrFun (congrFun hg 1) 0
      have h11 := congrFun (congrFun hg 1) 1
      simp [Fin.sum_univ_four, quatRep, Complex.ext_iff,
        QuaternionAlgebra.basisOneIJK] at h00 h01 h10 h11
      have hs : Real.sqrt 2 / 2 ≠ 0 := by positivity
      intro a
      fin_cases a <;> simp [Complex.ext_iff] <;> constructor <;>
        exact mul_right_cancel₀ hs
          (by linarith [h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2])
    · show (0 : ℝ) = (Matrix.trace (quatRep X * quatRep Y)).im
      rw [← quatRep_mul]
      simp [quatRep, Matrix.trace_fin_two]
  isOrthonormal := by
    have h : ∀ a b, quatForm (quatGenerators a) (quatGenerators b) =
        if a = b then (if a = 0 then 1 else -1) else 0 := by
      intro a b
      have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
      have hs : ∀ (c : ℝ) (X Y : ℍ[ℝ]), quatForm (c • X) (c • Y) = c * c * (2 * (X * Y).re) :=
        fun c X Y ↦ by
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, quatForm_apply_eq]
          ring
      refine (hs (Real.sqrt 2)⁻¹ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) a)
        (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1) b)).trans ?_
      rw [h2]
      fin_cases a <;> fin_cases b <;>
        simp [QuaternionAlgebra.basisOneIJK] <;> erw [Quaternion.re_mul] <;> simp
    refine ⟨fun a ↦ ?_, fun a b hab ↦ (h a b).trans (if_neg hab)⟩
    rw [h, if_pos rfl]
    split_ifs <;> simp

/-- The form of `quatGaugeTrace` is `2 Re(XY)`. -/
theorem quatGaugeTrace_form (X Y : ℍ[ℝ]) : quatGaugeTrace.form X Y = 2 * (X * Y).re :=
  quatForm_apply_eq X Y

/-- The normalisation of `quatGaugeTrace`, in the shape that `flatValues` takes: the fundamental
representation `ρ` on `ℂ²`, with `Re Tr(ρ X ρ Y)` the form. -/
theorem quatGaugeTrace_hnorm : ∃ (n : ℕ) (ρ : ℍ[ℝ] →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
    (∀ X Y, ρ ⁅X, Y⁆ = ρ X * ρ Y - ρ Y * ρ X) ∧
      ∀ X Y, quatGaugeTrace.form X Y = (Matrix.trace (ρ X * ρ Y)).re :=
  ⟨2, quatRep, quatRep_lie, fun _ _ ↦ rfl⟩

end ChernSimons.FlatValuesS3
