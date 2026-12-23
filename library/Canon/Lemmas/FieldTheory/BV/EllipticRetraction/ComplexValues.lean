/-
The complexification of real vectors and real matrices.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Complex values for real fields

A real vector is a complex one with real entries, and a real matrix acts on complex vectors
through the real and the imaginary part.  Symmetric matrices become self-adjoint maps.

## Main definitions

* `BVTheory.complexVec`, `BVTheory.reVec`, `BVTheory.imVec`: the real and imaginary parts.
* `BVTheory.complexMatrix`: the action of a real matrix on complex vectors.
-/

open scoped ContDiff Matrix

noncomputable section

namespace BVTheory

variable {N : ℕ}

/-- A real vector with complex values. -/
def complexVec : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 fun a => (u a : ℂ)
      map_add' := fun u v => PiLp.ext fun a => by simp
      map_smul' := fun c u => PiLp.ext fun a => by simp [Complex.real_smul] }

/-- The real part of a complex vector. -/
def reVec : EuclideanSpace ℂ (Fin N) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun a =>
    Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ)

/-- The imaginary part of a complex vector. -/
def imVec : EuclideanSpace ℂ (Fin N) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun a =>
    Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ)

/-- The entries of a real vector. -/
@[simp]
theorem complexVec_apply (u : Fin N → ℝ) (a : Fin N) : complexVec u a = (u a : ℂ) := rfl

/-- The entries of the real part. -/
@[simp]
theorem reVec_apply (v : EuclideanSpace ℂ (Fin N)) (a : Fin N) : reVec v a = (v a).re := rfl

/-- The entries of the imaginary part. -/
@[simp]
theorem imVec_apply (v : EuclideanSpace ℂ (Fin N)) (a : Fin N) : imVec v a = (v a).im := rfl

/-- A complex vector is made of its two parts. -/
theorem complexVec_reVec_add (v : EuclideanSpace ℂ (Fin N)) :
    complexVec (reVec v) + Complex.I • complexVec (imVec v) = v :=
  PiLp.ext fun a => by simp [mul_comm Complex.I]

/-- The real part of a vector made of two real ones. -/
@[simp]
theorem reVec_add_I_smul (u w : Fin N → ℝ) :
    reVec (complexVec u + Complex.I • complexVec w) = u :=
  funext fun a => by simp

/-- The imaginary part of a vector made of two real ones. -/
@[simp]
theorem imVec_add_I_smul (u w : Fin N → ℝ) :
    imVec (complexVec u + Complex.I • complexVec w) = w :=
  funext fun a => by simp

/-- The two parts of a vector made of two real ones determine them. -/
theorem complexVec_add_I_smul_inj {u w u' w' : Fin N → ℝ}
    (h : complexVec u + Complex.I • complexVec w = complexVec u' + Complex.I • complexVec w') :
    u = u' ∧ w = w' :=
  ⟨by simpa using congrArg reVec h, by simpa using congrArg imVec h⟩

/-- A real matrix acting on complex vectors. -/
def complexMatrix (P : Matrix (Fin N) (Fin N) ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofRealHom)

/-- The entries of the value of a real matrix. -/
theorem complexMatrix_apply (P : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℂ (Fin N))
    (a : Fin N) : complexMatrix P v a = ∑ b, (P a b : ℂ) * v b := by
  show WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℂ) (P.map Complex.ofRealHom) v) a = _
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

/-- On real vectors it is the matrix. -/
@[simp]
theorem complexMatrix_complexVec (P : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ) :
    complexMatrix P (complexVec u) = complexVec (P *ᵥ u) :=
  PiLp.ext fun a => by simp [complexMatrix_apply, Matrix.mulVec, dotProduct]

/-- On a vector made of two real ones. -/
theorem complexMatrix_add_I_smul (P : Matrix (Fin N) (Fin N) ℝ) (u w : Fin N → ℝ) :
    complexMatrix P (complexVec u + Complex.I • complexVec w) =
      complexVec (P *ᵥ u) + Complex.I • complexVec (P *ᵥ w) := by
  simp

/-- Products of matrices are composites. -/
theorem complexMatrix_mul (P R : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℂ (Fin N)) :
    complexMatrix P (complexMatrix R v) = complexMatrix (P * R) v := by
  simp only [complexMatrix, Matrix.map_mul, map_mul]
  rfl

/-- The zero matrix. -/
@[simp]
theorem complexMatrix_zero : complexMatrix (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  simp [complexMatrix]

/-- Sums of matrices are sums. -/
theorem complexMatrix_sum {β : Type*} (s : Finset β) (P : β → Matrix (Fin N) (Fin N) ℝ) :
    complexMatrix (∑ b ∈ s, P b) = ∑ b ∈ s, complexMatrix (P b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, ← ih, complexMatrix, complexMatrix,
      complexMatrix, Matrix.map_add _ (map_add _), map_add]

/-- Symmetric matrices are self-adjoint. -/
theorem adjoint_complexMatrix {P : Matrix (Fin N) (Fin N) ℝ} (hP : Pᵀ = P) :
    ContinuousLinearMap.adjoint (complexMatrix P) = complexMatrix P := by
  rw [← ContinuousLinearMap.star_eq_adjoint, complexMatrix, ← map_star, Matrix.star_eq_conjTranspose]
  congr 1
  ext a b
  conv_rhs => rw [← hP]
  simp

/-- A smooth matrix gives a smooth map. -/
theorem contDiffOn_complexMatrix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : F → Matrix (Fin N) (Fin N) ℝ} {O : Set F}
    (hP : ∀ a b, ContDiffOn ℝ ∞ (fun z => P z a b) O) :
    ContDiffOn ℝ ∞ (fun z => complexMatrix (P z)) O := by
  have e : ∀ z, complexMatrix (P z) =
      ∑ a, ∑ b, (P z a b : ℂ) • complexMatrix (Matrix.single a b 1) := fun z => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (P z)]
    simp only [complexMatrix_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [complexMatrix, complexMatrix, ← map_smul]
    congr 1
    ext i j
    simp [Matrix.single_apply]
    split_ifs <;> simp
  simp only [e]
  exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hP a b).smul contDiffOn_const

end BVTheory
