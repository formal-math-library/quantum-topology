import Canon.DerivedGeometry.DG.LineDerivation
import Canon.Lemmas.DerivedGeometry.DGExamples.TwoTermModule
import Mathlib.Data.Matrix.Mul

/-!
# Connections on the line given by a matrix

The trivial module over `k[x]` with the connection `u ↦ u' + A u` of a square matrix `A`, and the
complex of multiplication by a scalar with the connection that differentiates the coefficients.

## Main definitions

* `DerivedGeometry.DGExamples.matrixConnection A`: the module with the connection `d/dx + A`;
* `DerivedGeometry.DGExamples.scalarComplex c`: the complex of multiplication by `c`.
-/

universe u

open MvPolynomial

namespace DerivedGeometry.DGExamples

variable {k : Type u} [CommRing k] {ι : Type u}

/-- In characteristic zero a polynomial without derivative is constant. -/
theorem eq_C_of_pderiv_eq_zero [Algebra ℚ k] {p : MvPolynomial (Fin 1) k} (hp : pderiv 0 p = 0) :
    p = C (constantCoeff p) := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_C]
  split_ifs with hm
  · rw [← hm, constantCoeff_eq]
  · have h0 : m 0 ≠ 0 := fun h => hm (Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i, h]; rfl)
    have h1 : m - Finsupp.single 0 1 + Finsupp.single 0 1 = m := by
      refine Finsupp.ext fun i => ?_
      rw [Fin.fin_one_eq_zero i]
      simp
      omega
    have h2 := congrArg (coeff (m - Finsupp.single 0 1)) hp
    rw [coeff_pderiv, h1, coeff_zero] at h2
    have h3 : IsUnit (((m - Finsupp.single 0 1 : Fin 1 →₀ ℕ) 0 : k) + 1) := by
      have := (IsUnit.mk0 (((m - Finsupp.single 0 1 : Fin 1 →₀ ℕ) 0 : ℚ) + 1)
        (by positivity)).map (algebraMap ℚ k)
      simpa using this
    exact h3.mul_left_eq_zero.1 h2

/-- A free module over an algebra without differential has none. -/
theorem free_d {A : DGAlgCat.{u} k} (hA : ∀ a, A.d a = 0) (degree : ι → ℤ) (u : ι →₀ A.carrier) :
    (SemifreeModule.free A degree).toDGModule.d u = 0 := by
  show SemifreeModule.extendD A (fun _ => 0) u = 0
  induction u using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add u v hu hv => rw [map_add, hu, hv, add_zero]
  | single i c => rw [SemifreeModule.extendD_single, smul_zero, add_zero, hA, Finsupp.single_zero]

variable [Fintype ι] (A : Matrix ι ι (MvPolynomial (Fin 1) k))

/-- The operator `u ↦ u' + A u` on vectors of polynomials. -/
noncomputable def matrixDel : (ι →₀ MvPolynomial (Fin 1) k) →+ (ι →₀ MvPolynomial (Fin 1) k) where
  toFun u := Finsupp.equivFunOnFinite.symm fun i => pderiv 0 (u i) + A.mulVec u i
  map_zero' := Finsupp.ext fun i => by simp
  map_add' u v := Finsupp.ext fun i => by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_add, Matrix.mulVec_add,
      Pi.add_apply, map_add]
    abel

theorem matrixDel_apply (u : ι →₀ MvPolynomial (Fin 1) k) (i : ι) :
    matrixDel A u i = pderiv 0 (u i) + A.mulVec u i := rfl

theorem matrixDel_smul (r : MvPolynomial (Fin 1) k) (u : ι →₀ MvPolynomial (Fin 1) k) :
    matrixDel A (r • u) = pderiv 0 r • u + r • matrixDel A u := Finsupp.ext fun i => by
  simp only [matrixDel_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_smul,
    Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, pderiv_mul, mul_add]
  abel

theorem matrixDel_mem {n : ℤ} {u : ι →₀ MvPolynomial (Fin 1) k}
    (hu : ∀ i, u i ∈ CommDGAlgCat.degreeZeroDeg k (MvPolynomial (Fin 1) k) n) (i : ι) :
    matrixDel A u i ∈ CommDGAlgCat.degreeZeroDeg k (MvPolynomial (Fin 1) k) n := by
  by_cases hn : n = 0
  · exact hn ▸ CommDGAlgCat.mem_degreeZeroDeg_zero _
  · rw [show u = 0 from Finsupp.ext fun j => CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn (hu j),
      map_zero]
    exact zero_mem _

omit [Fintype ι] in
theorem matrixModule_d (u : ι →₀ MvPolynomial (Fin 1) k) :
    (SemifreeModule.free (polynomialDGAlgebra k 1).1.obj fun _ : ι => (0 : ℤ)).toDGModule.d u = 0 :=
  free_d (A := (polynomialDGAlgebra k 1).1.obj) (fun _ => rfl) _ u

/-- The free module on `ι` over `k[x]`, with the connection `u ↦ u' + A u`. -/
noncomputable def matrixConnection : ConnectionModule (lineDerivation k) where
  toSemifree := SemifreeModule.free _ fun _ : ι => (0 : ℤ)
  del := matrixDel (ι := ι) A
  del_mem {n _} hu i := matrixDel_mem (ι := ι) A (n := n - 0) hu i
  del_smul := matrixDel_smul (ι := ι) A
  del_d u := (congrArg (matrixDel (ι := ι) A) (matrixModule_d (ι := ι) u)).trans
    ((map_zero (matrixDel (ι := ι) A)).trans (matrixModule_d (ι := ι) (matrixDel A u)).symm)

/-- The complex of multiplication by the scalar `c` on `k[x]`, with the connection that
differentiates the coefficients. -/
noncomputable def scalarComplex (c : k) : ConnectionModule (lineDerivation k) :=
  ConnectionModule.ofConstant (lineDerivation k)
    (multiplication k (C c : MvPolynomial (Fin 1) k)) fun i j => by
      by_cases hi : i.down = 1
      · by_cases hj : j = ⟨0⟩
        · subst hj
          simp only [hi, if_true, Finsupp.single_eq_same]
          exact pderiv_C
        · simp [hi, Finsupp.single_eq_of_ne hj]
      · simp [hi]

theorem eq_single_zero {E : Type*} [Zero E] {v : ULift.{u} (Fin 2) →₀ E} {a : E} (h₀ : v ⟨0⟩ = a)
    (h₁ : v ⟨1⟩ = 0) : v = Finsupp.single ⟨0⟩ a :=
  Finsupp.ext fun ⟨i⟩ => by
    fin_cases i
    · exact h₀.trans Finsupp.single_eq_same.symm
    · exact h₁.trans (Finsupp.single_eq_of_ne (by simp)).symm

/-- The differential of the complex of a scalar. -/
theorem scalarComplex_d (c : k) (u : ULift.{u} (Fin 2) →₀ MvPolynomial (Fin 1) k) :
    (scalarComplex c).toSemifree.toDGModule.d u =
      (Finsupp.single ⟨0⟩ (u ⟨1⟩ * C c) : ULift.{u} (Fin 2) →₀ MvPolynomial (Fin 1) k) :=
  eq_single_zero (multiplication_d_zero (C c : MvPolynomial (Fin 1) k) u)
    (multiplication_d_one (C c : MvPolynomial (Fin 1) k) u)

end DerivedGeometry.DGExamples
