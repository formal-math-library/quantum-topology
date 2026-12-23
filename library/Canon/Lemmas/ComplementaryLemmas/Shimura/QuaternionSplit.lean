import Canon.Lemmas.ComplementaryLemmas.Shimura.QuaternionGroup
import Canon.NumberTheory.Automorphic.AdelicQuotient
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Quaternions and matrices of size two

If `-1` is a sum of two squares in a ring in which two is invertible, then the Hamilton quaternions
over it are the matrices of size two.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGroup
open scoped Quaternion

namespace ComplementaryLemmas.QuaternionGroup

section Ring

variable {A : Type*} [CommRing A] (a b c : A)

/-- The matrix of a quaternion for a solution of `a² + b² = -1`. -/
def toMatrix (x : ℍ[A]) : Matrix (Fin 2) (Fin 2) A :=
  !![x.re + a * x.imJ - b * x.imK, -x.imI + b * x.imJ + a * x.imK;
    x.imI + b * x.imJ + a * x.imK, x.re - a * x.imJ + b * x.imK]

/-- The quaternion of a matrix for a solution of `a² + b² = -1` and `2 c = 1`. -/
def ofMatrix (M : Matrix (Fin 2) (Fin 2) A) : ℍ[A] :=
  ⟨c * (M 0 0 + M 1 1), c * (M 1 0 - M 0 1),
    -c * (a * (M 0 0 - M 1 1) + b * (M 0 1 + M 1 0)),
    -c * (a * (M 0 1 + M 1 0) - b * (M 0 0 - M 1 1))⟩

theorem re_ofMatrix (M : Matrix (Fin 2) (Fin 2) A) :
    (ofMatrix a b c M).re = c * (M 0 0 + M 1 1) := rfl

theorem imI_ofMatrix (M : Matrix (Fin 2) (Fin 2) A) :
    (ofMatrix a b c M).imI = c * (M 1 0 - M 0 1) := rfl

theorem imJ_ofMatrix (M : Matrix (Fin 2) (Fin 2) A) : (ofMatrix a b c M).imJ =
    -c * (a * (M 0 0 - M 1 1) + b * (M 0 1 + M 1 0)) := rfl

theorem imK_ofMatrix (M : Matrix (Fin 2) (Fin 2) A) : (ofMatrix a b c M).imK =
    -c * (a * (M 0 1 + M 1 0) - b * (M 0 0 - M 1 1)) := rfl

/-- The matrix of a product. -/
theorem toMatrix_mul_add (x y : ℍ[A]) :
    toMatrix a b x * toMatrix a b y = toMatrix a b (x * y) + (a ^ 2 + b ^ 2 + 1) •
      !![x.imJ * y.imJ + x.imK * y.imK, x.imJ * y.imK - x.imK * y.imJ;
        x.imK * y.imJ - x.imJ * y.imK, x.imJ * y.imJ + x.imK * y.imK] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem toMatrix_one : toMatrix a b (1 : ℍ[A]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]

variable {a b c}

theorem ofMatrix_one (hc : 2 * c = 1) : ofMatrix a b c 1 = 1 := by
  ext <;> simp [re_ofMatrix, imI_ofMatrix, imJ_ofMatrix, imK_ofMatrix]
  linear_combination hc

variable {e : A} (he : e * (a ^ 2 + b ^ 2 + 1) = 0) (hc : 2 * c = 1)

include he

/-- Where `a² + b² = -1`, the matrix of a product is the product of the matrices. -/
theorem smul_toMatrix_mul (x y : ℍ[A]) :
    e • toMatrix a b (x * y) = e • (toMatrix a b x * toMatrix a b y) := by
  rw [toMatrix_mul_add, smul_add, smul_smul, he, zero_smul, add_zero]

include hc

/-- Where `a² + b² = -1`, a matrix is the matrix of its quaternion. -/
theorem smul_toMatrix_ofMatrix (M : Matrix (Fin 2) (Fin 2) A) :
    e • toMatrix a b (ofMatrix a b c M) = e • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofMatrix]
  · linear_combination (e * M 0 0) * hc - c * (M 0 0 - M 1 1) * he
  · linear_combination (e * M 0 1) * hc - c * (M 0 1 + M 1 0) * he
  · linear_combination (e * M 1 0) * hc - c * (M 0 1 + M 1 0) * he
  · linear_combination (e * M 1 1) * hc + c * (M 0 0 - M 1 1) * he

/-- Where `a² + b² = -1`, a quaternion is the quaternion of its matrix. -/
theorem smul_ofMatrix_toMatrix (x : ℍ[A]) :
    e • ofMatrix a b c (toMatrix a b x) = e • x := by
  ext <;> simp [toMatrix, re_ofMatrix, imI_ofMatrix, imJ_ofMatrix, imK_ofMatrix]
  · linear_combination (e * x.re) * hc
  · linear_combination (e * x.imI) * hc
  · linear_combination (e * x.imJ) * hc - 2 * c * x.imJ * he
  · linear_combination (e * x.imK) * hc - 2 * c * x.imK * he

/-- Where `a² + b² = -1`, the quaternion of a product is the product of the quaternions. -/
theorem smul_ofMatrix_mul (M N : Matrix (Fin 2) (Fin 2) A) :
    e • ofMatrix a b c (M * N) = e • (ofMatrix a b c M * ofMatrix a b c N) := by
  have h (P : Matrix (Fin 2) (Fin 2) A) : ofMatrix a b c (e • P) = e • ofMatrix a b c P := by
    ext <;> simp [re_ofMatrix, imI_ofMatrix, imJ_ofMatrix, imK_ofMatrix] <;> ring
  have h' : e • (toMatrix a b (ofMatrix a b c M) * toMatrix a b (ofMatrix a b c N)) =
      e • (M * N) := by
    rw [← smul_mul_assoc, smul_toMatrix_ofMatrix he hc, smul_mul_assoc, ← mul_smul_comm,
      smul_toMatrix_ofMatrix he hc, mul_smul_comm]
  rw [← smul_ofMatrix_toMatrix he hc (ofMatrix a b c M * ofMatrix a b c N), ← h, ← h,
    smul_toMatrix_mul he, h']

end Ring

section Split

variable {A : Type*} [CommRing A] {a b c : A}

/-- If `a² + b² = -1` and `2 c = 1`, then the quaternions are the matrices of size two. -/
def splitEquiv (h : a ^ 2 + b ^ 2 = -1) (hc : 2 * c = 1) :
    ℍ[A] ≃ₐ[A] Matrix (Fin 2) (Fin 2) A :=
  have he : 1 * (a ^ 2 + b ^ 2 + 1) = 0 := by rw [h, neg_add_cancel, mul_zero]
  { toFun := toMatrix a b
    invFun := ofMatrix a b c
    left_inv x := by simpa using smul_ofMatrix_toMatrix he hc x
    right_inv M := by simpa using smul_toMatrix_ofMatrix he hc M
    map_mul' x y := by simpa using smul_toMatrix_mul he x y
    map_add' x y := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix] <;> ring
    commutes' r := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [toMatrix, Matrix.algebraMap_matrix_apply] }

/-- The matrix of the image of a quaternion. -/
theorem toMatrix_map {B : Type*} [CommRing B] (f : A →+* B) (x : ℍ[A]) :
    toMatrix (f a) (f b) (map f x) = (toMatrix a b x).map f := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]

/-- The quaternion of the image of a matrix. -/
theorem ofMatrix_map {B : Type*} [CommRing B] (f : A →+* B) (M : Matrix (Fin 2) (Fin 2) A) :
    ofMatrix (f a) (f b) (f c) (M.map f) = map f (ofMatrix a b c M) := by
  ext <;> simp [re_ofMatrix, imI_ofMatrix, imJ_ofMatrix, imK_ofMatrix]

end Split

/-- **The units of the quaternions are the group of invertible matrices of size two** over a ring
with `a² + b² = -1` and `2 c = 1`. -/
def splitIso {k : Type u} [CommRing k] {a b c : k} (h : a ^ 2 + b ^ 2 = -1) (hc : 2 * c = 1) :
    units k ≅ generalLinearFin 2 :=
  have ha (A : CommAlgCat.{u} k) : algebraMap k A a ^ 2 + algebraMap k A b ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_neg, map_one]
  have hc' (A : CommAlgCat.{u} k) : 2 * algebraMap k A c = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, hc, map_one]
  NatIso.ofComponents (fun A => (Units.mapEquiv (splitEquiv (ha A) (hc' A)).toMulEquiv).toGrpIso)
    fun {A B} f => GrpCat.hom_ext (MonoidHom.ext fun x => Units.ext (by
      have h := toMatrix_map (a := algebraMap k A a) (b := algebraMap k A b) f.hom.toRingHom
        (show ℍ[A]ˣ from x).1
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, AlgHom.commutes] at h
      exact h))

section Conjugate

variable {K : Type*} [Field K]

/-- **Any two actions of the quaternions on a plane are conjugate**, if one of them gives all
matrices. -/
theorem exists_conj (φ : ℍ[K] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K)
    (ψ : ℍ[K] →ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ∃ g : GL (Fin 2) K, ∀ x, ψ x = g.1 * φ x * g⁻¹.1 := by
  let σ := ψ.comp φ.symm.toAlgHom
  have hσ : Function.Bijective σ := by
    have h : Function.Injective σ := σ.toRingHom.injective
    exact ⟨h, (LinearMap.injective_iff_surjective (f := σ.toLinearMap)).1 h⟩
  let τ := (Matrix.toLinAlgEquiv'.symm.trans (AlgEquiv.ofBijective σ hσ)).trans
    (Matrix.toLinAlgEquiv' (R := K) (n := Fin 2))
  obtain ⟨T, hT⟩ := τ.eq_linearEquivConjAlgEquiv
  let m := LinearMap.toMatrixAlgEquiv' (R := K) (n := Fin 2)
  have hm (e : (Fin 2 → K) ≃ₗ[K] Fin 2 → K) : m e.toLinearMap * m e.symm.toLinearMap = 1 := by
    rw [← map_mul, ← map_one m]
    exact congrArg m (LinearMap.ext e.apply_symm_apply)
  refine ⟨⟨m T.toLinearMap, m T.symm.toLinearMap, hm T, hm T.symm⟩, fun x => ?_⟩
  have h1 : ψ x = m (τ (Matrix.toLinAlgEquiv' (φ x))) := by
    simp [τ, σ, m]
  rw [h1, hT, LinearEquiv.conjAlgEquiv_apply]
  change m (T.toLinearMap * (Matrix.toLinAlgEquiv' (φ x) * T.symm.toLinearMap)) = _
  rw [map_mul, map_mul, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv', mul_assoc]
  rfl

end Conjugate

end ComplementaryLemmas.QuaternionGroup
