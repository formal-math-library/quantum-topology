import Canon.Lemmas.ComplementaryLemmas.RapoportZink.CyclicCubic.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The reduced norm form of the cyclic order

In the representation of `CyclicOrder O` by matrices over `O[θ]` the determinant of a linear
combination of elements is a polynomial with coefficients in `O`.
-/

open Polynomial

noncomputable section

namespace ComplementaryLemmas.CyclicCubic

variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]

/-- The elements of `O[θ]` that are fixed by `σ` lie in `O`. -/
theorem mem_range_of_rotate_eq {z : CubicRing O} (h : rotate z = z) :
    z ∈ Set.range (algebraMap O (CubicRing O)) := by
  obtain ⟨p, q, r, rfl⟩ := exists_eq_quadratic z
  simp only [map_add, map_mul, map_pow, rotate_theta, AlgHom.commutes] at h
  have h0 : AdjoinRoot.mk (cubic O)
      (C (2 * p - q) * X ^ 2 + C (q + p) * X + C (2 * q - 3 * p)) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    change (2 * algebraMap O (CubicRing O) p - algebraMap O (CubicRing O) q) * theta O ^ 2 +
      (algebraMap O (CubicRing O) q + algebraMap O (CubicRing O) p) * theta O +
        (2 * algebraMap O (CubicRing O) q - 3 * algebraMap O (CubicRing O) p) = 0
    linear_combination (algebraMap O (CubicRing O) p * (theta O - 1)) * theta_eq (O := O) - h
  have h1 : C (2 * p - q) * X ^ 2 + C (q + p) * X + C (2 * q - 3 * p) = 0 := by
    by_contra h1
    refine AdjoinRoot.mk_ne_zero_of_degree_lt monic_cubic h1 (degree_quadratic_lt.trans_eq ?_) h0
    rw [degree_eq_natDegree monic_cubic.ne_zero, natDegree_cubic]
    rfl
  have h2 := congrArg (coeff · 2) h1
  have h3 := congrArg (coeff · 1) h1
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h2 h3
  norm_num at h2 h3
  have hp : p = 0 := (mul_eq_zero.1 (by linear_combination h2 + h3 : 3 * p = 0)).resolve_left
    (by norm_num)
  have hq : q = 0 := by linear_combination h3 - hp
  exact ⟨r, by rw [hp, hq, map_zero, zero_mul, zero_mul, zero_add, zero_add]⟩

variable {m : ℕ} (b : Fin m → CyclicOrder O)

/-- The determinant of a linear combination of elements in the representation over `O[θ]`. -/
def normForm : MvPolynomial (Fin m) (CubicRing O) :=
  (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) (CubicRing O)) •
    (CyclicOrder.matrixOf (AlgHom.id O _) (b i)).map MvPolynomial.C).det

omit [IsDomain O] [CharZero O] in
theorem map_matrixOf {A B : Type*} [CommRing A] [Algebra O A] [CommRing B] [Algebra O B]
    (ι : CubicRing O →ₐ[O] A) (φ : A →ₐ[O] B) (x : CyclicOrder O) :
    (CyclicOrder.matrixOf ι x).map φ = CyclicOrder.matrixOf (φ.comp ι) x := by
  have h (y : A) : φ (2 * y) = 2 * φ y := by rw [map_mul, map_ofNat]
  rw [((CyclicOrder.matrixOf ι x).map φ).eta_fin_three, CyclicOrder.matrixOf]
  exact CyclicOrder.matrix_congr rfl rfl rfl (h _) rfl rfl (h _) (h _) rfl

omit [IsDomain O] [CharZero O] in
theorem matrixOf_uniformizer_mul (x : CyclicOrder O) :
    CyclicOrder.matrixOf (AlgHom.id O _) (CyclicOrder.uniformizer O) *
      CyclicOrder.matrixOf (AlgHom.id O _) x =
    (CyclicOrder.matrixOf (AlgHom.id O _) x).map rotate *
      CyclicOrder.matrixOf (AlgHom.id O _) (CyclicOrder.uniformizer O) := by
  have h : (CyclicOrder.matrixOf (AlgHom.id O _) x).map rotate =
      CyclicOrder.matrixOf (AlgHom.id O _) ⟨rotate x.a, rotate x.b, rotate x.c⟩ :=
    map_matrixOf _ _ x
  rw [h, ← CyclicOrder.matrixOf_mul, ← CyclicOrder.matrixOf_mul]
  refine congrArg _ (CyclicOrder.ext ?_ ?_ ?_) <;>
    simp only [CyclicOrder.mul_a, CyclicOrder.mul_b, CyclicOrder.mul_c, CyclicOrder.uniformizer_a,
      CyclicOrder.uniformizer_b, CyclicOrder.uniformizer_c, map_zero, map_one] <;> ring

omit [IsDomain O] [CharZero O] in
theorem two_mul_normForm :
    2 * normForm b =
      MvPolynomial.map (rotate : CubicRing O →ₐ[O] _).toRingHom (normForm b) * 2 := by
  have h2 : ((CyclicOrder.matrixOf (AlgHom.id O _) (CyclicOrder.uniformizer O)).map
      (MvPolynomial.C (σ := Fin m))).det = 2 := by
    rw [CyclicOrder.matrixOf, Matrix.det_fin_three]
    simp [map_ofNat]
  rw [← h2, normForm, RingHom.map_det, ← Matrix.det_mul, ← Matrix.det_mul]
  refine congrArg Matrix.det ?_
  rw [Matrix.mul_sum, map_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun M => M.map (MvPolynomial.C (σ := Fin m))) (matrixOf_uniformizer_mul (b i))
  simp only [Matrix.map_mul] at h
  rw [Matrix.mul_smul, h, ← Matrix.smul_mul]
  refine congrArg (· * _) (Matrix.ext fun j l => ?_)
  rw [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply,
    Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul,
    MvPolynomial.map_X, MvPolynomial.map_C]
  rfl

omit [IsDomain O] [CharZero O] in
/-- The determinant in the representation that belongs to a homomorphism of `O[θ]`. -/
theorem map_normForm {A : Type*} [CommRing A] [Algebra O A] (ι : CubicRing O →ₐ[O] A) :
    (normForm b).map ι.toRingHom = (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) A) •
      (CyclicOrder.matrixOf ι (b i)).map MvPolynomial.C).det := by
  rw [normForm, RingHom.map_det, map_sum]
  refine congrArg Matrix.det (Finset.sum_congr rfl fun i _ => Matrix.ext fun j l => ?_)
  have h := congrFun (congrFun (map_matrixOf (AlgHom.id O _) ι (b i)) j) l
  rw [Matrix.map_apply, AlgHom.comp_id] at h
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, MvPolynomial.map_X,
    MvPolynomial.map_C, ← h]
  rfl

/-- The determinant has coefficients in `O`. -/
theorem exists_map_eq_normForm :
    ∃ P : MvPolynomial (Fin m) O, P.map (algebraMap O (CubicRing O)) = normForm b := by
  refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun z hz => ?_
  obtain ⟨s, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
  refine mem_range_of_rotate_eq ?_
  have h := congrArg (MvPolynomial.coeff s) (two_mul_normForm b)
  rw [← map_ofNat (MvPolynomial.C (σ := Fin m)) 2, mul_comm _ (MvPolynomial.C 2),
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at h
  refine (smul_right_injective (CubicRing O) (two_ne_zero (α := O)) ?_).symm
  change (2 : O) • _ = (2 : O) • _
  rw [Algebra.smul_def, Algebra.smul_def, map_ofNat]
  exact h

end ComplementaryLemmas.CyclicCubic
