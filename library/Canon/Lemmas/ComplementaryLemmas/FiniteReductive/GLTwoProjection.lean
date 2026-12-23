import Canon.AlgebraicGeometry.Group.Reductive.Representation
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoPoints

/-!
# The cocharacters of `GL₂` given by projections

A projection `E` of rank one of a plane gives the cocharacter `t ↦ t E + (1 - E)` of `GL₂`.  Its
centraliser consists of the matrices that commute with `E`, and its parabolic subgroup of those that
keep the image of `E`.

## Main definitions

* `ComplementaryLemmas.GLTwoProjection.cocharacter`

## Main results

* `ComplementaryLemmas.GLTwoProjection.mem_dynamicLevi_iff`
* `ComplementaryLemmas.GLTwoProjection.mem_dynamicParabolic_iff`
-/

noncomputable section

open HopfAlgebra HopfPoint Matrix ComplementaryLemmas.GLTwoFrobenius
open scoped LaurentPolynomial TensorProduct

namespace ComplementaryLemmas.GLTwoProjection

variable {k : Type} [Field k] {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The matrix of a point of `GL₂`. -/
def toMatrix : Points k (GLTwo k) R →* Matrix (Fin 2) (Fin 2) R :=
  (Units.coeHom _).comp (matrixHom k R)

theorem toMatrix_injective : Function.Injective (toMatrix (k := k) (R := R)) :=
  Units.val_injective.comp (pointsEquiv k R).symm.injective

theorem isUnit_toMatrix (g : Points k (GLTwo k) R) : IsUnit (toMatrix g) :=
  (matrixHom k R g).isUnit

theorem exists_toMatrix_eq {M : Matrix (Fin 2) (Fin 2) R} (hM : IsUnit M) :
    ∃ g : Points k (GLTwo k) R, toMatrix g = M :=
  ⟨pointsEquiv k R hM.unit, congrArg Units.val ((pointsEquiv k R).symm_apply_apply hM.unit)⟩

theorem toMatrix_pointsMap (φ : R →ₐ[k] S) (g : Points k (GLTwo k) R) :
    toMatrix (pointsMap k (GLTwo k) φ g) = (toMatrix g).map φ := rfl

section Cocharacter

variable (E : Matrix (Fin 2) (Fin 2) k)

/-- The matrix `t E + (1 - E)`. -/
def family (t : R) : Matrix (Fin 2) (Fin 2) R :=
  (t - 1) • E.map (algebraMap k R) + 1

theorem map_family (φ : R →ₐ[k] S) (t : R) : (family E t).map φ = family E (φ t) := by
  ext i j
  simp [family, Matrix.one_apply, apply_ite φ]

theorem family_one : family E (1 : R) = 1 := by
  rw [family, sub_self, zero_smul, zero_add]

theorem family_zero : family E (0 : k) = 1 - E := by
  rw [family, zero_sub, neg_smul, one_smul, neg_add_eq_sub]
  rfl

variable {E} (h1 : E 0 0 + E 1 1 = 1) (h2 : E.det = 0)

include h1 h2

theorem det_family (t : R) : (family E t).det = t := by
  have e1 := congrArg (algebraMap k R) h1
  have e2 := congrArg (algebraMap k R) h2
  rw [det_fin_two] at e2
  simp only [map_add, map_one, map_sub, map_mul, map_zero] at e1 e2
  rw [family, det_fin_two]
  simp [Matrix.smul_apply]
  linear_combination (t - 1) * e1 + (t - 1) ^ 2 * e2

theorem mul_self : E * E = E := by
  rw [det_fin_two] at h2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination E 0 0 * h1 - h2
  · linear_combination E 0 1 * h1
  · linear_combination E 1 0 * h1
  · linear_combination E 1 1 * h1 - h2

theorem family_mul (s t : R) : family E s * family E t = family E (s * t) := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M.map (algebraMap k R)) (mul_self h1 h2)
  simp only [Matrix.map_mul] at h
  simp only [family, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h, mul_one, one_mul]
  module

theorem isUnit_family : IsUnit (family E (LaurentPolynomial.T 1 : k[T;T⁻¹]) 0 0 *
    family E (LaurentPolynomial.T 1) 1 1 - family E (LaurentPolynomial.T 1) 0 1 *
      family E (LaurentPolynomial.T 1) 1 0) := by
  rw [← det_fin_two, det_family h1 h2]
  exact LaurentPolynomial.isUnit_T 1

/-- The cocharacter `t ↦ t E + (1 - E)` of `GL₂`. -/
def cocharacter : GLTwo k →ₐc[k] k[T;T⁻¹] :=
  BialgHom.ofAlgHom
    (GLTwo.lift (fun i j => family E (LaurentPolynomial.T 1) i j) (isUnit_family h1 h2))
    (GLTwo.algHom_ext fun i j => by
      have h := congrFun (congrFun (map_family E (Bialgebra.counitAlgHom k k[T;T⁻¹])
        (LaurentPolynomial.T 1)) i) j
      rw [AlgHom.comp_apply, GLTwo.lift_x]
      refine Eq.trans h ?_
      have h' : Bialgebra.counitAlgHom k k[T;T⁻¹] (LaurentPolynomial.T 1) = 1 := by simp
      rw [h', family_one, Bialgebra.counitAlgHom_apply, GLTwo.counit_x, Matrix.one_apply])
    (GLTwo.algHom_ext fun i j => by
      have h := congrFun (congrFun (map_family E (Bialgebra.comulAlgHom k k[T;T⁻¹])
        (LaurentPolynomial.T 1)) i) j
      rw [AlgHom.comp_apply, AlgHom.comp_apply, GLTwo.lift_x, Bialgebra.comulAlgHom_apply,
        GLTwo.comul_x]
      refine Eq.trans ?_ h.symm
      have h' : Bialgebra.comulAlgHom k k[T;T⁻¹] (LaurentPolynomial.T 1) =
          (Algebra.TensorProduct.includeLeft : _ →ₐ[k] k[T;T⁻¹] ⊗[k] k[T;T⁻¹])
            (LaurentPolynomial.T 1) *
          (Algebra.TensorProduct.includeRight : _ →ₐ[k] k[T;T⁻¹] ⊗[k] k[T;T⁻¹])
            (LaurentPolynomial.T 1) := by simp
      rw [h', ← family_mul h1 h2, ← map_family, ← map_family, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [Matrix.map_apply])

theorem toMatrix_cocharacter :
    toMatrix (Points.ofAlgHom k (GLTwo k) (cocharacter h1 h2 : GLTwo k →ₐ[k] k[T;T⁻¹])) =
      family E (LaurentPolynomial.T 1) :=
  Matrix.ext fun i j => GLTwo.lift_x _ (isUnit_family h1 h2) i j

/-- The conjugate of a constant point by the cocharacter. -/
theorem toMatrix_conjByCocharacter_mul (g : Points k (GLTwo k) k) :
    toMatrix (conjByCocharacter (cocharacter h1 h2) k g) * family E (LaurentPolynomial.T 1) =
      family E (LaurentPolynomial.T 1) * (toMatrix g).map LaurentPolynomial.C := by
  have hlift : AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ (AddMonoidAlgebra.of k ℤ) =
      AlgHom.id k k[T;T⁻¹] :=
    (AddMonoidAlgebra.lift k k[T;T⁻¹] ℤ).apply_symm_apply (AlgHom.id k k[T;T⁻¹])
  rw [← toMatrix_cocharacter h1 h2, ← map_mul]
  have h : (toMatrix g).map LaurentPolynomial.C = toMatrix
      (pointsMap k (GLTwo k) (IsScalarTower.toAlgHom k k k[T;T⁻¹]) g) := rfl
  rw [h, ← map_mul, conjByCocharacter, hlift]
  congr 1
  exact inv_mul_cancel_right _ _

theorem eq_conjByCocharacter_iff (g : Points k (GLTwo k) k) (x : Points k (GLTwo k) k[T;T⁻¹]) :
    x = conjByCocharacter (cocharacter h1 h2) k g ↔
      toMatrix x * family E (LaurentPolynomial.T 1) =
        family E (LaurentPolynomial.T 1) * (toMatrix g).map LaurentPolynomial.C := by
  rw [← toMatrix_conjByCocharacter_mul h1 h2]
  refine ⟨fun h => by rw [h], fun h => toMatrix_injective ?_⟩
  rw [← toMatrix_cocharacter h1 h2, ← map_mul, ← map_mul] at h
  exact congrArg toMatrix (mul_right_cancel (toMatrix_injective h))

omit h1 h2 in
/-- An equation between Laurent polynomials that are polynomials. -/
theorem map_toLaurent_mul_family_iff (M : Matrix (Fin 2) (Fin 2) (Polynomial k))
    (A : Matrix (Fin 2) (Fin 2) k) :
    M.map Polynomial.toLaurent * family E (LaurentPolynomial.T 1) =
        family E (LaurentPolynomial.T 1) * A.map LaurentPolynomial.C ↔
      M * family E Polynomial.X = family E Polynomial.X * A.map Polynomial.C := by
  have h : family E (LaurentPolynomial.T 1) =
      (family E (Polynomial.X : Polynomial k)).map (Polynomial.toLaurentAlg (R := k)) := by
    rw [map_family, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
  have h' : A.map LaurentPolynomial.C =
      (A.map Polynomial.C).map (Polynomial.toLaurentAlg (R := k)) :=
    Matrix.ext fun i j => (Polynomial.toLaurent_C _).symm
  have h'' : M.map Polynomial.toLaurent = M.map (Polynomial.toLaurentAlg (R := k)) := rfl
  rw [h, h', h'', ← Matrix.map_mul, ← Matrix.map_mul]
  exact (Matrix.map_injective Polynomial.toLaurent_injective).eq_iff

omit h1 h2 in
/-- The value of such an equation at a number. -/
theorem aeval_mul_family {M : Matrix (Fin 2) (Fin 2) (Polynomial k)}
    {A : Matrix (Fin 2) (Fin 2) k}
    (h : M * family E Polynomial.X = family E Polynomial.X * A.map Polynomial.C) (c : k) :
    M.map (Polynomial.aeval c) * family E c = family E c * A := by
  have h3 := congrArg (fun N => N.map (Polynomial.aeval (R := k) c)) h
  simp only [Matrix.map_mul, map_family, Polynomial.aeval_X] at h3
  rw [h3]
  congr 1
  ext i j
  simp

/-- The centraliser of the cocharacter. -/
theorem mem_dynamicLevi_iff (g : Points k (GLTwo k) k) :
    g ∈ dynamicLevi (cocharacter h1 h2) k ↔ toMatrix g * E = E * toMatrix g := by
  rw [dynamicLevi, Subgroup.mem_comap, MonoidHom.mem_range]
  simp only [eq_conjByCocharacter_iff h1 h2]
  have hC : ∀ x : Points k (GLTwo k) k, toMatrix (pointsMap k (GLTwo k)
      (IsScalarTower.toAlgHom k k k[T;T⁻¹]) x) =
        ((toMatrix x).map Polynomial.C).map Polynomial.toLaurent := fun x =>
    Matrix.ext fun i j => (Polynomial.toLaurent_C _).symm
  simp only [hC, map_toLaurent_mul_family_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h3 := aeval_mul_family hx 0
    have h4 := aeval_mul_family hx 1
    have h5 : ∀ c : k, ((toMatrix x).map Polynomial.C).map (Polynomial.aeval c) = toMatrix x :=
      fun c => Matrix.ext fun i j => by simp
    rw [h5, family_one, mul_one, one_mul] at h4
    rw [h5, family_zero, h4, mul_sub, sub_mul, mul_one, one_mul] at h3
    exact sub_right_injective h3
  · intro h
    refine ⟨g, ?_⟩
    have h3 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M.map Polynomial.C) h
    simp only [Matrix.map_mul] at h3
    rw [family, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
    exact congrArg
      (fun M => (Polynomial.X - 1 : Polynomial k) • M + (toMatrix g).map Polynomial.C) h3

/-- The parabolic subgroup of the cocharacter. -/
theorem mem_dynamicParabolic_iff (g : Points k (GLTwo k) k) :
    g ∈ dynamicParabolic (cocharacter h1 h2) k ↔ toMatrix g * E = E * toMatrix g * E := by
  rw [dynamicParabolic, Subgroup.mem_comap, MonoidHom.mem_range]
  simp only [eq_conjByCocharacter_iff h1 h2]
  have hC : ∀ x : Points k (GLTwo k) (Polynomial k), toMatrix (pointsMap k (GLTwo k)
      ((Polynomial.toLaurentAlg (R := k)).restrictScalars k) x) =
        (toMatrix x).map Polynomial.toLaurent := fun x => rfl
  simp only [hC, map_toLaurent_mul_family_iff]
  constructor
  · rintro ⟨x, hx⟩
    have h3 := congrArg (· * E) (aeval_mul_family hx 0)
    simp only [family_zero, mul_assoc, sub_mul, one_mul, mul_self h1 h2, sub_self, mul_zero] at h3
    rw [mul_assoc]
    exact (sub_eq_zero.1 h3.symm)
  · intro h
    let M : Matrix (Fin 2) (Fin 2) (Polynomial k) := (toMatrix g * E + (1 - E) * toMatrix g).map
      Polynomial.C + (Polynomial.X : Polynomial k) • (E * toMatrix g * (1 - E)).map Polynomial.C
    have hM : M * family E Polynomial.X =
        family E Polynomial.X * (toMatrix g).map Polynomial.C := by
      let φ : Matrix (Fin 2) (Fin 2) k →+* Matrix (Fin 2) (Fin 2) (Polynomial k) :=
        Polynomial.C.mapMatrix
      have e1 : φ E * φ E = φ E := by rw [← map_mul, mul_self h1 h2]
      have e2 : φ E * (φ (toMatrix g) * φ E) = φ (toMatrix g) * φ E := by
        rw [← map_mul, ← map_mul, ← mul_assoc, ← h]
      show (φ (toMatrix g * E + (1 - E) * toMatrix g) + (Polynomial.X : Polynomial k) •
        φ (E * toMatrix g * (1 - E))) * ((Polynomial.X - 1 : Polynomial k) • φ E + 1) =
          ((Polynomial.X - 1 : Polynomial k) • φ E + 1) * φ (toMatrix g)
      simp only [map_add, map_mul, map_sub, add_mul, mul_add, sub_mul, mul_sub, one_mul,
        mul_one, Matrix.mul_smul, Matrix.smul_mul, mul_assoc, e1, e2]
      module
    obtain ⟨x, hx⟩ := exists_toMatrix_eq (k := k) (M := M) ((isUnit_iff_isUnit_det _).2 <| by
      have h3 := congrArg Matrix.det hM
      rw [det_mul, det_mul, det_family h1 h2, mul_comm] at h3
      rw [mul_left_cancel₀ Polynomial.X_ne_zero h3]
      exact (isUnit_iff_isUnit_det _).1 ((isUnit_toMatrix g).map Polynomial.C.mapMatrix))
    exact ⟨x, hx ▸ hM⟩

end Cocharacter

end ComplementaryLemmas.GLTwoProjection
