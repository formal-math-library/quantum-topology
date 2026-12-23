import Canon.KLR.GrothendieckTensorSquare
import Canon.KLR.ParameterPolynomials
import Canon.Algebra.TwistedBialgebra.Sanity
import Canon.Lemmas.Algebra.TwistedBialgebra
import Canon.Lemmas.KLR.EdgeDatum
import Canon.Lemmas.KLR.OneVertexDatum

/-!
# Tests for the twisted tensor square of `K₀(R)`

* The rule: for `x₂` in `K₀(R(ν))` and `x₁'` in `K₀(R(ν'))` the product of `x₁ ⊗ x₂` and
  `x₁' ⊗ x₂'` is `q ^ (-(ν · ν'))` times `(x₁ x₁') ⊗ (x₂ x₂')`, with `i · j` on two vertices;
  the unit is `1 ⊗ 1`; the scalars act on the tensor product; the pairing is the one of `ℕ[I]`
  for Lusztig's algebra; every choice of parameter polynomials of the datum is homogeneous.
* For one vertex `i` with `i · i = 4`, so that the symmetrizer is not `1`, the product of
  `1 ⊗ [R(i)]` and `[R(i)] ⊗ 1` is `q⁻⁴ [R(i)] ⊗ [R(i)]` and is not the product in the other
  order: the algebra is not commutative.
* For two vertices `i`, `j` with `i · j = -1` and `Q_ij = u + v` the product of `1 ⊗ [R(j)]` and `[R(i)] ⊗ 1` is
  `q [R(i)] ⊗ [R(j)]`: the exponent pairs the weight of the second left factor with the weight of
  the first right factor, and is not the value `-2` on either diagonal.
-/

namespace KLRAlgebra.GrothendieckTensorSquareSanity

universe u v

open scoped TensorProduct DirectSum

open LaurentPolynomial

open K0

attribute [local instance] KLRAlgebra.K0.gradedAlgebra

section General

variable {I : Type u} [DecidableEq I] (C : QuantumGroup.CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLR.IsParameterPolynomials C Q)]

set_option maxHeartbeats 4000000 in
-- unfolding the algebra on the Grothendieck groups is slow
/-- The product is the twisted multiplication of the tensor product. -/
theorem mul_eq (s t : (⨁ μ, K₀ C.pairing Q μ) ⊗[ℤ[T;T⁻¹]] ⨁ μ, K₀ C.pairing Q μ) :
    (tensorSquareOf C Q s * tensorSquareOf C Q t : tensorSquare C Q) =
      tensorSquareOf C Q (TwistedBialgebra.mul (isUnit_T 1).unit (weightPairing C)
        (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
          (fun ν => K₀ C.pairing Q ν) (Finsupp.toMultiset ν))) s t) := by
  delta tensorSquareOf tensorSquare
  with_unfolding_all rfl

/-- The rule of the source on tensors of homogeneous elements. -/
theorem mul_of_tmul (ν ν' : Multiset I) (x₁ : ⨁ μ, K₀ C.pairing Q μ) (x₂ : K₀ C.pairing Q ν)
    (x₁' : K₀ C.pairing Q ν') (x₂' : ⨁ μ, K₀ C.pairing Q μ) :
    (tensorSquareOf C Q (x₁ ⊗ₜ DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) ν x₂) *
        tensorSquareOf C Q (DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) ν' x₁' ⊗ₜ x₂') :
      tensorSquare C Q) =
      (T (-weightPairing C (Multiset.toFinsupp ν) (Multiset.toFinsupp ν')) : ℤ[T;T⁻¹]) •
        tensorSquareOf C Q
          ((x₁ * DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) ν' x₁') ⊗ₜ
            (DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) ν x₂ * x₂')) := by
  have h₂ := lof_mem_range C.pairing Q (Multiset.toFinsupp_toMultiset ν).symm x₂
  have h₁ := lof_mem_range C.pairing Q (Multiset.toFinsupp_toMultiset ν').symm x₁'
  rw [mul_eq, TwistedBialgebra.mul_tmul_of_mem (μ := Multiset.toFinsupp ν)
    (ν := Multiset.toFinsupp ν') (isUnit_T 1).unit (weightPairing C)
    (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
      (fun ν => K₀ C.pairing Q ν) (Finsupp.toMultiset ν))) x₁ x₂' h₂ h₁, map_smul,
    coe_unit_T_one_zpow]

/-- The pairing of two vertices is `i · j`. -/
theorem weightPairing_single (i j : I) :
    weightPairing C (Multiset.toFinsupp {i}) (Multiset.toFinsupp {j}) = C.pairing i j := by
  simp [weightPairing]

omit [DecidableEq I] in
/-- The pairing is the one that twists Lusztig's algebra of the same datum. -/
theorem weightPairing_eq_lusztigPairing :
    weightPairing C = TwistedBialgebra.Sanity.lusztigPairing C :=
  rfl

/-- For `x` in `K₀(R(j))` and `y` in `K₀(R(i))` the product of `1 ⊗ x` and `y ⊗ 1` is
`q ^ (-(j · i))` times `y ⊗ x`. -/
theorem one_tmul_mul_tmul_one (i j : I) (x : K₀ C.pairing Q {j}) (y : K₀ C.pairing Q {i}) :
    (tensorSquareOf C Q (1 ⊗ₜ DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) {j} x) *
        tensorSquareOf C Q (DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) {i} y ⊗ₜ 1) :
      tensorSquare C Q) =
      (T (-C.pairing j i) : ℤ[T;T⁻¹]) •
        tensorSquareOf C Q (DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) {i} y ⊗ₜ
          DirectSum.lof ℤ[T;T⁻¹] _ (fun μ => K₀ C.pairing Q μ) {j} x) := by
  rw [mul_of_tmul, one_mul, mul_one, weightPairing_single]

/-- The unit is `1 ⊗ 1`. -/
theorem one_eq : (1 : tensorSquare C Q) = tensorSquareOf C Q (1 ⊗ₜ 1) :=
  rfl

/-- The two factors commute with the twist in one order only: `(x ⊗ 1) (1 ⊗ y) = x ⊗ y`. -/
theorem left_mul_right (x y : ⨁ μ, K₀ C.pairing Q μ) :
    (tensorSquareOf C Q (x ⊗ₜ 1) * tensorSquareOf C Q (1 ⊗ₜ y) : tensorSquare C Q) =
      tensorSquareOf C Q (x ⊗ₜ y) := by
  have h : (1 : ⨁ μ, K₀ C.pairing Q μ) ∈ LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] _
      (fun μ => K₀ C.pairing Q μ) (Finsupp.toMultiset (0 : I →₀ ℕ))) :=
    (gradedMonoid_range_lof C.pairing Q).one_mem
  rw [mul_eq, TwistedBialgebra.mul_tmul_of_mem (μ := (0 : I →₀ ℕ)) (ν := (0 : I →₀ ℕ))
    (isUnit_T 1).unit (weightPairing C)
    (fun ν : I →₀ ℕ => LinearMap.range (DirectSum.lof ℤ[T;T⁻¹] (Multiset I)
      (fun ν => K₀ C.pairing Q ν) (Finsupp.toMultiset ν))) x y h h]
  simp only [map_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
    mul_one, one_mul]

/-- The scalars act as on the tensor product. -/
theorem smul_of (r : ℤ[T;T⁻¹]) (t : (⨁ μ, K₀ C.pairing Q μ) ⊗[ℤ[T;T⁻¹]] ⨁ μ, K₀ C.pairing Q μ) :
    tensorSquareOf C Q (r • t) = r • tensorSquareOf C Q t :=
  map_smul _ _ _

omit [DecidableEq I] [Fact (KLR.IsParameterPolynomials C Q)] in
/-- A choice of parameter polynomials of the datum is homogeneous for its form. -/
theorem isHomogeneous_of_isParameterPolynomials (h : KLR.IsParameterPolynomials C Q) :
    IsHomogeneous C.pairing Q :=
  (@KLR.instFactIsHomogeneousPairing _ _ _ C Q ⟨h⟩).out

end General

section OneVertex

/-- `(1 ⊗ [R(i)]) ([R(i)] ⊗ 1) = q⁻⁴ [R(i)] ⊗ [R(i)]` for `i · i = 4`. -/
theorem one_tmul_vertex_mul :
    (tensorSquareOf oneVertexDatum 0 (1 ⊗ₜ oneVertexClass) *
        tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ 1) : tensorSquare oneVertexDatum 0) =
      (T (-4) : ℤ[T;T⁻¹]) •
        tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ oneVertexClass) := by
  obtain ⟨x, hx⟩ := singleClass_mem oneVertexDatum.pairing (Q := 0) ()
  unfold oneVertexClass
  rw [← hx, mul_of_tmul, one_mul, mul_one, Finsupp.toMultiset_toFinsupp]
  congr 2
  simp [weightPairing, QuantumGroup.CartanDatum.pairing, oneVertexDatum]

/-- In the other order there is no power of `q`. -/
theorem vertex_tmul_one_mul :
    (tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ 1) *
        tensorSquareOf oneVertexDatum 0 (1 ⊗ₜ oneVertexClass) : tensorSquare oneVertexDatum 0) =
      tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ oneVertexClass) :=
  left_mul_right oneVertexDatum 0 _ _

/-- The twisted tensor square of one vertex is not commutative. -/
theorem vertex_not_commute :
    (tensorSquareOf oneVertexDatum 0 (1 ⊗ₜ oneVertexClass) *
        tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ 1) : tensorSquare oneVertexDatum 0) ≠
      tensorSquareOf oneVertexDatum 0 (oneVertexClass ⊗ₜ 1) *
        tensorSquareOf oneVertexDatum 0 (1 ⊗ₜ oneVertexClass) := by
  rw [one_tmul_vertex_mul, vertex_tmul_one_mul, ← map_smul]
  intro h
  refine tmul_single_ne_zero_smul oneVertexDatum.pairing (Q := 0) () () (show (-4 : ℤ) ≠ 0 by decide) ?_
  rw [T_zero, one_smul]
  exact (tensorSquareOf oneVertexDatum 0).injective h

end OneVertex

section TwoVertices

/-- `(1 ⊗ [R(j)]) ([R(i)] ⊗ 1) = q [R(i)] ⊗ [R(j)]` for `i · j = -1`, and `q` is not `q ^ b`
for any other `b`. -/
theorem edge_mixed_mul :
    ((tensorSquareOf edgeDatum edgeParameters (1 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1) *
          tensorSquareOf edgeDatum edgeParameters (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ 1) :
        tensorSquare edgeDatum edgeParameters) =
      (T 1 : ℤ[T;T⁻¹]) • tensorSquareOf edgeDatum edgeParameters
        (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1)) ∧
    ∀ b : ℤ, b ≠ 1 →
      (tensorSquareOf edgeDatum edgeParameters (1 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1) *
          tensorSquareOf edgeDatum edgeParameters (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ 1) :
        tensorSquare edgeDatum edgeParameters) ≠
      (T b : ℤ[T;T⁻¹]) • tensorSquareOf edgeDatum edgeParameters
        (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1) := by
  have h : (tensorSquareOf edgeDatum edgeParameters (1 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1) *
          tensorSquareOf edgeDatum edgeParameters (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ 1) :
        tensorSquare edgeDatum edgeParameters) =
      (T 1 : ℤ[T;T⁻¹]) • tensorSquareOf edgeDatum edgeParameters
        (singleClass edgeDatum.pairing (Q := edgeParameters) 0 ⊗ₜ singleClass edgeDatum.pairing (Q := edgeParameters) 1) := by
    unfold singleClass
    rw [← DirectSum.lof_eq_of ℤ[T;T⁻¹], ← DirectSum.lof_eq_of ℤ[T;T⁻¹], one_tmul_mul_tmul_one]
    rfl
  refine ⟨h, fun b hb e => ?_⟩
  rw [h, ← map_smul, ← map_smul] at e
  exact tmul_single_ne_zero_smul edgeDatum.pairing (Q := edgeParameters) 0 1 (Ne.symm hb)
    ((tensorSquareOf edgeDatum edgeParameters).injective e)

end TwoVertices

end KLRAlgebra.GrothendieckTensorSquareSanity
