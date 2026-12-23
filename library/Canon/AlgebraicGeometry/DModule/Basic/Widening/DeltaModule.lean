import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace WeylAlgebra.DeltaWidening

/-- The Weyl relation `∂_i x_i = x_i ∂_i + 1` in `D(n)`.

See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem D_mul_X_self {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
  simpa only [map_mul, map_add, map_one, X, D] using
    RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DXSelf (R := R) i)

/-- The coordinates kill the δ-function: `x_i δ = 0`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem X_smul_delta {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (X i : WeylAlgebra R ι) • delta R ι = 0 := by
  rw [delta, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The Euler operator acts on `δ` by `-n`: `I δ = -n δ`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem eulerOperator_smul_delta {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] :
    eulerOperator R ι • delta R ι = -(Fintype.card ι • delta R ι) := by
  have h (i : ι) : ((X i : WeylAlgebra R ι) * D i) • delta R ι = -delta R ι := by
    rw [show (X i : WeylAlgebra R ι) * D i = D i * X i - 1 by rw [D_mul_X_self]; abel, sub_smul,
      one_smul, mul_smul, X_smul_delta, smul_zero, zero_sub]
  rw [eulerOperator, Finset.sum_smul, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const,
    Finset.card_univ, smul_neg]

/-- Partial derivatives on the polynomial ring `R[ξ]` commute.

See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem pderiv_pderiv_comm {R : Type*} [CommRing R] {ι : Type*} (i j : ι)
    (p : MvPolynomial ι R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
      Pi.single_apply, hp]
    split_ifs <;> simp only [map_zero, MvPolynomial.pderiv_one, mul_zero, mul_one,
      zero_mul, add_zero, zero_add] <;> ring_nf

/-- The Fourier-dual polynomial representation of `D(n)` on `R[ξ_i]`: `x_i ↦ ∂/∂ξ_i`,
`∂_i ↦ -ξ_i`; it kills `1` under every `x_i`, and so detects `δ ≠ 0`.

See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
def fourierRep (R : Type*) [CommRing R] (ι : Type*) :
    WeylAlgebra R ι →ₐ[R] Module.End R (MvPolynomial ι R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Sum.elim
      (fun i => (MvPolynomial.pderiv i).toLinearMap)
      fun i => -LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial ι R)), by
    classical
    rintro _ _ (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, h⟩ | ⟨i⟩) <;>
      simp only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Sum.elim_inr] <;> refine LinearMap.ext fun p => ?_ <;>
      simp only [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, map_neg]
    · exact pderiv_pderiv_comm i j p
    · ring
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne h, smul_zero, add_zero, smul_eq_mul]
    · rw [Derivation.leibniz, MvPolynomial.pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
      abel⟩

/-- `x_i` acts on `R[ξ]` as `∂/∂ξ_i`.

See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem fourierRep_X {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    fourierRep R ι (X i) = (MvPolynomial.pderiv i).toLinearMap := by
  simp only [fourierRep, X, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl]

/-- Over a nonzero ring, `δ ≠ 0` for every index type: `δ ↦ 1` in the polynomial representation,
where every `x_i` kills `1`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem delta_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*} :
    delta R ι ≠ 0 := by
  intro h
  rw [delta, Submodule.Quotient.mk_eq_zero] at h
  have key (T : WeylAlgebra R ι)
      (hT : T ∈ Submodule.span (WeylAlgebra R ι) (Set.range (X : ι → WeylAlgebra R ι))) :
      fourierRep R ι T 1 = 0 := by
    induction hT using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [fourierRep_X, Derivation.coeFn_coe, MvPolynomial.pderiv_one]
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]
  have h1 := key 1 h
  simp only [map_one, Module.End.one_apply, one_ne_zero] at h1

/-- The instance `R = ℤ`, `ι = Fin 1`: in the δ-module over `WeylAlgebra ℤ (Fin 1)`, `δ ≠ 0`,
`x_0 δ = 0` and the Euler operator acts on `δ` by `-1`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem int_instance :
    delta ℤ (Fin 1) ≠ 0 ∧ (X 0 : WeylAlgebra ℤ (Fin 1)) • delta ℤ (Fin 1) = 0 ∧
      eulerOperator ℤ (Fin 1) • delta ℤ (Fin 1) = -delta ℤ (Fin 1) := by
  refine ⟨delta_ne_zero, X_smul_delta 0, ?_⟩
  rw [eulerOperator_smul_delta, Fintype.card_fin, one_smul]

/-- The assumption dropped at the instance `R = ℤ`: the source's ring of scalars is a field `k`,
and `ℤ` is no field.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The instance `R = ℚ`, `ι = ℕ` (infinitely many coordinates): in the δ-module over
`WeylAlgebra ℚ ℕ`, `δ ≠ 0` and every `x_i` kills `δ`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem nat_instance :
    delta ℚ ℕ ≠ 0 ∧ ∀ i : ℕ, (X i : WeylAlgebra ℚ ℕ) • delta ℚ ℕ = 0 :=
  ⟨delta_ne_zero, X_smul_delta⟩

/-- The assumption dropped at the instance `ι = ℕ`: the source's coordinates on `V = kⁿ` are
indexed by `Fin n`, and `ℕ` is in bijection with no `Fin n`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem nat_not_fin : ¬ ∃ n : ℕ, Nonempty (ℕ ≃ Fin n) := by
  rintro ⟨n, ⟨e⟩⟩
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv _ e.symm)

/-- An instance of the printed case: over the field `ℚ` with `ι = Fin 2` (`V = ℚ²`),
`δ ≠ 0` and
the Euler operator acts on `δ` by `-n = -2`.
See more: Bernstein, *Algebraic theory of D-modules*, §2.1(b), unnumbered (in the proof), pdf p. 8.
Catalogue: rt-con-delta-function-d-module-point. -/
theorem printed_case :
    IsField ℚ ∧ delta ℚ (Fin 2) ≠ 0 ∧
      eulerOperator ℚ (Fin 2) • delta ℚ (Fin 2) = -(2 • delta ℚ (Fin 2)) := by
  refine ⟨Field.toIsField ℚ, delta_ne_zero, ?_⟩
  rw [eulerOperator_smul_delta, Fintype.card_fin]

end WeylAlgebra.DeltaWidening
