import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace WeylAlgebra.TransposeWidening

open CategoryTheory MulOpposite

/-- The transpose of `∂_i` is `-∂_i`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeHom_D {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    transposeHom R ι (D i) = op (-D i) := by
  simp only [transposeHom, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr]

/-- Partial derivatives on the polynomial ring `R[ξ]` commute.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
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
`∂_i ↦ -ξ_i`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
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

/-- `∂_i` acts on `R[ξ]` as multiplication by `-ξ_i`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem fourierRep_D {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    fourierRep R ι (D i) = -LinearMap.mulLeft R (MvPolynomial.X i : MvPolynomial ι R) := by
  simp only [fourierRep, D, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr]

/-- Where `-1 ≠ 1` in `R`, `∂_i ≠ -∂_i` in `WeylAlgebra R ι`: the twist by `φ` is not the
identity on the generators.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem D_ne_neg_D {R : Type*} [CommRing R] {ι : Type*} (h2 : (-1 : R) ≠ 1) (i : ι) :
    (D i : WeylAlgebra R ι) ≠ -D i := by
  classical
  intro h
  have h1 := congrArg (fun T => MvPolynomial.coeff (Finsupp.single i 1) (fourierRep R ι T 1)) h
  simp only [map_neg, fourierRep_D, LinearMap.neg_apply, neg_neg, LinearMap.mulLeft_apply,
    mul_one, MvPolynomial.coeff_neg, MvPolynomial.coeff_X, ↓reduceIte] at h1
  exact h2 h1

/-- The transpose of the left regular module `D = WeylAlgebra R ι`: in `D^t`, `1 · ∂_i = -∂_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeLeftToRight_regular_D {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (show WeylAlgebra R ι from op (D i : WeylAlgebra R ι) •
      (show (transposeLeftToRight R ι).obj (ModuleCat.of _ (WeylAlgebra R ι)) from
        (1 : WeylAlgebra R ι))) = -D i := by
  change principalAntiautomorphism R ι (op (D i : WeylAlgebra R ι)) * 1 = _
  rw [principalAntiautomorphism_apply, MulOpposite.unop_op, transposeHom_D, MulOpposite.unop_op,
    mul_one]

/-- The transpose of the right regular module `D = WeylAlgebra R ι`: in `D^t`, `∂_i · 1 = -∂_i`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem transposeRightToLeft_regular_D {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (show WeylAlgebra R ι from (D i : WeylAlgebra R ι) •
      (show (transposeRightToLeft R ι).obj (ModuleCat.of (WeylAlgebra R ι)ᵐᵒᵖ (WeylAlgebra R ι))
        from (1 : WeylAlgebra R ι))) = -D i := by
  change transposeHom R ι (D i) • (1 : WeylAlgebra R ι) = _
  rw [transposeHom_D]
  exact one_mul _

/-- The instance `R = ℤ`, `ι = Fin 1`: both transposes of the regular modules of
`WeylAlgebra ℤ (Fin 1)` act on `1` by `∂_0 ↦ -∂_0`, which is not the untwisted value `∂_0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem int_instance :
    (show WeylAlgebra ℤ (Fin 1) from op (D 0 : WeylAlgebra ℤ (Fin 1)) •
      (show (transposeLeftToRight ℤ (Fin 1)).obj (ModuleCat.of _ (WeylAlgebra ℤ (Fin 1))) from
        (1 : WeylAlgebra ℤ (Fin 1)))) = -D 0 ∧
    (show WeylAlgebra ℤ (Fin 1) from (D 0 : WeylAlgebra ℤ (Fin 1)) •
      (show (transposeRightToLeft ℤ (Fin 1)).obj
        (ModuleCat.of (WeylAlgebra ℤ (Fin 1))ᵐᵒᵖ (WeylAlgebra ℤ (Fin 1)))
        from (1 : WeylAlgebra ℤ (Fin 1)))) = -D 0 ∧
    (D 0 : WeylAlgebra ℤ (Fin 1)) ≠ -D 0 :=
  ⟨transposeLeftToRight_regular_D 0, transposeRightToLeft_regular_D 0, D_ne_neg_D (by decide) 0⟩

/-- The assumption dropped at the instance `R = ℤ`: the source's ring of scalars is a field `k`,
and `ℤ` is no field.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The instance `R = ℚ`, `ι = ℕ`: both transposes of the regular modules of `WeylAlgebra ℚ ℕ`
act on `1` by `∂_0 ↦ -∂_0`, which is not the untwisted value `∂_0`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem nat_instance :
    (show WeylAlgebra ℚ ℕ from op (D 0 : WeylAlgebra ℚ ℕ) •
      (show (transposeLeftToRight ℚ ℕ).obj (ModuleCat.of _ (WeylAlgebra ℚ ℕ)) from
        (1 : WeylAlgebra ℚ ℕ))) = -D 0 ∧
    (show WeylAlgebra ℚ ℕ from (D 0 : WeylAlgebra ℚ ℕ) •
      (show (transposeRightToLeft ℚ ℕ).obj (ModuleCat.of (WeylAlgebra ℚ ℕ)ᵐᵒᵖ (WeylAlgebra ℚ ℕ))
        from (1 : WeylAlgebra ℚ ℕ))) = -D 0 ∧
    (D 0 : WeylAlgebra ℚ ℕ) ≠ -D 0 :=
  ⟨transposeLeftToRight_regular_D 0, transposeRightToLeft_regular_D 0,
    D_ne_neg_D (by norm_num) 0⟩

/-- The assumption dropped at the instance `ι = ℕ`: the source's variables are indexed by
`Fin n`, and `ℕ` is in bijection with no `Fin n`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem nat_not_fin : ¬ ∃ n : ℕ, Nonempty (ℕ ≃ Fin n) := by
  rintro ⟨n, ⟨e⟩⟩
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv _ e.symm)

/-- The printed case given back: over the field `ℚ` with `ι = Fin 2` (`D(2)`), the transpose of
the left regular module acts on `1` by `∂_1 ↦ -∂_1 ≠ ∂_1`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-con-transpose-functor-d-modules. -/
theorem printed_case :
    IsField ℚ ∧
    (show WeylAlgebra ℚ (Fin 2) from op (D 1 : WeylAlgebra ℚ (Fin 2)) •
      (show (transposeLeftToRight ℚ (Fin 2)).obj (ModuleCat.of _ (WeylAlgebra ℚ (Fin 2))) from
        (1 : WeylAlgebra ℚ (Fin 2)))) = -D 1 ∧
    (D 1 : WeylAlgebra ℚ (Fin 2)) ≠ -D 1 :=
  ⟨Field.toIsField ℚ, transposeLeftToRight_regular_D 1, D_ne_neg_D (by norm_num) 1⟩

end WeylAlgebra.TransposeWidening
