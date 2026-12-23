import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

universe u v

namespace WeylAlgebra.LeftRightWidening

open CategoryTheory MulOpposite

/-- The Weyl relation `∂_i x_i = x_i ∂_i + 1` in `D(n)`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 23 (pdf p. 29), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem D_mul_X_self {R : Type*} [CommRing R] {ι : Type*} (i : ι) :
    (D i * X i : WeylAlgebra R ι) = X i * D i + 1 := by
  simpa only [map_mul, map_add, map_one, X, D] using
    RingQuot.mkAlgHom_rel R (WeylAlgebra.Rel.DXSelf (R := R) i)

/-- Partial derivatives on the polynomial ring `R[ξ]` commute.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 23 (pdf p. 29), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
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
`∂_i ↦ -ξ_i`; it shows that `D(n)` is not the zero ring when `R` is not.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 23 (pdf p. 29), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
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

/-- Over a nonzero ring `R`, `D(n)` is not the zero ring: `1 ≠ 0` in `WeylAlgebra R ι`, for
every index type `ι`.

See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 23 (pdf p. 29), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem one_ne_zero' {R : Type*} [CommRing R] [Nontrivial R] {ι : Type*} :
    (1 : WeylAlgebra R ι) ≠ 0 := by
  intro h
  have h1 := congrArg (fourierRep R ι) h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- In the category of left modules over `D = WeylAlgebra R ι` (`R` nonzero), the regular object
`D` holds a nonzero element `m = 1` with `(∂_i x_i - x_i ∂_i) m = m`: the category is not the
one of modules over the zero ring.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem leftModuleCat_regular {R : Type u} [CommRing R] [Nontrivial R] {ι : Type v} (i : ι) :
    ∃ (M : LeftModuleCat.{u, v, max u v} R ι) (m : M), m ≠ 0 ∧
      (D i * X i - X i * D i : WeylAlgebra R ι) • m = m :=
  ⟨ModuleCat.of _ (WeylAlgebra R ι), (1 : WeylAlgebra R ι), one_ne_zero', by
    change (D i * X i - X i * D i : WeylAlgebra R ι) * 1 = 1
    rw [mul_one, D_mul_X_self, add_sub_cancel_left]⟩

/-- In the category of right modules over `D = WeylAlgebra R ι` (`R` nonzero), the right regular
object `D` holds a nonzero element `m = 1` with `(m x_i) ∂_i - (m ∂_i) x_i = -m`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem rightModuleCat_regular {R : Type u} [CommRing R] [Nontrivial R] {ι : Type v} (i : ι) :
    ∃ (M : RightModuleCat.{u, v, max u v} R ι) (m : M), m ≠ 0 ∧
      op (D i : WeylAlgebra R ι) • op (X i : WeylAlgebra R ι) • m -
        op (X i : WeylAlgebra R ι) • op (D i : WeylAlgebra R ι) • m = -m :=
  ⟨ModuleCat.of _ (WeylAlgebra R ι), (1 : WeylAlgebra R ι), one_ne_zero', by
    change (1 : WeylAlgebra R ι) * X i * D i - 1 * D i * X i = -1
    rw [one_mul, one_mul, D_mul_X_self, sub_add_cancel_left]⟩

/-- The instance `R = ℤ`, `ι = Fin 1`: `M_L` and `M_R` over `WeylAlgebra ℤ (Fin 1)` are abelian
categories (the source's clause), with nonzero `m` in each: `(∂_0 x_0 - x_0 ∂_0) m = m` on the left,
`(m x_0) ∂_0 - (m ∂_0) x_0 = -m` on the right.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem int_instance :
    Nonempty (Abelian (LeftModuleCat.{0, 0, 0} ℤ (Fin 1))) ∧
      Nonempty (Abelian (RightModuleCat.{0, 0, 0} ℤ (Fin 1))) ∧
      (∃ (M : LeftModuleCat.{0, 0, 0} ℤ (Fin 1)) (m : M), m ≠ 0 ∧
        (D 0 * X 0 - X 0 * D 0 : WeylAlgebra ℤ (Fin 1)) • m = m) ∧
      (∃ (M : RightModuleCat.{0, 0, 0} ℤ (Fin 1)) (m : M), m ≠ 0 ∧
        op (D 0 : WeylAlgebra ℤ (Fin 1)) • op (X 0 : WeylAlgebra ℤ (Fin 1)) • m -
          op (X 0 : WeylAlgebra ℤ (Fin 1)) • op (D 0 : WeylAlgebra ℤ (Fin 1)) • m = -m) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, leftModuleCat_regular 0, rightModuleCat_regular 0⟩

/-- The assumption dropped at the instance `R = ℤ`: the source's ring of scalars is a field `k`,
and `ℤ` is no field.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The instance `R = ℚ`, `ι = ℕ` (infinitely many variables): `M_L` and `M_R` over
`WeylAlgebra ℚ ℕ` are abelian categories, with nonzero `m` in each: `(∂_0 x_0 - x_0 ∂_0) m = m` on
the left, `(m x_0) ∂_0 - (m ∂_0) x_0 = -m` on the right.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem nat_instance :
    Nonempty (Abelian (LeftModuleCat.{0, 0, 0} ℚ ℕ)) ∧
      Nonempty (Abelian (RightModuleCat.{0, 0, 0} ℚ ℕ)) ∧
      (∃ (M : LeftModuleCat.{0, 0, 0} ℚ ℕ) (m : M), m ≠ 0 ∧
        (D 0 * X 0 - X 0 * D 0 : WeylAlgebra ℚ ℕ) • m = m) ∧
      (∃ (M : RightModuleCat.{0, 0, 0} ℚ ℕ) (m : M), m ≠ 0 ∧
        op (D 0 : WeylAlgebra ℚ ℕ) • op (X 0 : WeylAlgebra ℚ ℕ) • m -
          op (X 0 : WeylAlgebra ℚ ℕ) • op (D 0 : WeylAlgebra ℚ ℕ) • m = -m) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, leftModuleCat_regular 0, rightModuleCat_regular 0⟩

/-- The assumption dropped at the instance `ι = ℕ`: the source's variables are indexed by
`Fin n`, and `ℕ` is in bijection with no `Fin n`.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem nat_not_fin : ¬ ∃ n : ℕ, Nonempty (ℕ ≃ Fin n) := by
  rintro ⟨n, ⟨e⟩⟩
  exact not_finite_iff_infinite.mpr inferInstance (Finite.of_equiv _ e.symm)

/-- The printed case given back: over the field `ℚ` with `ι = Fin 2` (`D(2)`), `M_L` and `M_R`
are abelian categories.
See more: Miličić, *Lectures on algebraic theory of D-modules*, §6, p. 24 (pdf p. 30), prose.
Catalogue: rt-def-categories-left-right-d-modules. -/
theorem printed_case :
    IsField ℚ ∧ Nonempty (Abelian (LeftModuleCat.{0, 0, 0} ℚ (Fin 2))) ∧
      Nonempty (Abelian (RightModuleCat.{0, 0, 0} ℚ (Fin 2))) :=
  ⟨Field.toIsField ℚ, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

end WeylAlgebra.LeftRightWidening
