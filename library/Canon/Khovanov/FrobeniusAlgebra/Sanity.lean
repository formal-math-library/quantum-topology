/-
Tests of Khovanov's Frobenius algebra.
-/
import Canon.Khovanov.FrobeniusAlgebra
import Canon.Topology.Knot.Khovanov.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Tests of `KhovanovB.frobeniusAlgebra`

The four maps on the basis `1, ε` (the source's `1, x`), over every commutative ring and over the
rationals; the rank two; the counit as a trace; the values of the sphere and of the torus, the
handle element and the matrix of the trace form, which is non-degenerate; the non-examples (the
counit is not an augmentation, and the comultiplication is not that of a bialgebra); and the
links with `KhovanovB.coalgebra` and with `Khovanov.comul`.
-/

namespace KhovanovB

namespace FrobeniusAlgebraSanity

open scoped TensorProduct DualNumber

variable (R : Type*) [CommRing R]

/-- The underlying algebra is the algebra of dual numbers. -/
theorem carrier_eq : (frobeniusAlgebra R : Type _) = R[ε] :=
  rfl

/-- Value. The product `m` on the basis: `m(1 ⊗ 1) = 1`, `m(1 ⊗ x) = x`, `m(x ⊗ 1) = x` and
`m(x ⊗ x) = 0`. -/
theorem mul_values :
    LinearMap.mul' R (frobeniusAlgebra R) ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε])) = (1 : R[ε]) ∧
      LinearMap.mul' R (frobeniusAlgebra R) ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε])) = (ε : R[ε]) ∧
      LinearMap.mul' R (frobeniusAlgebra R) ((ε : R[ε]) ⊗ₜ[R] (1 : R[ε])) = (ε : R[ε]) ∧
      LinearMap.mul' R (frobeniusAlgebra R) ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε])) = (0 : R[ε]) := by
  change LinearMap.mul' R R[ε] ((1 : R[ε]) ⊗ₜ[R] 1) = 1 ∧
    LinearMap.mul' R R[ε] ((1 : R[ε]) ⊗ₜ[R] ε) = ε ∧
    LinearMap.mul' R R[ε] ((ε : R[ε]) ⊗ₜ[R] 1) = ε ∧ LinearMap.mul' R R[ε] ((ε : R[ε]) ⊗ₜ[R] ε) = 0
  simp

/-- Value. The unit `ι` sends `1` to `1`. -/
theorem unit_one : algebraMap R (frobeniusAlgebra R) 1 = (1 : R[ε]) :=
  map_one (algebraMap R R[ε])

/-- Value. `Δ 1 = 1 ⊗ x + x ⊗ 1`. -/
theorem comul_one_eq :
    Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (1 : R[ε]) =
      ((1 : R[ε]) ⊗ₜ[R] (ε : R[ε]) + (ε : R[ε]) ⊗ₜ[R] (1 : R[ε]) : R[ε] ⊗[R] R[ε]) :=
  comul_one

/-- Value. `Δ x = x ⊗ x`. -/
theorem comul_eps_eq :
    Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (ε : R[ε]) =
      ((ε : R[ε]) ⊗ₜ[R] (ε : R[ε]) : R[ε] ⊗[R] R[ε]) :=
  comul_eps

/-- Value. The counit vanishes on `1`. -/
theorem counit_one_eq : Coalgebra.counit (R := R) (A := frobeniusAlgebra R) (1 : R[ε]) = 0 :=
  counit_one

/-- Value. The counit of `x` is `1`. -/
theorem counit_eps_eq : Coalgebra.counit (R := R) (A := frobeniusAlgebra R) (ε : R[ε]) = 1 :=
  counit_eps

/-- The source's own case: over the rationals `A` has dimension two. -/
theorem finrank_rat : Module.finrank ℚ (frobeniusAlgebra ℚ) = 2 := by
  change Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- Property. Every element is `a 1 + b x` for the unique pair of scalars `(a, b)` of its
coordinates: `1, x` is a basis. -/
theorem eq_smul_one_add_smul_eps (z : frobeniusAlgebra R) (a b : R) :
    z = (a • (1 : R[ε]) + b • (ε : R[ε]) : R[ε]) ↔
      a = TrivSqZeroExt.fst (R := R) (M := R) z ∧ b = TrivSqZeroExt.snd (R := R) (M := R) z := by
  have key : ∀ z : R[ε], z = a • (1 : R[ε]) + b • (ε : R[ε]) ↔ a = z.fst ∧ b = z.snd := by
    intro z
    constructor
    · rintro rfl
      simp
    · rintro ⟨rfl, rfl⟩
      ext <;> simp
  exact key z

/-- The source's own case: over the rationals the four structure maps take the printed values,
`m(1 ⊗ x) = x`, `m(x ⊗ x) = 0`, `ι(1) = 1`, `Δ(1) = 1 ⊗ x + x ⊗ 1`, `Δ(x) = x ⊗ x`, `ε(1) = 0`
and `ε(x) = 1`. -/
theorem values_rat :
    LinearMap.mul' ℚ (frobeniusAlgebra ℚ) ((1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε])) = (ε : ℚ[ε]) ∧
      LinearMap.mul' ℚ (frobeniusAlgebra ℚ) ((ε : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε])) = (0 : ℚ[ε]) ∧
      algebraMap ℚ (frobeniusAlgebra ℚ) 1 = (1 : ℚ[ε]) ∧
      Coalgebra.comul (R := ℚ) (A := frobeniusAlgebra ℚ) (1 : ℚ[ε]) =
        ((1 : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]) + (ε : ℚ[ε]) ⊗ₜ[ℚ] (1 : ℚ[ε]) : ℚ[ε] ⊗[ℚ] ℚ[ε]) ∧
      Coalgebra.comul (R := ℚ) (A := frobeniusAlgebra ℚ) (ε : ℚ[ε]) =
        ((ε : ℚ[ε]) ⊗ₜ[ℚ] (ε : ℚ[ε]) : ℚ[ε] ⊗[ℚ] ℚ[ε]) ∧
      Coalgebra.counit (R := ℚ) (A := frobeniusAlgebra ℚ) (1 : ℚ[ε]) = 0 ∧
      Coalgebra.counit (R := ℚ) (A := frobeniusAlgebra ℚ) (ε : ℚ[ε]) = 1 :=
  ⟨(mul_values ℚ).2.1, (mul_values ℚ).2.2.2, unit_one ℚ, comul_one, comul_eps, counit_one,
    counit_eps⟩

/-- Property. The counit is a trace, so the Frobenius algebra is symmetric. -/
theorem isSymmetric : FrobeniusAlgebra.IsSymmetric R (frobeniusAlgebra R) :=
  ⟨fun a b => by rw [mul_comm]⟩

/-- Value. The sphere: the counit of the unit is `0`. -/
theorem counit_unit :
    Coalgebra.counit (R := R) (A := frobeniusAlgebra R) (algebraMap R (frobeniusAlgebra R) 1) =
      0 := by
  rw [map_one]
  exact counit_one

/-- Value. The torus: the counit of `m (Δ 1)` is `2`, the rank of `A`. -/
theorem counit_mul_comul_one :
    Coalgebra.counit (R := R) (A := frobeniusAlgebra R)
      (LinearMap.mul' R (frobeniusAlgebra R)
        (Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (1 : R[ε]))) = 2 := by
  change counit R (LinearMap.mul' R R[ε] (comul R 1)) = 2
  rw [comul_one, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, map_add,
    counit_eps, one_add_one_eq_two]

/-- Value. The handle element: `m (Δ 1) = 2 x`. -/
theorem mul_comul_one :
    LinearMap.mul' R (frobeniusAlgebra R)
        (Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (1 : R[ε])) =
      ((2 : R) • (ε : R[ε]) : R[ε]) := by
  change LinearMap.mul' R R[ε] (comul R 1) = (2 : R) • (ε : R[ε])
  rw [comul_one, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply, one_mul, mul_one, two_smul]

/-- Value. The matrix of the trace form `(a, b) ↦ ε(a b)` in the basis `1, x` has the entries
`ε(1 · 1) = 0`, `ε(1 · x) = ε(x · 1) = 1` and `ε(x · x) = 0`. -/
theorem counit_mul_values :
    Coalgebra.counit (R := R) (A := frobeniusAlgebra R) ((1 : R[ε]) * (1 : R[ε])) = 0 ∧
      Coalgebra.counit (R := R) (A := frobeniusAlgebra R) ((1 : R[ε]) * (ε : R[ε])) = 1 ∧
      Coalgebra.counit (R := R) (A := frobeniusAlgebra R) ((ε : R[ε]) * (1 : R[ε])) = 1 ∧
      Coalgebra.counit (R := R) (A := frobeniusAlgebra R) ((ε : R[ε]) * (ε : R[ε])) = 0 := by
  change counit R (1 * 1) = 0 ∧ counit R (1 * ε) = 1 ∧ counit R (ε * 1) = 1 ∧
    counit R (ε * ε) = 0
  simp [counit_apply]

/-- Property. The trace form `(a, b) ↦ ε(a b)` is non-degenerate: an element whose products all
have counit zero is zero. -/
theorem counit_mul_nondegenerate (a : frobeniusAlgebra R)
    (h : ∀ b : frobeniusAlgebra R,
      Coalgebra.counit (R := R) (A := frobeniusAlgebra R) (a * b) = 0) : a = 0 := by
  have key : ∀ a : R[ε], (∀ b : R[ε], counit R (a * b) = 0) → a = 0 := by
    intro a h
    have h1 : counit R (a * 1) = 0 := h 1
    have h2 : counit R (a * ε) = 0 := h ε
    simp only [counit_apply, mul_one, TrivSqZeroExt.snd_mul, DualNumber.fst_eps,
      DualNumber.snd_eps, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_zero, add_zero] at h1 h2
    ext
    · simpa using h2
    · simpa using h1
  exact key a h

/-- Non-example. Over a nontrivial ring the counit is not unital, so it is not the augmentation
`a + b x ↦ a` of the dual numbers. -/
theorem counit_one_ne_one [Nontrivial R] :
    Coalgebra.counit (R := R) (A := frobeniusAlgebra R) (1 : R[ε]) ≠ 1 := by
  rw [counit_one_eq]
  exact zero_ne_one

/-- Non-example. Over a nontrivial ring `Δ 1 ≠ 1 ⊗ 1`: the comultiplication is not a map of
algebras, and `A` is not a bialgebra. -/
theorem comul_one_ne_one_tmul_one [Nontrivial R] :
    Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (1 : R[ε]) ≠
      ((1 : R[ε]) ⊗ₜ[R] (1 : R[ε]) : R[ε] ⊗[R] R[ε]) := by
  intro h
  have h2 := congrArg ((counit R).rTensor R[ε]) h
  rw [show Coalgebra.comul (R := R) (A := frobeniusAlgebra R) (1 : R[ε]) = comul R 1 from rfl,
    show (counit R).rTensor R[ε] (comul R 1) = (1 : R) ⊗ₜ[R] (1 : R[ε]) from
      LinearMap.congr_fun (counit_rTensor_comul R) 1] at h2
  have h3 := congrArg (TensorProduct.lid R R[ε]) h2
  simp [counit_apply] at h3

/-- Link. The coalgebra structure is `KhovanovB.coalgebra`. -/
theorem coalgebra_eq : (frobeniusAlgebra R).coalgebra = coalgebra R :=
  rfl

/-- Link. The comultiplication is `Khovanov.comul`. -/
theorem comul_eq_khovanov_comul (a : R[ε]) :
    Coalgebra.comul (R := R) (A := frobeniusAlgebra R) a = Khovanov.comul R a :=
  rfl

end FrobeniusAlgebraSanity

end KhovanovB
