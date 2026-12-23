/-
The logarithmic derivative of a unit by a differential operator.
-/
import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.Algebra.LocallyNilpotentLog

/-!
# Logarithmic derivatives by differential operators

For a unit `g` of a commutative algebra `A` over a field of characteristic zero and a
differential operator `P`, the conjugates `g⁻ᵗ P gᵗ` depend polynomially on `t`, and their
derivative at `t = 0`, applied to `1`, is the value `P (log g)` that a logarithm of `g` would
give when `P 1 = 0`. On a derivation it is `g⁻¹ * v g`. This is the cocycle that carries the
transition functions of a line bundle to its class in de Rham cohomology.

## Main definitions

* `ClassicalLanglands.logDerivative`: `P ↦ P (log g)`.

## Main results

* `ClassicalLanglands.logDerivative_mulOperator`: multiplication operators give zero.
-/

namespace ClassicalLanglands

open DerivedGeometry

noncomputable section

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The endomorphism `P ↦ g⁻¹ P g - P` of the linear endomorphisms of `A`. -/
def conjugationDefect (g : Aˣ) : Module.End k (Module.End k A) :=
  LinearMap.mulLeftRight k ((Algebra.lsmul k k A (↑g⁻¹ : A) : Module.End k A),
    (Algebra.lsmul k k A (g : A) : Module.End k A)) - 1

/-- The value of the defect on an operator. -/
theorem conjugationDefect_apply (g : Aˣ) (P : Module.End k A) (a : A) :
    conjugationDefect g P a = ↑g⁻¹ * P (g * a) - P a := by
  simp [conjugationDefect, Module.End.mul_apply]

/-- The defect lowers the order of a differential operator, and kills those of order zero. -/
theorem conjugationDefect_pow_eq_zero (g : Aˣ) {n : ℕ} {P : Module.End k A}
    (hP : IsDifferentialOperatorLE A n P) : ((conjugationDefect g) ^ (n + 1)) P = 0 := by
  have e : ∀ Q : Module.End k A, conjugationDefect g Q =
      (Algebra.lsmul k k A (↑g⁻¹ : A) : Module.End k A) ∘ₗ scalarCommutator Q (g : A) := by
    intro Q
    ext a
    simp [conjugationDefect_apply, mul_sub]
  induction n generalizing P with
  | zero =>
    ext a
    simp [conjugationDefect_apply, show P (↑g * a) = ↑g * P a from hP g a]
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    refine ih ?_
    rw [e]
    exact Nat.zero_add n ▸ (IsDifferentialOperatorLE.lsmul (↑g⁻¹ : A)).comp (hP g)

/-- The logarithmic derivative `d log g = g⁻¹ dg` of a unit `g`, extended from vector fields to
differential operators. On a vector field `v` the value is `g⁻¹ * v g`; an operator `P` that kills
`1` has the value `P (log g)` that a logarithm of `g` would give, and a function has the value zero.
No logarithm is needed: the value is `∑ (-1) ^ m / (m + 1) • ((C ^ (m + 1)) P) 1` with
`C P = g⁻¹ P g - P`, a finite sum since `C` lowers the order, and so the derivative at `t = 0` of
the function `(g⁻ᵗ P gᵗ) 1`.

See more: standard textbooks
Convention: `k` is a field of characteristic zero, where the logarithm makes sense; in characteristic `p` the value is a default. Where the source has no value it is extended: to an operator `P` killing `1` by `P (log g)`, and to functions by zero. Only this extension needs characteristic zero; otherwise it is a default. `d log g` is given by its values: `g⁻¹ v(g)` on a vector field `v`, in every characteristic. -/
def logDerivative (g : Aˣ) : differentialOperators k A →ₗ[k] A where
  toFun P := Module.End.logOneAdd (conjugationDefect g) P.1 1
  map_add' P Q := by
    obtain ⟨n, hP⟩ := P.2
    obtain ⟨m, hQ⟩ := Q.2
    show Module.End.logOneAdd _ (P.1 + Q.1) 1 = _
    rw [Module.End.logOneAdd_add (conjugationDefect_pow_eq_zero g hP)
      (conjugationDefect_pow_eq_zero g hQ), LinearMap.add_apply]
  map_smul' c P := by
    show Module.End.logOneAdd _ (c • P.1) 1 = _
    rw [Module.End.logOneAdd_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The logarithmic derivative is the series at `1`. -/
theorem logDerivative_apply (g : Aˣ) (P : differentialOperators k A) :
    logDerivative g P = Module.End.logOneAdd (conjugationDefect g) P.1 1 :=
  rfl

/-- Multiplication operators have logarithmic derivative zero. -/
@[simp]
theorem logDerivative_mulOperator (g : Aˣ) (a : A) :
    logDerivative (k := k) g (mulOperator a) = 0 := by
  rw [logDerivative_apply, Module.End.logOneAdd_eq_sum (n := 1)
    (conjugationDefect_pow_eq_zero (P := (mulOperator a : differentialOperators k A).1) g
      (IsDifferentialOperatorLE.lsmul a))]
  simp [conjugationDefect_apply, mul_left_comm]

end

end ClassicalLanglands
