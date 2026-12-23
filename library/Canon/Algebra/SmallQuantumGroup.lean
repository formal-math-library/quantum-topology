/-
The positive half of small quantum sl₂ over the ring O_p.
-/
import Canon.QuantumGroup.QNumber
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Finset.NatAntidiagonal

/-!
# The positive half of the small quantum group of `sl₂` over `O_p`

`O_p = ℤ[q]/(1 + q² + ⋯ + q^(2(p-1)))` is the ring over which the divided powers
`E^(n) = E^n/[n]!`, `n < p`, of the generator of `O_p[E]/(E^p)` are defined.

## Main definitions

* `SmallQuantumRing p`, `SmallQuantumRing.q p`: the ring `O_p` and its unit `q`.
* `SmallQuantumPlus p`: the algebra `O_p[E]/(E^p)`.
* `SmallQuantumPlus.dividedPower p n`: the divided power `E^(n)`.
* `SmallQuantumPlus.comul p`: the comultiplication.
-/

noncomputable section

open Polynomial
open scoped TensorProduct

/-- The ring `O_p = ℤ[q]/(1 + q² + ⋯ + q^(2(p-1)))`.

See more: khovanov-qi-approach-categorification-some p.51
Convention: defined for every natural number `p`; the source's case is that of a prime. -/
def SmallQuantumRing (p : ℕ) : Type :=
  AdjoinRoot (∑ i ∈ Finset.range p, (X : ℤ[X]) ^ (2 * i))
deriving CommRing

namespace SmallQuantumRing

variable (p : ℕ)

/-- The class of the variable in `O_p`. -/
def root : SmallQuantumRing p :=
  AdjoinRoot.root _

/-- The root of a polynomial of the form `1 + X² + ⋯` satisfies it. -/
theorem sum_root_of_eq {f : ℤ[X]} (hf : f = ∑ i ∈ Finset.range p, X ^ (2 * i)) :
    ∑ i ∈ Finset.range p, AdjoinRoot.root f ^ (2 * i) = 0 := by
  have h := congrArg (AdjoinRoot.mk f) hf
  rw [AdjoinRoot.mk_self] at h
  simpa only [map_sum, map_pow, AdjoinRoot.mk_X] using h.symm

/-- In `O_p` the sum `1 + q² + ⋯ + q^(2(p-1))` is zero. -/
theorem sum_root : ∑ i ∈ Finset.range p, root p ^ (2 * i) = 0 :=
  sum_root_of_eq p (by with_reducible rfl)

/-- In `O_p` the `2p`-th power of `q` is `1`. -/
theorem root_pow_two_mul : root p ^ (2 * p) = 1 := by
  have h := geom_sum_mul (root p ^ 2) p
  simp only [← pow_mul, sum_root, zero_mul] at h
  exact sub_eq_zero.1 h.symm

/-- The unit `q` of `O_p`.

See more: khovanov-qi-approach-categorification-some p.51
Convention: a unit, as `q^(2p) = 1`; it needs `p` not to be zero. -/
def q [NeZero p] : (SmallQuantumRing p)ˣ :=
  Units.ofPowEqOne (root p) (2 * p) (root_pow_two_mul p)
    (mul_ne_zero two_ne_zero (NeZero.ne p))

end SmallQuantumRing

/-- The algebra `u⁺_O = O_p[E]/(E^p)`, the positive half of the small quantum group of `sl₂` over
`O_p`.

See more: khovanov-qi-approach-categorification-some p.51
Convention: it is presented by the generator `E` with `E^p = 0`, the integral form spanned by the divided powers being this algebra, as the quantum factorials `[n]!` with `n < p` are units for a prime `p`. -/
def SmallQuantumPlus (p : ℕ) : Type :=
  AdjoinRoot ((X : (SmallQuantumRing p)[X]) ^ p)
deriving CommRing, Algebra (SmallQuantumRing p)

namespace SmallQuantumPlus

/-- The generator `E` of `u⁺_O`. -/
def gen (p : ℕ) : SmallQuantumPlus p :=
  AdjoinRoot.root _

/-- The powers of `E` below `p` form a basis of `u⁺_O`. -/
def basis (p : ℕ) :
    Module.Basis (Fin (AdjoinRoot.powerBasis' (monic_X_pow (R := SmallQuantumRing p) p)).dim)
      (SmallQuantumRing p) (SmallQuantumPlus p) :=
  (AdjoinRoot.powerBasis' (monic_X_pow (R := SmallQuantumRing p) p)).basis

variable (p : ℕ) [NeZero p]

/-- The divided power `E^(n) = E^n/[n]!`, the quantum integers being the balanced ones
`[m] = q^(m-1) + q^(m-3) + ⋯ + q^(1-m)`.

See more: khovanov-qi-approach-categorification-some p.50
Convention: `Ring.inverse` inverts the factorial, a unit for a prime `p` and `n < p`; for `n ≥ p` the value is `0`, as `E^p = 0`. -/
def dividedPower (n : ℕ) : SmallQuantumPlus p :=
  Ring.inverse (QuantumGroup.qFactorial (SmallQuantumRing.q p) n) • gen p ^ n

/-- The comultiplication, `Δ E^(r) = ∑ q^(-ab) E^(a) ⊗ E^(b)` over `a + b = r`.

For a prime `p` it is the multiplicative extension of `Δ E = E ⊗ 1 + 1 ⊗ E`, for the product of
tensors with `(1 ⊗ E^n) (E^m ⊗ 1) = q^(-2nm) E^m ⊗ E^n`.  The source prints the factor `q^(nm)`, for
which there is no such extension, as `E^p = 0`.

See more: khovanov-qi-approach-categorification-some p.50
Convention: it is given on the basis `E^r`, `r < p`, by `[r]!` times the value on `E^(r)`, so for a prime `p` it has the displayed values. -/
def comul : SmallQuantumPlus p →ₗ[SmallQuantumRing p]
    SmallQuantumPlus p ⊗[SmallQuantumRing p] SmallQuantumPlus p :=
  (basis p).constr ℕ fun r =>
    QuantumGroup.qFactorial (SmallQuantumRing.q p) r •
      ∑ ab ∈ Finset.antidiagonal (r : ℕ),
        ((SmallQuantumRing.q p ^ (-((ab.1 * ab.2 : ℕ) : ℤ)) : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
          (dividedPower p ab.1 ⊗ₜ[SmallQuantumRing p] dividedPower p ab.2)

end SmallQuantumPlus
