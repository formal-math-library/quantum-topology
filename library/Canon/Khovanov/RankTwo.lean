/-
Khovanov's rank two Frobenius systems with parameters h and t.
-/
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Rank two Frobenius systems

For a commutative ring `R` with two elements `h` and `t` the algebra `A = R[X]/(X² - hX - t)` is
free on `1` and `X`.  With the trace `ε 1 = 0`, `ε X = 1` it is a commutative Frobenius algebra,
whose comultiplication is `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)`, `Δ X = X ⊗ X + t (1 ⊗ 1)`.  For
`R = ℤ[h, t]` this is Khovanov's universal system; `h = t = 0` gives the algebra of Khovanov
homology and `h = 0`, `t = 1` that of Lee.

The algebra is Mathlib's `QuadraticAlgebra R t h`, with `X = ω`.

## Main definitions

* `KhovanovB.rankTwoCounit h t`, `KhovanovB.rankTwoComul h t`: the counit and comultiplication.
-/

open scoped TensorProduct QuadraticAlgebra

namespace KhovanovB

universe u

variable {R : Type u} [CommRing R] (h t : R)

/-- The counit `ε : A → R` of the rank two algebra `A = R[X]/(X² - hX - t)`: the linear map with
`ε 1 = 0` and `ε X = 1`, that is `r + s X ↦ s`.

See more: khovanov-link-homology-frobenius p.4
Convention: `A` is `QuadraticAlgebra R t h` with `X = ω`, whose basis is `1`, `ω` and in which `ω * ω = t + h ω`. -/
def rankTwoCounit : QuadraticAlgebra R t h →ₗ[R] R :=
  QuadraticAlgebra.imₗ t h

/-- The comultiplication `Δ : A → A ⊗ A` of the rank two algebra `A = R[X]/(X² - hX - t)`: the
linear map with `Δ 1 = 1 ⊗ X + X ⊗ 1 - h (1 ⊗ 1)` and `Δ X = X ⊗ X + t (1 ⊗ 1)`.

See more: khovanov-link-homology-frobenius p.4
Convention: `A` is `QuadraticAlgebra R t h` with `X = ω`, as for the counit. -/
noncomputable def rankTwoComul :
    QuadraticAlgebra R t h →ₗ[R] QuadraticAlgebra R t h ⊗[R] QuadraticAlgebra R t h :=
  (QuadraticAlgebra.reₗ t h).smulRight
      ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] ω + ω ⊗ₜ[R] (1 : QuadraticAlgebra R t h) -
        h • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h))) +
    (QuadraticAlgebra.imₗ t h).smulRight
      ((ω : QuadraticAlgebra R t h) ⊗ₜ[R] ω +
        t • ((1 : QuadraticAlgebra R t h) ⊗ₜ[R] (1 : QuadraticAlgebra R t h)))

end KhovanovB
