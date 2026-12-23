import Canon.LinearAlgebra.BilinearForm.Discriminant
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace

open Polynomial

namespace LinearMap

section Trace

variable {R : Type*} [CommRing R] {H : ℕ → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]

/-- The alternating trace `tr(f | H*) = Σ_{i ≥ 0} (-1)^i tr(f_i | Hⁱ)` of a family of
endomorphisms `f i` of the modules `H i` indexed by the degree `i`. It is a `finsum` over `ℕ`, so
it is the honest alternating sum whenever only finitely many traces are nonzero.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.2.
See more: Møller, From singular chains to Alexander Duality; Friedl, Algebraic topology I-VI, Theorem
65.12; Stacks Project, Tag 03TX.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
noncomputable def alternatingTrace (f : ∀ i, Module.End R (H i)) : R :=
  ∑ᶠ i, (-1 : R) ^ i * LinearMap.trace R (H i) (f i)

end Trace

section AlternatingCharpolyRev

variable {K : Type*} [Field K] {H : ℕ → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
  [∀ i, Module.Finite K (H i)]

/-- The alternating determinant
`det(1 - Tf | H*) = Π_{i ≥ 0} det(1 - Tf_i | Hⁱ)^{(-1)^i}`, a rational function in `T`, of a
family of endomorphisms `f i` of finite-dimensional vector spaces `H i` indexed by the degree
`i`. It is a `finprod` over `ℕ` in `RatFunc K`, so it is the honest alternating product whenever
only finitely many factors differ from `1`.
Original citation: Poonen (2017), Rational points on varieties, Definition 7.5.2.
See more: Møller, From singular chains to Alexander Duality; Friedl, Algebraic topology I-VI, Theorem
65.12; Stacks Project, Tag 03TX.
Catalogue: nt-not-trace-and-determinant-notation-on-total-cohomology. -/
noncomputable def alternatingCharpolyRev (f : ∀ i, Module.End K (H i)) : RatFunc K :=
  ∏ᶠ i, algebraMap K[X] (RatFunc K) (f i).charpolyRev ^ ((-1 : ℤ) ^ i)

end AlternatingCharpolyRev

end LinearMap
