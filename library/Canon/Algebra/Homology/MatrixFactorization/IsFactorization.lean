import Canon.Algebra.Homology.MatrixFactorization.Duplex

/-!
# Factorizations among duplexes

An `(R, w)`-duplex is a factorization of `w`, or matrix factorization, when its two modules are
free (`Duplex.IsFactorization`). The factorizations are the objects of the category
`MatrixFactorization R w`.
-/

namespace Duplex

universe v u

variable {R : Type u} [CommRing R] {w : R}

/-- The `(R, w)`-duplex `M` is a factorization of `w` over `R`, also called a matrix
factorization: its two modules `M⁰` and `M¹` are free over `R`. The ranks are arbitrary: they may
be infinite, and nothing is asked of the rank of `M⁰` against that of `M¹`.

See more: khovanov-rozansky-matrix-factorizations-i p.14
See more: khovanov-rozansky-matrix-factorizations-i p.13
See more: khovanov-rozansky-matrix-factorizations-i p.19 -/
def IsFactorization (M : Duplex.{v} R w) : Prop :=
  Module.Free R M.X₀ ∧ Module.Free R M.X₁

end Duplex
