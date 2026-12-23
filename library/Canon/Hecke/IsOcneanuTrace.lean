import Canon.Hecke.Tower

/-!
# Ocneanu traces on the tower of Hecke algebras

A family of linear functionals on the Hecke algebras `HeckeAlgebraB R a b n`, one for each number
of strands, is an Ocneanu trace with parameter `z` when it is normalised, compatible with the
standard maps of the tower, a trace, and multiplies by `z` when the last generator is inserted.
Existence and uniqueness are proved in `Canon.Lemmas.Hecke.IsOcneanuTrace`.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- The family `tr` of `R`-linear functionals on the Hecke algebras `HeckeAlgebraB R a b n` is an
Ocneanu trace with parameter `z`: it takes the value `1` at `1`; it is compatible with the
standard maps of the tower, so that it is one functional on the union of the tower; it is a
trace, `tr (x * y) = tr (y * x)`; and `tr (u * g * v) = z * tr (u * v)` whenever `u` and `v` come
from the algebra on `n + 1` strands and `g` is the last generator of the algebra on `n + 2`
strands.

Convention: the family is indexed by the number of strands from `0`, the algebras on zero and on one strand being the ground ring; in the numbering of the source, which counts strands and generators from one, `u` and `v` range over `H_{n+1}` and `g` is `x_{n+1}`, for every `n ≥ 0`.

See more: birman-brendle-braids-survey p.48 -/
structure IsOcneanuTrace (a b z : R) (tr : ∀ n : ℕ, HeckeAlgebraB R a b n →ₗ[R] R) : Prop where
  /-- The value at `1` is `1`. -/
  map_one : ∀ n, tr n 1 = 1
  /-- The family is compatible with the standard maps of the tower. -/
  map_incl : ∀ n (x : HeckeAlgebraB R a b n), tr (n + 1) (incl a b (Nat.le_succ n) x) = tr n x
  /-- Each functional is a trace. -/
  map_mul_comm : ∀ n (x y : HeckeAlgebraB R a b n), tr n (x * y) = tr n (y * x)
  /-- The Markov property: inserting the last generator multiplies the value by `z`. -/
  markov : ∀ n (u v : HeckeAlgebraB R a b (n + 1)),
    tr (n + 2) (incl a b (Nat.le_succ (n + 1)) u * T a b (n := n + 2) (Fin.last n) *
      incl a b (Nat.le_succ (n + 1)) v) = z * tr (n + 1) (u * v)

end HeckeAlgebraB
