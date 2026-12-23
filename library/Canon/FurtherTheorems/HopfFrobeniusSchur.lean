import Canon.Hopf.Irreducible
import Mathlib.LinearAlgebra.Trace

/-!
# Irreducible characters of an algebra

* `FurtherTheorems.HopfFrobeniusSchur.irreducibleCharacters k A`: the set `Irr(A)` of the characters of
  the irreducible representations of finite dimension of an algebra `A` over a field `k`.
-/

namespace FurtherTheorems.HopfFrobeniusSchur

/-- The set `Irr(A)` of *irreducible characters* of an algebra `A` over a field `k`: a linear form
`χ` on `A` belongs to it when there is an irreducible representation `ρ` of `A`, of finite
dimension, such that `χ a` is the trace of `ρ a` for every `a`. Every finite-dimensional space is
some `k ^ n` in coordinates.

See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.2
See more: linchenko-montgomery-frobenius-schur-theorem-hopf p.1 -/
def irreducibleCharacters (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Set (Module.Dual k A) :=
  {χ | ∃ (n : ℕ) (ρ : A →ₐ[k] Module.End k (Fin n → k)), Hopf.IsIrreducibleRep ρ ∧
    ∀ a, χ a = LinearMap.trace k (Fin n → k) (ρ a)}

end FurtherTheorems.HopfFrobeniusSchur
