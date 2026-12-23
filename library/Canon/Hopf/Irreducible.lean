/-
Irreducible representations of an algebra.
-/
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Irreducible representations

A representation of a `k`-algebra `A` on a `k`-module `V` is a homomorphism of `k`-algebras
`ρ : A →ₐ[k] Module.End k V`, as in `Canon.Hopf.Representation`. A submodule `W` of `V` is
invariant when `ρ a w ∈ W` for all `a : A` and `w ∈ W`.

## Main definitions

* `Hopf.IsIrreducibleRep ρ`: the module `V` is not zero, and `⊥` and `⊤` are its only invariant
  submodules.

`Sanity.lean` proves that this says that `V` is a simple `A`-module, and that for the
representations of a group algebra it is Mathlib's `Representation.IsIrreducible`.
-/

namespace Hopf

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- The representation `ρ` of the algebra `A` on `V` is *irreducible*: `V` is not the zero
module, and every submodule `W` of `V` that is invariant, meaning that `ρ a w ∈ W` for all
`a : A` and all `w ∈ W`, is `⊥` or `⊤`. Here `A` is any algebra over a commutative ring `k`;
in the source `A` is a ribbon Hopf algebra and `k` is a field.

See more: bonahon-liu-quantum-teichmuller-representations p.14
See more: bonahon-liu-quantum-teichmuller-representations p.13 -/
def IsIrreducibleRep (ρ : A →ₐ[k] Module.End k V) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule k V, (∀ a : A, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤

end Hopf
