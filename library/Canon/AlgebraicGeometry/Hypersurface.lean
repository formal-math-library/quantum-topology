import Canon.AlgebraicTopology.CharacteristicClass.Chern
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace ComplexProjectiveSpace

variable {k : ℕ}

/-- The *zero set* in `Pᵏ(ℂ)` of a polynomial `f ∈ ℂ[x₀, …, xₖ]`: the complex lines `L ⊆ ℂᵏ⁺¹`
through `0` on which `f` vanishes identically, i.e. `{[v] | f(λv) = 0 for all λ ∈ ℂ}`. For a
homogeneous `f` this is `{[v] | f(v) = 0}`. No representative of a point is chosen.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Wikipedia, Hypersurface.
Catalogue: ht-def-algebraic-hypersurface. -/
def zeroLocus (f : MvPolynomial (Fin (k + 1)) ℂ) : Set (ComplexProjectiveSpace k) :=
  {L | ∀ v ∈ L.submodule, eval (WithLp.ofLp v) f = 0}

/-- `X ⊆ Pᵏ(ℂ)` is an *algebraic hypersurface of degree `d`*: it is the set of zeroes of a nonzero
homogeneous polynomial `f ∈ ℂ[x₀, …, xₖ]` of degree `d`. The polynomial is required to be nonzero,
since the zero set of `0` is all of `Pᵏ(ℂ)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Wikipedia, Hypersurface; Poonen, Lectures on rational points on curves, Definition 1.2.5;
Gathmann, Algebraic Topology of Smooth Manifolds.
Catalogue: ht-def-algebraic-hypersurface. -/
def IsAlgebraicHypersurface (d : ℕ) (X : Set (ComplexProjectiveSpace k)) : Prop :=
  ∃ f : MvPolynomial (Fin (k + 1)) ℂ, f ≠ 0 ∧ f.IsHomogeneous d ∧ X = zeroLocus f

/-- Membership in the zero set: `f` vanishes at every vector of the line `L`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Wikipedia, Hypersurface.
Catalogue: ht-def-algebraic-hypersurface. -/
@[simp]
theorem mem_zeroLocus {f : MvPolynomial (Fin (k + 1)) ℂ} {L : ComplexProjectiveSpace k} :
    L ∈ zeroLocus f ↔ ∀ v ∈ L.submodule, eval (WithLp.ofLp v) f = 0 :=
  Iff.rfl

end ComplexProjectiveSpace
