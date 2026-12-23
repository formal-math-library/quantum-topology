import Canon.FieldTheory.Separable.Perfect
import Canon.Topology.Algebra.Group.OrbitSpace
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TotallySplit

open scoped TensorProduct

universe u v w

namespace Algebra

variable (k : Type u) (L : Type v) [Field k] [CommRing L] [Algebra k L]

variable (G : Type w) [Group G]

/-- Let `L` be a `k`-algebra with a left action `ρ : G →* (L ≃ₐ[k] L)` of a finite group `G` by
`k`-algebra automorphisms. Then `L` is a *Galois étale `k`-algebra with Galois group `G`* if `L` is
étale over `k` and there is a field extension `Ω` of `k` and an isomorphism of `Ω`-algebras
`Ω ⊗_k L ≅ ∏_{g ∈ G} Ω = (G → Ω)` that is `G`-equivariant, where `G` acts on `Ω ⊗_k L` through
the factor `L` and on `G → Ω` through right translation of the index set:
`(g • f)(h) = f (h * g)`, a left action.

The field `Ω` ranges over the fields in the universe of `k`. This loses nothing: whenever some `Ω`
splits `L`, the separable closure `k_s`, which lies in that universe, does. An action given as
`[MulSemiringAction G L] [SMulCommClass G k L]` is `ρ = MulSemiringAction.toAlgAut G k L`. The
trivial group acting on `k` is Galois; a nontrivial group acting trivially never is.

Original citation: Poonen, Rational Points on Varieties, Definition 1.3.5.
See more: Cassou-Noguès, Chinburg, Morin and Taylor, On the trace form of Galois algebras,
arXiv:1707.05049, §2.1; Gille, Introduction to reductive group schemes over rings.
Catalogue: nt-def-galois-tale-algebra. -/
@[nolint unusedArguments]
def IsGaloisEtale [Finite G] (ρ : G →* L ≃ₐ[k] L) : Prop :=
  Etale k L ∧
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra k Ω) (e : Ω ⊗[k] L ≃ₐ[Ω] (G → Ω)),
      ∀ (g : G) (x : Ω ⊗[k] L),
        e (TensorProduct.map (AlgHom.id Ω Ω) (ρ g : L →ₐ[k] L) x) = fun h ↦ e x (h * g)

end Algebra
