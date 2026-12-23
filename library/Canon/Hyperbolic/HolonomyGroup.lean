/-
The holonomy group of a hyperbolic structure.
-/
import Canon.Hyperbolic.DevelopingPair

/-!
# Holonomy groups

Let `P` be a hyperbolic structure on a 3-manifold `X`, complete or not, with a developing map on
a universal covering `E` of `X` and its holonomy homomorphism `P.hol` from the group `Γ` of
covering transformations to the isometries of `H³`.

* `Hyperbolic.DevelopingPair.HasHolonomyGroup P G`: the group `G` of isometries of `H³` is the
  holonomy group of `P`, the image of its holonomy homomorphism.
-/

namespace Hyperbolic

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ]
  [MulAction Γ E] {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The group `G` of isometries of `H³` is the holonomy group of the hyperbolic structure on the
3-manifold `X` with developing pair `P`: the image of its holonomy homomorphism, which consists
of the holonomies `P.hol γ` of the covering transformations `γ` in `Γ`. The universal covering is
arbitrary: `X` need not have a complete hyperbolic structure.

See more: purcell-hyperbolic-knot-theory p.330
Convention: only structures on 3-manifolds, as for the knot complements cited, so surfaces are outside the domain and a surface group appears through its action on `H³`. The group is that of the given developing map; another developing map of the same structure has a conjugate one. -/
def HasHolonomyGroup (P : DevelopingPair e)
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  P.hol.range = G

end DevelopingPair

end Hyperbolic
