import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.RepresentationTheory.QuantumGroup.PBW

/-!
# The element `s_G` of a pinned split group

Let `G` be a split reductive group over `k`, given by its Hopf algebra of functions `H` with a
split maximal torus and a root datum (`HopfAlgebra.SplitReductiveGroup`), so that `G(k)` is
`HopfAlgebra.Points k H k`. A pinning `p` of `G` fixes a base of simple roots `α_i` and the
one-parameter subgroups `x_{α_i}`.

* `p.IsOpposite y` says that the family `y` consists of the opposite one-parameter subgroups
  `x_{-α_i}`, matched with the `x_{α_i}` as the two unipotent subgroups of `SL₂`.
* `p.simpleReflectionLift y i` is the lift `s̄_i = x_{α_i}(1) x_{-α_i}(-1) x_{α_i}(1)` of the
  simple reflection `s_i`.
* `p.IsSG y g` says that `g` is the element `s_G = w̄_0²`, the square of the lift
  `w̄_0 = s̄_{i_1} ⋯ s̄_{i_N}` of the longest element `w_0 = s_{i_1} ⋯ s_{i_N}` of the Weyl group.
-/

noncomputable section

universe u

namespace HopfAlgebra.SplitReductiveGroup

variable {k : Type*} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y}

/-- The negative half of a pinning: the family `y` gives, for every simple root `α_i` of the base
of the pinning `p`, a one-parameter subgroup `x_{-α_i}` of the root `-α_i` (a root homomorphism
for `-α_i`), matched with the `x_{α_i}` of `p` as the lower and upper unipotent subgroups of
`SL₂` are: over the Laurent polynomials in `T`,
`x_{α_i}(T) x_{-α_i}(-T⁻¹) x_{α_i}(T) = α_i^∨(T) · x_{α_i}(1) x_{-α_i}(-1) x_{α_i}(1)`. -/
def Pinning.IsOpposite (p : G.Pinning) (y : p.base.support → (H →ₐ[k] Polynomial k)) : Prop :=
  ∀ i : p.base.support,
    IsRootHom (G.torus : H →ₐ[k] AddMonoidAlgebra k X) (-G.rootDatum.root i) (y i) ∧
    rootPoint (p.rootHom i) (universalUnit k : LaurentPolynomial k) *
        rootPoint (y i) (-(↑(universalUnit k)⁻¹ : LaurentPolynomial k)) *
        rootPoint (p.rootHom i) (universalUnit k : LaurentPolynomial k) =
      torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X)
          (cocharacterPoint (G.rootDatum.coroot' i) (universalUnit k)) *
        (rootPoint (p.rootHom i) (1 : LaurentPolynomial k) *
          rootPoint (y i) (-1 : LaurentPolynomial k) *
          rootPoint (p.rootHom i) (1 : LaurentPolynomial k))

/-- The lift `s̄_i = x_{α_i}(1) x_{-α_i}(-1) x_{α_i}(1) ∈ G(k)` of the simple reflection `s_i`,
for the one-parameter subgroups `x_{α_i}` of a pinning `p` and `x_{-α_i} = y i`. -/
def Pinning.simpleReflectionLift (p : G.Pinning) (y : p.base.support → (H →ₐ[k] Polynomial k))
    (i : p.base.support) : Points k H k :=
  rootPoint (p.rootHom i) (1 : k) * rootPoint (y i) (-1 : k) * rootPoint (p.rootHom i) (1 : k)

/-- The element `s_G` of a split group `G` over `k` with a pinning `x_{±α_i}`, given as a pinning
`p` (the base and the `x_{α_i}`) with the opposite one-parameter subgroups `x_{-α_i} = y i`
(`p.IsOpposite y`): `p.IsSG y g` says that the Weyl group has a reduced expression
`w_0 = s_{i_1} ⋯ s_{i_N}` of its longest element in the simple reflections of the base of `p`
(`RootPairing.Base.IsReducedWordOfLongest`) and that, along every such expression, `g ∈ G(k)` is
the square `w̄_0²` of the lift `w̄_0 = s̄_{i_1} ⋯ s̄_{i_N}`, where
`s̄_i = x_{α_i}(1) x_{-α_i}(-1) x_{α_i}(1)`. So at most one `g` is `s_G`.
Convention: that `g` is `s_G` is a relation asking for every reduced word of `w_0`, so no word is chosen; the opposite subgroups are part of the pinning, as in the source; `G` is any pinned split reductive group over a commutative ring, the source's simply connected semisimple groups over a field being a special case.
See more: fock-goncharov-moduli-local-systems p.8 -/
def Pinning.IsSG [G.rootDatum.IsReduced] (p : G.Pinning)
    (y : p.base.support → (H →ₐ[k] Polynomial k)) (g : Points k H k) : Prop :=
  p.IsOpposite y ∧
    (∃ w : List p.base.support, p.base.IsReducedWordOfLongest (w.map fun i => i.1)) ∧
    ∀ w : List p.base.support, p.base.IsReducedWordOfLongest (w.map fun i => i.1) →
      g = (w.map (p.simpleReflectionLift y)).prod ^ 2

end HopfAlgebra.SplitReductiveGroup
