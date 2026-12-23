import Canon.Analysis.InnerProductSpace.EuclideanSpaceCat

/-!
# `G`-inner product spaces

A `G`-inner product space is a real inner product space of finite dimension on which a topological
group `G` acts continuously through linear isometries: an orthogonal representation of `G`. These
index equivariant orthogonal spectra.

## Main definitions

* `GInnerProductSpace G`: a `G`-inner product space, bundled over `EuclideanSpaceCat`.
* `GInnerProductSpace.IsEquivariant`: a map of `G`-inner product spaces commutes with the actions.
-/

universe w v

/-- A real `G`-inner product space: a real inner product space of finite dimension with an action
of the topological group `G` through linear isometries, for which every orbit map `g ↦ g • x` is
continuous. These are the finite dimensional real orthogonal representations of `G`.

Convention: `G` is any topological group, the source's being the finite or compact Lie groups; continuity, tacit in the source, is asked of each orbit map `g ↦ g • x`, and as `G` acts through isometries the action map `G × V → V` is then continuous.

See more: hhr-annals p.10
See more: mandell-may-equivariant-orthogonal p.34 -/
structure GInnerProductSpace (G : Type w) [Group G] [TopologicalSpace G] extends
    EuclideanSpaceCat.{v} where
  /-- The action of `G`, a homomorphism to the group of linear isometries of the space. -/
  act : G →* (carrier ≃ₗᵢ[ℝ] carrier)
  /-- Every orbit map `g ↦ g • x` is continuous. -/
  continuous_act : ∀ x, Continuous fun g => act g x

namespace GInnerProductSpace

variable {G : Type w} [Group G] [TopologicalSpace G]

instance : CoeSort (GInnerProductSpace.{w, v} G) (Type v) := ⟨fun V => V.carrier⟩

/-- A map `f : V → W` of `G`-inner product spaces is `G`-equivariant: `f (g • x) = g • f x` for
all `g` and `x`. The isomorphisms of `G`-inner product spaces are the equivariant linear isometric
isomorphisms.

See more: mandell-may-equivariant-orthogonal p.34 -/
def IsEquivariant (V W : GInnerProductSpace.{w, v} G) (f : V → W) : Prop :=
  ∀ g x, f (V.act g x) = W.act g (f x)

end GInnerProductSpace
