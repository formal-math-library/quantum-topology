import Canon.Geometry.Manifold.Topological
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Algebra.Homology.Kunneth
import Canon.AlgebraicTopology.DeltaComplex.Homology
import Canon.AlgebraicTopology.Manifold.Boundary.Orientation
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory

open CategoryTheory Limits Opposite Simplicial Topology

universe u v

namespace TopCat

variable (R : Type u) [CommRing R]

/-- The local homology group in degree `n` of a space `X` at a point `x`: the relative
homology `H_n(X | A; R)` with `A = {x}`, i.e. the homology of the pair `(X, X - {x})`.
Hatcher takes `R = ℤ`.
See more: Friedl, Algebraic topology I-VI, §44.1, first definition.
Catalogue: ht-def-local-homology-groups. -/
noncomputable abbrev localHomologyAt (X : TopCat.{u}) (x : X) (n : ℤ) : ModuleCat.{u} R :=
  (relativeSingularHomologyFunctor R n).obj (pair X {x}ᶜ)

end TopCat

namespace CategoryTheory.SemiSimplicialObject

/-- A simplicial fundamental cycle of the `n`-dimensional Δ-complex with combinatorial data `X`
(a semi-simplicial set, e.g. `K.toSemiSSet` for a Δ-complex structure `K` on a space), with
coefficients in `R`: a simplicial `n`-chain `∑ᵢ kᵢ σᵢ` (`σᵢ` the `n`-simplices) in which every
coefficient `kᵢ` is a unit of `R` (`±1` over `ℤ`, `1` over `ℤ/2`; in particular every `n`-simplex
occurs, so `X` has finitely many), and which is a cycle: its simplicial boundary
`boundaryMap R X (n - 1)`, `∑ᵢ kᵢ ∑ⱼ (-1)ʲ dⱼσᵢ` with `dⱼ` the face opposite the `j`-th vertex,
vanishes. In dimension `0` every chain is a cycle. For a closed `n`-manifold with a Δ-complex
structure these are Hatcher's candidates.
See more: Friedl, Algebraic topology I-VI, Exercise 68.15.
Catalogue: ht-con-fundamental-class-2. -/
def IsFundamentalCycle (R : Type v) [CommRing R] (X : SemiSimplicialObject (Type u)) (n : ℕ)
    (c : X.obj (op ⦋n⦌ₛ) →₀ R) : Prop :=
  (∀ σ, IsUnit (c σ)) ∧ match n, c with
    | 0, _ => True
    | m + 1, c => (boundaryMap R X m).hom c = 0

end CategoryTheory.SemiSimplicialObject
