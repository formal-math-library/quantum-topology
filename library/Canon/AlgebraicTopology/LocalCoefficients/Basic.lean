import Canon.Topology.Covering.Galois
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RepresentationTheory.Coinvariants

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology

noncomputable section

namespace Action

variable {G : Type u} [Group G]

/-- The singular simplices of a `G`-space `Y` as a simplicial `G`-set: `g` sends a singular
simplex `σ` to `g ∘ σ`. -/
def singularSimplices (Y : Action TopCat.{u} G) : SimplicialObject (Action (Type u) G) where
  obj n := (((evaluation _ _).obj n).mapAction G).obj ((TopCat.toSSet.mapAction G).obj Y)
  map f := ⟨(TopCat.toSSet.obj Y.V).map f, fun g => ((TopCat.toSSet.map (Y.ρ g)).naturality f).symm⟩
  map_id _ := Action.Hom.ext ((TopCat.toSSet.obj Y.V).map_id _)
  map_comp _ _ := Action.Hom.ext ((TopCat.toSSet.obj Y.V).map_comp _ _)

end Action
