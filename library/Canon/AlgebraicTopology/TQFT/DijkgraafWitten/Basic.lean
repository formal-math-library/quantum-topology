import Canon.Geometry.Manifold.ChernSimons.Functional
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Canon.RingTheory.Frobenius.Comultiplication
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boundary components with a base point

* `DijkgraafWitten.BasedBoundaryComponent`: a boundary component of a 3-manifold with a base point
  and a path to it;
* `DijkgraafWitten.BasedBoundaryComponent.restrict`: the restriction of homomorphisms on the
  fundamental group of the manifold goes along this map.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Set Topology
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace DijkgraafWitten

/-- A boundary component of the 3-manifold `M`, as an embedding of a path-connected space, with a
base point and a path `tail` to it from the base point `x₀` of `M`.

It is a part only of what the matrix elements of Dijkgraaf–Witten theory between two boundary
components are made of: the finite group, its cocycle and the sum over the homomorphisms on the
fundamental group of `M` are missing. `DijkgraafWitten.bordismMap` is the whole map, for the
trivial cocycle. -/
structure BasedBoundaryComponent (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (x₀ : M) where
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [pathConnectedSpace : PathConnectedSpace carrier]
  base : carrier
  incl : C(carrier, M)
  isEmbedding_incl : IsEmbedding incl
  range_incl_subset : range incl ⊆ (𝓡∂ 3).boundary M
  range_incl_eq : range incl = connectedComponentIn ((𝓡∂ 3).boundary M) (incl base)
  tail : Path x₀ (incl base)

attribute [instance] BasedBoundaryComponent.topologicalSpace
  BasedBoundaryComponent.pathConnectedSpace

namespace BasedBoundaryComponent

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- The map from the fundamental group of the boundary component to that of `M`, along `tail`. -/
def restrict (B : BasedBoundaryComponent M x₀) :
    FundamentalGroup.Concat B.carrier B.base →* FundamentalGroup.Concat M x₀ :=
  (FundamentalGroup.Concat.basepointChange B.tail).symm.toMonoidHom.comp
    (FundamentalGroup.Concat.map B.incl rfl)

end BasedBoundaryComponent

end DijkgraafWitten
