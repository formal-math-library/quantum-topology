import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# The topological category of linear isometric embeddings

The category `L` has the real inner product spaces of finite dimension as objects and the linear
isometric embeddings as morphisms. Its sets of morphisms are topological spaces.

## Main definitions

* `EuclideanSpaceCat`: a real inner product space of finite dimension, bundled; the type of
  objects.
* `EuclideanSpaceCat.category`: the category structure, with the linear isometric embeddings as
  morphisms.
* `EuclideanSpaceCat.homTopology`: the topology of the set of morphisms between two
  objects.
* `EuclideanSpaceCat.topologicalCategory`: the topological category `L`, as a category enriched
  in topological spaces.

## Implementation notes

The topology of `L(V, W)` is taken from the normed space of linear maps from `V` to `W`. It is the
topology of the quotient `O(W)/O(φ⊥)` and that of the Stiefel manifold of orthonormal frames
of `W`.
-/

universe u

open CategoryTheory

/-- A euclidean vector space, bundled: a real vector space of finite dimension with an inner
product, that is a symmetric bilinear form that is positive definite. The zero space is one. -/
structure EuclideanSpaceCat : Type (u + 1) where
  /-- The underlying type of the space. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]

namespace EuclideanSpaceCat

instance : CoeSort EuclideanSpaceCat.{u} (Type u) := ⟨carrier⟩

instance instNormedAddCommGroup (V : EuclideanSpaceCat.{u}) : NormedAddCommGroup V :=
  V.normedAddCommGroup

instance instInnerProductSpace (V : EuclideanSpaceCat.{u}) : InnerProductSpace ℝ V :=
  V.innerProductSpace

instance instFiniteDimensional (V : EuclideanSpaceCat.{u}) : FiniteDimensional ℝ V :=
  V.finiteDimensional

/-- The category of euclidean vector spaces and linear isometric embeddings: a morphism from `V`
to `W` is a linear map from `V` to `W` that preserves the inner products, the identity of `V` is
the identity map, and the composite of `f : V ⟶ W` with `g : W ⟶ X` is the map `x ↦ g (f x)`. -/
instance category : Category EuclideanSpaceCat.{u} where
  Hom V W := V →ₗᵢ[ℝ] W
  id V := LinearIsometry.id
  comp f g := g.comp f

/-- The linear map of a morphism, as an element of the normed space of bounded linear maps. -/
def toContinuousLinearMap {V W : EuclideanSpaceCat.{u}} (f : V ⟶ W) : V →L[ℝ] W :=
  LinearIsometry.toContinuousLinearMap f

/-- A morphism is applied to vectors as the linear map that it is. -/
instance instCoeFun (V W : EuclideanSpaceCat.{u}) : CoeFun (V ⟶ W) (fun _ => V → W) :=
  ⟨fun f => toContinuousLinearMap f⟩

/-- The topology on the set of morphisms from `V` to `W`: that of a subspace of the normed space
of linear maps from `V` to `W`. -/
noncomputable instance homTopology (V W : EuclideanSpaceCat.{u}) :
    TopologicalSpace (V ⟶ W) :=
  TopologicalSpace.induced toContinuousLinearMap inferInstance

/-- The composite of two morphisms depends continuously on both of them. -/
theorem continuous_comp_hom (V W X : EuclideanSpaceCat.{u}) :
    Continuous fun p : (V ⟶ W) × (W ⟶ X) => p.1 ≫ p.2 := by
  have h₁ : Continuous fun p : (V ⟶ W) × (W ⟶ X) => toContinuousLinearMap p.1 :=
    (continuous_induced_dom :
      Continuous (toContinuousLinearMap : (V ⟶ W) → V →L[ℝ] W)).comp continuous_fst
  have h₂ : Continuous fun p : (V ⟶ W) × (W ⟶ X) => toContinuousLinearMap p.2 :=
    (continuous_induced_dom :
      Continuous (toContinuousLinearMap : (W ⟶ X) → W →L[ℝ] X)).comp continuous_snd
  exact continuous_induced_rng.2 (h₂.clm_comp h₁)

/-- The topological category `L` of linear isometric embeddings, as a category enriched in
topological spaces: its objects are the real inner product spaces of finite dimension, the space
`L(V, W)` consists of the linear isometric embeddings of `V` in `W`, topologised as linear maps,
the unit of `V` picks out the identity map, and composition is the continuous composition of
maps.

Convention: the source gives `L(V, W)` the quotient topology of `O(W)/O(φ⊥)` for an embedding `φ`, equivalently that of the Stiefel manifold of orthonormal frames of `W`; the tests prove both to be the topology given here.

See more: schwede-global-homotopy-theory p.19
See more: schwede-global-homotopy-theory p.20
See more: schwede-global-homotopy-theory p.19 -/
noncomputable instance topologicalCategory :
    EnrichedCategory TopCat.{u} EuclideanSpaceCat.{u} where
  Hom V W := TopCat.of (V ⟶ W)
  id V := TopCat.ofHom ⟨fun _ => 𝟙 V, continuous_const⟩
  comp V W X := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp_hom V W X⟩
  id_comp _ _ := by
    ext f
    rfl
  comp_id _ _ := by
    ext f
    rfl
  assoc _ _ _ _ := by
    ext p
    rfl

end EuclideanSpaceCat
