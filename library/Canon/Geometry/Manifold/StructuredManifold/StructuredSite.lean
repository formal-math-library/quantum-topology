import Canon.Geometry.Manifold.StructuredManifold.Site

/-!
# Sites of structured manifolds

We define sites of structured manifolds. Such a site is small and subcanonical, has finite
products, and comes with two functors: a reduction to the site of smooth manifolds, and an
embedding of the smooth manifolds which the reduction undoes. Coverings are detected by the
reduction, and an open embedding of manifolds into a reduction has a strongly cartesian lift. The
objects that reduce to a manifold diffeomorphic to some `ℝ^n` are the structured cartesian spaces
of the site. The basic example is the site of smooth manifolds itself, where both functors are the
identity.
-/

open CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The precoverage of small smooth manifolds by open covers. A family of maps into `N` belongs to
it when each map is an open embedding and every point of `N` lies in the range of one of them. -/
def openCovers :
    Precoverage SmallSmoothManifoldCat :=
  { coverings := fun N =>
      {P | (∀ ⦃A⦄ (j : A ⟶ N), P j → IsSmoothOpenEmbedding j) ∧
        ∀ x : N, ∃ (A : SmallSmoothManifoldCat) (j : A ⟶ N), P j ∧ x ∈ Set.range j} }

/-- The Grothendieck topology on small smooth manifolds that the open covers generate. -/
def openCoverTopology :
    GrothendieckTopology SmallSmoothManifoldCat := openCovers.toGrothendieck

/-- The property that a small smooth manifold `N` is diffeomorphic to `ℝ^k`, that is, that `N` is
a cartesian space of dimension `k`. -/
def IsEuclidean (N : SmallSmoothManifoldCat) (k : ℕ) : Prop :=
  Nonempty <|
    Diffeomorph (𝓡 N.dim) (𝓡 k) N (EuclideanSpace ℝ (Fin k)) ∞

/-- A site of structured manifolds together with its structured cartesian spaces. The data are a
small category `Obj` with finite products, a subcanonical Grothendieck topology on it, and two
functors preserving finite products: `reduction`, from `Obj` to the small smooth manifolds, and
`embedding`, in the other direction. Embedding a manifold and then reducing gives back the
identity functor. The conditions relating `Obj` to manifolds are the following.

* A family of morphisms into `Y` covers if and only if its image under `reduction` covers the
  manifold `reduction.obj Y` in the topology of open covers.
* Any open embedding of a manifold into `reduction.obj Y` lifts along `reduction` to a strongly
  cartesian morphism into `Y`.
* The property `cartesian`, which singles out the structured cartesian spaces, holds for exactly
  those objects whose reduction is diffeomorphic to `ℝ^n` for some `n`.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: `Man` is `SmallSmoothManifoldCat` with the topology of open covers; a family of morphisms is covering when the sieve it generates is a covering sieve; cartesian means strongly cartesian, as in Mathlib; isomorphic to an object of `Cart` is read as diffeomorphic to some `ℝ^n`, an equivalent condition. -/
structure StructuredSite where
  /-- The type of structured manifolds, the objects of the site. -/
  Obj : Type
  [category : SmallCategory Obj]
  /-- The Grothendieck topology on structured manifolds. -/
  (topology : GrothendieckTopology Obj)
  [subcanonical : GrothendieckTopology.Subcanonical topology]
  [hasFiniteProducts :
    HasFiniteProducts Obj]
  /-- The functor taking a structured manifold to its underlying smooth manifold. -/
  (reduction : Obj ⥤ SmallSmoothManifoldCat)
  /-- Coverings are detected by reduction: a family covers if and only if its reductions do. -/
  generate_mem_topology_iff {Y : Obj} (P : Presieve Y) :
    Sieve.generate P ∈ topology Y ↔
      Sieve.generate (P.map reduction) ∈ openCoverTopology (reduction.obj Y)
  [preservesFiniteProducts_reduction :
    PreservesFiniteProducts reduction]
  /-- An open embedding into the reduction of an object has a strongly cartesian lift. -/
  exists_isStronglyCartesian (Y : Obj) {A : SmallSmoothManifoldCat} (j : A ⟶ reduction.obj Y) :
    IsSmoothOpenEmbedding j →
      ∃ (Z : Obj) (k : Z ⟶ Y), reduction.IsStronglyCartesian j k
  /-- The functor regarding a smooth manifold as a structured manifold. -/
  (embedding : SmallSmoothManifoldCat ⥤ Obj)
  [preservesFiniteProducts_embedding :
    PreservesFiniteProducts embedding]
  /-- Reduction is a strict left inverse of the embedding. -/
  embedding_comp_reduction :
    embedding ⋙ reduction = 𝟭 SmallSmoothManifoldCat
  /-- The property of being a structured cartesian space. -/
  (cartesian : ObjectProperty Obj)
  /-- An object is a structured cartesian space if and only if it reduces to a cartesian space. -/
  cartesian_iff (Y : Obj) :
    cartesian Y ↔ ∃ n : ℕ, IsEuclidean (reduction.obj Y) n

namespace StructuredSite

instance (T : StructuredSite) : SmallCategory T.Obj :=
  T.category

instance (T : StructuredSite) : T.topology.Subcanonical :=
  T.subcanonical

instance (T : StructuredSite) : HasFiniteProducts T.Obj :=
  T.hasFiniteProducts

instance (T : StructuredSite) :
    PreservesFiniteProducts T.reduction := T.preservesFiniteProducts_reduction

instance (T : StructuredSite) :
    PreservesFiniteProducts T.embedding := T.preservesFiniteProducts_embedding

/-- The structured cartesian spaces of `T`, as a full subcategory of the structured manifolds. -/
abbrev StCart (T : StructuredSite) : Type := T.cartesian.FullSubcategory

/-- An open embedding `j : A ⟶ T.reduction.obj Y` comes from a morphism into `Y`. The domain of
that morphism reduces to `A`, and under this identification the morphism reduces to `j`. -/
theorem exists_reduction_map_eq (T : StructuredSite) (Y : T.Obj)
    {A : SmallSmoothManifoldCat} (j : A ⟶ T.reduction.obj Y)
    (hj : IsSmoothOpenEmbedding j) :
    ∃ (Z : T.Obj) (k : Z ⟶ Y) (h : T.reduction.obj Z = A),
      T.reduction.map k = eqToHom h ≫ j := by
  rcases T.exists_isStronglyCartesian Y j hj with ⟨Z, k, hk⟩
  refine ⟨Z, k, IsHomLift.domain_eq T.reduction j k, ?_⟩
  have key := IsHomLift.fac' T.reduction j k
  simpa using key

end StructuredSite

end Manifold

end
