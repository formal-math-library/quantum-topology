import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Topology.Category.TopCat.Yoneda

/-!
# The cosimplicial space of extended simplices

The extended simplices `|Δ^l|_e` (the affine hyperplanes of points of `ℝ^(l+1)` with coordinate
sum one) and the affine maps between them induced by the monotone maps form a cosimplicial
topological space. Families of bordisms are parametrised by extended simplices, so the
continuous maps from this cosimplicial space to a topological space, a topological group or a
space with a continuous group action form the simplicial sets through which these meet the
simplicial sets of bordisms.

## Main definitions

* `HigherCat.extSimplexMap θ`: the continuous map of extended simplices induced by a morphism
  of the simplex category.
* `HigherCat.extSimplexTop`: the cosimplicial space of extended simplices.
* `HigherCat.extSing.map f`: the map of simplicial sets of singular simplices on extended
  simplices induced by a continuous map.
* `HigherCat.extSing.functor`: these simplicial sets as a functor of the space.

The singular simplices on extended simplices of a topological space `X` form the simplicial set
`ContinuousMap.yonedaPresheaf extSimplexTop X`: its `l`-simplices are the continuous maps from
`|Δ^l|_e` to `X`, and a simplicial operator acts by precomposition with the induced map of
extended simplices. The group structure on it for a topological group is in
`Canon.HigherCat.SingularGroup`, the action induced by a continuous group action in
`Canon.HigherCat.SingularAction`, and the horn-filling property in
`Canon.Lemmas.HigherCat.ExtendedSingular`.
-/

universe u

open CategoryTheory

namespace HigherCat

/-- The continuous map `|Δ^m|_e → |Δ^l|_e` of extended simplices induced by a morphism
`θ : ⦋m⦌ ⟶ ⦋l⦌` of the simplex category: the `j`-th barycentric coordinate of the image is the
sum of the coordinates with index in the fibre of `θ` over `j`. -/
def extSimplexMap {m l : SimplexCategory} (θ : m ⟶ l) :
    C(HigherBord.ExtSimplex m.len, HigherBord.ExtSimplex l.len) :=
  ⟨HigherBord.ExtSimplex.map θ.toOrderHom, HigherBord.ExtSimplex.continuous_map _⟩

/-- The map of extended simplices induced by an identity morphism is the identity. -/
theorem extSimplexMap_id (m : SimplexCategory) :
    extSimplexMap (𝟙 m) = ContinuousMap.id (HigherBord.ExtSimplex m.len) := by
  ext s : 1
  exact HigherBord.ExtSimplex.map_id s

/-- The map of extended simplices induced by a composite is the composite of the induced maps. -/
theorem extSimplexMap_comp {m l k : SimplexCategory} (θ : m ⟶ l) (τ : l ⟶ k) :
    extSimplexMap (θ ≫ τ) = (extSimplexMap τ).comp (extSimplexMap θ) := by
  ext s : 1
  exact HigherBord.ExtSimplex.map_comp (⇑θ.toOrderHom) (⇑τ.toOrderHom) s

/-- The cosimplicial space of extended simplices: the functor from the simplex category to
topological spaces which sends `⦋l⦌` to the extended simplex `|Δ^l|_e`, with the topology of a
subspace of `ℝ^(l+1)`, and a morphism `f : ⦋m⦌ ⟶ ⦋l⦌`, a monotone map, to the induced map
`|f| : |Δ^m|_e → |Δ^l|_e`, the affine map which sends the `i`-th vertex to the `f i`-th vertex.
Calaque and Scheimbauer let the simplicial operators of their spaces of intervals and of
bordisms act by pulling families over extended simplices back along these maps.

See more: calaque-scheimbauer-infinity-n-cobordisms p.31
See more: calaque-scheimbauer-infinity-n-cobordisms p.3
Convention: the induced map |f| is the affine map which sends the i-th vertex to the f(i)-th vertex: the j-th coordinate of the image of a point is the sum of its coordinates with index in the fibre of f over j; extended simplices carry the topology of a subspace of ℝ^(l+1). -/
def extSimplexTop : SimplexCategory ⥤ TopCat.{0} where
  obj l := TopCat.of (HigherBord.ExtSimplex l.len)
  map θ := TopCat.ofHom (extSimplexMap θ)
  map_id l := by
    rw [extSimplexMap_id]
    rfl
  map_comp θ τ := by
    rw [extSimplexMap_comp]
    rfl

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map of simplicial sets of singular simplices on extended simplices induced by a
continuous map `f : X → Y`: a simplex `σ` of `X` goes to the composite `f ∘ σ`. -/
def extSing.map (f : C(X, Y)) :
    ContinuousMap.yonedaPresheaf extSimplexTop X ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Y
        where
  app n := ↾fun σ => f.comp σ
  naturality n m θ := by
    ext σ
    rfl

/-- The simplicial set of singular simplices on extended simplices as a functor from topological
spaces to simplicial sets. -/
def extSing.functor : TopCat.{u} ⥤ SSet.{u} where
  obj X := ContinuousMap.yonedaPresheaf extSimplexTop X
  map f := extSing.map f.hom
  map_id _ := by
    ext n σ
    rfl
  map_comp _ _ := by
    ext n σ
    rfl

end HigherCat
