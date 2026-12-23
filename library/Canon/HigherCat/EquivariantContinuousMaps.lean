import Canon.HigherCat.Equivariant
import Canon.HigherCat.SingularAction

/-!
# The space of continuous equivariant maps as a simplicial set

Where a space of continuous equivariant maps is wanted, its singular complex is taken in the
form of the simplicial set whose simplices are families of equivariant maps. Passing to singular
complexes compares it with the simplicial set of equivariant maps of singular complexes.

## Main definitions

* `HigherCat.equivariantContinuousMaps G P Y`: the simplicial set of continuous equivariant maps.
* `HigherCat.equivariantContinuousMaps.toEquivariantHom G P Y`: the comparison map.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord

namespace HigherCat

/-- The simplicial set `Hom_G(P, Y)` of continuous equivariant maps between two topological
spaces with an action of a group `G`: an `l`-simplex is a continuous map from the product of `P`
with the extended simplex of dimension `l` to `Y` that commutes with the action for every fixed
parameter, and simplicial operators act by precomposition with the maps of extended simplices.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: it stands for the singular complex of the space of equivariant maps, by the exponential law, on the extended simplices of the library's singular complexes, not the standard ones; defined for every action of a group on two spaces. -/
def equivariantContinuousMaps (G : Type u) [Group G] (P Y : Type u) [TopologicalSpace P]
    [TopologicalSpace Y] [MulAction G P] [MulAction G Y] : SSet.{u} where
  obj n := {f : C(P × ExtSimplex n.unop.len, Y) //
    ∀ (g : G) (p : P) (s : ExtSimplex n.unop.len), f (g • p, s) = g • f (p, s)}
  map θ := ↾fun f => ⟨f.1.comp (ContinuousMap.prodMap (ContinuousMap.id P)
    (extSimplexMap θ.unop)), fun g p s => f.2 g p (extSimplexMap θ.unop s)⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (ContinuousMap.ext fun x => ?_)
    change f.1 (x.1, extSimplexMap (𝟙 n.unop) x.2) = f.1 x
    rw [extSimplexMap_id]
    rfl
  map_comp θ τ := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (ContinuousMap.ext fun x => ?_)
    change f.1 (x.1, extSimplexMap (τ.unop ≫ θ.unop) x.2) = _
    rw [extSimplexMap_comp]
    rfl

/-- Passing to singular complexes: the map from the simplicial set of continuous equivariant
maps `P → Y` to the simplicial set of equivariant maps of singular complexes, for the simplicial
group of singular simplices of `G`. An `l`-simplex `f` goes to the simplex whose component at a
simplicial operator `b` from `l` to `c` sends a singular simplex `σ` of `P` of dimension `c` to
`s ↦ f (σ s, b s)`; so a vertex, an equivariant map, goes to composition with it.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: singular complexes are formed on extended simplices, with the pointwise action of the singular simplices of G. -/
def equivariantContinuousMaps.toEquivariantHom (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y]
    [MulAction G P] [MulAction G Y] [ContinuousSMul G P] [ContinuousSMul G Y] :
    equivariantContinuousMaps G P Y ⟶
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet where
  app n := ↾fun f =>
    ⟨{ app := fun c b => ↾fun (σ : C(ExtSimplex c.unop.len, P)) =>
          (f.1.comp (ContinuousMap.prodMk σ (extSimplexMap b.unop)) : C(ExtSimplex c.unop.len, Y))
       naturality := fun {c d} θ b => by
        refine ConcreteCategory.hom_ext _ _ fun (σ : C(ExtSimplex c.unop.len, P)) =>
          ContinuousMap.ext fun (s : ExtSimplex d.unop.len) => ?_
        change f.1 (σ (extSimplexMap θ.unop s), extSimplexMap (θ.unop ≫ b.unop) s) = _
        rw [extSimplexMap_comp]
        rfl },
      fun c b (g : C(ExtSimplex c.unop.len, G)) (σ : C(ExtSimplex c.unop.len, P)) =>
        ContinuousMap.ext fun s => f.2 (g s) (σ s) (extSimplexMap b.unop s)⟩
  naturality n m θ := by
    ext f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    refine ConcreteCategory.hom_ext _ _ fun (σ : C(ExtSimplex c.unop.len, P)) =>
      ContinuousMap.ext fun s => ?_
    change f.1 (σ s, extSimplexMap θ.unop (extSimplexMap b.unop s)) =
      f.1 (σ s, extSimplexMap (b.unop ≫ θ.unop) s)
    rw [extSimplexMap_comp]
    rfl

end HigherCat
