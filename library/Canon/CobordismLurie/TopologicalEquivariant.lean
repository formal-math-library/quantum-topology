import Canon.HigherCat.Equivariant
import Canon.HigherCat.SingularAction

/-!
# The simplicial set of continuous equivariant maps and passage to singular complexes

For spaces `P` and `Y` with actions of a group `G`, the equivariant maps from `P` to `Y` form a
simplicial set whose `l`-simplices are the continuous equivariant maps `P × |Δ^l|_e → Y`. Passing
to singular complexes sends them to equivariant maps of simplicial sets.

## Main definitions

* `CobordismLurie.topEquivariantHom G P Y`: the simplicial set of continuous equivariant maps.
* `CobordismLurie.singularEquivariantMap G P Y`: the passage to singular complexes.
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismLurie

/-- The simplicial set `Hom_G(P, Y)` of continuous equivariant maps between two spaces with
actions of a group `G`: an `l`-simplex is a continuous map `P × |Δ^l|_e → Y` that commutes with the
action, `G` fixing the parameter, and a simplicial operator acts by precomposition with the
affine map of simplices that it induces. Its vertices are the continuous equivariant maps, its
edges the equivariant homotopies.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the space of equivariant maps is taken as the simplicial set of maps out of the products with simplices; simplices are extended, the affine hyperplanes, as in the structured cobordism hypothesis; only equivariance and continuity are required, so any action will do. -/
def topEquivariantHom (G P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y] [SMul G P]
    [SMul G Y] : SSet.{u} where
  obj n := {f : C(P × HigherBord.ExtSimplex n.unop.len, Y) //
    ∀ (g : G) (p : P) (t : HigherBord.ExtSimplex n.unop.len), f (g • p, t) = g • f (p, t)}
  map θ := ↾fun f =>
    ⟨f.1.comp ((ContinuousMap.id P).prodMap (extSimplexMap θ.unop)),
      fun g p t => f.2 g p (extSimplexMap θ.unop t)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun φ : C(HigherBord.ExtSimplex n.unop.len, HigherBord.ExtSimplex n.unop.len) =>
      f.1 (x.1, φ x.2)) (extSimplexMap_id n.unop)
  map_comp {n m k} θ τ := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun φ : C(HigherBord.ExtSimplex k.unop.len, HigherBord.ExtSimplex n.unop.len) =>
      f.1 (x.1, φ x.2)) (extSimplexMap_comp τ.unop θ.unop)

variable (G P Y : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace Y] [MulAction G P] [ContinuousSMul G P] [MulAction G Y]
  [ContinuousSMul G Y]

/-- Passage to singular complexes, from the simplicial set of continuous equivariant maps to the
simplicial set of maps of singular complexes that commute strictly with the simplicial group of
singular simplices of `G`. A simplex `f : P × |Δ^l|_e → Y` goes to the family that sends a
simplicial operator `b` and a simplex `σ` of `P` to `t ↦ f (σ t, |b| t)`; in particular an
equivariant map goes to composition with it.

See more: standard textbooks
Convention: singular simplices are taken on extended simplices, with the pointwise action. -/
def singularEquivariantMap :
    topEquivariantHom G P Y ⟶
      (equivariantHom (ContinuousMap.yonedaPresheaf extSimplexTop G)
        (ContinuousMap.yonedaPresheaf extSimplexTop P)
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet where
  app n := ↾fun f =>
    ⟨{ app := fun c b => ↾fun (σ : C(HigherBord.ExtSimplex c.unop.len, P)) =>
        f.1.comp (σ.prodMk (extSimplexMap b.unop))
       naturality := fun {c d} θ b => by
        ext σ
        let σ' : C(HigherBord.ExtSimplex c.unop.len, P) := σ
        refine ContinuousMap.ext fun t => ?_
        exact congrArg
          (fun φ : C(HigherBord.ExtSimplex d.unop.len, HigherBord.ExtSimplex n.unop.len) =>
            f.1 (σ' (extSimplexMap θ.unop t), φ t))
          (extSimplexMap_comp θ.unop b.unop) },
      fun c b g σ => by
        let g' : C(HigherBord.ExtSimplex c.unop.len, G) := g
        let σ' : C(HigherBord.ExtSimplex c.unop.len, P) := σ
        refine ContinuousMap.ext fun t => ?_
        exact f.2 (g' t) (σ' t) (extSimplexMap b.unop t)⟩
  naturality n m θ := by
    ext f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    let σ' : C(HigherBord.ExtSimplex c.unop.len, P) := σ
    refine ContinuousMap.ext fun t => ?_
    exact congrArg (fun φ : C(HigherBord.ExtSimplex c.unop.len, HigherBord.ExtSimplex n.unop.len) =>
      f.1 (σ' t, φ t))
      (extSimplexMap_comp b.unop θ.unop).symm

end CobordismLurie
