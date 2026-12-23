import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismLurie.TopologicalEquivariant
import Mathlib.Algebra.Module.ULift
import Mathlib.Topology.Algebra.MulAction

/-!
# Passage to singular complexes for a space in a larger universe

A small topological group `G` acts on a small space `P` and on a space `Y` of any universe `w`.
The lift of the singular simplicial group of `G` then acts on the singular complex of `Y`, and a
continuous equivariant map `P → Y` gives an equivariant map from the lifted singular complex of
`P` to that of `Y`.

## Main definitions

* `CobordismLurie.liftedSingularAction G Y`: the action on the singular complex of `Y`.
* `CobordismLurie.liftedSingularEquivariantMap G P Y`: the passage to singular complexes.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

namespace CobordismLurie

/-- The pointwise product of a simplex of a small group and a simplex of a space on which it
acts, of the same dimension. -/
def liftedSmulSimplex (G : Type) [Group G] [TopologicalSpace G] (Y : Type w) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] {n : SimplexCategoryᵒᵖ}
    (g : C(ExtSimplex n.unop.len, G)) (σ : C(ExtSimplex n.unop.len, Y)) :
    C(ExtSimplex n.unop.len, Y) :=
  ⟨fun t => g t • σ t, g.continuous.smul σ.continuous⟩

/-- The action of the lifted singular simplicial group of a small topological group `G` on the
singular complex of a space `Y` of any universe on which `G` acts continuously: on every
parameter `t`, the lift of a simplex `g` sends a simplex `σ` to `g t • σ t`.

See more: standard textbooks
Convention: singular simplices are taken on extended simplices and the group acts pointwise, as in the small case. -/
instance liftedSingularAction (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Y : Type w) [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ModObj (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
      (ContinuousMap.yonedaPresheaf extSimplexTop Y) where
  smul :=
    { app := fun c => ↾fun x => liftedSmulSimplex G Y (ULift.down x.1) x.2
      naturality := fun c d θ => by
        ext x
        rfl }
  one_smul := by
    ext c x
    exact ContinuousMap.ext fun t => one_smul G _
  mul_smul := by
    ext c x
    exact ContinuousMap.ext fun t => mul_smul _ _ _

/-- Passage to singular complexes for a small group `G`, a small space `P` and a space `Y` in a
universe `w`: from the simplicial set of continuous equivariant maps, `G` and `P` being lifted to
`w`, to that of maps from the lifted singular complex of `P` to the singular complex of `Y` that
commute strictly with the lifted singular simplicial group. A simplex `f : P × |Δ^l|_e → Y` goes
to the family that sends a simplicial operator `b` and a simplex `σ` of `P` to
`t ↦ f (σ t, |b| t)`.

See more: standard textbooks
Convention: G and P enter the universe of Y through lifting; singular simplices are taken on extended simplices with the pointwise action. -/
def liftedSingularEquivariantMap (G P : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P] (Y : Type w) [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] :
    topEquivariantHom (ULift.{w} G) (ULift.{w} P) Y ⟶
      (equivariantHom (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop G))
        (liftSSet.{w} (ContinuousMap.yonedaPresheaf extSimplexTop P))
        (ContinuousMap.yonedaPresheaf extSimplexTop Y)).toSSet where
  app n := ↾fun f =>
    ⟨{ app := fun c b => ↾fun σ =>
        f.1.comp ((ContinuousMap.mk ULift.up continuous_uliftUp).comp
          (ULift.down σ : C(ExtSimplex c.unop.len, P)) |>.prodMk (extSimplexMap b.unop))
       naturality := fun {c d} θ b => by
        ext σ
        refine ContinuousMap.ext fun t => ?_
        exact congrArg (fun φ : C(ExtSimplex d.unop.len, ExtSimplex n.unop.len) =>
            f.1 (ULift.up ((ULift.down σ : C(ExtSimplex c.unop.len, P))
              (extSimplexMap θ.unop t)), φ t))
          (extSimplexMap_comp θ.unop b.unop) },
      fun c b g σ => by
        let g' : C(ExtSimplex c.unop.len, G) := ULift.down g
        let σ' : C(ExtSimplex c.unop.len, P) := ULift.down σ
        refine ContinuousMap.ext fun t => ?_
        exact f.2 (ULift.up (g' t)) (ULift.up (σ' t)) (extSimplexMap b.unop t)⟩
  naturality n m θ := by
    ext f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    refine ContinuousMap.ext fun t => ?_
    exact congrArg (fun φ : C(ExtSimplex c.unop.len, ExtSimplex n.unop.len) =>
        f.1 (ULift.up ((ULift.down σ : C(ExtSimplex c.unop.len, P)) t), φ t))
      (extSimplexMap_comp b.unop θ.unop).symm

end CobordismLurie
