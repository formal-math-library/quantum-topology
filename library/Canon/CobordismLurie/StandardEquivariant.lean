import Canon.HigherCat.Equivariant
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Continuous equivariant maps on standard simplices and their singular complexes

For a topological group `G` the singular complex `TopCat.toSSet.obj (TopCat.of G)`, on standard
simplices, is a simplicial group, and it acts on the singular complex of a space with a continuous
action of `G`. The continuous equivariant maps `P × Δ^l → Y` form a simplicial set, which passing
to singular complexes sends to the equivariant maps of singular complexes.

## Main definitions

* `CobordismLurie.stdSingularGroup G`: the simplicial group.
* `CobordismLurie.stdSingularAction G Y`: its action on the singular complex of a `G`-space.
* `CobordismLurie.stdTopEquivariantHom G P Y`: the simplicial set of continuous equivariant maps.
* `CobordismLurie.stdSingularEquivariantMap G P Y`: the passage to singular complexes.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie

/-- The affine map of standard simplices induced by a simplicial operator, sending vertices to
vertices as the operator does. -/
noncomputable def stdSimplexOperator {n m : SimplexCategory} (θ : n ⟶ m) :
    C(stdSimplex ℝ (Fin (n.len + 1)), stdSimplex ℝ (Fin (m.len + 1))) :=
  ⟨stdSimplex.map θ.toOrderHom, stdSimplex.continuous_map _⟩

/-- The operator of a composite is the composite of the operators. -/
theorem stdSimplexOperator_comp {n m k : SimplexCategory} (θ : n ⟶ m) (τ : m ⟶ k)
    (t : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplexOperator (θ ≫ τ) t = stdSimplexOperator τ (stdSimplexOperator θ t) :=
  (stdSimplex.map_comp_apply (⇑θ.toOrderHom) (⇑τ.toOrderHom) t).symm

/-- The operator of an identity is the identity. -/
theorem stdSimplexOperator_id {n : SimplexCategory} (t : stdSimplex ℝ (Fin (n.len + 1))) :
    stdSimplexOperator (𝟙 n) t = t :=
  stdSimplex.map_id_apply t

/-- Two singular simplices with the same values are equal. -/
theorem singularSimplex_ext {X : Type u} [TopologicalSpace X] {n : SimplexCategoryᵒᵖ}
    {σ τ : (TopCat.toSSet.obj (TopCat.of X)).obj n}
    (h : ∀ t, (TopCat.of X).toSSetObjEquiv n σ t = (TopCat.of X).toSSetObjEquiv n τ t) : σ = τ :=
  ((TopCat.of X).toSSetObjEquiv n).injective (ContinuousMap.ext h)

/-- The singular simplex with the given values. -/
noncomputable def singularSimplex {X : Type u} [TopologicalSpace X] {n : SimplexCategoryᵒᵖ}
    (f : C(stdSimplex ℝ (Fin (n.unop.len + 1)), X)) : (TopCat.toSSet.obj (TopCat.of X)).obj n :=
  ((TopCat.of X).toSSetObjEquiv n).symm f

/-- The structure of a group object of simplicial sets on the singular complex of a topological
group `G`: singular simplices of one dimension are multiplied and inverted pointwise on the
standard simplex, and the unit is the constant simplex at `1`.

See more: standard textbooks -/
@[reducible]
noncomputable def stdSingularGroup (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : GrpObj (TopCat.toSSet.obj (TopCat.of G)) where
  one :=
    { app := fun n => ↾fun _ => singularSimplex (ContinuousMap.const _ (1 : G))
      naturality := fun n m θ => by
        ext x
        exact singularSimplex_ext fun _ => rfl }
  mul :=
    { app := fun n => ↾fun p => singularSimplex
        ((TopCat.of G).toSSetObjEquiv n p.1 * (TopCat.of G).toSSetObjEquiv n p.2 :
          C(stdSimplex ℝ (Fin (n.unop.len + 1)), G))
      naturality := fun n m θ => by
        ext p
        exact singularSimplex_ext fun _ => rfl }
  one_mul := by
    ext n p
    exact singularSimplex_ext fun _ => one_mul _
  mul_one := by
    ext n p
    exact singularSimplex_ext fun _ => mul_one _
  mul_assoc := by
    ext n p
    exact singularSimplex_ext fun _ => mul_assoc _ _ _
  inv :=
    { app := fun n => ↾fun σ => singularSimplex
        (((TopCat.of G).toSSetObjEquiv n σ : C(stdSimplex ℝ (Fin (n.unop.len + 1)), G))⁻¹)
      naturality := fun n m θ => by
        ext p
        exact singularSimplex_ext fun _ => rfl }
  left_inv := by
    ext n σ
    exact singularSimplex_ext fun _ => inv_mul_cancel _
  right_inv := by
    ext n σ
    exact singularSimplex_ext fun _ => mul_inv_cancel _

attribute [local instance] stdSingularGroup

/-- The action of the singular simplicial group of a topological group `G` on the singular complex
of a space `Y` with a continuous action of `G`: at each point `t` of the standard simplex a
simplex `g` sends a simplex `σ` to `g t • σ t`.

See more: standard textbooks -/
@[reducible]
noncomputable def stdSingularAction (G Y : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    ModObj (TopCat.toSSet.obj (TopCat.of G)) (TopCat.toSSet.obj (TopCat.of Y)) where
  smul :=
    { app := fun n => ↾fun p => singularSimplex
        ⟨fun t => ((TopCat.of G).toSSetObjEquiv n p.1 t : G) •
            ((TopCat.of Y).toSSetObjEquiv n p.2 t : Y),
          ((TopCat.of G).toSSetObjEquiv n p.1).continuous.smul
            ((TopCat.of Y).toSSetObjEquiv n p.2).continuous⟩
      naturality := fun n m θ => by
        ext p
        exact singularSimplex_ext fun _ => rfl }
  one_smul := by
    ext n p
    exact singularSimplex_ext fun _ => one_smul G _
  mul_smul := by
    ext n p
    exact singularSimplex_ext fun _ => mul_smul (α := G) _ _ _

attribute [local instance] stdSingularAction

/-- The simplicial set `Hom_G(P, Y)` of continuous equivariant maps between two spaces with
actions of a group `G`: an `l`-simplex is a continuous map `P × Δ^l → Y`, on the standard simplex,
that commutes with the action, `G` fixing the parameter; a simplicial operator acts by
precomposition with the affine map of simplices that it induces.

See more: lurie-classification-tft-cobordism-hypothesis p.46
Convention: the space of equivariant maps is taken as the simplicial set of maps out of the products with simplices; only equivariance and continuity are required, so any action will do. -/
noncomputable def stdTopEquivariantHom (G P Y : Type u) [TopologicalSpace P] [TopologicalSpace Y]
    [SMul G P] [SMul G Y] : SSet.{u} where
  obj n := {f : C(P × stdSimplex ℝ (Fin (n.unop.len + 1)), Y) //
    ∀ (g : G) (p : P) (t : stdSimplex ℝ (Fin (n.unop.len + 1))), f (g • p, t) = g • f (p, t)}
  map θ := ↾fun f =>
    ⟨f.1.comp ((ContinuousMap.id P).prodMap (stdSimplexOperator θ.unop)),
      fun g p t => f.2 g p (stdSimplexOperator θ.unop t)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun t => f.1 (x.1, t)) (stdSimplexOperator_id x.2)
  map_comp {n m k} θ τ := by
    apply ConcreteCategory.hom_ext
    intro f
    refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    exact congrArg (fun t => f.1 (x.1, t)) (stdSimplexOperator_comp τ.unop θ.unop x.2)

/-- Passage to singular complexes, from the simplicial set of continuous equivariant maps to the
simplicial set of maps of singular complexes that commute strictly with the singular simplicial
group of `G`. A simplex `f : P × Δ^l → Y` goes to the family that sends a simplicial operator `b`
and a singular simplex `σ` of `P` to `t ↦ f (σ t, |b| t)`; in particular an equivariant map goes
to composition with it.

See more: standard textbooks -/
noncomputable def stdSingularEquivariantMap (G P Y : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] :
    stdTopEquivariantHom G P Y ⟶
      (equivariantHom (TopCat.toSSet.obj (TopCat.of G)) (TopCat.toSSet.obj (TopCat.of P))
        (TopCat.toSSet.obj (TopCat.of Y))).toSSet where
  app n := ↾fun f =>
    ⟨{ app := fun c b => ↾fun σ => singularSimplex
        (f.1.comp (((TopCat.of P).toSSetObjEquiv c σ :
          C(stdSimplex ℝ (Fin (c.unop.len + 1)), P)).prodMk (stdSimplexOperator b.unop)))
       naturality := fun {c d} θ b => by
        ext σ
        refine singularSimplex_ext fun t => ?_
        exact congrArg (fun s => f.1 ((TopCat.of P).toSSetObjEquiv c σ
          (stdSimplexOperator θ.unop t), s)) (stdSimplexOperator_comp θ.unop b.unop t) },
      fun c b g σ => singularSimplex_ext fun t => f.2 _ _ _⟩
  naturality n m θ := by
    ext f
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext σ
    refine singularSimplex_ext fun t => ?_
    exact congrArg (fun s => f.1 ((TopCat.of P).toSSetObjEquiv c σ t, s))
      (stdSimplexOperator_comp b.unop θ.unop t).symm

end CobordismLurie
