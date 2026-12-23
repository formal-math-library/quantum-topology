/-
The morphisms in the simplices of the ∞-category of marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Covering
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver

/-!
# Simplices of the ∞-category of marked surfaces

The simplices of `Mkd2Op` are made of continuous families of morphisms of families, and all these
morphisms hit every marked point.

* `FactorizationHomology.Bridge.coversMarks_simplexMap_iff`: the morphisms of a continuous family
  in a simplex hit every marked point together with the edge that they belong to.
* `FactorizationHomology.Bridge.coversMarks_simplexMap`: those in `Mkd2Op` do.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface

/-- The morphisms of a continuous family in a coherent diagram of families hit every marked point
when the morphism at the edge does. -/
theorem coversMarks_simplexMap_iff {J : Type u} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{u} (SimplicialThickening J) Families.{u}) {a b : J} (hab : a ≤ b)
    (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    CoversMarks (Fam.simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d v) t) ↔
      CoversMarks ((CoherentNerve.underlying σ).map (CoherentNerve.edgePath a b hab)) :=
  coversMarks_congr (index_simplexMap_eq_orderFunctor_map σ hab d v t)

/-- At every edge the morphism of a simplex of `Mkd2Op` hits the marks. -/
theorem coversMarks_underlying_map {Δ : SimplexCategoryᵒᵖ} (τ : (Mkd2Op.{u}).1.obj Δ)
    {a b : ULift.{u} (Fin (Δ.unop.len + 1))} (hab : a ≤ b) :
    CoversMarks ((CoherentNerve.underlying τ.1).map (CoherentNerve.edgePath a b hab)) := by
  have h := τ.2 (SimplexCategory.mkOfLe a.down b.down hab)
  refine (congrArg CoversMarks ?_).mp h
  refine (CoherentNerve.underlying_comp_map (SimplicialThickening.functor
    (SimplexCategory.mkOfLe a.down b.down hab).toOrderHom.uliftMap) τ.1 _).trans ?_
  rw [CoherentNerve.underlying_functor_map_edgePath]
  rfl

/-- Every morphism of a simplex of `Mkd2Op` hits the marks. -/
theorem coversMarks_simplexMap {Δ : SimplexCategoryᵒᵖ} (τ : (Mkd2Op.{u}).1.obj Δ)
    (a b : ULift.{u} (Fin (Δ.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
    (v : (CoherentNerve.Chains a b).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    CoversMarks (Fam.simplexMap ((τ.1.map ⟨a⟩ ⟨b⟩).app d v) t) :=
  (coversMarks_simplexMap_iff τ.1 (SimplicialThickening.Path.le (v.obj 0)) d v t).2
    (coversMarks_underlying_map τ _)

end FactorizationHomology.Bridge

end
