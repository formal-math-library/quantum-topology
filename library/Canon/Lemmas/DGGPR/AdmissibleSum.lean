/-
Sums over the colourings of a spine and over the admissible ones.
-/
import Canon.DGGPR.SpineHandlebody
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Colourings that are not admissible contribute nothing

A colouring of the edges of a graph that has no morphism but zero at some vertex adds nothing to the
sum of the spaces of morphisms at the vertices.

## Main results

* `DGGPR.DecoratedCobordism.exists_directSum_equiv`: both sums agree.
-/

open CategoryTheory MonoidalCategory
open scoped DirectSum TensorProduct

universe w v u

namespace DGGPR.DecoratedCobordism

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- The space of morphisms at the vertex `v` of the graph of `M` for the colours `V (c r)` of its
edges. -/
abbrev vertexHom (M : DecoratedCobordism S S') {ι : Type*} (V : ι → C)
    (c : Fin M.graph.diagram.graph.ribbons → ι) (v : Fin M.graph.diagram.graph.coupons) : Type v :=
  M.graph.diagram.graph.baseColour (fun r => V (c r)) v false ⟶
    M.graph.diagram.graph.baseColour (fun r => V (c r)) v true

/-- **Only admissible colourings contribute**: the sum, over the colourings of the graph of `M` that
extend the colours of the marked points, of the spaces of morphisms at its vertices is the sum over
the admissible ones alone. -/
theorem exists_directSum_equiv (k : Type w) [Field k] [Preadditive C] [Linear k C]
    (M : DecoratedCobordism S S') {ι : Type*} [DecidableEq ι] (V : ι → C) :
    ∃ e : (⨁ c : M.admissibleColourings V, ⨂[k] v, M.vertexHom V c.1 v) ≃ₗ[k]
        ⨁ c : M.edgeColourings V, ⨂[k] v, M.vertexHom V c.1 v,
      ∀ (c : M.admissibleColourings V) (t : ⨂[k] v, M.vertexHom V c.1 v),
        e (DirectSum.lof k (M.admissibleColourings V)
            (fun c => ⨂[k] v, M.vertexHom V c.1 v) c t) =
          DirectSum.lof k (M.edgeColourings V) (fun c => ⨂[k] v, M.vertexHom V c.1 v)
            ⟨c.1, c.2.1⟩ t := by
  classical
  let Hom := M.vertexHom V
  let A := fun c : M.admissibleColourings V => ⨂[k] v, Hom c.1 v
  let E := fun c : M.edgeColourings V => ⨂[k] v, Hom c.1 v
  let f := DirectSum.toModule k _ (⨁ c, E c) fun c : M.admissibleColourings V =>
    DirectSum.lof k _ E ⟨c.1, c.2.1⟩
  let g₀ (c : M.edgeColourings V) : E c →ₗ[k] ⨁ c, A c :=
    if h : c.1 ∈ M.admissibleColourings V then DirectSum.lof k _ A ⟨c.1, h⟩ else 0
  let g := DirectSum.toModule k _ (⨁ c, A c) g₀
  have hf c t : f (DirectSum.lof k _ A c t) = DirectSum.lof k _ E ⟨c.1, c.2.1⟩ t :=
    DirectSum.toModule_lof k c t
  have hg c t : g (DirectSum.lof k _ E c t) = g₀ c t := DirectSum.toModule_lof k c t
  refine ⟨.ofLinearMap f g ?_ ?_, hf⟩
  · refine DirectSum.linearMap_ext k fun c => LinearMap.ext fun t => ?_
    change f (g (DirectSum.lof k _ E c t)) = DirectSum.lof k _ E c t
    by_cases h : c.1 ∈ M.admissibleColourings V
    · rw [hg, show g₀ c = _ from dif_pos h]
      exact hf ⟨c.1, h⟩ t
    · obtain ⟨v, hv⟩ : ∃ v, Subsingleton (Hom c.1 v) := by
        by_contra! h'
        exact h ⟨c.2, h'⟩
      have ht : t = 0 := by
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r m => rw [(PiTensorProduct.tprod k).map_coord_zero v (Subsingleton.elim _ _),
            smul_zero]
        | add x y hx hy => rw [hx, hy, add_zero]
      rw [ht, map_zero, map_zero, map_zero]
  · refine DirectSum.linearMap_ext k fun c => LinearMap.ext fun t => ?_
    change g (f (DirectSum.lof k _ A c t)) = DirectSum.lof k _ A c t
    rw [hf, hg, show g₀ ⟨c.1, c.2.1⟩ = _ from dif_pos c.2]

end DGGPR.DecoratedCobordism
