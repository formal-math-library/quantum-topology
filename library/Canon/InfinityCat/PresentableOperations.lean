import Canon.InfinityCat.AlgebraUnit
import Canon.InfinityCat.PresentableTensor

/-!
# Objects and unit maps in the operad of presentable infinity-categories

## Main definitions

* `InfinityCat.PrLTensor.underlyingObject hC`: a presentable infinity-category as an object over
  the one-pointed set.
* `InfinityCat.PrLTensor.objectOperation hT x`: an object of a presentable infinity-category as
  an operation without inputs.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.PrLTensor

/-- The edge of an object lies over the map from `{*}` to `{*, 1}`. -/
theorem proj_objectEdge {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) :
    proj.{w, u}.app (op ⦋1⦌) (objectEdge hT x) = (NFin.fold.{u + 1} 0).edge := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change CatFamily.indexFunctor.map ((CoherentNerve.underlying (EnrichedFunctor.comp SSet
    (CoherentNerve.ofOrderFunctor _) PresentableFamily.subcategory.{w, u}.inclusion)).map
      (CoherentNerve.edgePath _ _
        ((CoherentNerve.up.{u} 1).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).le)) = _
  rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_ofOrderFunctor_map_edgePath]
  rfl

/-- A presentable infinity-category as an object of `Pr^L`, the fibre of its operad over the
pointed set with one point besides the base point.

See more: lurie-ha p.708
Convention: small means w-small; C is a quasicategory of any universe u, the operad living one universe higher. -/
noncomputable def underlyingObject {C : SSet.{u}} [C.Quasicategory] (hC : IsPresentable.{w} C) :
    (underlying proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨object (fun _ : Fin 1 => member hC), by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    exact ComposableArrows.ext₀ rfl⟩

/-- An object `x` of a presentable infinity-category `T` as a vertex of the operations without
inputs of the operad of presentable infinity-categories: the map to `T` from the unit that the
colimit-preserving functor from spaces with value `x` at the point gives.

See more: lurie-ha p.720 ; lurie-ha p.708
Convention: the functor from spaces is replaced by its value x, an operation without inputs of the operad, so spaces are not named; small means w-small, T of any universe u. -/
noncomputable def objectOperation {T : SSet.{u}} [T.Quasicategory] (hT : IsPresentable.{w} T)
    (x : T _⦋0⦌) : (nullaryOperations proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨homVertexEquiv Δ[1] PrLTensor.{w, u} (SSet.yonedaEquiv.symm (objectEdge hT x)), by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
    rw [op_id, CategoryTheory.Functor.map_id_apply]
    have h : SSet.yonedaEquiv.symm (objectEdge hT x) ≫ proj.{w, u} = unitArrow := by
      rw [unitArrow, ← proj_objectEdge hT x]
      exact (SSet.yonedaEquiv_symm_comp _ _)
    exact (congrArg (homVertexEquiv _ _) h.symm)⟩

end InfinityCat.PrLTensor
