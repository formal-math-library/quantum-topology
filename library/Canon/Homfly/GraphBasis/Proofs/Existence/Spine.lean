/-
Every decorated surface has a spine handlebody.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.SpineModel
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Lemmas.DGGPR.EmptyCobordism

/-!
# Existence of spine handlebodies

Every decorated surface bounds a handlebody with a trivalent spine through its marked points:
each component is a model surface, in whose handlebody the spine is drawn, and the components are
put side by side.

## Main results

* `SkeinStructure.GraphBasis.exists_spineHandlebody`.
-/

open scoped Manifold ContDiff
open BordismB RibbonGraphB CategoryTheory MonoidalCategory Set DGGPR

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The surface without points has the spine handlebody without points. -/
theorem exists_spine_empty :
    ∃ M : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty,
      M.graph.IsSpine := by
  let M : DecoratedCobordism (DecoratedSurface.empty (C := C)) DecoratedSurface.empty :=
    DecoratedCobordism.ofIsEmpty _ _ 0
  refine ⟨M, IsSpine.intro (fun c => c.elim0) (fun c => c.elim0)
    ⟨⟨Equiv.equivOfIsEmpty _ _, ?_, ?_⟩, fun x => isEmptyElim x.1⟩⟩ <;>
    exact continuous_of_discreteTopology

variable [Limits.HasZeroMorphisms C]

/-- The model surface with a row of marks has the spine handlebody of the drawing. -/
theorem exists_spine_spineSurface (G n : ℕ) (row : Fin n → C × Bool) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty (spineSurface G n row),
      M.graph.IsSpine := by
  refine ⟨spineFilling G n row, IsSpine.intro (fun _ => rfl) (fun c => ?_)
    (exists_homeomorph_support_compl G n row)⟩
  show ((vertexEnds G n c).map _).length ≤ 3
  exact (List.length_map _).trans_le (length_vertexEnds_le G n c)

/-- **Every decorated surface has a spine handlebody.** -/
theorem exists_spineHandlebody (S : DecoratedSurface C) :
    ∃ M : DecoratedCobordism DecoratedSurface.empty S, M.graph.IsSpine := by
  refine exists_spine_of_components exists_spine_empty (fun T hT => ?_) S
  refine exists_spine_of_connected (F := Model.surface) (fun _ => inferInstance)
    (fun F => Model.exists_diffeomorph F) (fun G n row => ?_) T
  exact ⟨spineMark G n row, injective_pt_spineMark G n row, fun _ => rfl,
    spineSurface G n row, rfl, rfl, exists_spine_spineSurface G n row⟩

end SkeinStructure.GraphBasis

end
