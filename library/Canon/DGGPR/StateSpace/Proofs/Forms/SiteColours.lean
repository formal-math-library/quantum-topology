import Canon.DGGPR.StateSpace.Proofs.Model.RowSites
import Canon.DefectTQFT.Proofs.RT.Recolour.MapColours

/-!
# The sites of the standard surfaces in other colours

A functor carries the marked points and the cap of a site of a standard surface to those of the same
site in the carried colour.

## Main results

* `FieldTheoryResults.DGGPR.marks_site_obj`, `FieldTheoryResults.DGGPR.figure_cap_obj`
-/

open CategoryTheory MonoidalCategory Set DGGPR
open DefectTQFT.RT

noncomputable section

universe v u v' u'

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] {V : Type u'} [Category.{v'} V] (g : ℕ) (b : Bool) (A : C)
  (Φ : C ⥤ V)

/-- The marked points under a site in another colour. -/
theorem marks_site_obj : ((rowSitePair g).site b (Φ.obj A)).surface.marks =
    Recolour.mark Φ '' ((rowSitePair g).site b A).surface.marks := by
  have key : ∀ j : Fin 2, rowMark g (Shrink.half !b) (fingerRow (Φ.obj A)) j =
      Recolour.mark Φ (rowMark g (Shrink.half !b) (fingerRow A) j) := fun j => by
    fin_cases j <;> rfl
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨j, rfl⟩ := (marks_surface_rowSite g (!b) (Φ.obj A)).le hp
    exact ⟨_, (marks_surface_rowSite g (!b) A).ge ⟨j, rfl⟩, (key j).symm⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, rfl⟩ := (marks_surface_rowSite g (!b) A).le hp
    exact (marks_surface_rowSite g (!b) (Φ.obj A)).ge ⟨j, key j⟩

variable [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory V] [RightRigidCategory V]

/-- The cap of a site in another colour. -/
theorem figure_cap_obj : ((rowSitePair g).site b (Φ.obj A)).cap.graph.figure =
    LatticeConjectures.Skein.mapFigure Φ ((rowSitePair g).site b A).cap.graph.figure := by
  refine Prod.ext (Subset.antisymm (fun z hz => ?_) ?_) ?_
  · rcases ((rowSitePair g).site b (Φ.obj A)).figure_capGraph.le hz with
      h | ⟨b, hb, x, hx, y, hy, w, rfl⟩
    · obtain ⟨p, hp, -⟩ := mem_ribbonsOver_iff.1 h
      exact hp.elim
    · exact ⟨_, ((rowSitePair g).site _ A).figure_capGraph.ge (.inr ⟨b, hb, x, hx, y, hy, w, rfl⟩),
        rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases ((rowSitePair g).site b A).figure_capGraph.le hz with
      h | ⟨b, hb, x, hx, y, hy, w, rfl⟩
    · obtain ⟨p, hp, -⟩ := mem_ribbonsOver_iff.1 h
      exact hp.elim
    · exact ((rowSitePair g).site _ (Φ.obj A)).figure_capGraph.ge
        (.inr ⟨b, hb, x, hx, y, hy, w, rfl⟩)
  · exact ((rowSitePair g).site b (Φ.obj A)).figure_capGraph_snd.trans
      ((congrArg _ ((rowSitePair g).site b A).figure_capGraph_snd).trans (image_empty _)).symm

end FieldTheoryResults.DGGPR

end
