/-
The marked discs over a marked surface as a part of the operadic nerve of covering embeddings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.OverIso
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SliceEdges
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedUnderlying

/-!
# Marked discs over a marked surface

The part of `Disk2MkdOp` over a marked surface is the part over it of the unions of marked discs
in the operadic nerve of the embeddings that hit every mark.

* `FactorizationHomology.Bridge.coveredDiscs`: these vertices.
* `isLeftKanExtendedAt_marked_iff`: left Kan extensions from marked discs at a marked surface, as
  colimit cocones on that part.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

/-- The vertices of the families of unions of marked discs. -/
abbrev coveredDiscs :
    Set ((OperadicNerve CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) _⦋0⦌) :=
  {S | ∀ i, ((family S).2 i).marked.IsDiskUnion}

theorem pt_mem_coveredDiscs_iff (N : CoveredSurface.{w + 1}) :
    pt CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp N ∈ coveredDiscs ↔
      N.marked.IsDiskUnion := by
  have e : family (pt CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp N) =
      Fam.singleObj CoveredSurface.forget CoveredSurface.continuous_comp N :=
    family_vertex _
  change (∀ i, ((family (pt _ _ N)).2 i).marked.IsDiskUnion) ↔ _
  rw [e]
  exact ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- The unions of marked discs go to those of `Mkd2Op`. -/
theorem coveredToMarked_mem_discs_iff (Δ : SimplexCategoryᵒᵖ)
    (y : (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}).obj Δ) :
    (coveredToMarked.app Δ y).1 ∈ Disk2MkdOp.{w + 1}.obj Δ ↔
      y.1 ∈ (fullSubcomplex _ coveredDiscs).obj Δ :=
  Iff.rfl

/-- The vertex of a marked surface. -/
abbrev coveredVertex (X : CoveredSurface.{w + 1}) :
    (underlying (proj CoveredSurface.forget.{w + 1} CoveredSurface.continuous_comp) :
      SSet.{w + 2}) _⦋0⦌ :=
  underPoint injective_coveredForget_map X

/-- A map is a left Kan extension from marked discs at a marked surface exactly when it makes a
colimit cocone on the part of covering embeddings over it. -/
theorem isLeftKanExtendedAt_marked_iff {V : SSet.{w + 2}} (q : V ⟶ NFin.{w + 2})
    (F : (Mkd2Op.{w + 1}).1 ⟶ V) (X : CoveredSurface.{w + 1}) :
    IsLeftKanExtendedAt q (Mkd2Op.{w + 1}).2 Disk2MkdOp.{w + 1} F (Mkd2Op.vertex X.marked) ↔
      ∃ (h : (fullOver coveredDiscs (coveredVertex X) : SSet.{w + 2}) ⊗ Δ[1] ⟶
          (underlying q : SSet.{w + 2})) (y : (underlying q : SSet.{w + 2}) _⦋0⦌),
        h ≫ (underlying q).ι =
            subcomplexOverCocone (proj CoveredSurface.forget.{w + 1}
              CoveredSurface.continuous_comp) (fullSubcomplex _ coveredDiscs) (coveredVertex X) ≫
              coveredToMarked ≫ (underlying (Mkd2Op.{w + 1}).2).ι ≫ F ∧
          y.1 = F.app _ (Mkd2Op.vertex X.marked).1 ∧ IsColimitCocone h y := by
  rw [← coveredToMarked_vertex X]
  exact isLeftKanExtendedAt_iff_of_iso coveredToMarked coveredToMarked_mem_discs_iff
    (coveredVertex X) q F

end FactorizationHomology.Bridge

end
