import Canon.HigherFusion.Ribbon.Proofs.BoxLifts
import Canon.HigherFusion.Ribbon.Proofs.Completion.BoxShapes
import Canon.HigherFusion.Ribbon.Proofs.Completion.Localisation
import Canon.HigherFusion.Ribbon.Proofs.Completion.StrictMaps

/-!
# Localising diagrams on pictures at the shapes of ribbon categories

A diagram on pictures has a universal map to one of Kan complexes whose restriction to boxes is
local.  A local diagram on boxes is the restriction of a diagram indexed by numbers of intervals,
so it has invariant lifts.

## Main results

* `StatementNotions.RibbonCompletion.exists_boxLocalisation`
* `StatementNotions.RibbonCompletion.exists_indexed_of_isBoxLocal`
-/

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherFusion
open Canon (mapSpace)

noncomputable section

namespace StatementNotions.RibbonCompletion

/-- **Localisation at the shapes.** -/
theorem exists_boxLocalisation (X : PictureCellᵒᵖ ⥤ SSet.{0}) :
    ∃ (Z : PictureCellᵒᵖ ⥤ SSet.{0}) (η : X ⟶ Z), (∀ K, SSet.KanComplex (Z.obj K)) ∧
      IsBoxLocal (BoxCell.toPicture.op ⋙ Z) ∧
      ∀ H : BoxCellᵒᵖ ⥤ SSet.{0}, (∀ J, SSet.KanComplex (H.obj J)) →
        HasInvariantLifts boxParam H → IsBoxLocal H →
          IsWeakEquivalence
            (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η) H) := by
  obtain ⟨f, hm, hf⟩ := exists_boxShapes
  obtain ⟨Z, η, hK, hs, hu⟩ :=
    exists_localisation (fun t => Arrow.mk (extendMap (f t).hom)) X
  refine ⟨Z, η, hK, (hf _ fun J => hK _).1 fun t => ?_, fun H hH hL hl => ?_⟩
  · obtain ⟨e⟩ := nonempty_arrowIso_extendMap (f t).hom Z
    exact (Bridge.isWeakEquivalence_iff _).1
      ((isWeakEquivalence_iff_of_arrowIso e).1 (.of_rlp (hs t)))
  · let W := coherentRan BoxCell.toPicture.op H
    have hW : ∀ K, SSet.KanComplex (W.obj K) := fun K => Bridge.kanComplex_coherentNat _ hH
    have hr := hu W hW fun t => by
      obtain ⟨e⟩ := nonempty_arrowIso_extendMap (f t).hom W
      have := hm t
      have hW' : ∀ J, SSet.KanComplex ((BoxCell.toPicture.op ⋙ W).obj J) := fun J => hW _
      have := Bridge.fibration_precomp (G := BoxCell.toPicture.op ⋙ W) (f t).hom hW'
      have := Bridge.kanComplex_coherentNat (G := BoxCell.toPicture.op ⋙ W) (f t).left hW'
      refine (MorphismProperty.rlp _).arrow_mk_iso_iff e |>.2
        (Canon.IsWeakEquivalence.rlp_of_fibration ((isWeakEquivalence_iff_of_arrowIso e).1 ?_))
      exact (isWeakEquivalence_precomp_coherentRan_iff _ _).2
        (isWeakEquivalence_precomp_extendMap hH hL hl.framed _ ((hf H hH).2 hl t))
    exact (isWeakEquivalence_precomp_coherentRan_iff _ _).1 (.of_rlp hr)

variable {H : BoxCellᵒᵖ ⥤ SSet.{0}}

/-- **A local diagram is the restriction of one indexed by numbers of intervals.** -/
theorem exists_indexed_of_isBoxLocal (hH : ∀ J, SSet.KanComplex (H.obj J)) (hl : IsBoxLocal H) :
    ∃ (Y : NUpleSimplicialSpace.{0} 3) (v : (coherentNat (BoxCell.toIndex.op ⋙ Y) H) _⦋0⦌),
      (∀ k, SSet.KanComplex (Y.obj k)) ∧ ∀ J, IsWeakEquivalence (coherentNat.component v J) :=
  ⟨coherentRan BoxCell.toIndex.op H, RightExtension.comparison BoxCell.toIndex.op H,
    fun _ => Bridge.kanComplex_coherentNat _ hH,
    fun J => RightExtension.isWeakEquivalence_component _ J (hl.index J)⟩

/-- A local diagram has invariant lifts along the parameters. -/
theorem hasInvariantLifts_of_isBoxLocal (hH : ∀ J, SSet.KanComplex (H.obj J))
    (hl : IsBoxLocal H) : HasInvariantLifts boxParam H := by
  obtain ⟨Y, v, -, hv⟩ := exists_indexed_of_isBoxLocal hH hl
  intro d m α
  obtain ⟨e, i, ρ, hi, hw⟩ := hasInvariantLifts_boxParam Y d m α
  exact ⟨e, i, ρ, hi, (Bridge.isWeakEquivalence_iff _).2
    (isWeakEquivalence_map_target_of_component v hv i.op
      ((Bridge.isWeakEquivalence_iff _).1 hw))⟩

/-- A map that local diagrams with invariant lifts invert is inverted by the values of 2-monoidal
complete Segal spaces with adjoints. -/
theorem isWeakEquivalence_precomp_of_isKMonoidal {X Z : PictureCellᵒᵖ ⥤ SSet.{0}} {η : X ⟶ Z}
    (h : ∀ H : BoxCellᵒᵖ ⥤ SSet.{0}, (∀ J, SSet.KanComplex (H.obj J)) →
      HasInvariantLifts boxParam H → IsBoxLocal H →
        IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η) H))
    {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y) :
    IsWeakEquivalence (coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
      (BoxCell.toIndex.op ⋙ Y)) :=
  h _ (fun _ => hY.1.1.kanComplex_level _) (hasInvariantLifts_boxParam Y)
    (isBoxLocal_of_isKMonoidal hY ha)

end StatementNotions.RibbonCompletion

end
