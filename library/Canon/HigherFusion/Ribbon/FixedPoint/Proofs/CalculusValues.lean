import Canon.HigherFusion.Ribbon.FixedPoint.Proofs.Vertices
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.RestrictEquivalence
import Canon.HigherFusion.Ribbon.Proofs.Completion.CoherentExtensionFibrant

/-!
# Graphical calculi and their values on cells

A graphical calculus is the extension of its values on cells, and these are the values of a rigid
braided monoidal (∞,1)-category.  So the ∞-groupoid of calculi is that of the diagrams on cells that
are equivalent to the values of such a category.

## Main definition

* `Supplements.calculusValues`: the values of calculi on cells, as a functor.

## Main result

* `Supplements.isWeakEquivalence_nerveMap_calculusValues`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheorems.TangleHypothesis

noncomputable section

namespace Supplements

/-- The boxes, with the operators of cells, among the solidly framed boxes over a point. -/
abbrev cells : BoxCellᵒᵖ ⥤ (solidFramings ⦋0⦌).Elements :=
  BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1

variable {F : (solidFramings ⦋0⦌).Elements ⥤ SSet.{0}}

/-- The values of a calculus are Kan complexes. -/
theorem IsCalculusFamily.kanComplex (hF : IsCalculusFamily F) (x) : SSet.KanComplex (F.obj x) :=
  kanComplex_of_isInjectivelyFibrant hF.1 x

/-- Coherent transformations to a calculus restrict to cells without loss. -/
theorem IsCalculusFamily.isWeakEquivalence_reindex (hF : IsCalculusFamily F) (P) :
    IsWeakEquivalence (coherentNat.reindex cells P F) := by
  obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 0 1
  have kY (k) : SSet.KanComplex (Y.obj k) := hY.1.2.1 k.unop
  obtain ⟨⟨_, _, c, hc, -⟩, rfl⟩ := exists_calculus kY Γ (fun _ => hF.kanComplex _) e.hom
    fun J => isWeakEquivalence_of_isIso (e.hom.app J)
  have := isEquivalence_atVertex 1
  let E := (solidFramings.atVertex (p := ⦋0⦌) 0 1).asEquivalence
  exact (CobordismProgram.isWeakEquivalence_reindex_coreflective E.toAdjunction P F
    (coherentNat.isWeakEquivalence_precomp _ (fun x => isWeakEquivalence_of_isIso
      (P.map (E.counit.app x))) hF.kanComplex) hF.kanComplex).comp
    (isWeakEquivalence_reindex_of_cells kY (fun _ => hF.kanComplex _) c hc
      (fun J => hasCalculusAt_of_isKMonoidal hY ha J.unop) _)

/-- The values of a calculus on cells are those of a rigid braided category. -/
theorem IsCalculusFamily.exists_areEquivalent (hF : IsCalculusFamily F) :
    ∃ C : RigidBraided, AreEquivalent (cells ⋙ F) (BoxCell.toIndex.op ⋙ C.diagram) := by
  obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 0 1
  exact ⟨⟨Y, hY, ha⟩, ((AreEquivalent.of_iso Γ.kanComplex e.symm).restrict _).trans
    (areEquivalent_values (fun k => hY.1.2.1 k.unop) Γ)⟩

/-- The values of a rigid braided category on cells are those of a calculus. -/
theorem CellValues.exists_areEquivalent (M : CellValues) :
    ∃ F, IsCalculusFamily F ∧ AreEquivalent M.diagram (cells ⋙ F) := by
  obtain ⟨C, hC⟩ := M.property.2
  have kC (k) : SSet.KanComplex (C.diagram.obj k) := C.property.1.1.2.1 k.unop
  obtain ⟨x, Γ, ⟨e⟩⟩ := exists_vertex_of_isKMonoidal C.property.1 C.property.2
  exact ⟨x.1, x.2, hC.trans (((AreEquivalent.of_iso Γ.kanComplex e.symm).restrict _).trans
    (areEquivalent_values kC Γ)).symm⟩

/-- The extension of the values of a rigid braided category on cells is a calculus. -/
theorem CellValues.isCalculusFamily (M : CellValues) :
    IsCalculusFamily (coherentRan cells M.diagram) := by
  have hI {N : BoxCellᵒᵖ ⥤ SSet.{0}} (hN : ∀ J, SSet.KanComplex (N.obj J)) :
      Published3.IsInjectivelyFibrant (coherentRan cells N) := fun _ _ i _ hi =>
    StatementNotions.RibbonCompletion.isInjectivelyFibrant_coherentRan cells hN i ‹_› fun x =>
      (Bridge.isWeakEquivalence_iff _).2 (hi x)
  obtain ⟨F, hF, N, b, a, hN, hb, ha⟩ := M.exists_areEquivalent
  have hN' := hF.of_isWeakEquivalence (hI hN)
    ((toCobar ≫ cobarRestrict cells).app F ≫ (ranFunctor cells).map a) fun x =>
      ((cobar.isWeakEquivalence_unit_app F x).comp (hF.isWeakEquivalence_reindex _)).comp
        (isWeakEquivalence_ranFunctor_map a ha (fun _ => hF.kanComplex _) hN x)
  exact hN'.of_isWeakEquivalence' (hI M.property.1) ((ranFunctor cells).map b)
    (isWeakEquivalence_ranFunctor_map b hb M.property.1 hN)

/-- The values of calculi on cells. -/
def calculusValues : CalculusFamilies ⦋0⦌ ⥤ CellValues :=
  EquivalenceCategory.restrict cells fun _ hF => ⟨fun _ => hF.kanComplex _, hF.exists_areEquivalent⟩

/-- **Graphical calculi are determined by their values on cells**: taking these values is a weak
equivalence of ∞-groupoids. -/
theorem isWeakEquivalence_nerveMap_calculusValues : IsWeakEquivalence (nerveMap calculusValues) :=
  EquivalenceCategory.isWeakEquivalence_nerveMap_restrict _ (fun _ hF => hF.kanComplex)
    (fun _ hM => hM.1) (fun _ hF _ => hF.isWeakEquivalence_reindex _)
    (fun M hM => CellValues.exists_areEquivalent ⟨M, hM⟩)
    (fun M ⟨kM, C, e⟩ => ⟨fun _ => coherentNat.kanComplex_of_kanComplex kM, C,
      (AreEquivalent.of_isWeakEquivalence (fun _ => coherentNat.kanComplex_of_kanComplex kM)
        (cobar.unit M) (cobar.isWeakEquivalence_unit_app M)).symm.trans e⟩)
    fun M hM => CellValues.isCalculusFamily ⟨M, hM⟩

end Supplements
