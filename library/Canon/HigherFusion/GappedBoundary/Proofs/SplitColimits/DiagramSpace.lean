import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CellMaps

/-!
# Spaces of diagrams

The homotopy coherent transformations between two diagrams of spaces over the indices are the
maps out of the walking cells into the exponential of the replacement of the target. So the
diagrams of any shape in a complete 2-fold Segal space form a 2-fold Segal space.

## Main definitions

* `HigherFusion.SplitColimits.diagramSpaceIso S X`

## Main results

* `HigherFusion.SplitColimits.isNFoldSegal_coherentHom`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- Coherent transformations out of `S`, as maps out of the walking cells into the exponential of
the replacement. -/
def diagramSpaceIso (S X : NUpleSimplicialSpace.{0} 2) :
    coherentHom (𝟭 _) S X ≅ cellMaps (diagramExp S (Canon.InjectiveReplacement.obj X)) :=
  NatIso.ofComponents (fun k =>
    Bridge.coherentNatIso (S ⊗ (𝟭 _ ⋙ (NUpleSimplicialSpace.cell.{0} 2).obj k.unop)) X ≪≫
      (mapSpace.diagramExpIso S ((NUpleSimplicialSpace.cell.{0} 2).obj k.unop)
        (Canon.InjectiveReplacement.obj X)).symm)
    fun {k k'} f => by
      let α := (NUpleSimplicialSpace.cell.{0} 2).map f.unop
      let Z := Canon.InjectiveReplacement.obj X
      have h : mapSpace.precomp (S ◁ α) Z ≫ (mapSpace.diagramExpIso S _ Z).inv =
          (mapSpace.diagramExpIso S _ Z).inv ≫ mapSpace.precomp α (diagramExp S Z) := by
        rw [Iso.comp_inv_eq, Category.assoc, mapSpace.diagramExpIso_precomp, Iso.inv_hom_id_assoc]
      change coherentNat.precomp (S ◁ Functor.whiskerLeft (𝟭 _) α) X ≫
          (Bridge.coherentNatIso _ X).hom ≫ (mapSpace.diagramExpIso S _ Z).inv =
        ((Bridge.coherentNatIso _ X).hom ≫ (mapSpace.diagramExpIso S _ Z).inv) ≫
          mapSpace.precomp α (diagramExp S Z)
      rw [← Category.assoc, Bridge.precomp_coherentNatIso, Category.assoc, Category.assoc]
      exact congrArg _ h

/-- **Diagrams form a 2-fold Segal space.** So do the coherent transformations out of any shape
into a complete 2-fold Segal space. -/
theorem isNFoldSegal_coherentHom {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    (S : NUpleSimplicialSpace.{0} 2) : IsNFoldSegal (coherentHom (𝟭 _) S X) := by
  obtain ⟨hG, hG'⟩ := canon_isCompleteNFoldSegalSpace_replacement hX
  let R := diagramExp S (Canon.InjectiveReplacement.obj X)
  have hR : IsInjectivelyFibrant R := isInjectivelyFibrant_diagramExp S hG'
  refine (isNFoldSegal_iff_of_levelwise (diagramSpaceIso S X).hom
    (fun _ => Bridge.kanComplex_coherentNat _ fun K => hX.2.1 K.unop)
    (fun K => kanComplex_cellMaps hR K)
    (fun K => isWeakEquivalence_of_isIso ((diagramSpaceIso S X).hom.app K))).2 ?_
  exact isNFoldSegal_cellMaps hR fun i k =>
    hG.isCompleteSegalSpace_direction_diagramExp hG' S i k

end HigherFusion.SplitColimits
