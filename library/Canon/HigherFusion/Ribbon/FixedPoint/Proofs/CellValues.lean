import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.RestrictEquivalence
import Canon.HigherFusion.Ribbon.Proofs.BoxIndex
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.StrictModel

/-!
# Rigid braided categories and their values on cells

A rigid braided monoidal (∞,1)-category is determined by its values on the cells of boxes, which
forget nothing of its numbers of intervals.  So the ∞-groupoid of these categories is that of the
diagrams on cells that are equivalent to their values.

## Main definition

* `Supplements.cellValues`: the values on cells, as a functor.

## Main result

* `Supplements.isWeakEquivalence_nerveMap_cellValues`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheorems.TangleHypothesis

noncomputable section

namespace Supplements

/-- Rigid braided categories are preserved and reflected by levelwise weak equivalences of diagrams
of Kan complexes. -/
theorem isKMonoidal_and_hasAdjoints_iff {X Y : NUpleSimplicialSpace.{0} 3} (f : X ⟶ Y)
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (kY : ∀ K, SSet.KanComplex (Y.obj K))
    (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsKMonoidal 2 0 X ∧ HasAdjoints X ↔ IsKMonoidal 2 0 Y ∧ HasAdjoints Y :=
  and_congr (and_congr (isHybrid_iff_of_levelwise f kX kY hf)
    (forall₂_congr fun _ _ => isJConnected_iff_of_levelwise f hf))
    (hasAdjoints_iff_of_levelwise f kX kY hf)

/-- The levels of a rigid braided category are Kan complexes. -/
theorem RigidBraided.kanComplex (C : RigidBraided) (K) : SSet.KanComplex (C.diagram.obj K) :=
  C.property.1.1.2.1 K.unop

/-- A rigid braided category is the coherent right Kan extension of its values on cells. -/
theorem RigidBraided.isWeakEquivalence_toRan (C : RigidBraided) (K) : IsWeakEquivalence
    (((toCobar ≫ cobarRestrict BoxCell.toIndex.op).app C.diagram).app K) :=
  (cobar.isWeakEquivalence_unit_app C.diagram K).comp
    (isWeakEquivalence_reindex_toIndex C.kanComplex _)

/-- The coherent right Kan extension of the values of a rigid braided category on cells is a rigid
braided category. -/
theorem CellValues.isKMonoidal_and_hasAdjoints (M : CellValues) :
    IsKMonoidal 2 0 (coherentRan BoxCell.toIndex.op M.diagram) ∧
      HasAdjoints (coherentRan BoxCell.toIndex.op M.diagram) := by
  obtain ⟨kM, C, N, a, b, hN, ha, hb⟩ := M.property
  have k {H : BoxCellᵒᵖ ⥤ SSet.{0}} (hH : ∀ J, SSet.KanComplex (H.obj J)) (K) :
      SSet.KanComplex ((coherentRan BoxCell.toIndex.op H).obj K) :=
    coherentNat.kanComplex_of_kanComplex hH
  have kC (J) : SSet.KanComplex ((BoxCell.toIndex.op ⋙ C.diagram).obj J) := C.kanComplex _
  refine (isKMonoidal_and_hasAdjoints_iff ((ranFunctor BoxCell.toIndex.op).map a) (k kM) (k hN)
    (isWeakEquivalence_ranFunctor_map a ha kM hN)).2 ?_
  refine (isKMonoidal_and_hasAdjoints_iff ((ranFunctor BoxCell.toIndex.op).map b) (k kC) (k hN)
    (isWeakEquivalence_ranFunctor_map b hb kC hN)).1 ?_
  exact (isKMonoidal_and_hasAdjoints_iff _ C.kanComplex (k kC) C.isWeakEquivalence_toRan).1
    C.property

/-- The values of rigid braided categories on cells. -/
def cellValues : RigidBraided ⥤ CellValues :=
  EquivalenceCategory.restrict BoxCell.toIndex.op fun Y hY =>
    ⟨fun _ => hY.1.1.2.1 _, ⟨Y, hY⟩, .refl fun _ => hY.1.1.2.1 _⟩

/-- **Rigid braided categories are determined by their values on cells**: taking these values is a
weak equivalence of ∞-groupoids. -/
theorem isWeakEquivalence_nerveMap_cellValues : IsWeakEquivalence (nerveMap cellValues) :=
  EquivalenceCategory.isWeakEquivalence_nerveMap_restrict _
    (fun Y hY => RigidBraided.kanComplex ⟨Y, hY⟩) (fun _ hM => hM.1)
    (fun Y hY _ => isWeakEquivalence_reindex_toIndex (RigidBraided.kanComplex ⟨Y, hY⟩) _)
    (fun _ ⟨_, C, e⟩ => ⟨C.diagram, C.property, e⟩)
    (fun M ⟨kM, C, e⟩ => ⟨fun _ => coherentNat.kanComplex_of_kanComplex kM, C,
      (AreEquivalent.of_isWeakEquivalence (fun _ => coherentNat.kanComplex_of_kanComplex kM)
        (cobar.unit M) (cobar.isWeakEquivalence_unit_app M)).symm.trans e⟩)
    fun M hM => CellValues.isKMonoidal_and_hasAdjoints ⟨M, hM⟩

end Supplements

end
