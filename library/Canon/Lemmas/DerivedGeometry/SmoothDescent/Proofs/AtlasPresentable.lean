import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.QCohDescentPresentable
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveSections
import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleDiagram
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange

/-!
# Sheaves on a prestack with a smooth atlas are presentable

By flat descent the quasi-coherent sheaves on a prestack with a small smooth atlas descend to the
small diagram of the tuples of the atlas, so they form a presentable infinity-category, over a
field of characteristic zero.

## Main results

* `DerivedGeometry.Prestack.exists_small_descends_of_isSmoothAtlas`: the small diagram.
* `DerivedGeometry.Prestack.exists_isPresentable_qcoh_of_isSmoothAtlas`: presentability.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι]
  (v : ι → Y.points _⦋0⦌) (hv : IsSmoothAtlas Y v)

include hv

/-- **Single modules descend along a small diagram of dg points** of a prestack with a smooth
atlas. -/
theorem exists_small_descends_of_isSmoothAtlas :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C) (_ : ∀ d, Small.{u} (C.obj d))
      (s : C ⟶ (dgPoints Y : SSet.{u + 1})),
      MarkedPair.Descends (moduleOneProj k) (dgPoints.algebra Y) s := by
  obtain ⟨C, hCq, hC, s, -, hs⟩ := exists_tupleDiagram_descends (isEquivalence_toAnimated k)
    (fun _ _ _ hφ _ hX hR => (sections_clauses_of_conerve hX hφ hR).2.2.2.1) Y v hv
  refine ⟨C, hCq, hC, s, ?_⟩
  refine MarkedPair.Descends.of_isPullback (t := lift (𝟙 (DGAlgebra k))
    (SSet.const (NFin.pt.{u + 1} 1))) isPullback_moduleOneProj
    (isCoCartesianFibration_moduleFamilyProj k) ?_
  convert hs using 1
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [MarkedPair.baseAt, SSet.comp_const]

/-- **Sheaves on a prestack with a smooth atlas form a presentable infinity-category.** -/
theorem exists_isPresentable_qcoh_of_isSmoothAtlas :
    ∃ h : Quasicategory (QCoh Y : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (QCoh Y : SSet.{u + 1}) h := by
  obtain ⟨C, _, hC, s, hs⟩ := exists_small_descends_of_isSmoothAtlas Y v hv
  exact exists_isPresentable_qcoh_of_descends hC s hs

end DerivedGeometry.Prestack
