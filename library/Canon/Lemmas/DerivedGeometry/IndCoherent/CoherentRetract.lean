import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Retracts of coherent and of connective sheaves

The quasi-coherent sheaves on a prestack form a quasicategory.  In its homotopy category the
coherent sheaves and the connective sheaves are closed under retracts, in particular under
isomorphism: both conditions are read on the homology of the modules at the points.

## Main results

* `DerivedGeometry.Prestack.quasicategory_qcoh`;
* `DerivedGeometry.Prestack.mem_coherentObjects_of_retract`;
* `DerivedGeometry.Prestack.mem_connectiveSheaves_of_retract`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The quasi-coherent sheaves on a prestack form a quasicategory. -/
theorem quasicategory_qcoh (Y : Prestack k) : SSet.Quasicategory (QCoh Y : SSet.{u + 1}) := by
  have : SSet.InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : SSet.Quasicategory NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u + 1}))
  have : SSet.Quasicategory (QCohTensor Y : SSet.{u + 1}) :=
    quasicategory_coCartesianSections_of_innerFibration _ _
  have : SSet.InnerFibration (qcohProj Y) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) (qcohProj Y)
  exact quasicategory_fibre (qcohProj Y) _

variable {F F' : (QCoh Y : SSet.{u + 1}) _⦋0⦌}

/-- A property of homology at a point passes from a sheaf to its retracts. -/
theorem forall_valueTuple_of_retract (r : Retract (SSet.hoObj F) (SSet.hoObj F'))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (P : ∀ {A : DGAlgCat.{u} k}, DGModule A → Prop)
    (hP : ∀ {A : DGAlgCat.{u} k} {M N : DGModule A} (g : M ⟶ N) (h : N ⟶ M),
      (∀ n, ∀ z ∈ M.cycles n, h.toLinearMap (g.toLinearMap z) - z ∈ M.boundaries n) →
        P N → P M)
    (hy : ∀ a, P ((valueTuple Y F' y).obj a).toDGModule) :
    ∀ a, P ((valueTuple Y F y).obj a).toDGModule :=
  forall_tupleOf_of_retract (x := (underlyingEvaluation Y y).app _ F)
    (y := (underlyingEvaluation Y y).app _ F')
    (r.map (SSet.hoFunctor.map (underlyingEvaluation Y y)).toFunctor) P hP hy

/-- The connective sheaves are closed under retracts. -/
theorem mem_connectiveSheaves_of_retract (r : Retract (SSet.hoObj F) (SSet.hoObj F'))
    (h : F' ∈ connectiveSheaves Y) : F ∈ connectiveSheaves Y := fun y a n hn =>
  forall_valueTuple_of_retract r y (fun M => M.HomologyVanishes n)
    (fun g g' hg hN => hN.of_maps g g' hg) (fun a => h y a n hn) a

/-- The coherent sheaves are closed under retracts. -/
theorem mem_coherentObjects_of_retract (r : Retract (SSet.hoObj F) (SSet.hoObj F'))
    (h : F' ∈ coherentObjects Y) : F ∈ coherentObjects Y := by
  obtain ⟨⟨b, c, hb⟩, hc⟩ := h
  refine ⟨⟨b, c, fun y hy a n hn => ?_⟩, fun y hy a n => ?_⟩
  · exact forall_valueTuple_of_retract r y (fun M => M.HomologyVanishes n)
      (fun g g' hg hN => hN.of_maps g g' hg) (fun a => hb y hy a n hn) a
  · exact forall_valueTuple_of_retract r y (fun M => M.HasFiniteHomology n)
      (fun g g' hg hN => hN.of_maps g g' hg) (fun a => hc y hy a n) a

/-- The connective sheaves are closed under isomorphism. -/
theorem mem_connectiveSheaves_of_iso (e : SSet.hoObj F ≅ SSet.hoObj F')
    (h : F' ∈ connectiveSheaves Y) : F ∈ connectiveSheaves Y :=
  mem_connectiveSheaves_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ h

end DerivedGeometry.Prestack
