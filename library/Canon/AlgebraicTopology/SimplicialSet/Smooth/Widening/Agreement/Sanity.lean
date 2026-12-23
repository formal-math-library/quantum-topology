import Canon.AlgebraicTopology.SimplicialSet.Smooth.Widening.BridgeCechRestricted
import Canon.Lemmas.ComplementaryLemmas.CechNerve.GoodCover

/-!
# Tests for the printed form of the Čech nerve

* In the category of cartesian spaces a tuple meets exactly if its members have a common point, and
  for a good open cover exactly these tuples have fibre products. So every good open cover has a Čech
  nerve in the printed form, and it is isomorphic to `Presheaf.cechNerve`.
* The line, covered by itself and by two disjoint intervals, has a pair of members without a fibre
  product.
-/

namespace ComplementaryLemmas.PrintedCechNerveSanity

open CategoryTheory Limits Opposite Simplicial CartesianSpace Presheaf

/-- In the category of cartesian spaces a tuple meets exactly if the images of its members have a
common point. -/
theorem exists_nonempty_cechSummand_iff {I : Type} {U : I → CartesianSpace} {V : CartesianSpace}
    (f : ∀ i, U i ⟶ V) {m : ℕ} (α : Fin (m + 1) → I) :
    (∃ X : CartesianSpace, Nonempty ((cechSummand f α).obj (op X))) ↔
      (⋂ k, Set.range (f (α k))).Nonempty := by
  rw [← exists_cechCone_iff_nonempty_iInter]
  refine exists_congr fun X => ?_
  rw [← not_isEmpty_iff, cechSummand_isEmpty_iff]
  push Not
  exact ⟨fun ⟨b, g, h⟩ => ⟨g, fun k l => (h k).trans (h l).symm⟩,
    fun ⟨g, h⟩ => ⟨g 0 ≫ f (α 0), g, fun k => h k 0⟩⟩

/-- For a good open cover of a cartesian space the tuples that meet have fibre products. -/
theorem hasWidePullback_meetingTuple {A : CartesianSpace} {S : Presieve A}
    (hS : S ∈ goodOpenCover.coverings A) (a : SimplexCategory)
    (α : MeetingTuple (fun i : S.uncurry => i.1.2) a) :
    HasWidePullback A (fun k => (α.1 k).1.1) fun k => (α.1 k).1.2 :=
  (CechNerve.hasWidePullback_iff_nonempty (fun k => (α.1 k).1.2) hS fun k => (α.1 k).2).2
    ((exists_nonempty_cechSummand_iff (fun i : S.uncurry => i.1.2) α.1).1 α.2)

/-- Every good open cover of a cartesian space has a Čech nerve in the printed form, and it is
isomorphic to `Presheaf.cechNerve`. -/
theorem nonempty_cechNerve_iso_printed {A : CartesianSpace} {S : Presieve A}
    (hS : S ∈ goodOpenCover.coverings A) :
    haveI := hasWidePullback_meetingTuple hS
    Nonempty (cechNerve (fun i : S.uncurry => i.1.2) ≅
      ((printedCechNerve fun i : S.uncurry => i.1.2).flip : CartesianSpaceᵒᵖ ⥤ SSet)) :=
  haveI := hasWidePullback_meetingTuple hS
  ⟨cechNerveIsoPrinted _⟩

/-- The line, covered by itself and by two disjoint intervals: the pair of the intervals has no fibre
product, so fibre products cannot be asked of all tuples. -/
theorem exists_goodOpenCover_not_hasWidePullback :
    ∃ (A : CartesianSpace) (S : Presieve A), S ∈ goodOpenCover.coverings A ∧
      ∃ α : Fin 2 → S.uncurry, ¬ HasWidePullback A (fun k => (α k).1.1) fun k => (α k).1.2 := by
  obtain ⟨A, S, hS, B, φ, hφ, h⟩ := CechNerve.exists_goodOpenCover_disjoint
  exact ⟨A, S, hS, fun k => ⟨⟨B k, φ k⟩, hφ k⟩,
    fun h' => h ((CechNerve.hasWidePullback_iff_nonempty φ hS hφ).1 h')⟩

end ComplementaryLemmas.PrintedCechNerveSanity
