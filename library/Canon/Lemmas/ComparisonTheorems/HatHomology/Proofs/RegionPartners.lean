/-
Lemmas only: partners with basepoints moved inside their regions.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Signs.Nice.Proofs.HatBridge
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints

/-!
# Basepoints moved inside their regions

The multiplicities of a class of disks at two points of one region agree.  So when the basepoints of
a diagram are moved inside their regions, the graded parts and the signed counts stay the same, and
data that mark both sets of basepoints make the two diagrams partners.

## Main definitions

* `ComparisonTheorems.HatHomology.GradedPart.moved`, `ComparisonTheorems.HatHomology.GradedPart.ofMoved`: the
  graded parts.

## Main results

* `ComparisonTheorems.HatHomology.hasPartners_moveBasepoints`: the partners.

This file contains lemmas and two auxiliary definitions.
-/

open Set HeegaardFloer FloerAnalysis
open FarFloer.Based (Systems hatSigned IsHatClass NearlySymmetricData)
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {w' : Fin D.k → D.Surface}
  (hw' : ∀ i, w' i ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
  {z : Finset D.Surface}

include hw' in
/-- The values of a domain at the moved basepoints. -/
theorem sum_moveBasepoints {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y} {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∑ i, f (w' i) = ∑ i, f (D.w i) :=
  Finset.sum_congr rfl fun i _ => (hf _ (D.w_notMem i) _).1
    ((Grid.isClassMultiplicity_moved D w' hw' i φ _).1
      ((hf _ (Grid.moved_mem_offCurves D w' hw' i) _).2 rfl))

/-- A graded part of the diagram is one of the diagram with the moved basepoints. -/
def GradedPart.moved (N : GradedPart (toBasedDiagram D) z) :
    GradedPart (toBasedDiagram (Grid.moveBasepoints D w' hw')) z where
  gens := N.gens
  maslov := N.maslov
  alexander := N.alexander
  mem_of_class := N.mem_of_class
  sub_eq {_ _ _ _ f} hx hμ hf := by
    have hsum : ∑ i, f ((Grid.moveBasepoints D w' hw').w i) = ∑ i, f (D.w i) :=
      sum_moveBasepoints hw' hf
    rw [hsum]
    exact N.sub_eq hx hμ hf

/-- The graded parts of the diagram with the moved basepoints are those of the diagram. -/
def GradedPart.ofMoved (N : GradedPart (toBasedDiagram (Grid.moveBasepoints D w' hw')) z) :
    GradedPart (toBasedDiagram D) z where
  gens := N.gens
  maslov := N.maslov
  alexander := N.alexander
  mem_of_class := N.mem_of_class
  sub_eq {_ _ _ _ f} hx hμ hf := by
    have hsum : ∑ i, f ((Grid.moveBasepoints D w' hw').w i) = ∑ i, f (D.w i) :=
      sum_moveBasepoints hw' hf
    have h := N.sub_eq hx hμ hf
    rwa [hsum] at h

/-- **Basepoints moved inside their regions.**  The diagram has partners for the one with the moved
basepoints. -/
theorem hasPartners_moveBasepoints (hD : D.IsAdmissible)
    (hz : ∀ p ∈ z, p ∉ (⋃ i, range (D.lower i)) ∪ ⋃ j, range (D.upper j)) :
    HasPartners ⟨toBasedDiagram D, z⟩ ⟨toBasedDiagram (Grid.moveBasepoints D w' hw'), z⟩ := by
  intro A A' o'
  let D' := Grid.moveBasepoints D w' hw'
  have hD' : D'.IsAdmissible := (Grid.isAdmissible_moveBasepoints D w' hw').2 hD
  let B : NearlySymmetricData (toBasedDiagram D') :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion }
  obtain ⟨A₃, hm, -, -, -⟩ := A'.exists_refinement_union B A.disjoint_closure
  let d₃ : FarFloer.Based.AnalyticData (toBasedDiagram D) :=
    { marked := A₃.marked
      nearDiagonal := A₃.nearDiagonal
      metric := A₃.metric
      isData := A₃.isData
      meetsEveryRegion := A₃.meetsEveryRegion
      disjoint_closure := A₃.disjoint_closure
      w_mem := fun i => hm.symm ▸ Or.inr (A.w_mem i) }
  obtain ⟨o₃, ho₃⟩ := isPathIndependent (P := ⟨toBasedDiagram D', z⟩) hD' hz A₃ A' o'
  obtain ⟨o, ho⟩ := isPathIndependent (P := ⟨toBasedDiagram D, z⟩) hD hz A d₃ o₃
  refine ⟨o, fun N' => ⟨N'.ofMoved hw', NearlySymmetricData.HoldsForGenericPath.mono (ho₃ N')
    fun J' hJ' => ?_⟩⟩
  obtain ⟨J₃, hJ₃, e⟩ := A₃.exists_of_holdsForGenericPath (ho (N'.ofMoved hw')) hJ'
  have hclass : IsHatClass (toBasedDiagram D') = IsHatClass (toBasedDiagram D) :=
    funext fun x => funext fun y => funext fun φ => propext (and_congr_right fun _ =>
      forall₂_congr fun i n => iff_congr (Grid.isClassMultiplicity_moved D w' hw' i φ n) Iff.rfl)
  have hs : hatSigned (A := A₃) o₃ J₃ = hatSigned (A := d₃) o₃ J₃ :=
    congrArg (fun P => CoherentOrientation.signedDifferential o₃ J₃ P univ) hclass
  refine NearlySymmetricData.HoldsForGenericPath.mono hJ₃ fun J f U hU m => ?_
  have e := e U hU m
  unfold GradedPart.group at e
  rw [hs] at e
  exact ⟨e.some.trans (f U hU m).some⟩

end ComparisonTheorems.HatHomology

end
