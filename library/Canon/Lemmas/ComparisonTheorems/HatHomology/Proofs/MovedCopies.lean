/-
Lemmas only: the groups of the diagrams of a knot are copies of those of a doubly pointed one.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.Chains.Proofs.ArcPlacedForm
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.Copies
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.MovedPartners
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.SamePaths

/-!
# The groups of all diagrams of a knot

Let a diagram of a knot in a closed three-manifold with one pair of basepoints be filtered by the
second one.  At a regular path its groups are those of the diagram for any data.  Moves keep the
groups and one more pair of basepoints doubles them, so the groups of every admissible diagram of
the knot with `n + 1` pairs of basepoints are `2 ^ n` copies of them.

## Main results

* `ComparisonTheorems.HatHomology.hasCopies_zero`: the diagram with one pair.
* `ComparisonTheorems.HatHomology.holdsForGenericPath_hasCopies`: all diagrams of the knot.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Based
open FarFloer.Signs (toBasedDiagram)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

/-- **No copies.**  At a regular path the groups of a graded part of a filtered diagram are those of
the diagram. -/
theorem hasCopies_zero {P : BP.MarkedDiagram} (hF : IsFiltered P)
    {A : AnalyticData (toBasedDiagram P.1)} (o : Systems A) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤)
    {J : EndomorphismPath 𝓘(ℝ, Fin P.1.d → ℂ) (SymmetricProductSpace P.1.Surface P.1.d)}
    (hJ : A.IsPath J) (hr : (toBasedDiagram P.1).IsHatRegular p J)
    (N : GradedPart (toBasedDiagram P.1) P.2) :
    HasCopies (fun U m => N.group o J U m) P 0 := fun B => by
  have hz : ∀ q ∈ P.2, q ∉ (⋃ i, range (P.1.lower i)) ∪ ⋃ j, range (P.1.upper j) :=
    fun q hq => notMem_circleSet_of_vanishesOnPeriodic hF.2 hq
  obtain ⟨u, hu⟩ := isPathIndependent (P := ⟨toBasedDiagram P.1, P.2⟩) hF.1 hz B A o
  refine ⟨u, N, ?_⟩
  obtain ⟨J', hK, hr', hJ'⟩ := A.exists_of_holdsForGenericPath (hu N)
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular (p := p) hp hp'))
  refine NearlySymmetricData.HoldsForGenericPath.mono hK fun K e U hU m => ?_
  obtain ⟨e⟩ := e U hU m
  obtain ⟨f⟩ := N.haveSameGroups_of_isHatRegular hz hF.1 hp hp' o hJ' hJ hr' hr U hU m
  have h : ∀ s : Finset (Fin 0), (((· - (s.card : ℤ)) ⁻¹' U : Set ℤ), m + (s.card : ℤ)) = (U, m) :=
    fun s => by simp [Finset.eq_empty_of_isEmpty s]
  exact ⟨(e.symm.trans f).toAddEquiv.trans (((LinearEquiv.piUnique ℤ _).symm.toAddEquiv).trans
    (AddEquiv.piCongrRight fun s => AddEquiv.cast
      (M := fun p : Set ℤ × ℤ => N.group o J p.1 p.2) (h s).symm))⟩

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}

/-- **The diagrams of a knot.**  The groups of every admissible diagram of a knot with `n + 1` pairs
of basepoints are `2 ^ n` copies of those of a filtered doubly pointed diagram of the knot, for
generic paths on the latter. -/
theorem holdsForGenericPath_hasCopies [ConnectedSpace M.carrier] {P : BP.MarkedDiagram}
    (hP : IsPlacedAlong L P) (hk : P.1.k = 1) (hF : IsFiltered P)
    (A : AnalyticData (toBasedDiagram P.1)) (o : Systems A) : A.HoldsForGenericPath fun J =>
      ∀ (N : GradedPart (toBasedDiagram P.1) P.2) {n : ℕ} (Q : BP.MarkedDiagram),
        IsPlacedAlong L Q → Q.1.IsAdmissible → Q.1.k = n + 1 →
          HasCopies (fun U m => N.group o J U m) Q n := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and_isPath (A.holdsForGenericPath_isHatRegular hp hp'))
    fun J ⟨hr, hJ⟩ N n Q hQ hadm hn => ?_
  refine hP.form (fun P Q hcard hP hQ hm n => ?_) isDoubledByFingers_hasCopies hk hF
    (hasCopies_zero hF o hp hp' hJ hr N) hQ hadm hn
  have h := arePartners_of_isMove hcard hP hQ hm
  exact ⟨h.2.hasCopies, h.1.hasCopies⟩

end ComparisonTheorems.HatHomology

end
