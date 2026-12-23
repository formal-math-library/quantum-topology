/-
Good paths of diagrams with numbered pairs of basepoints.
-/
import Canon.FloerAnalysis.IndexFormula.Proofs
import Canon.Lemmas.FloerAnalysis.CONT.DataChange
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Good paths and the change of data for any number of pairs

Good paths are generic for all data, so two choices of data have a common good path.  If the good
paths of each single choice give minus complexes equivalent up to shifts, so do those of the two.

## Main results

* `FloerAnalysis.Link.LinkPointed.holdsForGenericPath_isGood`: genericity.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_self`: the change of data.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- **Good paths are generic.** -/
theorem holdsForGenericPath_isGood (P : LinkPointed k) (A : AnalyticData P.D) :
    A.HoldsForGenericPath (IsGood P A) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  refine TR.holdsForGenericPath_regularDiscs A hp ENNReal.ofNat_ne_top
    (TR.hasDiscIndex_of_smooth hp ENNReal.ofNat_ne_top (TR.hasSmoothDiscs A))
    fun J hJ => ⟨J.2, fun x y φ u hu ⟨z, hz⟩ => ?_⟩
  obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
  exact hJ x y u hd ⟨z, ⟨-Complex.I, by simp⟩, fun h => hz (h.trans (hd.1.1 _ rfl))⟩

/-- **The change of data.**  If for each single choice of data of a valid diagram the minus
complexes of any two good paths are equivalent up to shifts, then so are those of good paths for
any two choices. -/
theorem areEquivalentForGoodPaths_self {P : LinkPointed k} (hP : P.IsValid comp)
    (hfix : ∀ (A : AnalyticData P.D) (J J' : P.Path), IsGood P A J → IsGood P A J' →
      AreRelativelyEquivalent comp P J P J') :
    AreEquivalentForGoodPaths comp IsGood P P := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro A A' J J' hJ hJ'
  refine A.rel_of_two_data A'
    (fun K => P.D.IsMinusRegular 3 K) (R := fun K K' => AreRelativelyEquivalent comp P K P K')
    (fun _ _ _ h h' => h.trans h' hP.gradings)
    (fun K K' hK hK' hr hr' => hfix A K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun K K' hK hK' hr hr' => hfix A' K K' ⟨hK, hr⟩ ⟨hK', hr'⟩)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := P.holdsForGenericPath_isGood B
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

end FloerAnalysis.Link.LinkPointed

end
