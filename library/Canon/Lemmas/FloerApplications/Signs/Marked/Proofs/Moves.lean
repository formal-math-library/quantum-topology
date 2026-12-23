/-
Lemmas only: all moves keep what the groups of the levels determine, from their analytic inputs.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.IsotopyInvariance
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Signs.Chain.Proofs.KnotMoves
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Dual
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerCounts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerMove
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.FingerShifts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.LocalConstancy
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.MiddleCycles
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ModelStabilisation
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SquareZero
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Stabilisation
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlideCounts
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlideMaps
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlidePairs
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.TriangleMove
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TriangleLaws
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison

/-!
# All moves of rigid marked diagrams

The five kinds of moves join rigid marked diagrams by triangles, as soon as the ends of index one
triangle spaces of marked and of based diagrams carry signs.  Systems for triangles exist over tamed
families, fingers and thin slides count one triangle, and the middle pairs of thin slides have
cycles, as isotopies keep the hat groups with any number of basepoints.  Diagrams joined by
triangles have the same groups of the levels, so the moves keep every property over the integers
that such diagrams share, for instance a line at the greatest level.

## Main results

* `FarFloer.Signs.HasSameLineGroups.hasTopLine`: the same groups carry a line at the greatest
  level.
* `FarFloer.Signs.areJoinedByTriangles_of_moves`: all moves.
* `FarFloer.Signs.hasSameLineGroups_of_areJoinedByTriangles`: the groups of the levels.
* `FarFloer.Signs.isKeptByRigidMoves_of_sameLineGroups`: the properties.
* `FarFloer.Signs.isKeptByRigidMoves_hasTopLine`: a line at the greatest level.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.BP FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Signs

/-- The same groups carry a line at the greatest level. -/
theorem HasSameLineGroups.hasTopLine {P Q : MarkedDiagram} (h : HasSameLineGroups P Q)
    (hQ : HasTopLine Q) : HasTopLine P := fun A => by
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.1
  obtain ⟨Good, Good', hG, hG', hiso⟩ := h A A'
  obtain ⟨J', hJ', o', L', a, hL', habove, htop⟩ :=
    Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hG' (hQ A')
  obtain ⟨t, ht, hd, hGood⟩ := hG
  refine ⟨t, ht, hd, fun J hJ => ?_⟩
  obtain ⟨o, L, κ, hL, hgroup⟩ := hiso J.1 J' (hGood J hJ) hJ' o' L' hL'
  refine ⟨o, L, a + κ, hL, fun b hb => ?_, ⟨(hgroup a).some.trans htop.some⟩⟩
  have := habove (b - κ) (by omega)
  rw [← sub_add_cancel b κ]
  exact (hgroup (b - κ)).some.toEquiv.subsingleton

/-- **All moves join rigid diagrams by triangles.** -/
theorem areJoinedByTriangles_of_moves (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds)
    {P Q : MarkedDiagram} (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : PointedDiagram.IsMove P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface)) :
    AreJoinedByTriangles P Q := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have htamed := hasTamedTriangleSystems
  have hbase := hasBaseTriangleSystems_of_tamed htamed
  have hcycles := hasThinMiddleCycles_of_isotopy fun E a c ha hc hx _ hE hac Ha Hc =>
    (Based.hasSameHatGroups_of_isotopic hhat
      (fun Δ _ => Based.hasTamedTriangleBase_of_tamed htamed Δ (by decide) (by decide) (by decide))
      (fun _ Δ _ => Based.hasTamedTriangleBase_of_tamed htamed Δ (by decide) (by decide)
        (by decide))
      hE ha hc hx hac Ha Hc).1
  have hsq := fun (D : PointedDiagram) (z : Finset D.Surface) (hR : IsRigid D z) =>
    hasBlockedSquareZero hR
  have hisotopy := fun (P Q : MarkedDiagram) => areJoinedByTriangles_of_isIsotopic (P := P) (Q := Q)
    (hasJoinedTranslates_of_triangleMaps
      (hasTranslateTriangleMaps_of_signedEnds hends hbase hasBandTopCycle hsq))
    (hasJoinedFingers_of_triangleMaps hsq hasFingerShifts
      (hasFingerTriangleMaps_of_counts hends hbase hasWaveTopCycle hasFingerCounts))
  exact areJoinedByTriangles_of_isMove (areJoinedByTriangles_of_isHandleslide_of_maps hsq
    hasThinSlidePairs (hasThinSlideMaps_of_counts hends hbase hcycles hasThinSlideCounts) hisotopy)
    hisotopy hP hQ h

/-- **Diagrams joined by triangles have the same groups of the levels**, in both directions. -/
theorem hasSameLineGroups_of_areJoinedByTriangles {P Q : MarkedDiagram}
    (h : AreJoinedByTriangles P Q) : HasSameLineGroups P Q ∧ HasSameLineGroups Q P := by
  have hdual := hasSameLineGroups_of_dual fun _ _ hR => hasBlockedSquareZero hR
  have hdiffeo := hasSameLineGroups_of_areDiffeomorphic hasSameLineGroups_self
    fun _ _ _ F hR t₀ => eventually_hasSameLineGroups_diagramAt F hR t₀
  induction h with
  | diffeomorphic hP hQ h =>
    exact ⟨hdiffeo _ _ hP hQ h, hdiffeo _ _ hQ hP (MOV.areDiffeomorphic_symm h)⟩
  | triangles ha hb hc hab hbc hac hQ hP hθb hθc hθ A A' hmap =>
    exact hasSameLineGroups_both_of_triangleMap ha hb hc hab hbc hac hQ hP hθb hθc hθ A A' hmap
  | dual hP hQ _ ih => exact ⟨hdual _ _ hP hQ ih.1, hdual _ _ hQ hP ih.2⟩
  | model hR c hc hdis hz hw z₁ hz₁ hR₁ => exact hasSameLineGroups_model hR hz hw hz₁ hR₁
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih'.2.trans ih.2⟩

/-- **All moves keep what the groups of the levels determine.** -/
theorem isKeptByRigidMoves_of_sameLineGroups {Form : MarkedDiagram → ℕ → Prop}
    (hkeep : ∀ n P Q, HasSameLineGroups P Q → Form Q n → Form P n)
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds) :
    IsKeptByRigidMoves Form := fun P Q hP hQ h n => by
  obtain ⟨h₁, h₂⟩ :=
    hasSameLineGroups_of_areJoinedByTriangles (areJoinedByTriangles_of_moves hends hhat hP hQ h)
  exact ⟨hkeep n Q P h₂, hkeep n P Q h₁⟩

/-- **All moves keep a line at the greatest level.** -/
theorem isKeptByRigidMoves_hasTopLine
    (hends : HasSignedEnds) (hhat : Based.HasHatSignedEnds) :
    IsKeptByRigidMoves fun P _ => HasTopLine P :=
  isKeptByRigidMoves_of_sameLineGroups (fun _ _ _ h => h.hasTopLine) hends hhat

end FarFloer.Signs

end
