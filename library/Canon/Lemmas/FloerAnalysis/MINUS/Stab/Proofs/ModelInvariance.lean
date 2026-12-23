/-
Stabilisation keeps the minus complexes of good paths.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.Stabilisation
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.ParityZero
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.Confinement
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelCorrespondence
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelSetup
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBounds
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists

/-!
# Stabilisation from long necks

Every valid diagram has a set-up for a stabilisation near its basepoint.  Its long necks
exist and confine their discs of index at most one, so when the degeneration parities vanish one
model has an equivalent minus complex for good paths.  So stabilisation keeps the minus complexes.

## Main results

* `FloerAnalysis.Stab.exists_stabSetup`: a point of stabilisation of a valid diagram.
* `FloerAnalysis.Stab.StabSetup.exists_areEquivalentForGoodPaths`: a model of one long neck.
* `FloerAnalysis.Stab.hasMinusModelInvariance`: the models have equivalent minus complexes.
* `FloerAnalysis.Stab.areEquivalentForGoodPaths_of_isStabilisation`: so have stabilisations.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Stab

open MinusMoves PointedDiagram

/-- **The stabilisation of a minus complex from long necks.**  When the degeneration parities
vanish, long neck models exist at a point of a valid doubly pointed diagram with a good path, away
from the further point, and their discs of index at most one are confined, some model has an
equivalent minus complex for good paths. -/
theorem StabSetup.exists_areEquivalentForGoodPaths [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hparity : ∀ R : DoublyPointed, R.IsValid → ∀ B : AnalyticData R.D, ∀ K, R.IsGood B K →
      ∀ x : R.D.Generator, Degeneration.parity R.D.lower R.D.upper K x = 0)
    {P : DoublyPointed} (hP : P.IsValid) {A : AnalyticData P.D} {J : P.Path}
    (S : StabSetup P.D A J) (hSz : P.z ∉ (S.coord.coord 0).source) (htop : S.level = ⊤)
    (hmodels : S.HasNeckModels)
    (hconfined : S.HasConfinedDiscs) :
    ∃ (c : BoundaryCoordinates P.D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)),
      P.z ∉ (c.coord 0).source ∧
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ (P.D.w P.m) ∧
      P.AreEquivalentForGoodPaths DoublyPointed.IsGood
        (MinusMoves.modelPointed P c hc hdis) := by
  have : Subsingleton (Fin P.D.k) := Fin.subsingleton_iff_le_one.2 P.k_eq_one.le
  have hi : S.index = P.m := Subsingleton.elim _ _
  obtain ⟨M, L, hML⟩ := hP.exists_isRelativeGrading
  obtain ⟨c, hc, hdis, A', J', hsub, hpt, hJ', hr', horb⟩ := S.exists_model_orbits htop
    (MinusContinuation.hasRegularLowDiscs_of_isMinusRegular (by norm_num) ENNReal.ofNat_ne_top hP
      hML S.good.1 S.good.2) hmodels hconfined
  refine ⟨c, hc, hdis, fun h => hSz (hsub h), ?_, ?_⟩
  · rw [hi, offCurves_eq] at hpt
    exact hpt
  · exact MinusMoves.areEquivalentForGoodPaths_modelPointed_of_orbits hparity hP
      (fun h => hSz (hsub h)) S.good hJ' hr' fun x y n => horb x y fun m => m P.m (n : ℤ)

/-- **Every valid diagram has a point of stabilisation** for some data and path, away from the
further point. -/
theorem exists_stabSetup {P : DoublyPointed} (hP : P.IsValid) :
    ∃ (A : AnalyticData P.D) (J : P.Path) (S : StabSetup P.D A J),
      P.z ∉ (S.coord.coord 0).source ∧ S.level = ⊤ := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
  obtain ⟨J, hJ⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (P.holdsForGenericPath_isGood A)
  obtain ⟨M, _, hrel⟩ := hP.exists_isRelativeGrading
  obtain ⟨S, -, htop, hS⟩ := exists_stabSetup_at hJ
    (MinusContinuation.hasRegularLowDiscs_of_isMinusRegular (by norm_num) ENNReal.ofNat_ne_top hP
      hrel hJ.1 hJ.2) P.m (finite_singleton P.z)
  exact ⟨A, J, S, fun h => disjoint_left.1 hS h rfl, htop⟩

variable (I : MinusParity.SystemInputs)
include I

/-- **The models of stabilisations have equivalent minus complexes** at good paths. -/
theorem hasMinusModelInvariance : HasMinusModelInvariance DoublyPointed.IsGood := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro P hP
  obtain ⟨A, J, S, hSz, htop⟩ := exists_stabSetup hP
  obtain ⟨G, _, hrel⟩ := hP.exists_isRelativeGrading
  exact StabSetup.exists_areEquivalentForGoodPaths
    (fun R _ B K hK x => DoublyPointed.parity_eq_zero I hK x) hP S hSz htop S.hasNeckModels
    (S.hasConfinedDiscs hP.isAdmissible (fun x y φ μ n => hrel.maslovDifference_eq x y φ μ n)
      (S.hasNeckBounds hP.isAdmissible))

/-- **Stabilisation keeps the minus complex** at good paths, given that diffeomorphisms and
handleslides do. -/
theorem areEquivalentForGoodPaths_of_isStabilisation
    (hdiffeo : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
      P.D.AreDiffeomorphic {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths DoublyPointed.IsGood Q)
    (hslide : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
      P.D.IsHandleslide {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths DoublyPointed.IsGood Q)
    (P Q : DoublyPointed) (hP : P.IsValid) (h : P.D.IsStabilisation {P.z} Q.D {Q.z}) :
    P.AreEquivalentForGoodPaths DoublyPointed.IsGood Q :=
  MinusMoves.areEquivalentForGoodPaths_of_isStabilisation
    (fun P _ A => P.holdsForGenericPath_isGood A) (fun _ hP => hP.exists_isRelativeGrading)
    hdiffeo hslide (hasMinusModelInvariance I) P Q hP h

end FloerAnalysis.Stab

end
