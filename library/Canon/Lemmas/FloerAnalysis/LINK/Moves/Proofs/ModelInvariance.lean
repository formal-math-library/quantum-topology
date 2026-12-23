/-
The models of stabilisations of numbered diagrams, from long necks.
-/
import Canon.Lemmas.FloerAnalysis.Grid.GridComparison
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.StabilisationModels
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.Confinement
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ModelSetup
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBounds
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscs
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists

/-!
# The models of numbered stabilisations

In the region of each numbered basepoint of a valid diagram a generic path has a point of
stabilisation away from the further points.  Long necks exist there, and the gradings confine their
discs of index at most one, so some model has orbits of index one with the multiplicities of those
of the diagram at all numbered basepoints.  Hence a class of valid diagrams that stabilisations
keep and on which the squares vanish has the models that the invariance under stabilisation uses,
for any number of pairs.

## Main results

* `FloerAnalysis.Link.LinkPointed.hasModelInvariance`: the models.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open PointedDiagram FloerAnalysis.Stab

variable {k r : ℕ} {comp : Fin k → Fin r}

/-- **The models of stabilisations.**  A class of valid numbered diagrams which stabilisations
keep and on which the differentials of good paths square to zero has, in the region of each
numbered basepoint of each diagram, a model with an equivalent minus complex. -/
theorem hasModelInvariance {V : LinkPointed k → Prop}
    (hvalid : ∀ P : LinkPointed k, V P → P.IsValid comp)
    (hstab : ∀ P Q : LinkPointed k, V P → P.IsStabilisation Q → V Q)
    (hsq : ∀ P : LinkPointed k, V P → ∀ (A : AnalyticData P.D) (J : P.Path),
      IsGood P A J → P.differential J ∘ₗ P.differential J = 0) :
    HasModelInvariance comp V IsGood := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  intro P hV i
  have hP := hvalid P hV
  obtain ⟨A⟩ := Diag.nonempty_analyticData P.D
  obtain ⟨J, hJ⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (P.holdsForGenericPath_isGood A)
  choose σ hσ using fun j : Fin k => (P.range_w ▸ mem_range_self j : P.w j ∈ range P.D.w)
  have hr := hJ.hasRegularLowDiscs hP
  obtain ⟨S, hi, htop, hdz⟩ := exists_stabSetup_at hJ hr (σ i) (finite_range P.z)
  obtain ⟨G, L, hG⟩ := hP.gradings
  obtain ⟨c, hc, hdis, A', J', hsub, hpt, hJ', hr', horb⟩ := S.exists_model_orbits htop hr
    S.hasNeckModels (S.hasConfinedDiscs hP.isAdmissible
      (fun x y φ μ n => hG.maslovDifference_eq x y φ μ n) (S.hasNeckBounds hP.isAdmissible))
  have hzs : ∀ j, P.z j ∉ (c.coord 0).source := fun j h =>
    disjoint_left.1 hdz (hsub h) (mem_range_self j)
  have hat := isStabilisationAt_modelPointed (hc := hc) (hdis := hdis) hzs
  have hVQ := hstab P _ hV (isStabilisation_iff.2 ⟨_, hat⟩)
  refine ⟨c.point 0, P.modelPointed c hc hdis, hat, ?_,
    areEquivalentForGoodPaths_modelPointed_of_orbits (hsq P hV) (hsq _ hVQ) hP (hvalid _ hVQ) hzs
      hJ hJ' hr' fun x y n => ?_⟩
  · rwa [hi, hσ i] at hpt
  · have h := horb x y fun m => ∀ j, m (σ j) (n j)
    simp only [hσ] at h
    exact h

end FloerAnalysis.Link.LinkPointed

end
