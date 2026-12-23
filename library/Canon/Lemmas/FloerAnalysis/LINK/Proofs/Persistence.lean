/-
The minus differential of a valid numbered diagram persists at nearby parameters.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.MinusCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Continuation
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.Diffeomorphism

/-!
# Persistence for numbered diagrams

Along a deformation of the complex structure of a valid diagram with numbered pairs the paths
pulled back from nearby parameters to a good path have eventually its minus differential, so
diffeomorphic valid diagrams have equivalent minus complexes as soon as the complexes of the good
paths of each diagram are equivalent among themselves (Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.LinkPointed.hasPersistence`: persistence.
* `FloerAnalysis.Link.LinkPointed.areEquivalentForGoodPaths_of_areDiffeomorphic_of_refl`:
  diffeomorphic numbered diagrams.
-/

open Set Function Filter HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {P : LinkPointed k}

/-- **The differential persists** along every deformation of a valid diagram. -/
theorem hasPersistence (hP : P.IsValid comp) {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (F : Beltrami.Deformation P.D.Surface S') (A₀ : AnalyticData P.D) :
    P.HasPersistence F A₀ := by
  intro t₀ J₀ hJ₀ τ Φ W hWV hid hF
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hv : (P.deformedAt F t₀).IsValid comp := isValid_pushforward _ _ hP
  obtain ⟨M, L, hM⟩ := hv.gradings
  exact F.eventually_minusDifferential_eq_nearbyPullbacks A₀ hWV hid hF hJ₀.1 hv.isAdmissible
    hM.maslovDifference_eq (by norm_num : (2 : ℝ≥0∞) < 3) ENNReal.ofNat_ne_top hJ₀.2
    (P.deformedAt F t₀).w

/-- **Diffeomorphic valid diagrams have equivalent minus complexes** for all data and good paths,
when the good paths of each diagram diffeomorphic to the first give equivalent complexes. -/
theorem areEquivalentForGoodPaths_of_areDiffeomorphic_of_refl {Q : LinkPointed k}
    (hrefl : ∀ R : LinkPointed k, R.IsValid comp → P.AreDiffeomorphic R →
      AreEquivalentForGoodPaths comp IsGood R R)
    (hP : P.IsValid comp) (hQ : Q.IsValid comp) (h : P.AreDiffeomorphic Q) :
    AreEquivalentForGoodPaths comp IsGood P Q :=
  areEquivalentForGoodPaths_of_areDiffeomorphic hrefl hP hQ
    (fun F A₀ => hasPersistence hP F A₀) h

end FloerAnalysis.Link.LinkPointed

end
