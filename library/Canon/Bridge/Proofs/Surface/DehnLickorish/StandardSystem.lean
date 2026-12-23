/-
Humphries systems with twists exist on every closed oriented surface.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.ExistsHumphriesCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Lemmas.Surface.Curve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarSeparation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Surface.HumphriesSystem

/-!
# Existence of Humphries systems

Every closed oriented surface carries smooth curves in Humphries' pattern. Every smooth curve is the
core of a positive band, so the curves form a Humphries system in which every curve has a Dehn twist.

## Main results

* `Surface.ClosedOriented.exists_humphriesSystem`: the system with its twists.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Existence of Humphries systems.** A closed oriented surface of genus `g ≥ 1` has a
Humphries system each curve of which has a Dehn twist. -/
theorem ClosedOriented.exists_humphriesSystem (Sg : ClosedOriented S g) (hg : 1 ≤ g) :
    ∃ c : ℕ → Set S, IsHumphriesSystem g c ∧
      ∀ i ∈ humphriesIndices g, ∃ φ, IsDehnTwist Sg.orientation ∅ (c i) φ := by
  obtain ⟨T, Φ, hΦ, hT⟩ := Sg.exists_model_other
  have := hT.connectedSpace
  obtain ⟨c, hcn, hc⟩ := T.exists_humphriesCurves hg hT
  have hp : ∀ C : Set T.carrier, Φ ⁻¹' C = Φ.toHomeomorph.symm '' C := fun C =>
    (Φ.toHomeomorph.image_symm ▸ rfl)
  refine ⟨fun i => Φ ⁻¹' (c i).range, ⟨fun i hi => ⟨?_, ?_⟩, fun i hi j hj h => ?_,
    fun i hi j hj hne h => ((hc i hi j hj).2 hne h).preimage Φ⟩, fun i hi => ?_⟩
  · obtain ⟨f, hf, hinj, hr⟩ := (c i).exists_circleMap
    rw [hp, ← hr, ← range_comp]
    exact isSimpleClosedCurve_range_of_injective
      ⟨_, Φ.toHomeomorph.symm.continuous.comp hf⟩ (Φ.toHomeomorph.symm.injective.comp hinj)
  · rw [← preimage_compl, hp]
    exact (hcn i hi).image _ Φ.toHomeomorph.symm.continuous.continuousOn
  · rw [hp, hp, crossOnce_image_homeomorph]
    exact Transversality.crossOnce_of_isTransverse T.orientation ((hc i hi j hj).1 h).1
      ((hc i hi j hj).1 h).2
  · have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
      ⟨finrank_euclideanSpace_fin⟩
    obtain ⟨e, he, hcore, hpos⟩ := (c i).exists_band T.orientation
      Canon.Skein.Torus.planeOrientation
    obtain ⟨φ, hφ⟩ := exists_isDehnTwist_of_twistClass Φ hΦ he hpos
    exact ⟨φ, by rwa [show range (fun x : ℝ => e (x, 0)) = (c i).range from
      congrArg range (funext hcore)] at hφ⟩

end Surface
