/-
Stabilising the hemispheres of the three-sphere along arbitrary unknotted arcs.
-/
import Canon.Lemmas.Checks.Proofs.StandardSplitting
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.Equivalence

/-!
# Stabilised hemispheres and unknotted arcs

The literature builds the standard splitting of genus `g` of the three-sphere from the two closed
hemispheres by adding `g` times a tube about an unknotted arc of the second piece to the first one.
It does not matter which unknotted arcs and which closed tubular neighbourhoods of them are taken
and how the corners are smoothed: up to isotopy one obtains the stabilised hemispheres of the
library, whose tubes are round ones in charts.

## Main results

* `FurtherTheory.isotopic_isStabilisedHemispheres_iff`: the agreement.
* `FurtherTheory.isStandardHeegaardSplitting_iff_isotopic`: up to isotopy all standard splittings are
  stabilised hemispheres.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace FurtherTheory

variable {g : ℕ} {H₁ H₂ K₁ K₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The orientation of the three-sphere. -/
private noncomputable def o :
    Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Manifold.Orientation.ofOther (Canon.ManifoldOrientation.sphere 3)

/-- Every smooth Heegaard splitting of the three-sphere is a standard one. -/
theorem isStandardHeegaardSplitting_of_isSmoothHeegaardSplitting
    (h : IsSmoothHeegaardSplitting g K₁ K₂) : IsStandardHeegaardSplitting g K₁ K₂ := by
  obtain ⟨H₁, H₂, hH⟩ := (exists_isStandardHeegaardSplitting_proved.2.2 g).1
  obtain ⟨ψ, -, rfl, rfl⟩ := hH.exists_isotopy_of_isSmoothHeegaardSplitting h
  simpa [image_image] using Checks.isStandardHeegaardSplitting_image hH (ψ 1).symm

/-- **Up to isotopy, stabilised hemispheres are what stabilisation along unknotted arcs makes of the
two hemispheres**, for all arcs in the second piece, all closed tubular neighbourhoods of them and
all ways to smooth the corners. -/
theorem isotopic_isStabilisedHemispheres_iff :
    (∃ H₁ H₂, IsStabilisedHemispheres g H₁ H₂ ∧
      ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' H₁ = K₁ ∧ ψ 1 '' H₂ = K₂) ↔
    ∃ A B : ℕ → Set _, A 0 = {x | 0 ≤ x.1 3} ∧ B 0 = {x | x.1 3 ≤ 0} ∧
      (∀ i < g, IsArcStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) ∧
      ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' A g = K₁ ∧ ψ 1 '' B g = K₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    Manifold.fact_finrank_euclideanSpace_succ 3
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  constructor
  · rintro ⟨H₁, H₂, h, ψ, -, rfl, rfl⟩
    obtain ⟨A, B, hA, hB, hs, hψ⟩ := Checks.isStandardHeegaardSplitting_iff_sequence_isotopy.1
      (Checks.isStandardHeegaardSplitting_image
        ((exists_isStandardHeegaardSplitting_proved.2.1.2 g).2 _ _ h).2.2 (ψ 1))
    have key (i : ℕ) (hi : i ≤ g) : IsSmoothHeegaardSplitting i (A i) (B i) := by
      induction i with
      | zero => exact hA ▸ hB ▸ exists_isStandardHeegaardSplitting_proved.1.1
      | succ i ih =>
        exact Bridge.isSmoothHeegaardSplitting_of_isStabilisation o (ih (by omega)) (hs i hi)
    exact ⟨A, B, hA, hB, fun i hi => (hs i hi).isArcStabilisation o (key i hi.le), hψ⟩
  · rintro ⟨A, B, hA, hB, hs, ψ, -, rfl, rfl⟩
    have key (i : ℕ) (hi : i ≤ g) : IsSmoothHeegaardSplitting i (A i) (B i) := by
      induction i with
      | zero => exact hA ▸ hB ▸ exists_isStandardHeegaardSplitting_proved.1.1
      | succ i ih => exact (hs i hi).isSmoothHeegaardSplitting o (ih (by omega))
    exact (isStandardHeegaardSplitting_of_isSmoothHeegaardSplitting
      ((key g le_rfl).image (ψ 1))).exists_isotopy_stabilisedHemispheres

/-- **Up to isotopy the standard splittings are the stabilised hemispheres**: a diffeomorphism of the
sphere at the start and tubes on either piece add nothing. -/
theorem isStandardHeegaardSplitting_iff_isotopic :
    IsStandardHeegaardSplitting g K₁ K₂ ↔ ∃ H₁ H₂, IsStabilisedHemispheres g H₁ H₂ ∧
      ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' H₁ = K₁ ∧ ψ 1 '' H₂ = K₂ := by
  refine ⟨fun h => h.exists_isotopy_stabilisedHemispheres, ?_⟩
  rintro ⟨H₁, H₂, h, ψ, -, rfl, rfl⟩
  exact Checks.isStandardHeegaardSplitting_image
    ((exists_isStandardHeegaardSplitting_proved.2.1.2 g).2 _ _ h).2.2 (ψ 1)

end FurtherTheory
