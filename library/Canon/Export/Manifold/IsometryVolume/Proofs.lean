import Canon.Export.Manifold.IsometryVolume.Statements
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski

/-!
# Invariance of hyperbolic volume: proof

The change of coordinates to the model on `ℂ × ℝ` keeps distance and volume, and there every
isometry preserves the volume.
-/

noncomputable section

namespace Export.Manifold

open MeasureTheory

/-- The change of coordinates keeps the hyperbolic distance. -/
theorem dist_toCoord_eq_hyperbolicDist (p q : UpperHalfSpace) :
    dist (UpperHalfSpace.toCoord p) (UpperHalfSpace.toCoord q) =
      UpperHalfSpace.hyperbolicDist p q := by
  show Hyperbolic.UpperHalfSpace.hyperbolicDist _ _ = _
  rw [Hyperbolic.UpperHalfSpace.hyperbolicDist, UpperHalfSpace.hyperbolicDist]
  congr 4
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [UpperHalfSpace.toCoord_z, UpperHalfSpace.toCoord_t, Complex.normSq_apply]
    ring_nf

/-- A distance-preserving bijection of hyperbolic space preserves the hyperbolic volume.

Route: conjugated by the change of coordinates `UpperHalfSpace.toCoord`, which keeps distance
(`Export.Manifold.dist_toCoord_eq_hyperbolicDist`) and volume
(`UpperHalfSpace.map_hyperbolicMeasure`), the bijection is an isometry of the model on `ℂ × ℝ`,
which preserves volume by `Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv`. Departure
from the older proof: no classification of isometries is used, since that lemma rests on balls
of equal radius having equal volume. -/
theorem measurePreserving_isometryEquiv_proved (φ : UpperHalfSpace ≃ UpperHalfSpace)
    (hφ : ∀ p q, UpperHalfSpace.hyperbolicDist (φ p) (φ q) =
      UpperHalfSpace.hyperbolicDist p q) :
    MeasurePreserving φ UpperHalfSpace.hyperbolicMeasure UpperHalfSpace.hyperbolicMeasure ∧
      (∀ A : Set UpperHalfSpace, MeasurableSet A →
        UpperHalfSpace.hyperbolicMeasure (φ ⁻¹' A) = UpperHalfSpace.hyperbolicMeasure A) ∧
      Measure.map φ UpperHalfSpace.hyperbolicMeasure = UpperHalfSpace.hyperbolicMeasure := by
  let T := UpperHalfSpace.toCoord
  let g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
    IsometryEquiv.mk ((T.toEquiv.symm.trans φ).trans T.toEquiv)
      (Isometry.of_dist_eq fun a b => by
        obtain ⟨a, rfl⟩ := T.surjective a
        obtain ⟨b, rfl⟩ := T.surjective b
        simpa [T, dist_toCoord_eq_hyperbolicDist] using hφ a b)
  have hT : MeasurePreserving T UpperHalfSpace.hyperbolicMeasure volume :=
    ⟨T.measurable, UpperHalfSpace.map_hyperbolicMeasure T (fun _ => rfl) fun _ => rfl⟩
  have h : MeasurePreserving φ UpperHalfSpace.hyperbolicMeasure
      UpperHalfSpace.hyperbolicMeasure := by
    have := ((hT.symm T).comp
      (Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv g)).comp hT
    convert this using 1
    ext p : 1
    simp [g, T]
  exact ⟨h, fun A hA => h.measure_preimage hA.nullMeasurableSet, h.map_eq⟩

end Export.Manifold

end
