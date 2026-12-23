import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingClauses
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingExists
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingFamily
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetReadingRay

/-!
# An identification is given by offsets with lifts

On a closed set of parameters, over classes of frames in a compact set, an identification has the
walls of offsets of the doubles of the links with lifts of the tangent vectors.

## Main results

* `IsIdentificationOn.exists_offsetData`: identifications are given by offsets with lifts.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Structured.Excision (ConfigShape Walls IsLinkData IsLinkFamily)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  {Q : Set (Canon.TopologicalSimplex a.len)}

/-- **Identifications are given by offsets with lifts**: on a closed set of parameters, over
classes of frames in a compact set, their walls are those of such data. -/
theorem IsIdentificationOn.exists_offsetData (hk : k < n) (hX : IsLinkData X)
    (hF : IsLinkFamily X) (hB : HasBandedLinks X) (hσ : IsClassConfig σ) (hQ : IsClosed Q)
    (hω : IsIdentificationOn σ ω Q) {L : Set (FrameClass X)} (hL : IsCompact L)
    (hLσ : ∀ x ∈ doubleOn σ Q, pointClasses σ x ⊆ L) :
    ∃ (M N r : ℕ) (hM : k ≤ M) (hr : k ≤ r)
      (ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ))
      (h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
        (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)),
      IsOffsetData σ Q ι h hM hr ∧
        ∀ β c, ∀ z ∈ movedLift σ β c, z.1.2 ∈ Q →
          offsetWalls σ ι h z.1 z.2.2 = ω z.1 z.2.2 := by
  obtain ⟨M, N, r, hM, hr, ι, h, H, hr₀⟩ :=
    hω.exists_isPointReading hk hX hF hB hσ hL hLσ
  refine ⟨M, N, r, hM, hr, ι, h,
    { links := H.links
      base := fun x hx ↦ H.base x ⟨trivial, hx.2⟩
      smooth := H.smooth
      injOn := fun j x hx ↦ H.injOn hω hk hσ hX j hx
      immersive := fun j x hx e he ↦ H.immersive hω hk hσ hX j hx he
      fold := fun j x hx e _ ↦ congrFun (H.offset j x hx).1 e
      lift_fold := H.lift_fold
      support := fun j x hx e he ↦ H.support hω hk hσ hX j hx he
      flip := fun i j hji x hx e he ↦ H.flip i j hji hx he
      sign := fun i j hji x hx e he ↦ H.sign hω hk hσ hX i j hji hx he
      bands := H.bands hω hk hσ hX hF
      family := fun j ↦ H.family hω hk hσ hX hQ hr₀ j
      lift := fun j ↦ H.lift_mem_overTangent hω hk hσ hX hQ hr₀ j
      continuous_lift := H.continuous_lift
      ray := H.ray hω hk hσ hX }, H.offsetWalls_eq hω hk hσ hX⟩

end CobordismSingularities.Collar
