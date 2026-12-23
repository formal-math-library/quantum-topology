/-
The Euler characteristic of a smooth curve in the disc.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveSmoothing
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Data.Set.Card.Arithmetic
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEuler

/-!
# The Euler characteristic of a curve in the disc

Twice the Euler characteristic of a smooth curve in the disc is the number of its points on the
circle.

## Main results

* `ComparisonTheorems.WehrliEmbedded.two_mul_eulerCharacteristic`
-/

open Set Topology AlgebraicTopology Jordan BarNatan BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- **Twice the Euler characteristic of a smooth curve in the disc is the number of its points on
the circle.** -/
theorem two_mul_eulerCharacteristic {B T : Set ℂ} (hT : IsSmoothing B T) :
    2 * eulerCharacteristic T = B.ncard := by
  obtain ⟨-, hc, hT1, hneat, hTB⟩ := hT
  have := isCompact_iff_compactSpace.1 hc
  rw [(isCurveWithEnds hneat hT1).two_mul_eulerCharacteristic, ← hTB,
    ← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ T)))]
  congr 2
  ext z
  simp
  tauto

end ComparisonTheorems.WehrliEmbedded
