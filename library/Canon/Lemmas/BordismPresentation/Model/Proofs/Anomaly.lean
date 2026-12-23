/-
The data of the circle are anomaly-free.
-/
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.BordismPresentation.Model.AnomalyTube.Shape
import Canon.Lemmas.BordismPresentation.Model.BubbleInput
import Canon.Lemmas.BordismPresentation.Model.Normal
import Canon.Lemmas.BordismPresentation.Model.Proofs.Reached

/-!
# The anomaly of the circle

The bubble with the twist on one leg and the identity on the other has the shape of the product
of the square and the circle, with the faces of the identity, so it is the identity.  Hence the
anomaly, which is this bubble on the sphere, is the identity.

## Main results

* `BordismPresentation.Model.BuildInput.IsCircleInput.bubble_twist_id`: the bubble.
* `BordismPresentation.Model.BuildInput.IsCircleInput.anomaly`: the anomaly.
-/

open Set
open scoped Manifold ContDiff
open CategoryTheory Bicategory
open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

noncomputable section

namespace BordismPresentation.Model

namespace BuildInput.IsCircleInput

variable {I : BuildInput} (hI : I.IsCircleInput)
include hI

/-- The bubble with the twist on the first leg and the identity on the second is the identity. -/
theorem bubble_twist_id : I.data.bubble I.data.twist.hom (𝟙 _) = 𝟙 _ := by
  obtain ⟨ι, κ, ⟨-, -, W, ι₀, hW, hWW, hιι⟩, -, σ, δ, -, -, -, -, -, -, hθ⟩ := hI.circleCells
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨G, a, D, hG, ha, -, hG₀, hG₁, hDt, hD⟩ := exists_legProfile
  obtain ⟨Φ, hΦ⟩ := Anomaly.exists_isDoubledShape hW hG.continuous ha.le hG₀ hG₁ hD
  have hθ' : I.data.twist.hom = Class.ofDiffeo D := Class.IsDehnTwist.unique hθ hDt
  have h1 : 𝟙 (𝟙 I.data.obj) =
      Class.ofDiffeo (CollarDiffeo.refl (BordismB.cylinder circle)) :=
    (Class.ofDiffeo_refl _).symm
  rw [hθ', h1]
  have : T2Space
      (cylinderShape (S := BordismB.cylinder circle) (T := BordismB.cylinder circle) id).carrier :=
    inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × (BordismB.cylinder circle).carrier))
  exact (BuildInput.hasShape_bubble hI D (CollarDiffeo.refl _) _ Φ hΦ).eq
    (hasShape_id (BordismB.cylinder circle)) (CellShape.isReached_cylinderShape id)

/-- **The data of the circle are anomaly-free**: the bubble with one twist on the sphere is the
identity. -/
theorem anomaly : I.data.anomaly = 𝟙 _ := by
  rw [anomaly_eq, hI.bubble_twist_id]
  simp

end BuildInput.IsCircleInput

end BordismPresentation.Model
