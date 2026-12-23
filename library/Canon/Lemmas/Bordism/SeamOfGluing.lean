/-
Gluings of bordisms as gluings along a face.
-/
import Canon.Lemmas.Bordism.FaceCollar

/-!
# A gluing of bordisms is a gluing along the common end

## Main results

* `BordismB.IsGluing.isSeamGluing`.
-/

open scoped Manifold

namespace BordismB

/-- A gluing of bordisms is a gluing along the common end. -/
theorem IsGluing.isSeamGluing {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsSeamGluing (𝓡∂ (m + 1)) (𝓡 m) W₁.outCollar W₂.inCollar W₁.orientation W₂.orientation
      X.orientation j₁ j₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, isFaceCollar_outCollar _,
    isFaceCollar_inCollar _⟩

end BordismB
