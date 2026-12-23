/-
Room for a cylinder in the collar of an end of a bordism.
-/
import Canon.Lemmas.Bordism.TwoCylinderHUnit

/-!
# Cylinders in the collars of a bordism

A bordism is a gluing of itself and the cylinder over one of its ends by maps that only move points
along the collar, below a given height. So functions that are constant along the collar there are
the given ones on the bordism, and on the cylinder they depend on the point of the end alone.

## Main results

* `BordismB.exists_isGluing_inCollar`, `BordismB.exists_isGluing_outCollar`
-/

open Manifold Set

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A function that is constant along a collar below the height `δ` is not changed by a map along
the shrunk collar. -/
theorem apply_collarTwist_shrunkCollar {W X α : Type*} {c : EuclideanHalfSpace 1 × X → W} {δ : ℝ}
    (hδ : 0 < δ) {F : W → α} {f : X → α} (hF : ∀ p, p.1.1 0 < δ → F (c p) = f p.2)
    (hc : Function.Injective (shrunkCollar c δ)) (φ : ℝ → ℝ) (w : W) :
    F (collarTwist (shrunkCollar c δ) φ w) = F w := by
  have h (p) : F (shrunkCollar c δ p) = f p.2 := hF _ (halfLineCoord_halfLineMap_shrink_lt hδ _)
  by_cases hw : w ∈ range (shrunkCollar c δ)
  · obtain ⟨p, rfl⟩ := hw
    rw [collarTwist_apply hc, h, h]
  · rw [collarTwist_of_notMem_range hw]

/-- A bordism is a gluing of the cylinder over its incoming end and itself inside the collar. -/
theorem exists_isGluing_inCollar (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j₁ : (cylinder M).carrier → W.carrier) (j₂ : W.carrier → W.carrier),
      IsGluing (cylinder M) W W j₁ j₂ ∧ ∀ {α : Type} (F : W.carrier → α) (f : M.carrier → α),
        (∀ p, p.1.1 0 < δ → F (W.inCollar p) = f p.2) →
          (∀ q, F (j₁ q) = f (cylinderDiffeomorph M q).2) ∧ ∀ w, F (j₂ w) = F w := by
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := exists_diffeomorph_shift_eq_id one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, isGluing_squeezeIn W hδ Φ hΦ hΦ₀ hΦ₁ hβ, fun F f hF =>
    ⟨fun q => hF _ (halfLineCoord_halfLineMap_shrink_lt hδ _),
      apply_collarTwist_shrunkCollar hδ hF (injective_shrunkCollar W.injective_inCollar hδ) _⟩⟩

/-- A bordism is a gluing of itself and the cylinder over its outgoing end inside the collar. -/
theorem exists_isGluing_outCollar (W : BordismB M N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (j₁ : W.carrier → W.carrier) (j₂ : (cylinder N).carrier → W.carrier),
      IsGluing W (cylinder N) W j₁ j₂ ∧ ∀ {α : Type} (F : W.carrier → α) (f : N.carrier → α),
        (∀ p, p.1.1 0 < δ → F (W.outCollar p) = f p.2) →
          (∀ w, F (j₁ w) = F w) ∧ ∀ q, F (j₂ q) = f (cylinderDiffeomorph N q).2 := by
  obtain ⟨Φ, hΦ, hΦ₀, hΦ₁⟩ := exists_diffeomorph_shift_eq_id one_pos
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  exact ⟨_, _, isGluing_squeezeOut W hδ Φ hΦ hΦ₀ hΦ₁ hβ, fun F f hF =>
    ⟨apply_collarTwist_shrunkCollar hδ hF (injective_shrunkCollar W.injective_outCollar hδ) _,
      fun q => hF _ (halfLineCoord_halfLineMap_shrink_lt hδ _)⟩⟩

end BordismB
