/-
Standard Heegaard splittings of the three-sphere are those built from the hemispheres.
-/
import Canon.Lemmas.Manifold3.StabilisationImage
import Canon.Manifold3.WaldhausenSphere.Proofs.StandardChoices

/-!
# Standard Heegaard splittings and stabilised hemispheres

The literature builds the standard splitting of genus `g` of the three-sphere from the two closed
hemispheres by `g` stabilisations, each of which adds its tube to the first piece, and means it up
to isotopy.  These are the standard splittings of the library, whose stabilisations may begin with
any copy of the hemispheres and may add their tubes to either piece.

## Main results

* `Checks.isStandardHeegaardSplitting_iff_sequence_isotopy`: the agreement.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace Checks

variable {g : ℕ} {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A diffeomorphism of the sphere carries standard splittings to standard splittings. -/
theorem isStandardHeegaardSplitting_image (h : IsStandardHeegaardSplitting g H₁ H₂)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsStandardHeegaardSplitting g (e '' H₁) (e '' H₂) := by
  induction g generalizing H₁ H₂ with
  | zero =>
    obtain ⟨d, rfl, rfl⟩ := h
    exact ⟨d.trans e, image_comp e d _, image_comp e d _⟩
  | succ g ih =>
    obtain ⟨K₁, K₂, hK, hs⟩ := h
    exact ⟨_, _, ih hK, hs.imp (·.image e) (·.image e)⟩

/-- **A standard splitting is isotopic to stabilised hemispheres**: the sequence `(A i, B i)` begins
with the two closed hemispheres, each step stabilises it with the tube on the first piece, and an
isotopy of the sphere carries its end to the splitting, piece by piece. -/
theorem isStandardHeegaardSplitting_iff_sequence_isotopy :
    IsStandardHeegaardSplitting g H₁ H₂ ↔ ∃ A B : ℕ → Set _, A 0 = {x | 0 ≤ x.1 3} ∧
      B 0 = {x | x.1 3 ≤ 0} ∧ (∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) ∧
      ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' A g = H₁ ∧ ψ 1 '' B g = H₂ := by
  constructor
  · intro h
    obtain ⟨K₁, K₂, hK, ψ, hψ, rfl, rfl⟩ := h.exists_isotopy_stabilisedHemispheres
    suffices ∃ A B : ℕ → Set _, A 0 = {x | 0 ≤ x.1 3} ∧ B 0 = {x | x.1 3 ≤ 0} ∧
        (∀ i < g, IsStabilisation (A i) (B i) (A (i + 1)) (B (i + 1))) ∧ A g = K₁ ∧ B g = K₂ by
      obtain ⟨A, B, hA, hB, hs, rfl, rfl⟩ := this
      exact ⟨A, B, hA, hB, hs, ψ, hψ, rfl, rfl⟩
    clear h hψ
    induction g generalizing K₁ K₂ with
    | zero => exact ⟨fun _ => K₁, fun _ => K₂, hK.1, hK.2, by simp, rfl, rfl⟩
    | succ g ih =>
      obtain ⟨L₁, L₂, hL, hs⟩ := hK
      obtain ⟨A, B, hA, hB, h, rfl, rfl⟩ := ih L₁ L₂ hL
      refine ⟨Function.update A (g + 1) K₁, Function.update B (g + 1) K₂, by simp [hA], by simp [hB],
        fun i hi => ?_, by simp, by simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · simpa [Function.update_of_ne (show i ≠ g + 1 by omega),
          Function.update_of_ne (show i + 1 ≠ g + 1 by omega)] using h i hi
      · simpa [Function.update_of_ne (show i ≠ i + 1 by omega)] using hs
  · rintro ⟨A, B, hA, hB, h, ψ, -, rfl, rfl⟩
    refine isStandardHeegaardSplitting_image ?_ _
    clear ψ
    induction g with
    | zero => exact ⟨.refl (𝓡 3) _ ∞, by simp [hA], by simp [hB]⟩
    | succ g ih => exact ⟨_, _, ih fun i hi => h i (hi.trans g.lt_succ_self),
        Or.inl (h g g.lt_succ_self)⟩

end Checks
