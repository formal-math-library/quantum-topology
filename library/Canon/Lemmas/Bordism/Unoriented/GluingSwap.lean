/-
The bicollar of a gluing, read backwards.
-/
import Canon.Bordism.Unoriented.Gluing
import Canon.Lemmas.Bordism.Unoriented.GluingAssoc
import Canon.Lemmas.Manifold.DiffeomorphComp

/-!
# The bicollar of a gluing, read backwards

In a gluing of `W₁` and `W₂` along `N`, the bicollar `ℝ × N → X` runs from `W₁` to `W₂`.  Read
backwards, from `W₂` to `W₁`, it is still a local diffeomorphism at the points of `N`, and the
two pieces still meet exactly along `N`.  These are the clauses of a gluing which change when
the two pieces exchange their roles.

## Main results

* `BordismB.IsGluing.isLocalDiffeomorphAt_bicollar_swap`: the backward bicollar is a local
  diffeomorphism at the points `(0, y)`.
* `BordismB.IsGluing.eq_iff_swap`: `j₂ w₂ = j₁ w₁` exactly when both are the same point of `N`.
-/

namespace Unoriented

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

namespace IsGluing

variable {m : ℕ} {M N P : ClosedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The backward bicollar of a gluing is the bicollar precomposed with the reflection
`(s, y) ↦ (-s, y)` of `ℝ × N`. -/
theorem bicollar_swap (h : IsGluing W₁ W₂ X j₁ j₂) (p : ℝ × N.carrier) :
    (if p.1 ≤ 0 then j₂ (W₂.inCollar (Manifold.halfLineMk (-p.1), p.2))
      else j₁ (W₁.outCollar (Manifold.halfLineMk p.1, p.2))) =
      bicollar W₁ W₂ j₁ j₂ (-p.1, p.2) := by
  obtain ⟨s, y⟩ := p
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h1 : ¬ (-s ≤ 0) := by linarith
    simp [bicollar, hs.le, h1]
  · simpa [bicollar] using (h.seam y).symm
  · have h1 : ¬ (s ≤ 0) := not_le.2 hs
    have h2 : -s ≤ 0 := by linarith
    simp [bicollar, h1, h2]

/-- The backward bicollar of a gluing, made of the in-collar of `W₂` on `s ≤ 0` and of the
out-collar of `W₁` on `0 < s`, is a local diffeomorphism at the points of `N`. -/
theorem isLocalDiffeomorphAt_bicollar_swap (h : IsGluing W₁ W₂ X j₁ j₂) (y : N.carrier) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (fun p : ℝ × N.carrier =>
        if p.1 ≤ 0 then j₂ (W₂.inCollar (Manifold.halfLineMk (-p.1), p.2))
        else j₁ (W₁.outCollar (Manifold.halfLineMk p.1, p.2))) (0, y) := by
  let ρ : (ℝ × N.carrier) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 m), 𝓘(ℝ, ℝ).prod (𝓡 m)⟯ (ℝ × N.carrier) :=
    (ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
      (Diffeomorph.refl (𝓡 m) N.carrier ∞)
  have hρ : ∀ p : ℝ × N.carrier, ρ p = (-p.1, p.2) := fun p => rfl
  have hb : (fun p : ℝ × N.carrier =>
      if p.1 ≤ 0 then j₂ (W₂.inCollar (Manifold.halfLineMk (-p.1), p.2))
      else j₁ (W₁.outCollar (Manifold.halfLineMk p.1, p.2))) = bicollar W₁ W₂ j₁ j₂ ∘ ρ := by
    funext p
    rw [h.bicollar_swap, Function.comp_apply, hρ]
  rw [hb]
  refine ρ.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 ?_
  rw [hρ]
  simpa using h.isLocalDiffeomorphAt_bicollar y

/-- In a gluing, a point of the second piece and a point of the first piece have the same image
exactly when both are the same point of `N`. -/
theorem eq_iff_swap (h : IsGluing W₁ W₂ X j₁ j₂) (w₂ : W₂.carrier) (w₁ : W₁.carrier) :
    j₂ w₂ = j₁ w₁ ↔ ∃ y : N.carrier, w₂ = W₂.inCollar (Manifold.halfLineMk 0, y) ∧
      w₁ = W₁.outCollar (Manifold.halfLineMk 0, y) := by
  rw [eq_comm, h.eq_iff]
  exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h2, h1⟩ => ⟨y, h1, h2⟩⟩

end IsGluing

end BordismB

end

end Unoriented
