/-
A gluing with a glued second piece, bracketed the other way.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.Bordism.GluingAssoc
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.Bordism.GluingUnique

/-!
# Rebracketing a gluing of three bordisms

A gluing of `B` with a gluing of `W₁` and `W₂` is, with the same inclusions, a gluing of some
gluing of `B` and `W₁` with `W₂`.

## Main results

* `BordismB.IsGluing.exists_rebracket`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {A M N P : ClosedOrientedManifold m} {B : BordismB A M} {W₁ : BordismB M N}
  {W₂ : BordismB N P} {V : BordismB M P} {W : BordismB A P} {j₁ : B.carrier → W.carrier}
  {j : V.carrier → W.carrier} {k₁ : W₁.carrier → V.carrier} {k₂ : W₂.carrier → V.carrier}

/-- **Rebracketing.** -/
theorem exists_rebracket (hW : IsGluing B V W j₁ j) (hV : IsGluing W₁ W₂ V k₁ k₂) :
    ∃ (Z : BordismB A N) (i₁ : B.carrier → Z.carrier) (i₂ : W₁.carrier → Z.carrier)
      (l : Z.carrier → W.carrier), IsGluing B W₁ Z i₁ i₂ ∧ IsGluing Z W₂ W l (j ∘ k₂) ∧
        ∀ w, l (i₂ w) = j (k₁ w) := by
  obtain ⟨Z, i₁, i₂, hZ⟩ := exists_isGluing B W₁
  obtain ⟨X, l₁, l₂, hX⟩ := exists_isGluing Z W₂
  have h := hZ.assoc hV hX
  obtain ⟨ψ, hψ₁, hψ₂⟩ := h.exists_comparison hW
  let φ := (h.isLocalDiffeomorph_comparison hW hψ₁ hψ₂).diffeomorphOfBijective
    (h.bijective_comparison hW hψ₁ hψ₂)
  have hφ : ∀ x, φ x = ψ x := fun _ => rfl
  have e₂ : φ ∘ l₂ = j ∘ k₂ := funext fun w => by
    rw [comp_apply, hφ, ← assocMap_right hZ hV hX w, hψ₂]
    rfl
  refine ⟨Z, i₁, i₂, φ ∘ l₁, hZ, e₂ ▸ hX.of_equiv_target φ
    (h.preserves_comparison hW hψ₁ hψ₂) ?_ ?_, fun w => ?_⟩
  · obtain ⟨ε, hε, hc⟩ := h.exists_inCollar
    obtain ⟨ε', hε', hc'⟩ := hW.exists_inCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    rw [hφ, ← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₁,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · obtain ⟨ε, hε, hc⟩ := h.exists_outCollar
    obtain ⟨ε', hε', hc'⟩ := hW.exists_outCollar
    refine ⟨min ε ε', lt_min hε hε', fun p hp => ?_⟩
    rw [hφ, ← hc p (lt_of_lt_of_le hp (min_le_left _ _)), hψ₂,
      hc' p (lt_of_lt_of_le hp (min_le_right _ _))]
  · rw [comp_apply, hφ, ← assocMap_left hZ hV hX w, hψ₂]

end BordismB.IsGluing

end
