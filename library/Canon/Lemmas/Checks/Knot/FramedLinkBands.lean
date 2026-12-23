/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SharedLemmasB.FramedLinkClasses

/-!
# Framed links of space as curves with a field and as annuli

A framed link is given by curves with a normal field (`Knot.FramedLink`) or by annuli
(`Skein.FramedLink`).  The thin annuli along the curves, in the direction of the field, lead from
the first form to the second.

## Main results

* `Checks.FramedLinkBands.exists_bands`: the thin annuli along two framed links are isotopic
  exactly when the framed links have the same class.
* `Checks.FramedLinkBands.skeinClass_eq_iff`: two framed links of `ℝ³` have the same class exactly
  when they are isotopic after a renumbering and a reversal of some components.
-/

open Knot
open scoped Manifold

namespace Checks.FramedLinkBands

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The union of the bands of half-width `w` along a framed link. -/
theorem coe_bandLink (K : FramedLink F n) {w : ℝ} (hw : 0 < w)
    (h : Skein.IsBandFamily 𝓘(ℝ, F) (K.bandOfWidth w)) :
    (K.bandLink w h : Set F) =
      {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ K.toFun i t + a • K.framing i t = x} := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, 2 * Real.pi * s, w * t,
      by simpa [abs_mul, abs_of_pos hw] using mul_le_of_le_one_right hw.le ht, rfl⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    refine ⟨i, t / (2 * Real.pi), a / w, by rwa [abs_div, abs_of_pos hw, div_le_one hw], ?_⟩
    rw [FramedLink.bandOfWidth, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_div_cancel₀ _ hw.ne']

/-- For every small `w > 0` the points at distance at most `w` from the framed links `K` and `K'`,
measured along their fields, form unions of annuli, and these are isotopic exactly when `K` and
`K'` have the same class. -/
theorem exists_bands (K K' : FramedLink F n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℝ, 0 < w → w ≤ δ → ∃ B B' : Skein.FramedLink 𝓘(ℝ, F) F,
      (B : Set F) =
        {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ K.toFun i t + a • K.framing i t = x} ∧
      (B' : Set F) =
        {x | ∃ (i : Fin n) (t a : ℝ), |a| ≤ w ∧ K'.toFun i t + a • K'.framing i t = x} ∧
      (B.IsotopicB B' ↔ K.skeinClass = K'.skeinClass) := by
  obtain ⟨δ, hδ, h⟩ := K.exists_pos_isBandFamily
  obtain ⟨δ', hδ', h'⟩ := K'.exists_pos_isBandFamily
  refine ⟨min δ δ', lt_min hδ hδ', fun w hw hwδ => ?_⟩
  have hb := h w hw (hwδ.trans (min_le_left _ _))
  have hb' := h' w hw (hwδ.trans (min_le_right _ _))
  refine ⟨K.bandLink w hb, K'.bandLink w hb', coe_bandLink K hw hb, coe_bandLink K' hw hb', ?_⟩
  rw [K.skeinClass_eq hw hb, K'.skeinClass_eq hw hb']
  exact ⟨fun h => Quotient.sound h, fun h => Quotient.exact h⟩

/-- Two framed links of `ℝ³` have the same class exactly when the first, after a renumbering and a
reversal of some components, is isotopic to the second. -/
theorem skeinClass_eq_iff {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} :
    K.skeinClass = K'.skeinClass ↔ ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
      (K₁ : FramedLink (EuclideanSpace ℝ (Fin 3)) n),
      (∀ i t, K₁.toFun i t = K.toFun (σ i) (Link.flip (ε i) t)) ∧
        (∀ i t, K₁.framing i t = K.framing (σ i) (Link.flip (ε i) t)) ∧ K₁.IsotopicB K' := by
  rw [SharedLemmasB.FramedLinks.skeinClass_eq_iff]
  refine exists_congr fun σ => exists_congr fun ε =>
    ⟨fun hK => ⟨_, fun _ _ => rfl, fun _ _ => rfl, hK⟩, ?_⟩
  rintro ⟨K₁, hc, hf, hK⟩
  have e₁ : SharedLemmasB.FramedLinks.reorient (K.reindex σ) ε = K₁ := by
    obtain ⟨L₁, f₁, _, _, _⟩ := K₁
    have hL : ((K.reindex σ).toLink.reorient ε) = L₁ := Link.ext fun i t => (hc i t).symm
    have hf₁ : (fun i t => K.framing (σ i) (Link.flip (ε i) t)) = f₁ :=
      funext fun i => funext fun t => (hf i t).symm
    subst hL hf₁
    rfl
  rwa [e₁]

end Checks.FramedLinkBands
