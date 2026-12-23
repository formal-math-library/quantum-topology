/-
The image of a smoothing of a node.
-/
import Canon.Lemmas.BareCurves.Node.NeckChart
import Canon.Lemmas.BareCurves.Node.SheetCharts

/-!
# The image of a smoothing

A smoothing of a node is a map of the old surface.  Its image consists of three parts: off the node
it is that of a surface with tails, over a ring it is that of the sheets with their tails, and near
the node it is a quadric.

## Main result

* `BareCurves.HasSheets.mem_image_path_iff`
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {ε : Fin n → ℂ}

/-- The points of a smoothing are those of the surface with tails off the node, of its sheets with
their tails, and of the neck. -/
theorem HasSheets.mem_image_path_iff (h : HasSheets J' i t₀ u φ U Ω κ) {t : ℝ} {T : Series × Series}
    {w path : S → X} (hw : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → φ t (w (κ k a)) 0 = a) {r m ρ s : ℝ}
    {A C V B : Series} (hV : ‖V - monomial 0‖ ≤ 1 / 2) (hρ : 0 < ρ) (hr : |r| < ρ ^ 2)
    (hs0 : 0 ≤ s) (hs : s + |m| + ρ ≤ 1 / 2) (hrs : |r| ≤ s ^ 2)
    (h1 : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 3 / 4 → |r| ≤ ρ * ‖a‖ → (t, path (κ k a)) ∈ U ∧
      ‖φ t (path (κ k a)) 0‖ < 1 ∧
      neckChart m A C V B (φ t (path (κ k a))) = ![a - r / a, ε k * (a + r / a), 0])
    (h2 : ∀ k, ∀ a ∈ Ω, 1 / 2 ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → ∃ b ∈ Ω, |r| < ρ * ‖b‖ ∧
      (t, path (κ k b)) ∈ U ∧ φ t (path (κ k b)) = φ t (w (κ k a)) + cutTail (ε k) T a)
    (h3 : ∀ k, ∀ b ∈ Ω, 3 / 4 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → ∃ a ∈ Ω, 1 / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 ∧
      (t, path (κ k b)) ∈ U ∧ φ t (path (κ k b)) = φ t (w (κ k a)) + cutTail (ε k) T a)
    (h4 : ∀ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → path p = w p) (z : X) :
    z ∈ path '' {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| ≤ ‖a‖ ^ 2} ↔
      (∃ p, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) ∧ z = w p) ∨
      (∃ k, ∃ a ∈ Ω, 1 / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 ∧ (t, z) ∈ U ∧
        φ t z = φ t (w (κ k a)) + cutTail (ε k) T a) ∨
      ∃ k, ∃ a ∈ Ω, |r| ≤ ‖a‖ ^ 2 ∧ ‖a‖ ≤ 3 / 4 ∧ (t, z) ∈ U ∧ ‖φ t z 0‖ < 1 ∧
        neckChart m A C V B (φ t z) = ![a - r / a, ε k * (a + r / a), 0] := by
  have hm := abs_nonneg m
  have hle {a : ℂ} (ha : |r| ≤ ‖a‖ ^ 2) : |r| ≤ ρ * ‖a‖ := by
    rcases le_total ‖a‖ ρ with h5 | h5
    · nlinarith [norm_nonneg a]
    · nlinarith
  constructor
  · rintro ⟨p, hp, rfl⟩
    by_cases hpo : ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a
    · exact .inl ⟨p, hpo, h4 p hpo⟩
    push Not at hpo
    obtain ⟨k, b, hb, hb', rfl⟩ := hpo
    rcases le_total ‖b‖ (3 / 4) with h5 | h5
    · have h6 := hp k b hb rfl
      exact .inr (.inr ⟨k, b, hb, h6, h5, h1 k b hb h5 (hle h6)⟩)
    · obtain ⟨a, ha, h6, h7, h8⟩ := h3 k b hb h5 hb'
      exact .inr (.inl ⟨k, a, ha, h6, h7, h8⟩)
  · rintro (⟨p, hp, rfl⟩ | ⟨k, a, ha, ha1, ha2, hz, hz'⟩ | ⟨k, a, ha, ha1, ha2, hz, hz', hz''⟩)
    · refine ⟨p, fun k a ha hpa => ?_, h4 p hp⟩
      have h5 : 7 / 4 < ‖a‖ := not_le.1 fun h => hp k a ha h hpa
      nlinarith
    · obtain ⟨b, hb, hb1, hb2, hb3⟩ := h2 k a ha ha1 ha2
      refine ⟨κ k b, fun l a' ha' he => ?_, h.isFlatChart.injOn t hb2 hz (hb3.trans hz'.symm)⟩
      obtain ⟨rfl, rfl⟩ := h.eq_and_eq hb ha' he
      rcases le_total ‖b‖ (3 / 4) with h5 | h5
      · obtain ⟨-, -, h6⟩ := h1 k b hb h5 hb1.le
        have h7 : a - m = b - r / b := by
          have h8 := congrFun h6 0
          rw [hb3] at h8
          simpa [neckChart, cutTail, hw k a ha ha2] using h8
        have hb0 : 0 < ‖b‖ := pos_of_mul_pos_right ((abs_nonneg r).trans_lt hb1) hρ.le
        have h8 : ‖a‖ ≤ |m| + ‖b‖ + |r| / ‖b‖ := by
          rw [show a = m + b - r / b by linear_combination h7]
          refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
          rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h9 : |r| / ‖b‖ < ρ := (div_lt_iff₀ hb0).2 hb1
        have h10 : s ≤ ‖b‖ := by linarith
        nlinarith
      · nlinarith
    · refine ⟨κ k a, fun l a' ha' he => ?_, ?_⟩
      · obtain ⟨rfl, rfl⟩ := h.eq_and_eq ha ha' he
        exact ha1
      · obtain ⟨h5, h6, h7⟩ := h1 k a ha ha2 (hle ha1)
        exact h.isFlatChart.injOn t h5 hz (eq_of_neckChart_eq (inner_ne_zero hV h6.le)
          (inner_ne_zero hV hz'.le) (h7.trans hz''.symm))

end BareCurves
