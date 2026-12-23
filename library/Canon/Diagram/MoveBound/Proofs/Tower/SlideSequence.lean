/-
Boundedly many slides in a row.
-/
import Canon.Lemmas.Reidemeister.Polygon

/-!
# Boundedly many slides

## Main definitions

* `LowDimensionalTopology.Tower.SlidesWithin`: two configurations are joined by at most `S` slides.

## Main results

* `LowDimensionalTopology.Tower.SlidesWithin.trans`, `LowDimensionalTopology.Tower.SlidesWithin.symm`.
* `LowDimensionalTopology.Tower.SlidesWithin.exists_fin`: the slides as a finite sequence.
-/

open Reidemeister

namespace LowDimensionalTopology.Tower

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι] {next : ι → ι}
  {S T : ℕ} {u v w : ι → E}

/-- The configurations `v` and `w` are joined by at most `S` slides. -/
def SlidesWithin (next : ι → ι) (S : ℕ) (v w : ι → E) : Prop :=
  ∃ S' ≤ S, ∃ γ : ℕ → ι → E, γ 0 = v ∧ γ S' = w ∧ ∀ i < S', Slide next (γ i) (γ (i + 1))

/-- No slide is needed from a configuration to itself. -/
theorem SlidesWithin.refl (next : ι → ι) (v : ι → E) : SlidesWithin next 0 v v :=
  ⟨0, le_rfl, fun _ => v, rfl, rfl, fun i hi => absurd hi i.not_lt_zero⟩

/-- One slide. -/
theorem SlidesWithin.single (h : Slide next v w) : SlidesWithin next 1 v w :=
  ⟨1, le_rfl, fun i => if i = 0 then v else w, rfl, rfl, fun i hi => by
    obtain rfl : i = 0 := by omega
    simpa using h⟩

/-- A larger bound is a bound. -/
theorem SlidesWithin.mono (h : SlidesWithin next S v w) (hST : S ≤ T) :
    SlidesWithin next T v w :=
  let ⟨S', hS', hγ⟩ := h
  ⟨S', hS'.trans hST, hγ⟩

/-- Slides run backwards. -/
theorem SlidesWithin.symm (h : SlidesWithin next S v w) : SlidesWithin next S w v := by
  obtain ⟨S', hS', γ, h0, h1, hγ⟩ := h
  refine ⟨S', hS', fun i => γ (S' - i), by simpa using h1, by simpa using h0, fun i hi => ?_⟩
  have h := hγ (S' - (i + 1)) (by omega)
  rw [show S' - (i + 1) + 1 = S' - i by omega] at h
  exact h.symm

/-- Sequences of slides in a row. -/
theorem SlidesWithin.trans (h : SlidesWithin next S u v) (h' : SlidesWithin next T v w) :
    SlidesWithin next (S + T) u w := by
  obtain ⟨S', hS', γ, h0, h1, hγ⟩ := h
  obtain ⟨T', hT', δ, k0, k1, hδ⟩ := h'
  refine ⟨S' + T', add_le_add hS' hT', fun i => if i ≤ S' then γ i else δ (i - S'),
    by simpa using h0, ?_, fun i hi => ?_⟩
  · rcases T'.eq_zero_or_pos with rfl | hT
    · simpa [h1, ← k1] using k0.symm
    · simp [show ¬ S' + T' ≤ S' by omega, k1]
  · rcases lt_trichotomy i S' with hiS | rfl | hiS
    · simpa [hiS.le, show i + 1 ≤ S' by omega] using hγ i hiS
    · simpa [h1, ← k0] using hδ 0 (by omega)
    · have h := hδ (i - S') (by omega)
      rw [show i - S' + 1 = i + 1 - S' by omega] at h
      simpa [show ¬ i ≤ S' by omega, show ¬ i + 1 ≤ S' by omega] using h

/-- The slides as a finite sequence. -/
theorem SlidesWithin.exists_fin (h : SlidesWithin next S v w) :
    ∃ (T : ℕ) (u : Fin (T + 1) → ι → E), T ≤ S ∧ u 0 = v ∧ u (Fin.last T) = w ∧
      ∀ i : Fin T, Slide next (u i.castSucc) (u i.succ) := by
  obtain ⟨T, hT, γ, h0, h1, hγ⟩ := h
  exact ⟨T, fun i => γ i, hT, h0, h1, fun i => hγ i i.2⟩

end LowDimensionalTopology.Tower
