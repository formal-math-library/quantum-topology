/-
The local steps of the sweep from its bumped events.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Localise
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Sweep

/-!
# Steps at the special levels

A special level is that of a turn or lies between `-3/2` and `3/2`, and then all that is special
at it lies over one point.  So a bumped step over that place gives the step across the level.

## Main definitions

* `FloerLinks.Sweep.HasBumpedStep`: a bump at a place whose lifts up and down are carried.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_step_of_bumpedSteps`: the step at each special level.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable (N : ℕ) (k : Type) [CommRing k] {n : ℕ} {α P : Type*}

/-- A bump at the place `z₀` whose small lifts down and up of the position of level `t₀` differ by
a carried step. -/
def HasBumpedStep (M : Link (𝓡 3) Space n) (i : Fin n) (ρ : ℝ → ℝ) (c σ t₀ z₀ : ℝ)
    (A : α → Fin n × ℝ) (T : P → Fin n × ℝ) : Prop :=
  ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ 0 < β z₀ ∧ ∀ {Q : ℝ × ℝ → Link (𝓡 3) Space n}
    (hQ : Link.IsLinkFamily Q), (∀ v j θ, Q v j θ =
      sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + v.1 * β z + v.2) j θ) →
    ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 → IsCarriedBetween N k
      (Link.Isotopy.alongTo hQ (rfl : Q (-η, 0) = Q (-η, 0)) (rfl : Q (η, 0) = Q (η, 0))) A A T T

variable {N k} {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}

/-- **The levels of the rest** lie between `-3/2` and `3/2`. -/
theorem IsSweepRest.abs_level_le (h : IsSweepRest L M i a b ρ c θ₁ θ₂) (hσ : σ = 1 ∨ σ = -1)
    {j : Fin n} {θ : ℝ} (hoff : OffArc i a b j θ) : |level M c σ j θ| ≤ 3 / 2 := by
  have h0 := abs_le.1 (h.abs_coord_le_one hoff 0)
  have h1 := abs_le.1 (h.abs_coord_le_one hoff 1)
  have hc := h.le_half
  have hp := h.pos
  rw [abs_le, level]
  rcases hσ with rfl | rfl <;> constructor <;> nlinarith

/-- **The step at each special level** from the bumped steps at turns and over critical and double
points of the rest. -/
theorem IsSweepRest.exists_step_of_bumpedSteps (h : IsSweepRest L M i a b ρ c θ₁ θ₂) (hN : 2 ≤ N)
    (hσ : σ = 1 ∨ σ = -1) {Q : ℝ → Link (𝓡 3) Space n} (hQ : Link.IsLinkFamily Q)
    (hQeq : ∀ t j θ, Q t j θ = sweptCurve M i ρ σ (sideLine c σ t) j θ) [Finite P]
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T) (t₀ : ℝ)
    (hev : t₀ = M i θ₁ 0 ∨ t₀ = M i θ₂ 0 ∨ ∃ j θ, OffArc i a b j θ ∧
      (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) ∧ level M c σ j θ = t₀)
    (hT : ∀ p, level M c σ (T p).1 (T p).2 ≠ t₀)
    (hturn : ∀ θ, θ = θ₁ ∨ θ = θ₂ → t₀ = M i θ 0 → HasBumpedStep N k M i ρ c σ t₀ t₀ A T)
    (hrest : ∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
      level M c σ j θ = t₀ → HasBumpedStep N k M i ρ c σ t₀ (M j θ 0) A T) :
    ∃ δ > 0, ∀ t t', t₀ - δ < t → t < t₀ → t₀ < t' → t' < t₀ + δ →
      IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q t = Q t) (rfl : Q t' = Q t'))
        A A T T := by
  obtain ⟨hf₁, hf₂⟩ := h.turn_far
  -- a turn and a point of the rest are never at one level
  have hexcl : ∀ θ, θ = θ₁ ∨ θ = θ₂ → ∀ j η, OffArc i a b j η →
      level M c σ j η ≠ M i θ 0 := fun θ hθ j η hoff e => by
    have := abs_le.1 (h.abs_level_le hσ hoff)
    rcases hθ with rfl | rfl <;> linarith [this.1, this.2]
  obtain ⟨z₀, hz, hspecial, hbump⟩ : ∃ z₀,
      (∀ θ, θ = θ₁ ∨ θ = θ₂ → M i θ 0 = t₀ → z₀ = t₀) ∧
      (∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
        level M c σ j θ = t₀ → M j θ 0 = z₀) ∧ HasBumpedStep N k M i ρ c σ t₀ z₀ A T := by
    by_cases hev' : ∃ θ, (θ = θ₁ ∨ θ = θ₂) ∧ t₀ = M i θ 0
    · obtain ⟨θ, hθ, e⟩ := hev'
      exact ⟨t₀, fun _ _ _ => rfl, fun j η hoff _ hl => absurd (hl.trans e) (hexcl θ hθ j η hoff),
        hturn θ hθ e⟩
    push Not at hev'
    obtain ⟨j, θ, hoff, hs, hl⟩ := (hev.resolve_left (hev' θ₁ (.inl rfl))).resolve_left
      (hev' θ₂ (.inr rfl))
    refine ⟨M j θ 0, fun θ' hθ' e => absurd e.symm (hev' θ' hθ'), fun j' θ' hoff' hs' hl' => ?_,
      hrest j θ hoff hs hl⟩
    exact congrArg Prod.fst (h.apart σ hσ j' θ' j θ hoff' hoff hs' hs (hl'.trans hl.symm))
  obtain ⟨β, hβ, hβ₀, hstep⟩ := hbump
  obtain ⟨Q₂, hQ₂, hQ₂eq⟩ := h.exists_sweptFamily (V := ℝ × ℝ)
    (r := fun v z => sideLine c σ t₀ z + v.1 * β z + v.2) (s := fun _ => σ)
    (by unfold sideLine; fun_prop) contDiff_const fun v z => one_le_norm_of_side hσ _
  obtain ⟨δ, hδ, hlocal⟩ := isCarriedBetween_of_bumped hN h hσ hz hspecial hβ hβ₀ hQ₂ hQ₂eq hAT.1
    (fun p => ⟨(hAT.2 p).1, (hAT.2 p).2,
      fun e => hT p ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 e)⟩) (hstep hQ₂ hQ₂eq)
  exact ⟨δ, hδ, fun t t' a₁ a₂ a₃ a₄ => hlocal t t' a₁ a₂ a₃ a₄ hQ hQeq⟩

end FloerLinks.Sweep
