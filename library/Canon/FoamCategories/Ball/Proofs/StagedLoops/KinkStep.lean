/-
The bumped step at a turn.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.BumpedMove
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Kink

/-!
# The step at a turn

The positions bumped at a turn differ at the two ends by a kink in a disc about the vertex of the
bend.  The rest is outside this disc, so the marks and the tracked points on it are carried
across the move.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_bump_of_turn`: **the bumped step at a turn.**
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (vertProj)
open Diagram.PlaneDiagram (InArc)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep.IsSweepRest

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}
  {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}

/-- **The bumped step at a turn.**  All places on the rest are carried from one side of the turn
to the other. -/
theorem exists_bump_of_turn (h : IsSweepRest L M i a b ρ c θ₁ θ₂) (hN : 2 ≤ N)
    (hmaps : MovePlacement.HasMoveMaps N) (hσ : σ = 1 ∨ σ = -1) {θ₀ t₀ : ℝ}
    (hθ₀ : θ₀ = θ₁ ∨ θ₀ = θ₂) (ht₀ : t₀ = M i θ₀ 0) {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (hAT : IsRestPlaces M i a b A T) : HasBumpedStep N k M i ρ c σ t₀ t₀ A T := by
  subst ht₀
  obtain ⟨β, hβ, hβ₀, R, lo, hi, δ, -, -, -, -, -, -, hδ, hout, hdisc, hkink⟩ :=
    h.exists_turnKink hσ hθ₀
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), |η| < δ :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ)
  refine h.hasBumpedStep_of_move (p := !₂[M i θ₀ 0, 0]) (r := R) (na := 1) (I := fun _ => i) hN
    hmaps hσ (fun _ _ _ => rfl) (fun j θ hoff _ hl => absurd hl fun e => ?_) hAT hβ hβ₀
    (fun x => hout _ _ (hAT.1 x).1) (fun x => hout _ _ (hAT.2 x).1) ?_ ?_
  · have h₁ := h.two_lt_abs_turn hθ₀
    rw [← e] at h₁
    linarith [h.abs_level_le hσ hoff]
  · filter_upwards [hsmall] with η hη hne K D hK hD
    obtain ⟨v, t, hk⟩ := hkink η hne hη (K 0) (K 1) (D 0) (D 1)
      (fun j θ => by simpa using hK 0 j θ) (fun j θ => by simpa using hK 1 j θ) (hD 0) (hD 1)
    refine ⟨fun _ => lo, fun _ => hi, ?_⟩
    convert isMoveArcs_of_addsKink_or hk using 1
    exact funext fun e => by fin_cases e <;> rfl
  · filter_upwards [hsmall] with η hη _ u hu j θ hor
    have h₁ : |u| < δ := hu.trans_lt hη
    have h₂ : |-η| < δ := by rwa [abs_neg]
    have hnot : ¬ InArc i lo hi j θ := fun hin => by
      rcases hor with hor | hor <;> refine hor (Metric.mem_closedBall.2 ?_)
      exacts [((hdisc u h₁ j θ).2.1.2 hin).le, ((hdisc (-η) h₂ j θ).2.1.2 hin).le]
    rw [(hdisc u h₁ j θ).2.2 hnot, (hdisc (-η) h₂ j θ).2.2 hnot]

end FloerLinks.Sweep.IsSweepRest

end
