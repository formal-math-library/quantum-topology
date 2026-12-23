/-
Staged loops of swings from rests with bumped events.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Assembly
import Canon.FoamCategories.Ball.Proofs.StagedLoops.BumpedMove
import Canon.FoamCategories.Ball.Proofs.StagedLoops.KinkStep
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Rest.Exists
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Steps
import Canon.Lemmas.FloerLinks.Sweep.Proofs.ClosureLoops

/-!
# Staged loops

A closed braid is drawn at a rest.  So it has a staged loop of swings once the levels of the
double points of a rest have bumped steps: at a turn the step adds or removes a kink, at a
critical point a bigon.

## Main results

* `FloerLinks.Sweep.hasStagedLoops_of`: **staged loops** from the steps at double points.
-/

noncomputable section

open GlFoam GlFoam.BraidDrawing FoamCat FoamCat.DrawingCode Knot Set
open FloerLinks.SphereLoops
open scoped Manifold ContDiff

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N n : ℕ} {k : Type} [CommRing k]

/-- **Staged loops** from the bumped steps at the double points of the rests. -/
theorem hasStagedLoops_of (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hdouble : ∀ {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ : ℝ},
      IsSweepRest L M i a b ρ c θ₁ θ₂ → ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      ∀ {α P : Type} [Finite P] {A : α → Fin n × ℝ} {T : P → Fin n × ℝ},
      IsRestPlaces M i a b A T → ∀ {j : Fin n} {θ t₀ : ℝ}, OffArc i a b j θ →
      IsDouble M (M j θ) → level M c σ j θ = t₀ → (∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) →
      HasBumpedStep N k M i ρ c σ t₀ (M j θ 0) A T) :
    HasStagedLoops N n k := by
  intro r w f B hB c₀ hc₀
  obtain ⟨L, M, i, a, b, ρ, c, θ₁, θ₂, h, hR, hd, hnode⟩ := exists_sweepRest hB hc₀
  have hu : (diagram w).IsUncoloured := fun _ => rfl
  have ha : CrossingsApart (diagram w) := crossingsApart_closure
  obtain ⟨g, hg⟩ := hR.exists_stagedLoop (N := N) (k := k) hN ⟨diagram w, h, hu, ha, hd⟩
    fun hσ _ hQ hQeq _ hAT t₀ hev hT =>
      hR.exists_step_of_bumpedSteps hN hσ hQ hQeq hAT t₀ hev hT
        (fun _ hθ e => hR.exists_bump_of_turn hN hmaps hσ hθ e hAT)
        fun _ _ hoff hs hl => hs.elim
          (fun hcrit => hR.exists_bump_of_crit hN hmaps hσ hAT hoff hcrit hl hT)
          fun hdbl => hdouble hR hσ hAT hoff hdbl hl hT
  exact ⟨L, M, i, a, b, ρ, h, hu, ha, hd, hR.turned, hR.radius, hR.cycled, hnode, g, hg⟩

end FloerLinks.Sweep
