/-
The classes of traces of surgeries on the sphere with result the sphere.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.MirrorTrace
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SphereTubesClass

/-!
# Classes of traces with result the sphere

Up to twist classes all traces of surgeries on the sphere with result the sphere are multiples of
one class, that of the trace of the unit circle with framing one.

## Main results

* `BordismPresentation.Signature.exists_delta_traceFilling_map_mem_sup_zmultiples`.
-/

open scoped Manifold ContDiff
open Set Function Canon Canon.CircleSurgery
open Canon.Link.IsOpenTubeFamily (sphereTube)

noncomputable section

namespace BordismPresentation.Signature

open Filling

/-- **One class generates the classes of traces with result the sphere**, modulo twist classes. -/
theorem exists_delta_traceFilling_map_mem_sup_zmultiples :
    ∃ e₁ : BordismB.BordismGroup 4, ∀ {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier]
      {ι : Type} {τ : ι → Circle × ℂ → (BordismB.ClosedOrientedManifold.sphere 3).carrier}
          {σ : ι → Circle × ℂ → N.carrier}
      {ψ : (BordismB.ClosedOrientedManifold.sphere 3).carrier → N.carrier}
      (g : IsFramedSurgeryGluing (BordismB.ClosedOrientedManifold.sphere 3).toOther.orientation
          N.toOther.orientation τ σ ψ)
      (e : N.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (BordismB.ClosedOrientedManifold.sphere 3).carrier)
      (he : N.orientation.Preserves (BordismB.ClosedOrientedManifold.sphere 3).orientation e),
      ((traceFilling g).map e he).delta ball ∈
        twistClasses ⊔ AddSubgroup.zmultiples e₁ := by
  obtain ⟨C₁, C₀, σ₁, σ₀, p₁, p₀, g₁, g₀, hC₁, hC₀, hsum⟩ :=
    exists_delta_unknotTrace_add_mem_twistClasses true
  refine ⟨(traceFilling g₁).delta ball, fun g e he =>
    delta_traceFilling_map_mem_of_le le_sup_left (fun b C σ p g hC => ?_) g e he⟩
  have h₁ : (traceFilling g₁).delta ball ∈
      twistClasses ⊔ AddSubgroup.zmultiples ((traceFilling g₁).delta ball) :=
    AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  cases b
  · have h := delta_unknotTrace_sub_mem_twistClasses hC hC₀ g g₀
    rw [show (traceFilling g).delta ball = (traceFilling g).delta ball -
        (traceFilling g₀).delta ball + ((traceFilling g₁).delta ball +
        (traceFilling g₀).delta ball) - (traceFilling g₁).delta ball by abel]
    exact sub_mem (AddSubgroup.mem_sup_left (add_mem h hsum)) h₁
  · have h := delta_unknotTrace_sub_mem_twistClasses hC hC₁ g g₁
    rw [show (traceFilling g).delta ball = (traceFilling g).delta ball -
        (traceFilling g₁).delta ball + (traceFilling g₁).delta ball by abel]
    exact add_mem (AddSubgroup.mem_sup_left h) h₁

end BordismPresentation.Signature

end
