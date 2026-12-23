/-
The winding number of a reversed loop.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingRules

/-!
# The winding number of a reversed loop

## Main results

* `EmbeddedContact.Ends.HasWinding.comp_neg`: a loop that is run through backwards winds as often,
  with the sign changed.
-/

namespace EmbeddedContact.Ends

variable {f : ℝ → ℂ} {W : ℤ}

/-- The winding number of a loop that is run through backwards. -/
theorem HasWinding.comp_neg (hf : HasWinding f 1 W) (hp : Function.Periodic f 1) :
    HasWinding (fun t => f (-t)) 1 (-W) := by
  obtain ⟨h0, φ, hφ, h1, h2⟩ := hf.comp_add_const hp 1 (-1)
  have h3 (t : ℝ) : f (-t) = f (1 - t + -1) := by rw [show 1 - t + -1 = -t by ring]
  refine ⟨fun t => (h3 t).trans_ne (h0 (1 - t)), fun t => φ (1 - t), by fun_prop, fun t => ?_, ?_⟩
  · simpa only [h3] using h1 (1 - t)
  simp only [Nat.cast_one, one_mul] at h2
  simp only [sub_self, sub_zero]
  push_cast
  linarith

end EmbeddedContact.Ends
