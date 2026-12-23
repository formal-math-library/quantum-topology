import Canon.Lemmas.Braid.ConfLoop

/-!
# Radial translations of loops of configurations

* `Braid.ConfHomotopic.add_const`: translating the radii of all strands of a loop of
  configurations by one constant gives a homotopic loop, as long as the radii stay positive.
-/

namespace Braid

variable {A : Type*}

/-- Translating the radii of a loop of configurations by a constant `d` for which the radii stay
positive gives a homotopic loop: the segment between the two loops translates by the constants
between `0` and `d`, and the strands keep their radial and vertical distances. -/
theorem ConfHomotopic.add_const {π : Equiv.Perm A} {r z : A → ℝ → ℝ} (h : IsConfLoop π r z)
    {d : ℝ} (hd : ∀ a θ, 0 < r a θ + d) :
    ConfHomotopic π r z (fun a θ => r a θ + d) z := by
  refine ConfHomotopic.of_pattern h (fun a => (h.contDiff_r a).add contDiff_const) h.contDiff_z
    hd (fun a θ => by simp only [h.shift_r]) h.shift_z fun θ a b hab => ?_
  rcases h.ne_or_ne θ hab with hr | hz
  · refine Or.inl ?_
    have e : (r a θ - r b θ) * (r a θ + d - (r b θ + d)) = (r a θ - r b θ) * (r a θ - r b θ) := by
      ring
    rw [e]
    exact mul_self_pos.2 (sub_ne_zero.2 hr)
  · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 hz))

end Braid
