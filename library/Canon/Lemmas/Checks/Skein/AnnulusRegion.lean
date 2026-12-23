/-
The annulus of the framed Homfly skein is the product of a circle and an interval.
-/
import Canon.Lemmas.Homfly.AnnulusStack
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The round annulus as a product

The source takes the skein of the annulus `S¹ × I`.  The library takes that of the part
`1 ≤ |w| ≤ 2` of the plane.  The map `(z, t) ↦ (1 + t) z` is a homeomorphism from the first onto
the second, with the two boundary circles at `t = 0` and `t = 1` and with the rest of `S¹ × I` in
the interior, where the diagrams lie.

## Main results

* `Checks.AnnulusRegion.exists_homeomorph`: the homeomorphism.
* `Checks.AnnulusRegion.mem_interior_iff`: its values in the interior.
-/

open Set Metric Homfly.Annulus

open scoped unitInterval

noncomputable section

namespace Checks.AnnulusRegion

/-- The point `(1 + t) z` has distance `1 + t` from `0`. -/
theorem norm_stretch (z : Circle) (t : I) : ‖(1 + (t : ℝ) : ℂ) * z‖ = 1 + t := by
  rw [norm_mul, Circle.norm_coe, mul_one]
  have h : (1 + (t : ℝ) : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.1])]

/-- **The annulus is `S¹ × I`**: the map `(z, t) ↦ (1 + t) z` is a homeomorphism from the product
of the unit circle with the unit interval onto the round annulus. -/
theorem exists_homeomorph :
    ∃ e : Circle × I ≃ₜ region, ∀ z t, (e (z, t) : ℂ) = (1 + (t : ℝ)) * z := by
  let f : Circle × I → region := fun p => ⟨(1 + (p.2 : ℝ)) * p.1, by
    rw [region, mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, norm_stretch]
    exact ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hinj : Function.Injective f := fun p q h => by
    have h' := congrArg Subtype.val h
    have ht : p.2 = q.2 := Subtype.ext (by
      have := congrArg norm h'
      simpa only [f, norm_stretch, add_right_inj] using this)
    refine Prod.ext (Circle.ext ?_) ht
    have h0 : (1 + (q.2 : ℝ) : ℂ) ≠ 0 := fun h0 => by
      have := norm_stretch 1 q.2
      rw [h0, zero_mul, norm_zero] at this
      linarith [q.2.2.1]
    simp only [f, ht] at h'
    exact mul_left_cancel₀ h0 h'
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨h2, h1⟩ := w.2
    rw [mem_closedBall_zero_iff] at h2
    rw [mem_ball_zero_iff, not_lt] at h1
    have h0 : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      linarith
    refine ⟨(⟨w / ‖(w : ℂ)‖, ?_⟩, ⟨‖(w : ℂ)‖ - 1, by linarith, by linarith⟩), Subtype.ext ?_⟩
    · exact mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)])
    · change (1 + ((‖(w : ℂ)‖ - 1 : ℝ) : ℂ)) * ((w : ℂ) / ‖(w : ℂ)‖) = w
      push_cast
      rw [add_sub_cancel, mul_div_cancel₀ _ h0]
  have : CompactSpace (Circle × I) := inferInstance
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun _ _ => rfl⟩

/-- The homeomorphism sends a point to the interior of the annulus exactly when its height is
neither `0` nor `1`. -/
theorem mem_interior_iff (z : Circle) (t : I) :
    (1 + (t : ℝ) : ℂ) * z ∈ interior region ↔ t ≠ 0 ∧ t ≠ 1 := by
  rw [mem_interior_region, norm_stretch, ← unitInterval.pos_iff_ne_zero,
    ← unitInterval.lt_one_iff_ne_one, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe, Icc.coe_zero,
    Icc.coe_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end Checks.AnnulusRegion

end
