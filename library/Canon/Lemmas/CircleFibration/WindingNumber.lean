import Canon.Lemmas.Links2.Winding.Basic
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.FibersOverCircle

/-!
# The turns of a loop in the circle

The winding number of the class of a loop in the unit circle counts its turns: along the loop every
continuous choice of the angle grows by `2π` times this number, and the loop has the same winding
number about the origin of the plane.
-/

open scoped unitInterval Real

namespace Circle

variable {z : Circle} (γ : Path z z)

/-- **The degree of a loop in the circle.** Every continuous choice of the angle along the loop
grows by `2π` times its winding number. -/
theorem sub_eq_windingNumber_mul {θ : I → ℝ} (hθ : Continuous θ)
    (h : ∀ t, Circle.exp (θ t) = γ t) :
    θ 1 - θ 0 = (windingNumber z (.fromPath (.mk γ))).toAdd * (2 * π) := by
  rw [sub_eq_iff_eq_add', show windingNumber z _ = fundamentalGroupEquiv z _ from
    ofAdd_round_monodromy_exp z _]
  exact (fundamentalGroupEquiv_apply_eq_iff γ ⟨θ, hθ⟩ h _).1 rfl

/-- **The winding number of a loop** in the unit circle is the one about the origin in the plane. -/
theorem toAdd_windingNumber :
    ((windingNumber z (.fromPath (.mk γ))).toAdd : ℝ) =
      Published2.Winding.windingNumber 0 ⟨fun t => ⟨γ t, (γ t).coe_ne_zero⟩, by fun_prop⟩ := by
  obtain ⟨θ, hθ⟩ := Published2.Winding.exists_angle γ.toContinuousMap
  rw [Published2.Winding.windingNumber_eq_of_exp (l := fun t => θ t * Complex.I) (by fun_prop)
    fun t => by simpa using congrArg Subtype.val (hθ t)]
  have := sub_eq_windingNumber_mul γ θ.continuous hθ
  simp only [← sub_mul, ← Complex.ofReal_sub, Complex.im_ofReal_mul, Complex.I_im, mul_one, this]
  field_simp

end Circle
