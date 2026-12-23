/-
Rotating the circles of the solid cylinder.
-/
import Canon.BarNatan.CylinderCobordism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Rotating the circles about the axis of the solid cylinder

Every point of a circle about the origin is rotated by an angle that depends on the point.  If the
angle changes slowly, this is a bijection of the circle.  So one gets bijections of the solid
cylinder which move the levels and keep the radii.

## Main results

* `ComparisonTheorems.WehrliEmbedded.bijOn_sphere_of_lipschitz`: the circle.
* `ComparisonTheorems.WehrliEmbedded.bijOn_solidCylinder_of_lipschitz`: the cylinder.
-/

open Set Metric BarNatan.CylinderCobordism

namespace ComparisonTheorems.WehrliEmbedded

/-- Two angles rotate a point of the circle of radius `r` to points of distance at most `r` times
their difference. -/
theorem norm_mul_exp_sub_le (w : ℂ) (a b : ℝ) :
    ‖w * Complex.exp (a * Complex.I) - w * Complex.exp (b * Complex.I)‖ ≤ ‖w‖ * |a - b| := by
  have e : w * Complex.exp (a * Complex.I) - w * Complex.exp (b * Complex.I) =
      w * Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  rw [e, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le) (norm_nonneg _)

/-- **Rotating the points of a circle** by angles `a z` which change slowly is a bijection of the
circle. -/
theorem bijOn_sphere_of_lipschitz {r : ℝ} {a : ℂ → ℝ}
    (ha : ∀ z ∈ sphere (0 : ℂ) r, ∀ w ∈ sphere (0 : ℂ) r, r * |a z - a w| ≤ ‖z - w‖ / 2) :
    BijOn (fun z => z * Complex.exp (a z * Complex.I)) (sphere (0 : ℂ) r) (sphere (0 : ℂ) r) := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hz]
  · have h1 : ‖z - w‖ ≤ ‖z - w‖ / 2 := by
      refine le_trans (le_trans (le_of_eq ?_) (norm_mul_exp_sub_le w (a w) (a z))) ?_
      · dsimp only at h
        rw [← h, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [mem_sphere_zero_iff_norm.1 hw, abs_sub_comm]
        exact ha z hz w hw
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hmaps : MapsTo (fun z => w * Complex.exp ((-a z : ℝ) * Complex.I)) (sphere (0 : ℂ) r)
        (sphere (0 : ℂ) r) := fun z _ => by
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hw]
    have hcon : ContractingWith (1 / 2 : NNReal) (hmaps.restrict _ _ _) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      show dist (w * Complex.exp ((-a z : ℝ) * Complex.I))
        (w * Complex.exp ((-a z' : ℝ) * Complex.I)) ≤ _
      rw [dist_eq_norm]
      refine (norm_mul_exp_sub_le w _ _).trans ?_
      rw [mem_sphere_zero_iff_norm.1 hw, Subtype.dist_eq, dist_eq_norm]
      have h1 := ha z z.2 z' z'.2
      rw [show -a z - -a z' = -(a z - a z') by ring, abs_neg]
      push_cast
      linarith
    obtain ⟨z, hz, hfix, -⟩ := hcon.exists_fixedPoint' isClosed_sphere.isComplete hmaps hw
      (edist_ne_top _ _)
    refine ⟨z, hz, ?_⟩
    have h1 : w * Complex.exp ((-a z : ℝ) * Complex.I) = z := hfix
    show z * Complex.exp (a z * Complex.I) = w
    nth_rewrite 1 [← h1]
    rw [mul_assoc, ← Complex.exp_add]
    have e : ((-a z : ℝ) : ℂ) * Complex.I + a z * Complex.I = 0 := by push_cast; ring
    rw [e, Complex.exp_zero, mul_one]

/-- **Rotating the circles of the solid cylinder.**  The levels are moved, for each radius `r`, by a
bijection `φ r` of the unit interval, and the points are rotated by angles which change slowly on
the circles about the axis. -/
theorem bijOn_solidCylinder_of_lipschitz {φ : ℝ → ℝ → ℝ} {a : ℂ × ℝ → ℝ}
    (hφ : ∀ r ∈ Icc (0 : ℝ) 1, BijOn (φ r) (Icc 0 1) (Icc 0 1))
    (ha : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ sphere (0 : ℂ) r,
      ∀ w ∈ sphere (0 : ℂ) r, r * |a (z, t) - a (w, t)| ≤ ‖z - w‖ / 2) :
    BijOn (fun q : ℂ × ℝ => (q.1 * Complex.exp (a q * Complex.I), φ ‖q.1‖ q.2)) solidCylinder
      solidCylinder := by
  have hn : ∀ q : ℂ × ℝ, ‖q.1 * Complex.exp (a q * Complex.I)‖ = ‖q.1‖ := fun q => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hr : ∀ q ∈ solidCylinder, ‖q.1‖ ∈ Icc (0 : ℝ) 1 := fun q hq =>
    ⟨norm_nonneg _, mem_closedBall_zero_iff.1 hq.1⟩
  refine ⟨fun q hq => ⟨?_, (hφ _ (hr q hq)).mapsTo hq.2⟩, fun q hq q' hq' h => ?_, fun q hq => ?_⟩
  · rw [mem_closedBall_zero_iff, hn]
    exact (hr q hq).2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 : ‖q.1‖ = ‖q'.1‖ := by rw [← hn q, ← hn q', h1]
    rw [← h3] at h2
    have h4 : q.2 = q'.2 := (hφ _ (hr q hq)).injOn hq.2 hq'.2 h2
    refine Prod.ext ?_ h4
    have h5 := (bijOn_sphere_of_lipschitz (a := fun z => a (z, q.2))
      (ha _ (hr q hq) q.2 hq.2)).injOn
    refine h5 (mem_sphere_zero_iff_norm.2 rfl) (mem_sphere_zero_iff_norm.2 h3.symm) ?_
    show q.1 * Complex.exp (a (q.1, q.2) * Complex.I) =
      q'.1 * Complex.exp (a (q'.1, q.2) * Complex.I)
    rw [h1, h4]
  · obtain ⟨t, ht, ht'⟩ := (hφ _ (hr q hq)).surjOn hq.2
    obtain ⟨z, hz, hz'⟩ := (bijOn_sphere_of_lipschitz (a := fun z => a (z, t))
      (ha _ (hr q hq) t ht)).surjOn (mem_sphere_zero_iff_norm.2 (rfl : ‖q.1‖ = ‖q.1‖))
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    refine ⟨(z, t), ⟨mem_closedBall_zero_iff.2 (hz1.trans_le (hr q hq).2), ht⟩, Prod.ext hz' ?_⟩
    show φ ‖z‖ t = q.2
    rw [hz1, ht']

end ComparisonTheorems.WehrliEmbedded
