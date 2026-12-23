/-
The two smoothings of a crossing as curves in the disc, and the saddle between them as a surface in
the cylinder.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collared
import Canon.Lemmas.BarNatan.DiskCob3.Basic
import Canon.Lemmas.BarNatan.DiskCob3.CrossingFunction
import Canon.Lemmas.TopManifold.RegularZero

/-!
# The smoothings of a crossing and the saddle between them

The smoothings of a crossing, whose four darts are the points `BarNatan.circlePoints 4` of the unit
circle, are the zero sets of the functions `Re z² - c β(z)` for `c = 1` and for `c = -1`, where the
function `β` is positive near the centre of the disc and zero away from it.  When `c` runs from one
of these values to the other with the level, the zero set is a saddle.

## Main definitions

* `BarNatan.DiskCob3.crossing`: the two smoothings of a crossing.
* `BarNatan.DiskCob3.crossingCob`: the saddle from one to the other.
-/

open Set Metric Topology CategoryTheory
open scoped ContDiff

noncomputable section

namespace BarNatan

open CylinderCobordism (solidCylinder)

/-- The rays through four equally spaced points are the two diagonals. -/
theorem mem_rays_circlePoints_four {z : ℂ} : z ∈ rays (circlePoints 4) ↔ (z ^ 2).re = 0 := by
  have key : ∀ θ : ℝ, ((Circle.exp θ : ℂ) ^ 2).re = Real.cos (2 * θ) := fun θ => by
    rw [← Circle.coe_pow, ← Circle.exp_nsmul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      nsmul_eq_mul, Nat.cast_ofNat]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, h⟩
    rw [h, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, key]
    refine mul_eq_zero_of_right _ (Real.cos_eq_zero_iff.2 ⟨q, ?_⟩)
    rw [markAngle]
    push_cast
    ring
  · intro h
    rcases eq_or_ne z 0 with rfl | hz
    · exact ⟨_, ⟨0, rfl⟩, by simp⟩
    have hz' : z = ‖z‖ * (Circle.exp z.arg : ℂ) := by
      rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    rw [hz', mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, key] at h
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1
      ((mul_eq_zero.1 h).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hz)))
    have h4 : (0 : ℤ) ≤ n % 4 := Int.emod_nonneg _ four_ne_zero
    refine ⟨_, ⟨⟨(n % 4).toNat, by omega⟩, rfl⟩, hz'.trans
      (congrArg (fun u : Circle => (‖z‖ * u : ℂ)) (Circle.exp_eq_exp.2 ⟨n / 4, ?_⟩))⟩
    have h5 : ((n % 4).toNat : ℝ) = n - 4 * (n / 4 : ℤ) := by
      have h6 : ((n % 4).toNat : ℤ) = n - 4 * (n / 4) := by omega
      exact_mod_cast congrArg (Int.cast (R := ℝ)) h6
    rw [markAngle]
    simp only [h5]
    push_cast
    linear_combination hn / 2

namespace DiskCob3

/-- The number `c` for which the smoothing `b` of a crossing is the zero set of `Re z² - c β(z)`. -/
def crossingLevel (oddOver b : Bool) : ℝ := if oddOver = b then 1 else -1

theorem crossingLevel_ne_zero (oddOver b : Bool) : crossingLevel oddOver b ≠ 0 := by
  unfold crossingLevel
  split_ifs <;> norm_num

/-- The part of the zero set of `Re z² - c β(z)` in the closed unit disc is a smoothing. -/
theorem isSmoothing_crossing (oddOver b : Bool) : IsSmoothing (circlePoints 4)
    {z | ‖z‖ ≤ 1 ∧ crossingFun (crossingLevel oddOver b) z = 0} := by
  refine isSmoothing_of_radial (finite_circlePoints 4) (circlePoints_subset 4)
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (differentiable_crossingFun _).continuous continuous_const))
    (fun z hz => mem_closedBall_zero_iff.2 hz.1) ⟨3 / 4, by norm_num, fun z hz hz' => ?_⟩
    fun z hz hz1 => TopManifold.hasFlatChartAt_of_fderiv_ne_zero Complex.finrank_real_complex
      ((contDiff_crossingFun.comp (contDiff_prodMk_right _)).contDiffAt.of_le (by simp))
      (fderiv_crossingFun_ne_zero (crossingLevel_ne_zero oddOver b) hz.2) ?_
  · rw [mem_rays_circlePoints_four, ← crossingFun_of_lt hz]
    exact and_iff_right hz'
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz1] with w hw
    exact and_iff_right (le_of_lt hw)

/-- The two smoothings of a crossing, as curves in the unit disc.  The darts of the crossing are
four equally spaced points of the circle, numbered counterclockwise from `0` to `3`; `oddOver` tells
whether the strand through the darts `1` and `3` passes over, and `b` is `false` for the
`0`-smoothing and `true` for the `1`-smoothing.  The `0`-smoothing joins each dart of the upper
strand to the next dart clockwise, and the `1`-smoothing joins it to the next dart counterclockwise.
Two darts lie on one arc of the curve exactly when the abstract smoothing
`BarNatan.crossingSmoothing` joins them: `BarNatan.DiskCob3.mem_connectedComponentIn_crossing_iff`.

See more: bar-natan-tangles-cobordisms p.8
Convention: the darts are the points of argument (2q+1)π/4 of the unit circle; the curve is the zero set of Re z² - c β(z), where β is a smooth function that is positive near the centre and zero away from it and c is 1 if the darts 0 and 3 are joined, and -1 if the darts 0 and 1 are. -/
def crossing (oddOver b : Bool) : DiskCob3 (circlePoints 4) :=
  ⟨{z | ‖z‖ ≤ 1 ∧ crossingFun (crossingLevel oddOver b) z = 0}, isSmoothing_crossing oddOver b⟩

/-- The zero set of `Re z² - c β(z)`, where `c` runs with the level from the value for one smoothing
of a crossing to the value for the other, is a cobordism between the smoothings. -/
theorem isCobordism_crossing (oddOver b b' : Bool) :
    IsCobordism (crossing oddOver b) (crossing oddOver b')
      {p | p ∈ solidCylinder ∧
        crossingFun (ramp (crossingLevel oddOver b') (crossingLevel oddOver b) p.2) p.1 = 0} := by
  refine .of_radial ((isClosed_closedBall.prod isClosed_Icc).inter
    (isClosed_eq (contDiff_saddleFun _ _).continuous continuous_const)) (fun p hp => hp.1)
    ⟨1 / 3, by norm_num, fun z t ht ht' => ?_⟩ ⟨1 / 3, by norm_num, fun z t ht ht' => ?_⟩
    ⟨3 / 4, by norm_num, fun z t hz hz' ht ht' => ?_⟩
    fun p hp hp' => TopManifold.hasFlatChartAt_of_fderiv_ne_zero
      (by rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self])
      ((contDiff_saddleFun _ _).contDiffAt.of_le (by simp))
      (fderiv_saddleFun_ne_zero (crossingLevel_ne_zero _ _) (crossingLevel_ne_zero _ _) hp.2) ?_
  · change _ ∧ crossingFun (ramp _ _ t) z = 0 ↔ _
    rw [ramp_of_ge (by linarith), EmbeddedCob3.mem_solidCylinder]
    exact and_congr_left' (and_iff_left ⟨by linarith, ht'⟩)
  · change _ ∧ crossingFun (ramp _ _ t) z = 0 ↔ _
    rw [ramp_of_le ht'.le, EmbeddedCob3.mem_solidCylinder]
    exact and_congr_left' (and_iff_left ⟨ht, by linarith⟩)
  · change _ ∧ crossingFun (ramp _ _ t) z = 0 ↔ _
    rw [mem_rays_circlePoints_four, crossingFun_of_lt hz, EmbeddedCob3.mem_solidCylinder]
    exact and_iff_right ⟨hz', ht, ht'⟩
  · filter_upwards [isOpen_openCylinder.mem_nhds hp'] with q hq
    exact and_iff_right (openCylinder_subset hq)

/-- The cobordism between two smoothings of a crossing in the cylinder over the disc: the **saddle**
from one smoothing to the other, and the vertical curtain from a smoothing to itself. The saddle is
a single disc with its rim on the boundary of the cylinder: `BarNatan.DiskCob3.isBallPair_saddle`.

See more: bar-natan-tangles-cobordisms p.8
Convention: the source draws the saddle from the 0-smoothing to the 1-smoothing; here it is given in both directions, and between equal smoothings the value is the identity. -/
def crossingCob (oddOver b b' : Bool) : crossing oddOver b ⟶ crossing oddOver b' :=
  homMk _ (isCobordism_crossing oddOver b b')

/-- Between equal smoothings of a crossing the cobordism is the identity. -/
@[simp]
theorem crossingCob_self (oddOver b : Bool) : crossingCob oddOver b b = 𝟙 _ := by
  rw [id_eq_homMk, crossingCob, homMk_eq_homMk]
  have : {p : ℂ × ℝ | p ∈ solidCylinder ∧
        crossingFun (ramp (crossingLevel oddOver b) (crossingLevel oddOver b) p.2) p.1 = 0} =
      EmbeddedCob3.curtain (crossing oddOver b).curve := by
    ext ⟨z, t⟩
    rw [EmbeddedCob3.mem_curtain]
    change _ ∧ crossingFun (ramp _ _ t) z = 0 ↔ (_ ∧ _) ∧ _
    rw [ramp_self, EmbeddedCob3.mem_solidCylinder]
    tauto
  rw [this]

end DiskCob3

end BarNatan
