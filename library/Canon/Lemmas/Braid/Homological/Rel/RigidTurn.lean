import Canon.Braid.Homological.Representation
import Canon.Lemmas.Braid.Homological.DehnTwistLift

/-!
# The lift of a rigid half turn

A twist of the disc about a centre `c` with radius `ρ` by the angle `π` turns the closed disc of
radius `ρ / 2` about `c` rigidly by half a turn and fixes the points at distance at least `ρ`
from `c`.  Suppose that it is a member `g` of `Braid.discHomeoGroup P` and that every marked
point lies in the rigid disc or at distance at least `ρ` from `c`.  This file computes the lift
of `g` to the cover `Braid.LKCover P` at the points of the cover above a configuration whose two
points both lie in the rigid disc, and above a configuration whose two points are both fixed.

## Main results

* `Complex.logChange_eq_log_div_sub_log_div`: the change of the logarithm along a curve in an
  open disc that does not contain the origin.
* `DiscTwist.logChange_rotate_pi_sub`, `DiscTwist.logChange_rotate_pi_sub_const`,
  `DiscTwist.logChange_const_sub_rotate_pi`: the changes of the logarithm of the difference of
  two points along the twists by the angles from `0` to `π`.
* `Braid.LKCover.lift_rotate_pi_of_le_half`: the two logarithms of the lift of a half turn at a
  configuration in the rigid disc.
* `Braid.LKCover.lift_rotate_pi_im_of_real`: for real data, the lift adds `2 π` to the imaginary
  part of the first logarithm for each marked point of the rigid disc, and `2 π` to that of the
  second.
* `Braid.LKCover.lift_rotate_pi_of_le`: the lift of a half turn fixes the points of the cover
  above the configurations that the half turn fixes.
* `Braid.LKCover.ext_of_im`, `Braid.LKCover.eq_deck_of_im`: points of the cover above one
  configuration are compared through the imaginary parts of their logarithms.
-/

open Metric

open scoped Real

namespace Complex

/-- Along a curve that stays in an open disc about `A` not containing the origin, the change of
the logarithm is the difference of the principal values of the logarithm of the two ends divided
by `A`. -/
theorem logChange_eq_log_div_sub_log_div {γ : unitInterval → ℂ} (hγ : Continuous γ) {A : ℂ}
    (h : ∀ s, ‖γ s - A‖ < ‖A‖) : logChange γ = log (γ 1 / A) - log (γ 0 / A) := by
  have hA : A ≠ 0 := by
    rintro rfl
    have h1 := h 0
    rw [norm_zero] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))
  have hmem : ∀ s, γ s / A ∈ slitPlane := fun s => by
    have e : γ s / A = 1 + (γ s - A) / A := by
      field_simp
      ring
    rw [e]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 hA)]
    exact h s
  have hc : Continuous fun s => γ s / A := hγ.div_const A
  have e : γ = fun s => A * (γ s / A) := by
    funext s
    field_simp
  rw [e, logChange_const_mul hA hc fun s => slitPlane_ne_zero (hmem s),
    logChange_of_mem_slitPlane hc hmem]
  simp only [mul_div_cancel_left₀ _ hA]

end Complex

namespace DiscTwist

/-- Along the twists about `c` by the angles from `0` to `π`, the logarithm of the difference of
the images of two points of the rigidly turned disc changes by `π i`. -/
theorem logChange_rotate_pi_sub {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z p : ℂ} (hzp : z ≠ p)
    (hz : ‖z - c‖ ≤ ρ / 2) (hp : ‖p - c‖ ≤ ρ / 2) :
    Complex.logChange (fun s : unitInterval =>
        rotate c ρ (π * (s : ℝ)) z - rotate c ρ (π * (s : ℝ)) p) = π * Complex.I := by
  have h : (fun s : unitInterval => rotate c ρ (π * (s : ℝ)) z - rotate c ρ (π * (s : ℝ)) p) =
      fun s : unitInterval => (z - p) * Complex.exp (π * Complex.I * s) := by
    funext s
    rw [rotate_of_le_half hρ _ hz, rotate_of_le_half hρ _ hp]
    have e : ((π * (s : ℝ) : ℝ) : ℂ) * Complex.I = π * Complex.I * s := by
      push_cast
      ring
    rw [e]
    ring
  rw [h, Complex.logChange_const_mul (sub_ne_zero.2 hzp) (by fun_prop)
    fun s => Complex.exp_ne_zero _,
    Complex.logChange_exp (f := fun s : unitInterval => π * Complex.I * s) (by fun_prop)]
  simp

/-- The twisted point stays in the rigid disc about the centre. -/
theorem norm_rotate_sub_sub_lt {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {w a : ℂ} (hw : ‖w - c‖ ≤ ρ / 2)
    (ha : ρ ≤ ‖a - c‖) (b : ℝ) : ‖rotate c ρ b w - a - (c - a)‖ < ‖c - a‖ := by
  have e : rotate c ρ b w - a - (c - a) = rotate c ρ b w - c := by ring
  rw [e, norm_rotate_sub, norm_sub_rev c a]
  linarith

/-- Along the twists about `c` by the angles from `0` to `π`, the change of the logarithm of the
difference of the image of a point `w` of the rigidly turned disc and a point `a` that the
twists fix is the difference of two principal values. -/
theorem logChange_rotate_pi_sub_const {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {w a : ℂ}
    (hw : ‖w - c‖ ≤ ρ / 2) (ha : ρ ≤ ‖a - c‖) :
    Complex.logChange (fun s : unitInterval => rotate c ρ (π * (s : ℝ)) w - a) =
      Complex.log ((rotate c ρ π w - a) / (c - a)) - Complex.log ((w - a) / (c - a)) := by
  have hc : Continuous fun s : unitInterval => rotate c ρ (π * (s : ℝ)) w - a :=
    (continuous_rotate_comp c continuous_const (by fun_prop) continuous_const
      fun _ => hρ.ne').sub continuous_const
  rw [Complex.logChange_eq_log_div_sub_log_div hc (A := c - a)
    fun s => norm_rotate_sub_sub_lt hρ hw ha _]
  simp [rotate_zero]

/-- Along the twists about `c` by the angles from `0` to `π`, the change of the logarithm of the
difference of a point `a` that the twists fix and the image of a point `w` of the rigidly turned
disc is the difference of two principal values. -/
theorem logChange_const_sub_rotate_pi {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {w a : ℂ}
    (hw : ‖w - c‖ ≤ ρ / 2) (ha : ρ ≤ ‖a - c‖) :
    Complex.logChange (fun s : unitInterval => a - rotate c ρ (π * (s : ℝ)) w) =
      Complex.log ((a - rotate c ρ π w) / (a - c)) - Complex.log ((a - w) / (a - c)) := by
  have hc : Continuous fun s : unitInterval => a - rotate c ρ (π * (s : ℝ)) w :=
    continuous_const.sub (continuous_rotate_comp c continuous_const (by fun_prop)
      continuous_const fun _ => hρ.ne')
  rw [Complex.logChange_eq_log_div_sub_log_div hc (A := a - c) fun s => by
    have h := norm_rotate_sub_sub_lt hρ hw ha (π * (s : ℝ))
    have e : a - rotate c ρ (π * (s : ℝ)) w - (a - c) =
        -(rotate c ρ (π * (s : ℝ)) w - a - (c - a)) := by ring
    rw [e, norm_neg, norm_sub_rev a c]
    exact h]
  simp [rotate_zero]

end DiscTwist

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- A member of `discHomeoGroup P` permutes the marked points, so a sum over the marked points
may be reindexed along it. -/
theorem sum_apply_punctureIncl (h : discHomeoGroup P) (f : closedBall (0 : ℂ) 1 → ℂ) :
    ∑ p ∈ P, f (h.1 (punctureIncl p)) = ∑ p ∈ P, f (punctureIncl p) := by
  have hQ : (P.map ⟨punctureIncl, punctureIncl_injective⟩).map h.1.toEquiv.toEmbedding =
      P.map ⟨punctureIncl, punctureIncl_injective⟩ := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Homeomorph.coe_toEquiv,
      exists_exists_and_eq_and]
    rw [exists_punctureIncl_eq_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h.2.2 _).2 ⟨p, hp, rfl⟩
    · intro hz
      have hz' : ((h.1.symm z : closedBall (0 : ℂ) 1) : ℂ) ∈ punctures P := by
        rw [← h.2.2, Homeomorph.apply_symm_apply]
        exact hz
      obtain ⟨p, hp, hpz⟩ := (exists_punctureIncl_eq_iff P _).2 hz'
      exact ⟨p, hp, by rw [hpz, Homeomorph.apply_symm_apply]⟩
  calc ∑ p ∈ P, f (h.1 (punctureIncl p))
      = ∑ z ∈ (P.map ⟨punctureIncl, punctureIncl_injective⟩).map h.1.toEquiv.toEmbedding,
          f z := by
        rw [Finset.sum_map, Finset.sum_map]
        rfl
    _ = ∑ p ∈ P, f (punctureIncl p) := by
        rw [hQ, Finset.sum_map]
        rfl

/-- The family of the twists about `c` with radius `ρ` by the angles from `0` to `π`, on the
disc. -/
noncomputable def halfTurnFamily (c : ℂ) (ρ : ℝ) (q : unitInterval × closedBall (0 : ℂ) 1) : ℂ :=
  DiscTwist.rotate c ρ (π * (q.1 : ℝ)) (q.2 : ℂ)

/-- The family of the twists is jointly continuous in the angle and the point. -/
theorem continuous_halfTurnFamily (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    Continuous (halfTurnFamily c ρ) := by
  unfold halfTurnFamily
  exact DiscTwist.continuous_rotate_comp c continuous_const (by fun_prop) (by fun_prop)
    fun _ => hρ

/-- Each twist of the family is injective. -/
theorem halfTurnFamily_injective (c : ℂ) (ρ : ℝ) (s : unitInterval) :
    Function.Injective fun z : closedBall (0 : ℂ) 1 => halfTurnFamily c ρ (s, z) := fun _ _ h =>
  Subtype.ext (DiscTwist.rotate_injective c ρ _ h)

/-- The family of the twists starts at the inclusion of the disc. -/
theorem halfTurnFamily_zero (c : ℂ) (ρ : ℝ) (z : closedBall (0 : ℂ) 1) :
    halfTurnFamily c ρ (0, z) = z := by
  simp [halfTurnFamily, DiscTwist.rotate_zero]

/-- The family of the twists ends at the twist by the angle `π`. -/
theorem halfTurnFamily_one (c : ℂ) (ρ : ℝ) (z : closedBall (0 : ℂ) 1) :
    halfTurnFamily c ρ (1, z) = DiscTwist.rotate c ρ π z := by
  simp [halfTurnFamily]

/-- The curve of the differences of the images of a point and a marked point under the family of
the twists is continuous. -/
theorem continuous_halfTurnFamily_sub (c : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) (z w : closedBall (0 : ℂ) 1) :
    Continuous fun s : unitInterval => halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, w) :=
  ((continuous_halfTurnFamily c hρ).comp (continuous_id.prodMk continuous_const)).sub
    ((continuous_halfTurnFamily c hρ).comp (continuous_id.prodMk continuous_const))

/-- Along the family of the half turns about `c`, the logarithm of the product of the
differences of a point `z` of the rigidly turned disc with the marked points changes by `π i`
for each marked point in that disc and by a difference of two principal values for each of the
other marked points; here every marked point is in the rigid disc or outside the twist. -/
theorem logChange_prod_halfTurnFamily_of_le_half {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) {z : closedBall (0 : ℂ) 1}
    (hzP : (z : ℂ) ∉ punctures P) (hz : ‖(z : ℂ) - c‖ ≤ ρ / 2) :
    Complex.logChange (fun s : unitInterval =>
        ∏ p ∈ P, (halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p))) =
      ∑ p ∈ P, if ‖(p : ℂ) - c‖ ≤ ρ / 2 then (π : ℂ) * Complex.I else
        Complex.log ((2 * c - z - p) / (c - p)) - Complex.log ((z - p) / (c - p)) := by
  have hne : ∀ p ∈ P, z ≠ punctureIncl p := fun p hp h =>
    hzP ⟨p, hp, (congrArg Subtype.val h).symm⟩
  rw [Complex.logChange_prod P
    (fun p (s : unitInterval) => halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p))
    (fun p _ => continuous_halfTurnFamily_sub c hρ.ne' z _)
    (fun p hp s => sub_ne_zero.2 fun h => hne p hp (halfTurnFamily_injective c ρ s h))]
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases hP p hp with hin | hfar
  · rw [if_pos hin]
    exact DiscTwist.logChange_rotate_pi_sub hρ (fun h => hne p hp (Subtype.ext h)) hz hin
  · rw [if_neg fun h => absurd (h.trans_lt (half_lt_self hρ)) (not_lt.2 hfar)]
    have h : (fun s : unitInterval =>
        halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p)) =
        fun s : unitInterval => DiscTwist.rotate c ρ (π * (s : ℝ)) z - p := by
      funext s
      show DiscTwist.rotate c ρ _ z - DiscTwist.rotate c ρ _ p = _
      rw [DiscTwist.rotate_of_le hρ _ hfar]
    rw [h, DiscTwist.logChange_rotate_pi_sub_const hρ hz hfar, DiscTwist.rotate_pi_of_le_half hρ hz]

/-- Along the family of the half turns about `c`, which ends at the member `g` of
`discHomeoGroup P`, the logarithm of the product of the differences of a point `z` that the
twists fix with the marked points does not change: the marked points in the rigid disc are
permuted, and the changes of the logarithms cancel. -/
theorem logChange_prod_halfTurnFamily_of_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) {z : closedBall (0 : ℂ) 1}
    (hzP : (z : ℂ) ∉ punctures P) (hz : ρ ≤ ‖(z : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        ∏ p ∈ P, (halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p))) = 0 := by
  have hne : ∀ p ∈ P, z ≠ punctureIncl p := fun p hp h =>
    hzP ⟨p, hp, (congrArg Subtype.val h).symm⟩
  rw [Complex.logChange_prod P
    (fun p (s : unitInterval) => halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p))
    (fun p _ => continuous_halfTurnFamily_sub c hρ.ne' z _)
    (fun p hp s => sub_ne_zero.2 fun h => hne p hp (halfTurnFamily_injective c ρ s h))]
  have hterm : ∀ p ∈ P, Complex.logChange (fun s : unitInterval =>
      halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p)) =
      Complex.log (((z : ℂ) - (g.1 (punctureIncl p) : ℂ)) / (z - c)) -
        Complex.log (((z : ℂ) - (punctureIncl p : ℂ)) / (z - c)) := by
    intro p hp
    have h : (fun s : unitInterval =>
        halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p)) =
        fun s : unitInterval => (z : ℂ) - DiscTwist.rotate c ρ (π * (s : ℝ)) p := by
      funext s
      show DiscTwist.rotate c ρ _ z - DiscTwist.rotate c ρ _ p = _
      rw [DiscTwist.rotate_of_le hρ _ hz]
    rw [h, hg]
    rcases hP p hp with hin | hfar
    · exact DiscTwist.logChange_const_sub_rotate_pi hρ hin hz
    · have h' : (fun s : unitInterval => (z : ℂ) - DiscTwist.rotate c ρ (π * (s : ℝ)) p) =
          fun _ => (z : ℂ) - p := by
        funext s
        rw [DiscTwist.rotate_of_le hρ _ hfar]
      have e1 : ((punctureIncl p : closedBall (0 : ℂ) 1) : ℂ) = p := rfl
      rw [h', e1, DiscTwist.rotate_of_le hρ _ hfar, sub_self]
      exact Complex.logChange_const (sub_ne_zero.2 fun h => hne p hp (Subtype.ext h))
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_apply_punctureIncl g fun w => Complex.log (((z : ℂ) - (w : ℂ)) / (z - c)), sub_self]

end Braid

namespace Braid

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- The moved product of a family at the configuration `{x, y}` is the product of the two
products of the differences of the moved points `x` and `y` with the moved marked points. -/
theorem movedProd_mk (J : unitInterval × closedBall (0 : ℂ) 1 → ℂ) (s : unitInterval)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) :
    movedProd P J (s, PairConfig.mk P x y hxP hyP hxy) =
      (∏ p ∈ P, (J (s, x) - J (s, punctureIncl p))) *
        ∏ p ∈ P, (J (s, y) - J (s, punctureIncl p)) := by
  rw [← Finset.prod_mul_distrib]
  rfl

/-- Along the family of the half turns, the logarithm of the moved product at the configuration
`{x, y}` changes by the sum of the changes for `x` and for `y`. -/
theorem logChange_movedProd_halfTurnFamily (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) :
    Complex.logChange (fun s : unitInterval =>
        movedProd P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) =
      Complex.logChange (fun s : unitInterval =>
          ∏ p ∈ P, (halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, punctureIncl p))) +
        Complex.logChange (fun s : unitInterval =>
          ∏ p ∈ P, (halfTurnFamily c ρ (s, y) - halfTurnFamily c ρ (s, punctureIncl p))) := by
  have hcont : ∀ z : closedBall (0 : ℂ) 1, Continuous fun s : unitInterval =>
      ∏ p ∈ P, (halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p)) := fun z =>
    continuous_finsetProd _ fun p _ => continuous_halfTurnFamily_sub c hρ.ne' z _
  have hne : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∉ punctures P → ∀ s : unitInterval,
      (∏ p ∈ P, (halfTurnFamily c ρ (s, z) - halfTurnFamily c ρ (s, punctureIncl p))) ≠ 0 :=
    fun z hzP s => Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h =>
      hzP ⟨p, hp, (congrArg Subtype.val (halfTurnFamily_injective c ρ s h)).symm⟩
  simp only [movedProd_mk]
  exact Complex.logChange_mul (hcont x) (hne x hxP) (hcont y) (hne y hyP)

/-- Along the family of the half turns about `c`, which ends at the member `g` of
`discHomeoGroup P`, the logarithm of the moved product does not change at a configuration whose
two points are fixed by the twists. -/
theorem logChange_movedProd_halfTurnFamily_of_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) {x y : closedBall (0 : ℂ) 1}
    (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P) (hxy : x ≠ y)
    (hx : ρ ≤ ‖(x : ℂ) - c‖) (hy : ρ ≤ ‖(y : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        movedProd P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) = 0 := by
  rw [logChange_movedProd_halfTurnFamily c hρ hxP hyP hxy,
    logChange_prod_halfTurnFamily_of_le hρ g hg hP hxP hx,
    logChange_prod_halfTurnFamily_of_le hρ g hg hP hyP hy, add_zero]

/-- Along the family of the half turns about `c`, the logarithm of the moved squared difference
does not change at a configuration whose two points are fixed by the twists. -/
theorem logChange_movedSep_halfTurnFamily_of_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ρ ≤ ‖(x : ℂ) - c‖) (hy : ρ ≤ ‖(y : ℂ) - c‖) :
    Complex.logChange (fun s : unitInterval =>
        movedSep P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) = 0 := by
  have h : (fun s : unitInterval =>
      movedSep P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) =
      fun _ => ((x : ℂ) - y) ^ 2 := by
    funext s
    show (DiscTwist.rotate c ρ _ x - DiscTwist.rotate c ρ _ y) ^ 2 = _
    rw [DiscTwist.rotate_of_le hρ _ hx, DiscTwist.rotate_of_le hρ _ hy]
  rw [h, Complex.logChange_const (pow_ne_zero 2 (sub_ne_zero.2 fun h => hxy (Subtype.ext h)))]

/-- Along the family of the half turns about `c`, the logarithm of the moved squared difference
changes by `2 π i` at a configuration in the rigidly turned disc. -/
theorem logChange_movedSep_halfTurnFamily_of_le_half {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2) (hy : ‖(y : ℂ) - c‖ ≤ ρ / 2) :
    Complex.logChange (fun s : unitInterval =>
        movedSep P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) =
      2 * π * Complex.I := by
  have hcont := continuous_halfTurnFamily_sub c hρ.ne' x y
  have hne : ∀ s : unitInterval, halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, y) ≠ 0 :=
    fun s => sub_ne_zero.2 fun h => hxy (halfTurnFamily_injective c ρ s h)
  have h : (fun s : unitInterval =>
      movedSep P (halfTurnFamily c ρ) (s, PairConfig.mk P x y hxP hyP hxy)) = fun s : unitInterval =>
      (halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, y)) *
        (halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, y)) := by
    funext s
    show (halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, y)) ^ 2 = _
    ring
  have h2 : Complex.logChange (fun s : unitInterval =>
      halfTurnFamily c ρ (s, x) - halfTurnFamily c ρ (s, y)) = π * Complex.I :=
    DiscTwist.logChange_rotate_pi_sub hρ (fun h => hxy (Subtype.ext h)) hx hy
  rw [h, Complex.logChange_mul hcont hne hcont hne, h2]
  ring

namespace LKCover

/-- **The lift of a half turn at a configuration in the rigid disc.**  Let `g` be a member of
`discHomeoGroup P` that acts as the twist about `c` with radius `ρ` by the angle `π`, and
suppose that every marked point lies in the disc of radius `ρ / 2` about `c`, which `g` turns
rigidly by half a turn, or at distance at least `ρ` from `c`.  At a point of the cover above a
configuration `{x, y}` in the rigid disc, the lift of `g` adds `2 π i` to the logarithm of the
squared difference, and it adds to the logarithm of the product `π i` for each of `x`, `y` and
each marked point of the rigid disc, and a difference of principal values of logarithms for each
of `x`, `y` and each of the other marked points. -/
theorem lift_rotate_pi_of_le_half {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1)
    (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2) (hy : ‖(y : ℂ) - c‖ ≤ ρ / 2)
    (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    (lift P g ξ).1.2.1 = ξ.1.2.1 +
        ((∑ p ∈ P, if ‖(p : ℂ) - c‖ ≤ ρ / 2 then (π : ℂ) * Complex.I else
            Complex.log ((2 * c - x - p) / (c - p)) - Complex.log ((x - p) / (c - p))) +
          ∑ p ∈ P, if ‖(p : ℂ) - c‖ ≤ ρ / 2 then (π : ℂ) * Complex.I else
            Complex.log ((2 * c - y - p) / (c - p)) - Complex.log ((y - p) / (c - p))) ∧
      (lift P g ξ).1.2.2 = ξ.1.2.2 + 2 * π * Complex.I := by
  have hL := isLift_liftFun P g
  obtain ⟨h1, h2⟩ := logs_of_family (continuous_halfTurnFamily c hρ.ne')
    (halfTurnFamily_injective c ρ) (halfTurnFamily_zero c ρ) g
    (fun z => (halfTurnFamily_one c ρ z).trans (hg z).symm) hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 ξ
  have hout : ∀ b : ℂ, ‖b‖ = 1 → ρ ≤ ‖b - c‖ := fun b hb => by
    have := norm_sub_norm_le b c
    linarith
  have hB1 : Complex.logChange (fun s : unitInterval =>
      movedProd P (halfTurnFamily c ρ) (s, PairConfig.base P)) = 0 :=
    logChange_movedProd_halfTurnFamily_of_le hρ g hg hP
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (hout _ norm_baseWest) (hout _ norm_baseEast)
  have hB2 : Complex.logChange (fun s : unitInterval =>
      movedSep P (halfTurnFamily c ρ) (s, PairConfig.base P)) = 0 :=
    logChange_movedSep_halfTurnFamily_of_le (P := P) hρ
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (hout _ norm_baseWest) (hout _ norm_baseEast)
  rw [hξ, hB1, sub_zero, logChange_movedProd_halfTurnFamily c hρ hxP hyP hxy,
    logChange_prod_halfTurnFamily_of_le_half hρ hP hxP hx,
    logChange_prod_halfTurnFamily_of_le_half hρ hP hyP hy] at h1
  rw [hξ, hB2, sub_zero, logChange_movedSep_halfTurnFamily_of_le_half hρ hxP hyP hxy hx hy] at h2
  exact ⟨h1, h2⟩

/-- **The lift of a half turn fixes the points above fixed configurations.**  Let `g` be a
member of `discHomeoGroup P` that acts as the twist about `c` with radius `ρ` by the angle `π`,
and suppose that every marked point lies in the disc of radius `ρ / 2` about `c` or at distance
at least `ρ` from `c`.  Then the lift of `g` fixes every point of the cover above a
configuration `{x, y}` whose two points are at distance at least `ρ` from `c`. -/
theorem lift_rotate_pi_of_le {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1)
    (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ρ ≤ ‖(x : ℂ) - c‖) (hy : ρ ≤ ‖(y : ℂ) - c‖)
    (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    lift P g ξ = ξ := by
  have hL := isLift_liftFun P g
  obtain ⟨h1, h2⟩ := logs_of_family (continuous_halfTurnFamily c hρ.ne')
    (halfTurnFamily_injective c ρ) (halfTurnFamily_zero c ρ) g
    (fun z => (halfTurnFamily_one c ρ z).trans (hg z).symm) hL.1 hL.2.1 hL.2.2.1 hL.2.2.2 ξ
  have hout : ∀ b : ℂ, ‖b‖ = 1 → ρ ≤ ‖b - c‖ := fun b hb => by
    have := norm_sub_norm_le b c
    linarith
  have hB1 : Complex.logChange (fun s : unitInterval =>
      movedProd P (halfTurnFamily c ρ) (s, PairConfig.base P)) = 0 :=
    logChange_movedProd_halfTurnFamily_of_le hρ g hg hP
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (hout _ norm_baseWest) (hout _ norm_baseEast)
  have hB2 : Complex.logChange (fun s : unitInterval =>
      movedSep P (halfTurnFamily c ρ) (s, PairConfig.base P)) = 0 :=
    logChange_movedSep_halfTurnFamily_of_le (P := P) hρ
      (not_mem_punctures_of_norm_eq_one P norm_baseWest)
      (not_mem_punctures_of_norm_eq_one P norm_baseEast)
      (x := ⟨baseWest, by simp [norm_baseWest]⟩) (y := ⟨baseEast, by simp [norm_baseEast]⟩)
      (fun h => baseWest_ne_baseEast (congrArg Subtype.val h))
      (hout _ norm_baseWest) (hout _ norm_baseEast)
  rw [hξ, hB1, sub_zero, logChange_movedProd_halfTurnFamily_of_le hρ g hg hP hxP hyP hxy hx hy,
    add_zero] at h1
  rw [hξ, hB2, sub_zero, logChange_movedSep_halfTurnFamily_of_le hρ hxP hyP hxy hx hy,
    add_zero] at h2
  have hgx : g.1 x = x := Subtype.ext (by rw [hg, DiscTwist.rotate_of_le hρ _ hx])
  have hgy : g.1 y = y := Subtype.ext (by rw [hg, DiscTwist.rotate_of_le hρ _ hy])
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext h1 h2)
  show proj P (liftFun P g ξ) = proj P ξ
  rw [hL.2.1, hξ]
  exact Quotient.sound (Or.inl (Prod.ext hgx hgy))

/-- The principal value of the logarithm of the quotient `(w - a) / (c - a)` is real when `c`,
`w`, `a` are real, `w` lies within `ρ / 2` of `c` and `a` at distance at least `ρ` from `c`. -/
theorem im_log_div_eq_zero {c w a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ‖w - c‖ ≤ ρ / 2)
    (ha : ρ ≤ ‖a - c‖) (hcr : c.im = 0) (hwr : w.im = 0) (har : a.im = 0) :
    (Complex.log ((w - a) / (c - a))).im = 0 := by
  have hca : c - a ≠ 0 := by
    rw [← norm_pos_iff, norm_sub_rev]
    exact hρ.trans_le ha
  rw [Complex.log_im, Complex.arg_eq_zero_iff]
  constructor
  · have e : (w - a) / (c - a) = 1 + (w - c) / (c - a) := by
      field_simp
      ring
    have h2 : ‖(w - c) / (c - a)‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hca), norm_sub_rev c a]
      linarith
    have h3 := abs_le.1 ((Complex.abs_re_le_norm _).trans h2)
    rw [e, Complex.add_re, Complex.one_re]
    linarith [h3.1]
  · rw [Complex.div_im]
    simp [hcr, hwr, har]

/-- **The lift of a half turn of real points.**  In the situation of
`lift_rotate_pi_of_le_half`, suppose that the centre, the marked points and the points `x`, `y`
are real.  Then the lift of the half turn adds `2 π` to the imaginary part of the logarithm of
the product for each marked point of the rigidly turned disc, and `2 π` to the imaginary part
of the logarithm of the squared difference. -/
theorem lift_rotate_pi_im_of_real {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ‖c‖ + ρ ≤ 1)
    (g : discHomeoGroup P)
    (hg : ∀ z : closedBall (0 : ℂ) 1, (g.1 z : ℂ) = DiscTwist.rotate c ρ π z)
    (hP : ∀ p ∈ P, ‖(p : ℂ) - c‖ ≤ ρ / 2 ∨ ρ ≤ ‖(p : ℂ) - c‖) (hcr : c.im = 0)
    (hPr : ∀ p ∈ P, (p : ℂ).im = 0)
    {x y : closedBall (0 : ℂ) 1} (hxP : (x : ℂ) ∉ punctures P) (hyP : (y : ℂ) ∉ punctures P)
    (hxy : x ≠ y) (hx : ‖(x : ℂ) - c‖ ≤ ρ / 2) (hy : ‖(y : ℂ) - c‖ ≤ ρ / 2)
    (hxr : (x : ℂ).im = 0) (hyr : (y : ℂ).im = 0)
    (ξ : LKCover P) (hξ : proj P ξ = PairConfig.mk P x y hxP hyP hxy) :
    ((lift P g ξ).1.2.1).im = (ξ.1.2.1).im +
        ((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℝ) * (2 * π) ∧
      ((lift P g ξ).1.2.2).im = (ξ.1.2.2).im + 2 * π := by
  obtain ⟨h1, h2⟩ := lift_rotate_pi_of_le_half hρ hc g hg hP hxP hyP hxy hx hy ξ hξ
  have key : ∀ z : ℂ, ‖z - c‖ ≤ ρ / 2 → z.im = 0 →
      (∑ p ∈ P, if ‖(p : ℂ) - c‖ ≤ ρ / 2 then (π : ℂ) * Complex.I else
        Complex.log ((2 * c - z - p) / (c - p)) - Complex.log ((z - p) / (c - p))).im =
      ((P.filter fun p : ball (0 : ℂ) 1 => ‖(p : ℂ) - c‖ ≤ ρ / 2).card : ℝ) * π := by
    intro z hz hzr
    rw [Complex.im_sum, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hin : ‖(p : ℂ) - c‖ ≤ ρ / 2
    · rw [if_pos hin, if_pos hin]
      simp
    · have hfar : ρ ≤ ‖(p : ℂ) - c‖ := (hP p hp).resolve_left hin
      have hz' : ‖2 * c - z - c‖ ≤ ρ / 2 := by
        have e : 2 * c - z - c = -(z - c) := by ring
        rw [e, norm_neg]
        exact hz
      rw [if_neg hin, if_neg hin, Complex.sub_im,
        im_log_div_eq_zero hρ hz' hfar hcr (by simp [hcr, hzr]) (hPr p hp),
        im_log_div_eq_zero hρ hz hfar hcr hzr (hPr p hp)]
      simp
  constructor
  · rw [h1, Complex.add_im, Complex.add_im, key x hx hxr, key y hy hyr]
    ring
  · rw [h2]
    simp

variable (P) in
/-- Two points of the cover above the same configuration are equal as soon as their two
logarithms have the same imaginary parts. -/
theorem ext_of_im {e e' : LKCover P} (h : proj P e = proj P e')
    (h1 : e.1.2.1.im = e'.1.2.1.im) (h2 : e.1.2.2.im = e'.1.2.2.im) : e = e' := by
  have hre : ∀ u u' : ℂ, Complex.exp u = Complex.exp u' → u.im = u'.im → u = u' := by
    intro u u' hexp him
    refine Complex.ext ?_ him
    have hn := congrArg norm hexp
    rw [Complex.norm_exp, Complex.norm_exp] at hn
    exact Real.exp_injective hn
  apply Subtype.ext
  refine Prod.ext h (Prod.ext (hre _ _ ?_ h1) (hre _ _ ?_ h2))
  · rw [e.2.1, e'.2.1]
    exact congrArg (PairConfig.punctureProd P) h
  · rw [e.2.2, e'.2.2]
    exact congrArg (PairConfig.sepSq P) h

variable (P) in
/-- A point `e` of the cover is the image of a point `e'` above the same configuration under
the covering transformation `(a, b)` as soon as the imaginary parts of the two logarithms of
`e` are those of `e'` plus `2 π a` and `2 π b`. -/
theorem eq_deck_of_im {e e' : LKCover P} (h : proj P e = proj P e') (a b : ℤ)
    (h1 : e.1.2.1.im = e'.1.2.1.im + a * (2 * π))
    (h2 : e.1.2.2.im = e'.1.2.2.im + b * (2 * π)) :
    e = deck P (Multiplicative.ofAdd (a, b)) e' := by
  refine ext_of_im P (h.trans (proj_deck P _ e').symm) ?_ ?_
  · rw [h1, deck_logProd]
    simp
  · rw [h2, deck_logSep]
    simp

end LKCover

end Braid
