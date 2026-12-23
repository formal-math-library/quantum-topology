import Canon.Lemmas.Braid.Homological.Lift

/-!
# The twist about the boundary and its lift to the Lawrence–Krammer cover

The twist about the boundary of the unit disc with inner radius `r < 1` fixes the points of norm
at most `r` and the boundary circle, and turns the circles in between counterclockwise by an
angle that grows from `0` at the boundary to a full turn at the radius `r`.  If all marked points
have norm at most `r`, it is a member of `Braid.discHomeoGroup P`; its isotopy class is the full
twist `Δ²` of the braid group.

Turning the boundary circle back clockwise by a full turn joins the identity to the twist
through homeomorphisms of the disc that fix the marked points.  Along this family the two base
points on the boundary wind once, clockwise, around every marked point and once around each
other.  Hence the lift of the twist that fixes the base point of the cover is homotopic to the
covering transformation `(2 n, 2)`, where `n` is the number of marked points: on the homology of
the cover the full twist acts as multiplication by `q ^ (2 n) t ^ 2`.

## Main definitions and results

* `Braid.collarTwist r`: the twist, a homeomorphism of the closed unit disc.
* `Braid.boundaryTwist P hr hP`: the twist as a member of `Braid.discHomeoGroup P`.
* `Braid.boundaryFamily r`: the family of homeomorphisms joining the identity to the twist.
* `Braid.LKCover.homotopic_deck_of_boundaryTwist`: the lift of the twist is homotopic to the
  covering transformation `(2 n, 2)`.
* `Braid.exists_lt_one_forall_norm_le`: every finite set of marked points lies in a closed disc
  of radius less than one.
-/

open Set Metric

namespace Braid

/-! ### The twist about the boundary -/

/-- The profile of a twist about the boundary of the unit disc with inner radius `r < 1`, as a
function of the distance `x` to the origin: the value is `1` for `x ≤ r` and `0` for `1 ≤ x`,
and it is affine in between. -/
noncomputable def collarProfile (r x : ℝ) : ℝ :=
  max 0 (min 1 ((1 - x) / (1 - r)))

theorem collarProfile_of_le {r x : ℝ} (hr : r < 1) (h : x ≤ r) : collarProfile r x = 1 := by
  have h1 : 1 ≤ (1 - x) / (1 - r) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [collarProfile, min_eq_left h1, max_eq_right zero_le_one]

theorem collarProfile_one (r : ℝ) : collarProfile r 1 = 0 := by
  simp [collarProfile]

/-- The family of homeomorphisms of the disc that joins the identity to the twist about the
boundary while the points of norm at most `r` stay fixed: at the time `s` the circle of radius
`x` about the origin is rotated by the angle `2 π s (collarProfile r x - 1)`.  So the boundary
circle turns clockwise by the angle `2 π s`. -/
noncomputable def boundaryFamily (r : ℝ) (q : unitInterval × Metric.closedBall (0 : ℂ) 1) : ℂ :=
  (q.2 : ℂ) * Complex.exp
    ((2 * Real.pi * (q.1 : ℝ) * (collarProfile r ‖(q.2 : ℂ)‖ - 1) : ℝ) * Complex.I)

theorem continuous_boundaryFamily (r : ℝ) : Continuous (boundaryFamily r) := by
  unfold boundaryFamily collarProfile
  fun_prop

theorem norm_boundaryFamily (r : ℝ) (q : unitInterval × Metric.closedBall (0 : ℂ) 1) :
    ‖boundaryFamily r q‖ = ‖(q.2 : ℂ)‖ := by
  rw [boundaryFamily, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem boundaryFamily_injective (r : ℝ) (s : unitInterval) :
    Function.Injective fun z => boundaryFamily r (s, z) := by
  intro z z' h
  have hn : ‖(z : ℂ)‖ = ‖(z' : ℂ)‖ := by
    have h1 := congrArg norm h
    simpa only [norm_boundaryFamily] using h1
  apply Subtype.ext
  simp only [boundaryFamily, hn] at h
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) h

theorem boundaryFamily_zero (r : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    boundaryFamily r (0, z) = z := by
  simp [boundaryFamily]

theorem boundaryFamily_of_le {r : ℝ} (hr : r < 1) (s : unitInterval)
    (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ ≤ r) : boundaryFamily r (s, z) = z := by
  simp [boundaryFamily, collarProfile_of_le hr hz]

theorem boundaryFamily_of_norm_eq_one (r : ℝ) (s : unitInterval)
    (z : Metric.closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    boundaryFamily r (s, z) = z * Complex.exp (-(2 * Real.pi * (s : ℝ) * Complex.I)) := by
  simp only [boundaryFamily, hz, collarProfile_one]
  congr 2
  push_cast
  ring

/-- The map `z ↦ z exp (2 π i a (collarProfile r |z|))` of the closed unit disc. -/
noncomputable def collarRotate (r a : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 :=
  ⟨(z : ℂ) * Complex.exp ((2 * Real.pi * a * collarProfile r ‖(z : ℂ)‖ : ℝ) * Complex.I), by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mem_closedBall_zero_iff.1 z.2⟩

theorem continuous_collarRotate (r a : ℝ) : Continuous (collarRotate r a) := by
  unfold collarRotate collarProfile
  fun_prop

theorem norm_collarRotate (r a : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    ‖(collarRotate r a z : ℂ)‖ = ‖(z : ℂ)‖ := by
  show ‖(z : ℂ) * Complex.exp _‖ = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem collarRotate_collarRotate (r a b : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    collarRotate r a (collarRotate r b z) = collarRotate r (a + b) z := by
  apply Subtype.ext
  show (collarRotate r b z : ℂ) * Complex.exp _ = (z : ℂ) * Complex.exp _
  rw [norm_collarRotate]
  show (z : ℂ) * Complex.exp _ * Complex.exp _ = _
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem collarRotate_zero (r : ℝ) (z : Metric.closedBall (0 : ℂ) 1) : collarRotate r 0 z = z := by
  apply Subtype.ext
  simp [collarRotate]

/-- The twist about the boundary of the closed unit disc with inner radius `r`: the points of
norm at most `r` and the points of the boundary circle are fixed, and the circle of radius `x`
in between is rotated counterclockwise by the angle `2 π (1 - x) / (1 - r)`, which grows from
`0` at the boundary to a full turn at the radius `r`. -/
noncomputable def collarTwist (r : ℝ) :
    Metric.closedBall (0 : ℂ) 1 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun := collarRotate r 1
  invFun := collarRotate r (-1)
  left_inv z := by rw [collarRotate_collarRotate, neg_add_cancel, collarRotate_zero]
  right_inv z := by rw [collarRotate_collarRotate, add_neg_cancel, collarRotate_zero]
  continuous_toFun := continuous_collarRotate r 1
  continuous_invFun := continuous_collarRotate r (-1)

theorem collarTwist_apply (r : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    (collarTwist r z : ℂ) =
      (z : ℂ) * Complex.exp ((2 * Real.pi * 1 * collarProfile r ‖(z : ℂ)‖ : ℝ) * Complex.I) :=
  rfl

theorem collarTwist_of_le {r : ℝ} (hr : r < 1) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ ≤ r) : collarTwist r z = z := by
  apply Subtype.ext
  rw [collarTwist_apply, collarProfile_of_le hr hz]
  have h : ((2 * Real.pi * 1 * 1 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

theorem collarTwist_of_norm_eq_one (r : ℝ) (z : Metric.closedBall (0 : ℂ) 1)
    (hz : ‖(z : ℂ)‖ = 1) : collarTwist r z = z := by
  apply Subtype.ext
  rw [collarTwist_apply, hz, collarProfile_one]
  simp

theorem boundaryFamily_one (r : ℝ) (z : Metric.closedBall (0 : ℂ) 1) :
    boundaryFamily r (1, z) = collarTwist r z := by
  rw [collarTwist_apply, boundaryFamily]
  congr 1
  have h : ((2 * Real.pi * ((1 : unitInterval) : ℝ) * (collarProfile r ‖(z : ℂ)‖ - 1) : ℝ) : ℂ) *
      Complex.I = ((2 * Real.pi * 1 * collarProfile r ‖(z : ℂ)‖ : ℝ) : ℂ) * Complex.I -
        2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

variable (P : Finset (Metric.ball (0 : ℂ) 1))

/-- The twist about the boundary with inner radius `r` as a member of `discHomeoGroup P`, when
all marked points have norm at most `r`: it fixes the boundary circle and the marked points. -/
noncomputable def boundaryTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    discHomeoGroup P :=
  ⟨collarTwist r, fun z hz => collarTwist_of_norm_eq_one r z hz, fun z => by
    constructor
    · rintro ⟨p, hp, hpz⟩
      have hn : ‖(z : ℂ)‖ ≤ r := by
        rw [← norm_collarRotate r 1 z]
        show ‖(collarTwist r z : ℂ)‖ ≤ r
        rw [← hpz]
        exact hP p hp
      rw [collarTwist_of_le hr z hn] at hpz
      exact ⟨p, hp, hpz⟩
    · rintro ⟨p, hp, hpz⟩
      have hn : ‖(z : ℂ)‖ ≤ r := by
        rw [← hpz]
        exact hP p hp
      rw [collarTwist_of_le hr z hn]
      exact ⟨p, hp, hpz⟩⟩

variable {P}

/-- The stages of the family fix the marked points. -/
theorem boundaryFamily_punctureIncl {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (s : unitInterval) {p : Metric.ball (0 : ℂ) 1} (hp : p ∈ P) :
    boundaryFamily r (s, punctureIncl p) = p :=
  boundaryFamily_of_le hr s _ (hP p hp)

/-- The stages of the family map unmarked points to unmarked points. -/
theorem boundaryFamily_not_mem_punctures {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (s : unitInterval) {z : Metric.closedBall (0 : ℂ) 1} (hz : (z : ℂ) ∉ punctures P) :
    boundaryFamily r (s, z) ∉ punctures P := by
  rintro ⟨p, hp, hpz⟩
  have hn : ‖(z : ℂ)‖ ≤ r := by
    rw [← norm_boundaryFamily r (s, z), ← hpz]
    exact hP p hp
  rw [boundaryFamily_of_le hr s z hn] at hpz
  exact hz ⟨p, hp, hpz⟩

/-- The stage `s` of the family applied to both entries of an ordered pair. -/
noncomputable def boundaryFamilyPair {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (q : unitInterval × orderedConfig P) : orderedConfig P :=
  ⟨(⟨boundaryFamily r (q.1, q.2.1.1), mem_closedBall_zero_iff.2 (by
      rw [norm_boundaryFamily]
      exact mem_closedBall_zero_iff.1 q.2.1.1.2)⟩,
    ⟨boundaryFamily r (q.1, q.2.1.2), mem_closedBall_zero_iff.2 (by
      rw [norm_boundaryFamily]
      exact mem_closedBall_zero_iff.1 q.2.1.2.2)⟩),
    boundaryFamily_not_mem_punctures hr hP q.1 q.2.2.1,
    boundaryFamily_not_mem_punctures hr hP q.1 q.2.2.2.1,
    fun e => q.2.2.2.2 (boundaryFamily_injective r q.1 (congrArg Subtype.val e))⟩

theorem continuous_boundaryFamilyPair {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    Continuous (boundaryFamilyPair hr hP) := by
  unfold boundaryFamilyPair
  refine Continuous.subtype_mk ?_ _
  have hc1 : Continuous fun q : unitInterval × orderedConfig P => (q.1, q.2.1.1) :=
    continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hc2 : Continuous fun q : unitInterval × orderedConfig P => (q.1, q.2.1.2) :=
    continuous_fst.prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
  exact (((continuous_boundaryFamily r).comp hc1).subtype_mk _).prodMk
    (((continuous_boundaryFamily r).comp hc2).subtype_mk _)

/-- The action of the stages of the family on the configuration space: at the time `s` the
unordered pair `{x, y}` goes to the pair of the images of `x` and `y`. -/
noncomputable def boundaryFamilyConfig {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (q : unitInterval × PairConfig P) : PairConfig P :=
  Quotient.map (fun w : orderedConfig P => boundaryFamilyPair hr hP (q.1, w)) (by
    rintro a b (hab | hab)
    · exact Or.inl (by simp [boundaryFamilyPair, hab])
    · exact Or.inr (by simp [boundaryFamilyPair, hab])) q.2

theorem continuous_boundaryFamilyConfig {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r) :
    Continuous (boundaryFamilyConfig hr hP) := by
  refine (isQuotientMap_quotient_mk' (s := swapSetoid P)).continuous_lift_prod_right ?_
  show Continuous fun q : unitInterval × orderedConfig P =>
    Quotient.mk (swapSetoid P) (boundaryFamilyPair hr hP q)
  exact continuous_quotient_mk'.comp (continuous_boundaryFamilyPair hr hP)

theorem boundaryFamilyConfig_zero {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (c : PairConfig P) : boundaryFamilyConfig hr hP (0, c) = c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    refine Quotient.sound (Or.inl ?_)
    exact Prod.ext (Subtype.ext (boundaryFamily_zero r _)) (Subtype.ext (boundaryFamily_zero r _))

theorem boundaryFamilyConfig_one {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (c : PairConfig P) :
    boundaryFamilyConfig hr hP (1, c) = PairConfig.map P (boundaryTwist P hr hP) c := by
  induction c using Quotient.inductionOn with
  | _ w =>
    refine Quotient.sound (Or.inl ?_)
    exact Prod.ext (Subtype.ext (boundaryFamily_one r _)) (Subtype.ext (boundaryFamily_one r _))

/-- The moved product of the family is the product function at the moved configuration. -/
theorem movedProd_boundaryFamily {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (q : unitInterval × PairConfig P) :
    movedProd P (boundaryFamily r) q =
      PairConfig.punctureProd P (boundaryFamilyConfig hr hP q) := by
  obtain ⟨s, c⟩ := q
  induction c using Quotient.inductionOn with
  | _ w =>
    show (∏ p ∈ P, ((boundaryFamily r (s, w.1.1) - boundaryFamily r (s, punctureIncl p)) *
      (boundaryFamily r (s, w.1.2) - boundaryFamily r (s, punctureIncl p)))) =
      ∏ p ∈ P, ((boundaryFamily r (s, w.1.1) - (p : ℂ)) * (boundaryFamily r (s, w.1.2) - (p : ℂ)))
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [boundaryFamily_punctureIncl hr hP s hp]

/-- The moved squared difference of the family is the squared difference at the moved
configuration. -/
theorem movedSep_boundaryFamily {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (q : unitInterval × PairConfig P) :
    movedSep P (boundaryFamily r) q = PairConfig.sepSq P (boundaryFamilyConfig hr hP q) := by
  obtain ⟨s, c⟩ := q
  induction c using Quotient.inductionOn with
  | _ w => rfl

/-- A logarithm of `b exp (-2 π i s) - p` that is continuous in `s`, for a point `b` of the unit
circle and a point `p` of the open unit disc. -/
noncomputable def turnLog (b p : ℂ) (s : ℝ) : ℂ :=
  Complex.log b - 2 * Real.pi * s * Complex.I +
    Complex.log (1 - p * Complex.exp (2 * Real.pi * s * Complex.I) / b)

theorem norm_turn_lt {b p : ℂ} (hb : ‖b‖ = 1) (hp : ‖p‖ < 1) (s : ℝ) :
    ‖-(p * Complex.exp (2 * Real.pi * s * Complex.I) / b)‖ < 1 := by
  have h : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_neg, norm_div, norm_mul, hb, div_one, h, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hp

theorem continuous_turnLog {b p : ℂ} (hb : ‖b‖ = 1) (hp : ‖p‖ < 1) : Continuous (turnLog b p) := by
  unfold turnLog
  refine (continuous_const.sub (by fun_prop)).add (Continuous.clog (by fun_prop) fun s => ?_)
  have h := Complex.mem_slitPlane_of_norm_lt_one (norm_turn_lt hb hp s)
  rwa [← sub_eq_add_neg] at h

theorem exp_turnLog {b p : ℂ} (hb : ‖b‖ = 1) (hp : ‖p‖ < 1) (s : ℝ) :
    Complex.exp (turnLog b p s) = b * Complex.exp (-(2 * Real.pi * s * Complex.I)) - p := by
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have h1 : (1 - p * Complex.exp (2 * Real.pi * s * Complex.I) / b) ≠ 0 := by
    have h := Complex.mem_slitPlane_of_norm_lt_one (norm_turn_lt hb hp s)
    rw [← sub_eq_add_neg] at h
    exact Complex.slitPlane_ne_zero h
  rw [turnLog, Complex.exp_add, Complex.exp_sub, Complex.exp_log hb0, Complex.exp_log h1,
    Complex.exp_neg]
  have he : Complex.exp (2 * Real.pi * s * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp

theorem turnLog_one_sub_turnLog_zero (b p : ℂ) :
    turnLog b p 1 - turnLog b p 0 = -(2 * Real.pi * Complex.I) := by
  have h1 : Complex.exp (2 * Real.pi * ((1 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]
  have h0 : Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I) = 1 := by
    simp
  rw [turnLog, turnLog, h1, h0]
  push_cast
  ring

namespace LKCover

variable {P : Finset (Metric.ball (0 : ℂ) 1)}

/-- **The twist about the boundary lifts to `q ^ (2 n) t ^ 2` up to homotopy.**  Let all `n`
marked points have norm at most `r < 1`.  A continuous self-map of the cover that lies above the
action of the twist about the boundary with inner radius `r`, commutes with the covering
transformations and fixes the base point is homotopic to the covering transformation
`(2 n, 2)`: turning the boundary back by a full turn joins the twist to the identity through
homeomorphisms that fix the marked points, and meanwhile the two base points wind once around
every marked point and once around each other. -/
theorem homotopic_deck_of_boundaryTwist {r : ℝ} (hr : r < 1) (hP : ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r)
    (F : C(LKCover P, LKCover P))
    (hproj : ∀ x, proj P (F x) = PairConfig.map P (boundaryTwist P hr hP) (proj P x))
    (hdeck : ∀ a x, F (deck P a x) = deck P a (F x)) (hbase : F (base P) = base P) :
    F.Homotopic ((deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) :
      LKCover P ≃ₜ LKCover P) : C(LKCover P, LKCover P)) := by
  obtain ⟨U, V, hU, hV, hUexp, hVexp, hU0, hV0, hUdeck, hVdeck⟩ :=
    exists_logs_of_family (P := P) (continuous_boundaryFamily r) (boundaryFamily_injective r)
      (boundaryFamily_zero r)
  have hUexp' : ∀ s x, Complex.exp (U (s, x)) =
      PairConfig.punctureProd P (boundaryFamilyConfig hr hP (s, proj P x)) := fun s x => by
    rw [hUexp, movedProd_boundaryFamily hr hP]
  have hVexp' : ∀ s x, Complex.exp (V (s, x)) =
      PairConfig.sepSq P (boundaryFamilyConfig hr hP (s, proj P x)) := fun s x => by
    rw [hVexp, movedSep_boundaryFamily hr hP]
  -- the homotopy from the identity
  let Φ : unitInterval × LKCover P → LKCover P := fun q =>
    ⟨(boundaryFamilyConfig hr hP (q.1, proj P q.2), U q, V q), hUexp' q.1 q.2, hVexp' q.1 q.2⟩
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun q : unitInterval × LKCover P => (q.1, proj P q.2) :=
      continuous_fst.prodMk ((continuous_proj P).comp continuous_snd)
    exact ((continuous_boundaryFamilyConfig hr hP).comp hc).prodMk (hU.prodMk hV)
  have hpL : ∀ p ∈ P, ‖(p : ℂ)‖ < 1 := fun p _ => mem_ball_zero_iff.1 p.2
  -- the first logarithm above the base point
  have hUbase : U (1, base P) =
      (base P).1.2.1 - ((2 * P.card : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    let W : unitInterval → ℂ := fun s =>
      ∑ p ∈ P, (turnLog baseWest p (s : ℝ) + turnLog baseEast p (s : ℝ))
    have hW : Continuous W := by
      refine continuous_finsetSum _ fun p hp => ?_
      exact ((continuous_turnLog norm_baseWest (hpL p hp)).comp continuous_subtype_val).add
        ((continuous_turnLog norm_baseEast (hpL p hp)).comp continuous_subtype_val)
    have hg : Continuous fun s : unitInterval => U (s, base P) - W s :=
      (hU.comp (continuous_id.prodMk continuous_const)).sub hW
    have hint : ∀ s : unitInterval, ∃ m : ℤ, U (s, base P) - W s =
        m * (2 * Real.pi * Complex.I) := by
      intro s
      have h1 : Complex.exp (U (s, base P)) = Complex.exp (W s) := by
        rw [hUexp, Complex.exp_sum]
        show (∏ p ∈ P, ((boundaryFamily r (s, ⟨baseWest, _⟩) -
            boundaryFamily r (s, punctureIncl p)) *
          (boundaryFamily r (s, ⟨baseEast, _⟩) - boundaryFamily r (s, punctureIncl p)))) = _
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Complex.exp_add, exp_turnLog norm_baseWest (hpL p hp),
          exp_turnLog norm_baseEast (hpL p hp), boundaryFamily_punctureIncl hr hP s hp,
          boundaryFamily_of_norm_eq_one r s _ norm_baseWest,
          boundaryFamily_of_norm_eq_one r s _ norm_baseEast]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have h := Complex.eq_of_continuous_of_forall_exists_int_mul hg hint 1 0
    have hW10 : W 1 - W 0 = -(((2 * P.card : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      show (∑ p ∈ P, (turnLog baseWest p ((1 : unitInterval) : ℝ) +
          turnLog baseEast p ((1 : unitInterval) : ℝ))) -
        (∑ p ∈ P, (turnLog baseWest p ((0 : unitInterval) : ℝ) +
          turnLog baseEast p ((0 : unitInterval) : ℝ))) = _
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p ∈ P, turnLog baseWest p ((1 : unitInterval) : ℝ) +
          turnLog baseEast p ((1 : unitInterval) : ℝ) -
          (turnLog baseWest p ((0 : unitInterval) : ℝ) +
            turnLog baseEast p ((0 : unitInterval) : ℝ)) =
          -(2 * (2 * Real.pi * Complex.I)) := by
        intro p _
        have e1 := turnLog_one_sub_turnLog_zero baseWest p
        have e2 := turnLog_one_sub_turnLog_zero baseEast p
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
        linear_combination e1 + e2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    rw [hU0] at h
    linear_combination h + hW10
  -- the second logarithm above the base point
  have hVbase : V (1, base P) =
      (base P).1.2.2 - ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hg : Continuous fun s : unitInterval =>
        V (s, base P) + 2 * (2 * Real.pi * (s : ℝ) * Complex.I) := by
      refine (hV.comp (continuous_id.prodMk continuous_const)).add ?_
      fun_prop
    have hint : ∀ s : unitInterval, ∃ m : ℤ,
        V (s, base P) + 2 * (2 * Real.pi * (s : ℝ) * Complex.I) - (base P).1.2.2 =
          m * (2 * Real.pi * Complex.I) := by
      intro s
      have h1 : Complex.exp (V (s, base P) + 2 * (2 * Real.pi * (s : ℝ) * Complex.I)) =
          Complex.exp (base P).1.2.2 := by
        rw [Complex.exp_add, hVexp, (base P).2.2]
        show (boundaryFamily r (s, ⟨baseWest, _⟩) - boundaryFamily r (s, ⟨baseEast, _⟩)) ^ 2 *
          _ = (baseWest - baseEast) ^ 2
        rw [boundaryFamily_of_norm_eq_one r s _ norm_baseWest,
          boundaryFamily_of_norm_eq_one r s _ norm_baseEast, ← sub_mul, mul_pow,
          ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
        have h0 : ((2 : ℕ) : ℂ) * -(2 * Real.pi * (s : ℝ) * Complex.I) +
            2 * (2 * Real.pi * (s : ℝ) * Complex.I) = 0 := by
          push_cast
          ring
        rw [h0, Complex.exp_zero, mul_one]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      exact ⟨m, by rw [hm]; ring⟩
    have h : V (1, base P) + 2 * (2 * Real.pi * ((1 : unitInterval) : ℝ) * Complex.I) -
        (base P).1.2.2 =
        V (0, base P) + 2 * (2 * Real.pi * ((0 : unitInterval) : ℝ) * Complex.I) -
          (base P).1.2.2 :=
      Complex.eq_of_continuous_of_forall_exists_int_mul (hg.sub continuous_const) hint 1 0
    rw [hV0, Set.Icc.coe_one, Set.Icc.coe_zero] at h
    push_cast at h ⊢
    linear_combination h
  -- the map `F` is the end of the homotopy followed by the covering transformation
  have hΦdeck : ∀ a x, deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ)))
      (Φ (1, deck P a x)) =
      deck P a (deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) (Φ (1, x))) := by
    intro a x
    have h1 : Φ (1, deck P a x) = deck P a (Φ (1, x)) := by
      apply Subtype.ext
      exact Prod.ext rfl (Prod.ext (hUdeck 1 a x) (hVdeck 1 a x))
    rw [h1, ← Homeomorph.mul_apply, ← Homeomorph.mul_apply, ← map_mul, ← map_mul, mul_comm]
  have hΦbase : deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) (Φ (1, base P)) =
      base P := by
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show boundaryFamilyConfig hr hP (1, PairConfig.base P) = PairConfig.base P
      rw [boundaryFamilyConfig_one]
      exact PairConfig.map_base P _
    · show U (1, base P) + ((2 * P.card : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = _
      rw [hUbase]
      ring
    · show V (1, base P) + ((2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) = _
      rw [hVbase]
      ring
  have hF : (F : LKCover P → LKCover P) = fun x =>
      deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) (Φ (1, x)) := by
    refine eq_of_proj_eq P F.continuous
      ((deck P _).continuous.comp (hΦ.comp (continuous_const.prodMk continuous_id)))
      (fun x => ?_) hdeck hΦdeck (hbase.trans hΦbase.symm)
    rw [hproj]
    show _ = boundaryFamilyConfig hr hP (1, proj P x)
    rw [boundaryFamilyConfig_one]
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q => deck P (Multiplicative.ofAdd ((2 * P.card : ℤ), (2 : ℤ))) (Φ q)
    continuous_toFun := (deck P _).continuous.comp hΦ
    map_zero_left := fun x => ?_
    map_one_left := fun x => (congrFun hF x).symm }⟩
  show deck P _ (Φ (0, x)) = deck P _ x
  congr 1
  apply Subtype.ext
  exact Prod.ext (boundaryFamilyConfig_zero hr hP _) (Prod.ext (hU0 x) (hV0 x))

end LKCover

/-- A finite set of points of the open unit disc lies in a closed disc of radius less than
one about the origin. -/
theorem exists_lt_one_forall_norm_le (P : Finset (Metric.ball (0 : ℂ) 1)) :
    ∃ r : ℝ, r < 1 ∧ ∀ p ∈ P, ‖(p : ℂ)‖ ≤ r := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0, zero_lt_one, by simp⟩
  | insert a s _ ih =>
    obtain ⟨r, hr, h⟩ := ih
    refine ⟨max r ‖(a : ℂ)‖, max_lt hr (mem_ball_zero_iff.1 a.2), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact le_max_right _ _
    · exact (h p hp).trans (le_max_left _ _)

end Braid
