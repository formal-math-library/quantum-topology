/-
Unknotted arcs in half of the 3-sphere.
-/
import Canon.Bridge.Proofs.Knot.LongKnot.ArcExtension
import Canon.Lemmas.Checks.Knot.Proofs.LongKnotClasses
import Canon.Lemmas.Knot.CarrierRange
import Canon.Lemmas.Knot.ConnectedSum
import Canon.Lemmas.Knot.GenusOneFibred.Proofs.Classification
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Topology.RadialExtension

/-!
# Unknotted arcs in half of the 3-sphere

A knot follows the unit circle in the half `x₀ ≤ 0` of space, so the half `0 ≤ x₀` of the 3-sphere
is a ball that meets it in one arc.  The knot is an unknot exactly when this arc is unknotted: the
ball has coordinates in which the arc is a diameter.

## Main results

* `Checks.PrimeLink.exists_ball_of_isotopicB_unknot`: an unknot has an unknotted arc.  After a
  rotation of the sphere it is the closure of a long knot that is knotted in the unit ball only,
  and this long knot is straightened within the ball.
* `Checks.PrimeLink.isotopicB_unknot_of_ball`: if the arc is unknotted, then so is the knot.  The
  coordinates of the ball extend to a homeomorphism of the sphere, by a cone in the other half.
-/

open Function InnerProductGeometry Knot Metric Real Set
open scoped ContDiff Manifold

noncomputable section

namespace Checks.PrimeLink

open Published3

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : E4) 1

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-! ### The arc of an unknot -/

/-- The rotation of `ℝ⁴` that takes `(cos θ, sin θ, 0, 0)` to `(sin θ, 0, 0, -cos θ)`. -/
def turnFour : E4 ≃ₗᵢ[ℝ] E4 :=
  (coordRotation 0 3 (by decide) (-(π / 2))).trans (coordRotation 0 1 (by decide) (-(π / 2)))

/-- The rotation in coordinates. -/
theorem turnFour_apply (y : E4) : turnFour y = !₂[y 1, -y 3, y 2, -y 0] := by
  ext i
  fin_cases i <;> simp [turnFour, coordRotation_apply]

/-- The rotation moves knots of the sphere to isotopic ones. -/
theorem isotopicB_turnFour (K : Link (𝓡 3) S3 1) : K.IsotopicB (K.rotate turnFour) := by
  have h : K.rotate turnFour = (K.rotate (coordRotation 0 3 (by decide) (-(π / 2)))).rotate
      (coordRotation 0 1 (by decide) (-(π / 2))) := Link.ext fun _ _ => rfl
  rw [h]
  exact (K.isotopic_rotate_coordRotation _ _).trans (Link.isotopic_rotate_coordRotation _ _ _)

/-- The rotation moves the unit circle to the great circle through the pole. -/
theorem turnFour_stereoInv_unknotCurve (θ : ℝ) :
    turnFour (stereoInv (unknotCurve θ)) = !₂[sin θ, 0, 0, -cos θ] := by
  have h : ‖unknotCurve θ‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_three]
    simp [unknotCurve]
  rw [turnFour_apply, stereoInv_of_norm_eq_one h]
  simp [unknotCurve]

/-- The rotated unknot is the closure of the straight line. -/
theorem closure_straight : LongKnot.closure LongKnot.straight = unknot.toSphere.rotate turnFour :=
  Link.ext fun _ θ => Subtype.ext <| (LongKnot.closedCurve_eq_greatCircle LongKnot.straight
    (R := 0) (fun _ _ => rfl) (.inr (abs_nonneg _))).trans
      (turnFour_stereoInv_unknotCurve θ).symm

variable {K : Link (𝓡 3) E3 1} {c : ℝ}

/-- The last coordinate of a point of the sphere tells whether its projection is in the unit
ball. -/
theorem stereoInv_three (x : E3) :
    ((stereoInv x : E4) 3 < 0 ↔ ‖x‖ < 1) ∧ ((stereoInv x : E4) 3 = 0 ↔ ‖x‖ = 1) := by
  have h0 : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have h : (stereoInv x : E4) 3 = (‖x‖ ^ 2 - 1) / (‖x‖ ^ 2 + 1) := by
    rw [stereoInv_apply]
    rfl
  rw [h, div_lt_iff₀ h0, div_eq_iff h0.ne', zero_mul, sub_neg, sub_eq_zero]
  exact ⟨sq_lt_one_iff₀ (norm_nonneg x), pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero⟩

/-- The first coordinate of a point of the sphere has the sign of that of its projection. -/
theorem stereoInv_zero_pos (x : E3) : 0 < (stereoInv x : E4) 0 ↔ 0 < x 0 := by
  have h0 : 0 < ‖x‖ ^ 2 + 1 := by positivity
  have h : (stereoInv x : E4) 0 = 2 * x 0 / (‖x‖ ^ 2 + 1) := by
    rw [stereoInv_apply]
    rfl
  rw [h, div_pos_iff_of_pos_right h0, mul_pos_iff_of_pos_left two_pos]

/-- A knot that follows the unit circle in one half of space is, after a rotation of the sphere,
the closure of a long knot whose knotted part lies in the unit ball. -/
theorem exists_longKnot (hc : 0 < c) (h : ∀ t, cos t < c → K 0 t = unknotCurve t)
    (hpos : ∀ t, 0 < cos t → 0 < K 0 t 0) :
    ∃ J : Knot.LongKnot, LongKnot.closure J = K.toSphere.rotate turnFour ∧
      ∃ ρ < 1, Canon.Tie.IsLongKnot ρ J := by
  have hK (θ : ℝ) (hθ : cos θ < c) :
      (K.toSphere.rotate turnFour 0 θ : E4) = !₂[sin θ, 0, 0, -cos θ] := by
    rw [Link.coe_rotate_apply, Link.toSphere_apply, h θ hθ, turnFour_stereoInv_unknotCurve]
  obtain ⟨J, hJ⟩ := LongKnots.exists_closure_eq (by linarith) hK
  have hJK (s : ℝ) : (stereoInv (J s) : E4) = turnFour (stereoInv (K 0 (2 * arctan s))) := by
    have h1 : (LongKnot.closure J 0 (2 * arctan s) : E4) = stereoInv (J s) := by
      change LongKnot.closedCurve J (2 * arctan s) = _
      rw [LongKnot.closedCurve, mul_div_cancel_left₀ _ two_ne_zero, if_neg (cos_arctan_pos s).ne',
        tan_arctan]
    rw [← h1, hJ, Link.coe_rotate_apply, Link.toSphere_apply]
  have hcos (s : ℝ) : cos (2 * arctan s) = 2 / (1 + s ^ 2) - 1 := by
    rw [cos_two_mul, cos_sq_arctan, mul_one_div]
  have hin (s : ℝ) (hs : |s| < 1) : ‖J s‖ < 1 := by
    refine (stereoInv_three _).1.1 ?_
    rw [hJK, turnFour_apply]
    simp only [Matrix.cons_val]
    rw [neg_lt_zero, stereoInv_zero_pos]
    refine hpos _ ?_
    rw [hcos, sub_pos, lt_div_iff₀ (by positivity)]
    linarith [(sq_lt_one_iff_abs_lt_one s).2 hs]
  have hout (s : ℝ) (hs : 1 / (1 + c) ≤ s ^ 2) : J s = Knot.LongKnot.line s := by
    refine stereoInv_injective (Subtype.ext ?_)
    have h1 := LongKnot.stereoInv_line_tan (θ := 2 * arctan s)
    rw [mul_div_cancel_left₀ _ two_ne_zero, tan_arctan] at h1
    rw [h1 (cos_arctan_pos s).ne', ← hK, hJK]
    · rfl
    · rw [hcos, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      have := (div_le_iff₀ (by linarith : 0 < 1 + c)).1 hs
      nlinarith
  have hr1 : √(1 / (1 + c)) < 1 := by
    rw [sqrt_lt' one_pos, one_pow, div_lt_one (by linarith)]
    linarith
  set r := √(1 / (1 + c))
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr (s : ℝ) (hs : r ≤ |s|) : J s = Knot.LongKnot.line s :=
    hout s (sq_abs s ▸ (sqrt_le_left (abs_nonneg s)).1 hs)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : -r ≤ r))
    J.contDiff'.continuous.norm.continuousOn
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (max_lt hr1 (hin s₀ ((abs_le.2 hs₀).trans_lt hr1)))
  rw [max_lt_iff] at hρ
  refine ⟨J, hJ, ρ, hρ1, J.contDiff', J.deriv_ne_zero', J.injective', hr0.trans_lt hρ.1,
    fun s hs => (hr s (hρ.1.le.trans hs)).trans (LongKnots.line_eq_axis s), fun s hs => ?_⟩
  rcases le_total |s| r with h1 | h1
  · exact (hmax (abs_le.1 h1)).trans_lt hρ.2
  · rwa [hr s h1, LongKnots.line_eq_axis, Canon.Tie.norm_axis]

/-- **An unknot meets half of the sphere in an unknotted arc.** -/
theorem exists_ball_of_isotopicB_unknot (hc : 0 < c) (h : ∀ t, cos t < c → K 0 t = unknotCurve t)
    (hpos : ∀ t, 0 < cos t → 0 < K 0 t 0) (hK : K.IsotopicB unknot) :
    ∃ B : closedBall (0 : E3) 1 → S3, Continuous B ∧ Injective B ∧
      range B = {x : S3 | 0 ≤ (x : E4) 0} ∧
      (∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0) ∧
      ∀ p : closedBall (0 : E3) 1,
        B p ∈ range (K.toSphere 0) ↔ (p : E3) 1 = 0 ∧ (p : E3) 2 = 0 := by
  obtain ⟨J, hJ, ρ, hρ, hJρ⟩ := exists_longKnot hc h hpos
  have hiso : J.Isotopic LongKnot.straight := LongKnots.isotopic_iff_closure.2 <| by
    rw [hJ, closure_straight]
    exact ((isotopicB_turnFour _).symm.trans hK.toSphere).trans (isotopicB_turnFour _)
  have hline : Canon.Tie.IsLongKnot ρ LongKnot.straight :=
    ⟨LongKnot.straight.contDiff', LongKnot.straight.deriv_ne_zero', LongKnot.straight.injective',
      hJρ.radius_pos, fun s _ => LongKnots.line_eq_axis s, fun s hs => by
        rw [show LongKnot.straight s = _ from LongKnots.line_eq_axis s, Canon.Tie.norm_axis]
        exact hs⟩
  obtain ⟨L, hL, hlong, h0, h1⟩ := ((LongKnots.isotopic_iff _ _).1 hiso).within hJρ hline
  obtain ⟨Θ, ⟨hs, -, ⟨Θ', hs', hinv⟩, C, -, hCO, hid⟩, hΘ⟩ :=
    Canon.exists_supportedFamily_of_arcs hL (a := -1) (b := 1)
      (fun s t _ => (hlong s).deriv_ne_zero t) (fun s => (hlong s).injective.injOn)
      hJρ.radius_pos hρ (fun s s' t _ hn => by
        have ht : ρ ≤ |t| := le_of_not_gt fun hlt => ((hlong s).norm_lt t hlt).not_ge hn
        rw [(hlong s).eq_axis t ht, (hlong s').eq_axis t ht]) 1
  set f := Θ 1
  set g := Θ' 1
  have hgf (x : E3) : g (f x) = x := (hinv 1 x).1
  have hfg (x : E3) : f (g x) = x := (hinv 1 x).2
  have hf (x : E3) (hx : 1 ≤ ‖x‖) : f x = x :=
    hid 1 x fun h => (mem_ball_zero_iff.1 (hCO h)).not_ge hx
  have hfn (x : E3) : ‖f x‖ < 1 ↔ ‖x‖ < 1 := by
    constructor
    · intro h
      by_contra hx
      exact hx (hf x (not_lt.1 hx) ▸ h)
    · intro h
      by_contra hx
      have := congrArg g (hf (f x) (not_lt.1 hx))
      rw [hgf, hgf] at this
      exact hx (this.symm ▸ h)
  have hg (x : E3) : (‖g x‖ < 1 ↔ ‖x‖ < 1) ∧ (‖g x‖ = 1 ↔ ‖x‖ = 1) := by
    rw [← hfn, hfg]
    refine ⟨Iff.rfl, fun h => ?_, fun h => ?_⟩
    · rw [← hfg x, hf _ h.ge, h]
    · rw [← hf x h.ge, hgf, h]
  have hJf (t : ℝ) : f (J t) = Canon.Tie.axis t := by
    rw [← LongKnots.line_eq_axis]
    rcases le_or_gt |t| 1 with ht | ht
    · have := hΘ t (abs_le.1 ht)
      rwa [h0, h1] at this
    · have h2 := hJρ.eq_axis t (hρ.trans ht).le
      rw [h2, hf _ (by rw [Canon.Tie.norm_axis]; exact ht.le), LongKnots.line_eq_axis]
  have hgc : Continuous g := (hs'.comp (contDiff_const.prodMk contDiff_id)).continuous
  let B : closedBall (0 : E3) 1 → S3 := fun p =>
    Manifold.sphereEquiv turnFour.symm (stereoInv (g p))
  have hB (p : closedBall (0 : E3) 1) : turnFour (B p) = stereoInv (g p) :=
    turnFour.apply_symm_apply _
  have hB0 (p : closedBall (0 : E3) 1) : (B p : E4) 0 = -(stereoInv (g p) : E4) 3 := by
    rw [← hB, turnFour_apply]
    simp
  refine ⟨B, ?_, ?_, ?_, fun p => ?_, fun p => ?_⟩
  · exact (Manifold.contMDiff_sphereEquiv (n := 3) turnFour.symm).continuous.comp
      (continuous_stereoInv.comp (hgc.comp continuous_subtype_val))
  · intro p q h
    have h2 := stereoInv_injective ((Manifold.sphereEquiv turnFour.symm).injective h)
    exact Subtype.ext (by rw [← hfg p, h2, hfg])
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      rw [mem_ofPred_eq, hB0, neg_nonneg]
      rcases (mem_closedBall_zero_iff.1 p.2).lt_or_eq with h | h
      · exact ((stereoInv_three _).1.2 ((hg p).1.2 h)).le
      · exact ((stereoInv_three _).2.2 ((hg p).2.2 h)).le
    · intro hx
      have h3 : (Manifold.sphereEquiv turnFour x : E4) 3 = -(x : E4) 0 := by
        rw [Manifold.coe_sphereEquiv, turnFour_apply]
        simp
      obtain ⟨z, hz⟩ : Manifold.sphereEquiv turnFour x ∈ range stereoInv := by
        rw [range_stereoInv, mem_ofPred_eq, h3]
        have : (0 : ℝ) ≤ (x : E4) 0 := hx
        linarith
      have hz1 : ‖f z‖ ≤ 1 := by
        rw [← hz] at h3
        rcases (neg_nonpos.2 hx : -(x : E4) 0 ≤ 0).lt_or_eq with h | h
        · exact ((hfn z).2 ((stereoInv_three z).1.1 (h3.trans_lt h))).le
        · have := (stereoInv_three z).2.1 (h3.trans h)
          rw [hf z this.ge, this]
      refine ⟨⟨f z, mem_closedBall_zero_iff.2 hz1⟩, ?_⟩
      change Manifold.sphereEquiv turnFour.symm (stereoInv (g (f z))) = x
      rw [hgf, hz]
      exact (Manifold.sphereEquiv turnFour).symm_apply_apply x
  · rw [hB0, neg_eq_zero, (stereoInv_three _).2, (hg p).2]
  · have h2 : B p ∈ range (K.toSphere 0) ↔
        stereoInv (g p) ∈ range (K.toSphere.rotate turnFour 0) := exists_congr fun t => by
      rw [Subtype.ext_iff, Subtype.ext_iff, Link.coe_rotate_apply, ← hB, turnFour.injective.eq_iff]
    rw [h2, ← hJ, LongKnots.stereoInv_mem_range_closure_iff]
    constructor
    · rintro ⟨s, h3⟩
      rw [← hfg p, ← h3, hJf]
      simp [Canon.Tie.axis]
    · rintro ⟨h3, h4⟩
      refine ⟨(p : E3) 0, ?_⟩
      rw [← hgf (J _), hJf]
      congr 1
      ext i
      fin_cases i <;> simp [Canon.Tie.axis, h3, h4]

/-! ### The knot of an unknotted arc -/

/-- The sphere seen from the first coordinate direction, as a ball. -/
def shadow (y : E4) : E3 := !₂[y 1, y 2, y 3]

/-- The shadow of a point of the sphere lies in the unit ball. -/
theorem norm_shadow_sq (y : S3) : ‖shadow y‖ ^ 2 = 1 - (y : E4) 0 ^ 2 := by
  have h := norm_sq_eq_sum_four (y : E4)
  rw [norm_eq_of_mem_sphere] at h
  rw [norm_sq_eq_sum_three]
  simp only [shadow, Matrix.cons_val]
  linarith

/-- The point of the lower half of the sphere over a point of the unit ball. -/
def lower (p : closedBall (0 : E3) 1) : S3 :=
  ⟨!₂[-√(1 - ‖(p : E3)‖ ^ 2), (p : E3) 0, (p : E3) 1, (p : E3) 2], by
    have h := mem_closedBall_zero_iff.1 p.2
    have h0 : 0 ≤ 1 - ‖(p : E3)‖ ^ 2 := by nlinarith [norm_nonneg (p : E3)]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_sum_four]
    simp only [Matrix.cons_val]
    rw [neg_sq, sq_sqrt h0, norm_sq_eq_sum_three]
    ring⟩

/-- The point of the lower half over a point of the ball has this point as its shadow. -/
theorem shadow_lower (p : closedBall (0 : E3) 1) : shadow (lower p) = p := by
  ext i
  fin_cases i <;> rfl

/-- Two points of the sphere with one shadow and first coordinates of one sign are equal. -/
theorem eq_of_shadow_eq {y z : S3} (h : shadow y = shadow z)
    (h0 : 0 ≤ (y : E4) 0 * (z : E4) 0) : y = z := by
  have h1 := norm_shadow_sq y
  rw [h, norm_shadow_sq] at h1
  have h2 : (y : E4) 0 = (z : E4) 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : (y : E4) 0 ^ 2 = (z : E4) 0 ^ 2) with e | e
    · exact e
    · rw [e] at h0 ⊢
      nlinarith
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h2, congrArg (fun p : E3 => p 0) h, congrArg (fun p : E3 => p 1) h,
    congrArg (fun p : E3 => p 2) h]

/-- The lower half is parametrised continuously. -/
theorem continuous_lower : Continuous lower := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The shadow of a point of the sphere as a point of the ball. -/
def shadowBall (y : S3) : closedBall (0 : E3) 1 :=
  ⟨shadow y, mem_closedBall_zero_iff.2 <| (sq_le_one_iff₀ (norm_nonneg _)).1 <| by
    rw [norm_shadow_sq]
    linarith [sq_nonneg ((y : E4) 0)]⟩

/-- The shadow moves continuously. -/
theorem continuous_shadow : Continuous shadow := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The shadow moves continuously, as a point of the ball. -/
theorem continuous_shadowBall : Continuous shadowBall :=
  (continuous_shadow.comp continuous_subtype_val).subtype_mk _

/-- The height of the lower half over a point of the ball. -/
theorem lower_apply_zero (p : closedBall (0 : E3) 1) :
    (lower p : E4) 0 = -√(1 - ‖(p : E3)‖ ^ 2) := rfl

/-- A parametrisation of the upper half of the sphere by the ball extends to a homeomorphism of
the sphere, which on the lower half is a cone. -/
theorem exists_homeomorph_of_ball {B : closedBall (0 : E3) 1 → S3} (hc : Continuous B)
    (hi : Injective B) (hr : range B = {x : S3 | 0 ≤ (x : E4) 0})
    (h1 : ∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0) :
    ∃ (h : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1) (Φ : S3 ≃ₜ S3),
      (∀ u, (h u : E3) = shadow (B ⟨u, sphere_subset_closedBall u.2⟩)) ∧
      (∀ y : S3, 0 ≤ (y : E4) 0 → Φ y = B (shadowBall y)) ∧
      ∀ y : S3, (y : E4) 0 < 0 → Φ y = lower (h.radialExtensionClosedBall (shadowBall y)) := by
  have hn (u : sphere (0 : E3) 1) :
      (B ⟨u, sphere_subset_closedBall u.2⟩ : E4) 0 = 0 :=
    (h1 ⟨u, _⟩).1 (norm_eq_of_mem_sphere u)
  let h₀ : sphere (0 : E3) 1 → sphere (0 : E3) 1 := fun u =>
    ⟨shadow (B ⟨u, sphere_subset_closedBall u.2⟩), mem_sphere_zero_iff_norm.2 <| by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_shadow_sq, hn]
      norm_num⟩
  have hbij : Bijective h₀ := by
    constructor
    · intro u v huv
      have := hi (eq_of_shadow_eq (congrArg Subtype.val huv) (by rw [hn, zero_mul]))
      exact Subtype.ext (congrArg (fun p : closedBall (0 : E3) 1 => (p : E3)) this)
    · intro v
      have hv : (lower ⟨v, sphere_subset_closedBall v.2⟩ : E4) 0 = 0 := by
        rw [lower_apply_zero]
        simp [norm_eq_of_mem_sphere v]
      obtain ⟨p, hp⟩ : lower ⟨v, sphere_subset_closedBall v.2⟩ ∈ range B := hr ▸ hv.ge
      refine ⟨⟨p, mem_sphere_zero_iff_norm.2 ((h1 p).2 (hp ▸ hv))⟩, Subtype.ext ?_⟩
      change shadow (B p) = v
      rw [hp, shadow_lower]
  have hhc : Continuous h₀ := (continuous_shadow.comp (continuous_subtype_val.comp
    (hc.comp (continuous_subtype_val.subtype_mk _)))).subtype_mk _
  let h : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h₀ hbij) hhc
  let H := h.radialExtensionClosedBall
  let Φ : S3 → S3 := fun y => if 0 ≤ (y : E4) 0 then B (shadowBall y) else lower (H (shadowBall y))
  have hΦ : Continuous Φ := by
    refine Continuous.if_le (hc.comp continuous_shadowBall)
      (continuous_lower.comp (H.continuous.comp continuous_shadowBall)) continuous_const
      (by fun_prop) fun y hy => ?_
    have hy1 : ‖shadow y‖ = 1 := by
      rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_shadow_sq, ← hy]
      norm_num
    have hu : (H (shadowBall y) : E3) = shadow (B (shadowBall y)) :=
      h.radialExtension_of_mem_sphere ⟨shadow y, mem_sphere_zero_iff_norm.2 hy1⟩
    refine eq_of_shadow_eq (by rw [shadow_lower, hu]) ?_
    rw [(h1 (shadowBall y)).1 hy1, zero_mul]
  have hpos (p : closedBall (0 : E3) 1) : 0 ≤ (B p : E4) 0 := by
    have : B p ∈ {x : S3 | 0 ≤ (x : E4) 0} := hr ▸ mem_range_self p
    exact this
  have hHn (p : closedBall (0 : E3) 1) : ‖(H p : E3)‖ = ‖(p : E3)‖ := h.norm_radialExtension _
  have hneg (y : S3) (hy : (y : E4) 0 < 0) : (lower (H (shadowBall y)) : E4) 0 = (y : E4) 0 := by
    rw [lower_apply_zero, hHn, show ‖(shadowBall y : E3)‖ ^ 2 = _ from norm_shadow_sq y,
      sub_sub_cancel, sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]
  have hΦb : Bijective Φ := by
    constructor
    · intro y z hyz
      simp only [Φ] at hyz
      split_ifs at hyz with hy hz hz
      · exact eq_of_shadow_eq (congrArg (fun p : closedBall (0 : E3) 1 => (p : E3)) (hi hyz))
          (mul_nonneg hy hz)
      · have := hpos (shadowBall y)
        rw [hyz, hneg z (not_le.1 hz)] at this
        exact absurd this hz
      · have := hpos (shadowBall z)
        rw [← hyz, hneg y (not_le.1 hy)] at this
        exact absurd this hy
      · have h2 := congrArg (fun x : S3 => shadow x) hyz
        simp only [shadow_lower] at h2
        exact eq_of_shadow_eq (congrArg (fun p : closedBall (0 : E3) 1 => (p : E3))
          (H.injective (Subtype.ext h2)))
          (mul_nonneg_of_nonpos_of_nonpos (not_le.1 hy).le (not_le.1 hz).le)
    · intro z
      rcases le_or_gt 0 ((z : E4) 0) with hz | hz
      · obtain ⟨p, rfl⟩ : z ∈ range B := hr ▸ hz
        have hp : shadowBall (-lower (-p)) = p := Subtype.ext <| PiLp.ext fun i => by
          fin_cases i <;> exact neg_neg _
        have hp0 : 0 ≤ ((-lower (-p) : S3) : E4) 0 := by
          exact neg_nonneg.2 (neg_nonpos.2 (sqrt_nonneg _))
        exact ⟨-lower (-p), (if_pos hp0).trans (by rw [hp])⟩
      · have hz' : lower (shadowBall z) = z := eq_of_shadow_eq (shadow_lower _) <|
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (sqrt_nonneg _)) hz.le
        have hq : shadowBall (lower (H.symm (shadowBall z))) = H.symm (shadowBall z) :=
          Subtype.ext (shadow_lower _)
        have h0 : (lower (H.symm (shadowBall z)) : E4) 0 < 0 := by
          rw [lower_apply_zero, ← hHn, H.apply_symm_apply, ← lower_apply_zero, hz']
          exact hz
        exact ⟨lower (H.symm (shadowBall z)), (if_neg h0.not_ge).trans (by
          rw [hq, H.apply_symm_apply, hz'])⟩
  refine ⟨h, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hΦb) hΦ, fun u => rfl,
    fun y hy => if_pos hy, fun y hy => if_neg hy.not_ge⟩

/-- The radial extension of a homeomorphism that keeps the axis keeps the axis. -/
theorem radialExtension_mem_axis_iff (h : sphere (0 : E3) 1 ≃ₜ sphere (0 : E3) 1)
    (hh : ∀ u, (h u : E3) 1 = 0 ∧ (h u : E3) 2 = 0 ↔ (u : E3) 1 = 0 ∧ (u : E3) 2 = 0) (p : E3) :
    h.radialExtension p 1 = 0 ∧ h.radialExtension p 2 = 0 ↔ p 1 = 0 ∧ p 2 = 0 := by
  change Homeomorph.radialFun h p 1 = 0 ∧ Homeomorph.radialFun h p 2 = 0 ↔ _
  by_cases hp : p = 0
  · simp [hp, Homeomorph.radialFun_zero]
  · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
    simp only [Homeomorph.radialFun, dif_neg hp, PiLp.smul_apply, smul_eq_mul, mul_eq_zero, hn,
      false_or]
    rw [hh]
    simp [Homeomorph.unitDir, hp]

/-- **A knot that meets half of the sphere in an unknotted arc is an unknot**, if it follows the
unit circle in the other half. -/
theorem isotopicB_unknot_of_ball (hc : 0 < c) (h : ∀ t, cos t < c → K 0 t = unknotCurve t)
    (hpos : ∀ t, 0 < cos t → 0 < K 0 t 0) {B : closedBall (0 : E3) 1 → S3} (hB : Continuous B)
    (hi : Injective B) (hr : range B = {x : S3 | 0 ≤ (x : E4) 0})
    (h1 : ∀ p : closedBall (0 : E3) 1, ‖(p : E3)‖ = 1 ↔ (B p : E4) 0 = 0)
    (hK : ∀ p : closedBall (0 : E3) 1,
      B p ∈ range (K.toSphere 0) ↔ (p : E3) 1 = 0 ∧ (p : E3) 2 = 0) : K.IsotopicB unknot := by
  obtain ⟨g, Φ, hg, hΦ, hΦ'⟩ := exists_homeomorph_of_ball hB hi hr h1
  have hU (x : S3) : x ∈ range (unknot.toSphere 0) ↔ (x : E4) 2 = 0 ∧ (x : E4) 3 = 0 := by
    rw [← Link.carrier_eq_range, carrier_unknot_toSphere_eq_greatCircle]
    rfl
  have hL (x : S3) (hx : (x : E4) 0 ≤ 0) :
      x ∈ range (K.toSphere 0) ↔ (x : E4) 2 = 0 ∧ (x : E4) 3 = 0 := by
    rw [← hU]
    refine exists_congr fun t => ?_
    have ht (hn : ¬ 0 < cos t) : K 0 t = unknotCurve t := h t ((not_lt.1 hn).trans_lt hc)
    rw [Link.toSphere_apply, Link.toSphere_apply]
    constructor
    · rintro rfl
      rw [ht fun h0 => hx.not_gt ((stereoInv_zero_pos _).2 (hpos t h0))]
      rfl
    · rintro rfl
      rw [ht fun h0 => hx.not_gt ((stereoInv_zero_pos _).2 h0)]
      rfl
  have hax (u : sphere (0 : E3) 1) :
      (g u : E3) 1 = 0 ∧ (g u : E3) 2 = 0 ↔ (u : E3) 1 = 0 ∧ (u : E3) 2 = 0 := by
    rw [hg, ← hK ⟨u, sphere_subset_closedBall u.2⟩, hL]
    · rfl
    · exact ((h1 ⟨u, sphere_subset_closedBall u.2⟩).1 (norm_eq_of_mem_sphere u)).le
  have key (y : S3) : Φ y ∈ range (K.toSphere 0) ↔ y ∈ range (unknot.toSphere 0) := by
    rw [hU]
    rcases le_or_gt 0 ((y : E4) 0) with hy | hy
    · rw [hΦ y hy, hK]
      rfl
    · rw [hΦ' y hy, hL _ (neg_nonpos.2 (sqrt_nonneg _))]
      exact radialExtension_mem_axis_iff g hax (shadow y)
  have hcoarse : CoarseEquivalent K.toSphere.carrier unknot.toSphere.carrier := by
    refine ⟨Φ.symm, ?_⟩
    rw [Link.carrier_eq_range, Link.carrier_eq_range, Φ.symm.image_eq_preimage_symm]
    exact Set.ext key
  refine Link.isotopic_of_isotopic_toSphere ?_
  rcases GenusOneFibred.isotopicB_of_coarseEquivalent unknot_isotopic_reverse hcoarse with e | e
  · exact e
  · rwa [mirror_unknot_eq] at e

end Checks.PrimeLink
