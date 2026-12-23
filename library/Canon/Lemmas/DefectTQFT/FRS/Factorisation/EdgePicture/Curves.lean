/-
The straight picture of the edge and its turn.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.EdgePicture.Turn
import Canon.Lemmas.DefectTQFT.Manifold.PlaneHalfTurn

/-!
# The straight picture of the edge and its turn

The ribbons of the straight picture are two vertical lines and two pieces of the graph of the
height.  The turn about the vertex on the line of `M` keeps those right of the pairing; the other
three become curves whose coordinates are those of turned radii.

## Main definitions

* `DefectTQFT.FRS.straightPoint`, `DefectTQFT.FRS.straightRibbon`: the straight picture.
* `DefectTQFT.FRS.edgeTurnPoint`, `DefectTQFT.FRS.turnedAcross`, `DefectTQFT.FRS.turnedHeight`,
  `DefectTQFT.FRS.turnBox`: the turned picture.

## Main results

* `DefectTQFT.FRS.exists_isIsotopy_edgeTurnPoint`: the turn is the end of an isotopy.
* `DefectTQFT.FRS.straightPoint_image`: the parametrisation of the straight picture.
-/

open Set Real Filter RibbonGraphB CompactFamily
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- The rectangles of the three coupons after the turn. -/
def turnBox : Fin 3 → GridBox
  | 0 => ⟨26, 19, 6, 2⟩
  | 1 => ⟨8, 19, 3, 2⟩
  | 2 => ⟨37 / 2, 34, 3, 2⟩

/-- The six ribbons in the straight picture, as sets. -/
def straightRibbon (e : ℝ → ℝ) : Fin 6 → Set (ℝ × ℝ)
  | 0 => {30} ×ˢ Icc 0 19
  | 1 => {30} ×ˢ Icc 21 40
  | 2 => (fun u => (u, e u)) '' Icc (41 / 2) 28
  | 3 => {10} ×ˢ Icc 21 40
  | 4 => (fun u => (u, e u)) '' Icc 11 (39 / 2)
  | 5 => {10} ×ˢ Icc 0 19

/-! ### The straight picture -/

/-- The distance from the centre of the turn along the line of `M`. -/
def straightDepth (s : ℝ) : ℝ :=
  1 + (1 - s) + 18 * (1 - s) ^ 3

/-- The parametrised ribbons of the straight picture. -/
def straightPoint : Fin 6 → ℝ → ℝ × ℝ
  | 0 => fun s => (30, 19 * s)
  | 1 => fun s => (30, 21 + 19 * s)
  | 2 => fun s => (28 - 15 / 2 * s, edgeTurnHeight (28 - 15 / 2 * s))
  | 3 => fun s => (10, 20 + straightDepth s)
  | 4 => fun s => (11 + 17 / 2 * s, edgeTurnHeight (11 + 17 / 2 * s))
  | 5 => fun s => (10, 20 - straightDepth (1 - s))

theorem contDiff_straightDepth : ContDiff ℝ ∞ straightDepth := by
  unfold straightDepth
  fun_prop

theorem straightDepth_lt {s s' : ℝ} (h : s < s') : straightDepth s' < straightDepth s := by
  unfold straightDepth
  nlinarith [sq_nonneg ((1 - s) + (1 - s') / 2), sq_nonneg (1 - s'), sub_pos.2 h]

theorem straightDepth_le {s s' : ℝ} (h : s ≤ s') : straightDepth s' ≤ straightDepth s :=
  h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (straightDepth_lt h).le

theorem straightDepth_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    straightDepth s ∈ Icc (1 : ℝ) 20 := by
  have h0 := straightDepth_le hs.1
  have h1 := straightDepth_le hs.2
  norm_num [straightDepth] at h0 h1 ⊢
  constructor <;> linarith

theorem deriv_straightDepth_neg (s : ℝ) : deriv straightDepth s < 0 := by
  have h : HasDerivAt straightDepth (0 + (-1) + 18 * ((3 : ℕ) * (1 - s) ^ (3 - 1) * (-1))) s :=
    ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id' s).const_sub 1)).add
      ((((hasDerivAt_id' s).const_sub 1).pow 3).const_mul 18)
  rw [h.deriv]
  push_cast
  nlinarith [sq_nonneg (1 - s)]

/-- The parametrised ribbons fill those of the straight picture. -/
theorem straightPoint_image (r : Fin 6) :
    straightPoint r '' Icc 0 1 = straightRibbon edgeTurnHeight r := by
  have up : ∀ {f : ℝ → ℝ} {a b : ℝ}, Continuous f → Monotone f → f 0 = a → f 1 = b →
      f '' Icc 0 1 = Icc a b := fun hc hm ha hb =>
    ha ▸ hb ▸ hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hm.monotoneOn _)
  have down : ∀ {f : ℝ → ℝ} {a b : ℝ}, Continuous f → Antitone f → f 1 = a → f 0 = b →
      f '' Icc 0 1 = Icc a b := fun hc hm ha hb =>
    ha ▸ hb ▸ hc.continuousOn.image_Icc_of_antitoneOn zero_le_one (hm.antitoneOn _)
  have hd : Continuous straightDepth := contDiff_straightDepth.continuous
  have vert : ∀ (c : ℝ) (f : ℝ → ℝ),
      (fun s => (c, f s)) '' Icc 0 1 = {c} ×ˢ (f '' Icc 0 1) := fun c f => by
    rw [singleton_prod, image_image]
  fin_cases r
  · exact (vert 30 _).trans (congrArg _
      (up (by fun_prop) (fun _ _ h => by linarith) (by norm_num) (by norm_num)))
  · exact (vert 30 _).trans (congrArg _
      (up (by fun_prop) (fun _ _ h => by linarith) (by norm_num) (by norm_num)))
  · exact (image_image (fun u => (u, edgeTurnHeight u)) (fun s => 28 - 15 / 2 * s) _).symm.trans
      (congrArg _ (down (by fun_prop) (fun _ _ h => by linarith) (by norm_num) (by norm_num)))
  · exact (vert 10 _).trans (congrArg _ (down (by fun_prop)
      (fun _ _ h => by linarith [straightDepth_le h])
      (by norm_num [straightDepth]) (by norm_num [straightDepth])))
  · exact (image_image (fun u => (u, edgeTurnHeight u)) (fun s => 11 + 17 / 2 * s) _).symm.trans
      (congrArg _ (up (by fun_prop) (fun _ _ h => by linarith) (by norm_num) (by norm_num)))
  · exact (vert 10 _).trans (congrArg _ (down (by fun_prop)
      (fun a b h => by linarith [straightDepth_le (show 1 - b ≤ 1 - a by linarith)])
      (by norm_num [straightDepth]) (by norm_num [straightDepth])))

/-! ### The turned picture -/

/-- The point to which the turn moves `p`. -/
def edgeTurnPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (10 + (cos (edgeTurnAngle ((p.1 - 10) ^ 2 + (p.2 - 20) ^ 2)) * (p.1 - 10) -
      sin (edgeTurnAngle ((p.1 - 10) ^ 2 + (p.2 - 20) ^ 2)) * (p.2 - 20)),
    20 + (sin (edgeTurnAngle ((p.1 - 10) ^ 2 + (p.2 - 20) ^ 2)) * (p.1 - 10) +
      cos (edgeTurnAngle ((p.1 - 10) ^ 2 + (p.2 - 20) ^ 2)) * (p.2 - 20)))

/-- The sideways coordinates along the turned ribbons. -/
def turnedAcross (r : Fin 6) (s : ℝ) : ℝ :=
  (edgeTurnPoint (straightPoint r s)).1

/-- The heights along the turned ribbons. -/
def turnedHeight (r : Fin 6) (s : ℝ) : ℝ :=
  (edgeTurnPoint (straightPoint r s)).2

/-- **The turn is the end of an isotopy** supported left of the pairing. -/
theorem exists_isIsotopy_edgeTurnPoint :
    ∃ (K : Set (ℝ × ℝ)) (φ : ℝ → ℝ × ℝ → ℝ × ℝ),
      IsIsotopy K φ ∧ K ⊆ Ioo 2 18 ×ˢ Ioo 1 33 ∧ ∀ p, φ 1 p = edgeTurnPoint p := by
  obtain ⟨φ, hφ, e⟩ := exists_isIsotopy_turn (10, 20) (R := 63 / 8) (by norm_num)
    contDiff_edgeTurnAngle fun q hq => edgeTurnAngle_of_ge (by linarith)
  refine ⟨_, φ, hφ, fun p hp => ?_, fun p => e p⟩
  replace hp : (p.1 - 10) ^ 2 + (p.2 - 20) ^ 2 ≤ (63 / 8 : ℝ) ^ 2 := hp
  obtain ⟨a, a'⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (show (p.1 - 10) ^ 2 ≤ (63 / 8 : ℝ) ^ 2 by nlinarith [sq_nonneg (p.2 - 20)]) (by norm_num))
  obtain ⟨b, b'⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (show (p.2 - 20) ^ 2 ≤ (63 / 8 : ℝ) ^ 2 by nlinarith [sq_nonneg (p.1 - 10)]) (by norm_num))
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem edgeTurnPoint_injective : Function.Injective edgeTurnPoint := by
  obtain ⟨K, φ, hφ, -, e⟩ := exists_isIsotopy_edgeTurnPoint
  exact funext e ▸ (hφ.bijective 1).1

theorem edgeTurnPoint_of_near {p : ℝ × ℝ}
    (h : (p.1 - 10) ^ 2 + (p.2 - 20) ^ 2 ≤ 2025 / 256) :
    edgeTurnPoint p = (20 - p.1, 40 - p.2) := by
  simp only [edgeTurnPoint, edgeTurnAngle_of_le h, cos_pi, sin_pi]
  exact Prod.ext (by ring) (by ring)

theorem edgeTurnPoint_of_far {p : ℝ × ℝ}
    (h : 3969 / 64 ≤ (p.1 - 10) ^ 2 + (p.2 - 20) ^ 2) : edgeTurnPoint p = p := by
  simp only [edgeTurnPoint, edgeTurnAngle_of_ge h, cos_zero, sin_zero]
  exact Prod.ext (by ring) (by ring)

theorem edgeTurnPoint_vertical (t : ℝ) :
    edgeTurnPoint (10, 20 + t) = (10 - t * sin (edgeTurnAngle (t ^ 2)),
      20 + t * cos (edgeTurnAngle (t ^ 2))) := by
  simp only [edgeTurnPoint, sub_self, add_sub_cancel_left, mul_zero, zero_sub, zero_add,
    zero_pow two_ne_zero]
  exact Prod.ext (by ring) (by ring)

theorem contDiff_edgeTurnPoint : ContDiff ℝ ∞ edgeTurnPoint := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      edgeTurnAngle ((p.1 - 10) ^ 2 + (p.2 - 20) ^ 2) :=
    contDiff_edgeTurnAngle.comp (by fun_prop)
  have hc := h.cos
  have hs := h.sin
  unfold edgeTurnPoint
  fun_prop

theorem contDiff_straightPoint (r : Fin 6) : ContDiff ℝ ∞ (straightPoint r) := by
  have h := contDiff_edgeTurnHeight
  have h' := contDiff_straightDepth
  fin_cases r <;> simp only [straightPoint] <;> fun_prop

theorem contDiff_turnedAcross (r : Fin 6) : ContDiff ℝ ∞ (turnedAcross r) :=
  (contDiff_edgeTurnPoint.comp (contDiff_straightPoint r)).fst

theorem contDiff_turnedHeight (r : Fin 6) : ContDiff ℝ ∞ (turnedHeight r) :=
  (contDiff_edgeTurnPoint.comp (contDiff_straightPoint r)).snd

/-- Where two ribbons meet in the straight picture they meet after the turn, and only there. -/
theorem eq_of_turn_eq {r r' : Fin 6} {s s' : ℝ} (h : turnedAcross r s = turnedAcross r' s')
    (h' : turnedHeight r s = turnedHeight r' s') : straightPoint r s = straightPoint r' s' :=
  edgeTurnPoint_injective (Prod.ext h h')

/-- The lines on the side of `N` do not move. -/
theorem turn_right {r : Fin 6} (hr : r = 0 ∨ r = 1 ∨ r = 2) {s : ℝ} (hs : s ≤ 4 / 3) :
    (turnedAcross r s, turnedHeight r s) = straightPoint r s := by
  refine edgeTurnPoint_of_far ?_
  rcases hr with rfl | rfl | rfl <;> simp only [straightPoint] <;>
    nlinarith [sq_nonneg (edgeTurnHeight (28 - 15 / 2 * s) - 20)]

theorem turn_three (s : ℝ) :
    turnedAcross 3 s = 10 - turnSide (straightDepth s) ∧
      turnedHeight 3 s = 20 + turnRise (straightDepth s) :=
  Prod.ext_iff.1 (edgeTurnPoint_vertical (straightDepth s))

theorem turn_five (s : ℝ) :
    turnedAcross 5 s = 10 + turnSide (straightDepth (1 - s)) ∧
      turnedHeight 5 s = 20 - turnRise (straightDepth (1 - s)) := by
  have h := Prod.ext_iff.1 (edgeTurnPoint_vertical (-straightDepth (1 - s)))
  simp only [neg_sq, neg_mul, ← sub_eq_add_neg, sub_neg_eq_add] at h
  exact h

variable {v : ℝ}

theorem edgeTurnPoint_inner (hv : v ∈ Icc (0 : ℝ) (45 / 16)) :
    edgeTurnPoint (10 + v, edgeTurnHeight (10 + v)) = (10 - v, 20 + edgeTurnDip (10 + v)) := by
  have e : edgeTurnHeight (10 + v) = 20 - edgeTurnDip (10 + v) := by
    rw [edgeTurnHeight, edgeTurnLift_eq_zero (by linarith [hv.2]), add_zero]
  rw [edgeTurnPoint_of_near, e]
  · exact Prod.ext (by ring) (by ring)
  · obtain ⟨a, a'⟩ := edgeTurnDip_mem (10 + v)
    simp only [e]
    rcases le_or_gt v (41 / 16) with h | h
    · nlinarith [hv.1]
    · rw [edgeTurnDip_eq_zero (.inr (by linarith))]
      nlinarith [hv.1, hv.2]

theorem edgeTurnPoint_middle (hv : v ∈ Icc (41 / 16 : ℝ) 8) :
    edgeTurnPoint (10 + v, edgeTurnHeight (10 + v)) = (10 + turnRise v, 20 + turnSide v) := by
  have e : edgeTurnHeight (10 + v) = 20 := by
    rw [edgeTurnHeight, edgeTurnLift_eq_zero (by linarith [hv.2]),
      edgeTurnDip_eq_zero (.inr (by linarith [hv.1]))]
    norm_num
  simp only [edgeTurnPoint, e, add_sub_cancel_left, sub_self, mul_zero, sub_zero, add_zero,
    zero_pow two_ne_zero, turnRise, turnSide]
  exact Prod.ext (by ring) (by ring)

theorem edgeTurnPoint_outer (hv : 63 / 8 ≤ v) :
    edgeTurnPoint (10 + v, edgeTurnHeight (10 + v)) = (10 + v, edgeTurnHeight (10 + v)) :=
  edgeTurnPoint_of_far (by nlinarith [sq_nonneg (edgeTurnHeight (10 + v) - 20)])

/-- Along the edge from the vertex on `M` the sideways coordinate is that of a turned radius. -/
theorem edgeTurnPoint_fst (hv : 0 ≤ v) :
    (edgeTurnPoint (10 + v, edgeTurnHeight (10 + v))).1 = 10 + turnRise v := by
  rcases le_or_gt v (45 / 16) with h | h
  · rw [edgeTurnPoint_inner ⟨hv, h⟩, (turn_inner ⟨hv, h⟩).2]
    ring
  rcases le_or_gt v 8 with h' | h'
  · rw [edgeTurnPoint_middle ⟨by linarith, h'⟩]
  · rw [edgeTurnPoint_outer (by linarith), (turn_outer (by linarith)).2]

theorem le_edgeTurnPoint_snd (hv : v ∈ Icc (0 : ℝ) 20) :
    20 ≤ (edgeTurnPoint (10 + v, edgeTurnHeight (10 + v))).2 := by
  rcases le_or_gt v (45 / 16) with h | h
  · rw [edgeTurnPoint_inner ⟨hv.1, h⟩]
    exact le_add_of_nonneg_right (edgeTurnDip_mem _).1
  rcases le_or_gt v 8 with h' | h'
  · rw [edgeTurnPoint_middle ⟨by linarith, h'⟩]
    exact le_add_of_nonneg_right (turnSide_nonneg hv.1)
  · rw [edgeTurnPoint_outer (by linarith)]
    simp only [edgeTurnHeight, edgeTurnDip_eq_zero (.inr (show 201 / 16 ≤ 10 + v by linarith))]
    linarith [edgeTurnLift_nonneg (u := 10 + v) (by linarith [hv.2])]

theorem turn_four (s : ℝ) :
    turnedAcross 4 s =
        (edgeTurnPoint (10 + (1 + 17 / 2 * s), edgeTurnHeight (10 + (1 + 17 / 2 * s)))).1 ∧
      turnedHeight 4 s =
        (edgeTurnPoint (10 + (1 + 17 / 2 * s), edgeTurnHeight (10 + (1 + 17 / 2 * s)))).2 := by
  rw [show (10 : ℝ) + (1 + 17 / 2 * s) = 11 + 17 / 2 * s by ring]
  exact ⟨rfl, rfl⟩

theorem turnedAcross_four {s : ℝ} (hs : -(2 / 17) ≤ s) :
    turnedAcross 4 s = 10 + turnRise (1 + 17 / 2 * s) :=
  (turn_four s).1.trans (edgeTurnPoint_fst (by linarith))

theorem turnedHeight_four_inner {s : ℝ} (h : 1 + 17 / 2 * s ∈ Icc (0 : ℝ) (45 / 16)) :
    turnedHeight 4 s = 20 + edgeTurnDip (10 + (1 + 17 / 2 * s)) := by
  rw [(turn_four s).2, edgeTurnPoint_inner h]

theorem turnedHeight_four_middle {s : ℝ} (h : 1 + 17 / 2 * s ∈ Icc (41 / 16 : ℝ) 8) :
    turnedHeight 4 s = 20 + turnSide (1 + 17 / 2 * s) := by
  rw [(turn_four s).2, edgeTurnPoint_middle h]

theorem turnedHeight_four_outer {s : ℝ} (h : 63 / 8 ≤ 1 + 17 / 2 * s) :
    turnedHeight 4 s = edgeTurnHeight (10 + (1 + 17 / 2 * s)) := by
  rw [(turn_four s).2, edgeTurnPoint_outer h]

theorem le_turnedHeight_four {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 20 ≤ turnedHeight 4 s := by
  rw [(turn_four s).2]
  exact le_edgeTurnPoint_snd ⟨by linarith [hs.1], by linarith [hs.2]⟩

end DefectTQFT.FRS

end
