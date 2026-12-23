/-
The two ends of the motion of the three turns at a vertex of a graph link.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeFamily
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Manifold3.TrivalentGraphLink

/-!
# The ends of the motion at a vertex

The motion starts at the turn of the tangle continued by a pair of strands, and ends in the
coordinate planes of the node, at curves whose coordinate across the band goes monotonely from
one leg to the other.

## Main results

* `Clasper.GraphLink.nodeCurve_zero_image_turn`,
  `Clasper.GraphLink.nodeCurve_zero_image_strands`, `Clasper.GraphLink.isStrandPair_startStrands`:
  the start.
* `Clasper.GraphLink.antitoneOn_axialB`, `Clasper.GraphLink.abs_axialB_lt`,
  `Clasper.GraphLink.axialA_pi_lt`: the end.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace Clasper.GraphLink

open Polar (coreRadius coreHeight polarPoint)
open ModelBridge (breadth starOf)
open Canon.UnknotTube (V)
open Canon.Clasper (nodeTurn)

/-- The reversal of heights for a form of the tangle. -/
def mirrorMap (b : Bool) (p : ℝ × ℂ) : ℝ × ℂ := (mirrorSign b * p.1, p.2)

/-- Turning to a slot commutes with the reversal of heights. -/
theorem slotRot_mirrorMap (b : Bool) (k : Fin 3) (p : ℝ × ℂ) :
    slotRot k (mirrorMap b p) = mirrorMap b (slotRot k p) := rfl

/-- The curves for either form of the tangle differ by the reversal of heights. -/
theorem nodeCurve_eq_mirrorMap (b : Bool) (v : ℝ) (k : Fin 3) (φ : ℝ) :
    nodeCurve b v k φ =
      mirrorMap b (slotRot k (polarPoint φ (nodeRadius v φ) (nodeHeight v φ))) := rfl

/-- At the start the radius is that of the turn. -/
theorem nodeRadius_zero (φ : ℝ) : nodeRadius 0 φ = turnRadius φ := by
  simp [nodeRadius, stage_of_le (j := 1) (v := 0) (by norm_num)]

/-- At the start the height is that of the core, faded out along the legs. -/
theorem nodeHeight_zero (φ : ℝ) : nodeHeight 0 φ = (1 - legWeight φ) * coreHeight φ := by
  simp [nodeHeight, stage_of_le (j := 0) (v := 0) (by norm_num),
    stage_of_le (j := 2) (v := 0) (by norm_num)]

/-- At the end the radius is that of the last shape. -/
theorem nodeRadius_one (φ : ℝ) : nodeRadius 1 φ = ovalRadius φ := by
  simp [nodeRadius, stage_of_ge (j := 1) (v := 1) (by norm_num)]

/-! ### The end -/

/-- The coordinate along the axis of the point of the last shape. -/
def axialA (φ : ℝ) : ℝ := ovalRadius φ / breadth * (√3 / 2 * cos φ + sin φ / 2)

/-- The coordinate across, along the next axis, of the point of the last shape. -/
def axialB (φ : ℝ) : ℝ := ovalRadius φ / breadth * sin φ

/-- Away from `sin φ = 0` at the front the coordinate across of the last shape, in closed form. -/
theorem ovalRadius_mul_sin (φ : ℝ) (h : cos φ < 1) :
    ovalRadius φ * sin φ = (1 - frontWeight φ) * (backRadius φ * sin φ) +
      frontWeight φ * (if 0 ≤ sin φ then 8 / 5 else -(1 + 3 / 5 * dropWeight φ)) := by
  rcases lt_trichotomy (sin φ) 0 with hs | hs | hs
  · rw [if_neg (not_le.2 hs), ovalRadius, sideRadius_of_neg hs]
    field_simp [hs.ne]
  · have hc : cos φ ≤ -1 / 10 := by
      nlinarith [Real.sin_sq_add_cos_sq φ, neg_one_le_cos φ]
    simp [hs, frontWeight_eq_zero hc]
  · rw [if_pos hs.le, ovalRadius, sideRadius_of_pos hs]
    field_simp

/-- The coordinate across at the back is monotone in the sine, between `-1` and `8/5`. -/
theorem back_mul_le {s t : ℝ} (hs : -1 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    (73 / 50 + 4 / 25 * s - 3 / 10 * s ^ 2) * s ≤ (73 / 50 + 4 / 25 * t - 3 / 10 * t ^ 2) * t ∧
      -1 ≤ (73 / 50 + 4 / 25 * t - 3 / 10 * t ^ 2) * t ∧
      (73 / 50 + 4 / 25 * s - 3 / 10 * s ^ 2) * s ≤ 8 / 5 := by
  have mono : ∀ {s t : ℝ}, -1 ≤ s → s ≤ t → t ≤ 1 →
      (73 / 50 + 4 / 25 * s - 3 / 10 * s ^ 2) * s ≤
        (73 / 50 + 4 / 25 * t - 3 / 10 * t ^ 2) * t := by
    intro s t hs hst ht
    have h : 0 ≤ 73 / 50 + 4 / 25 * (t + s) - 3 / 10 * (t ^ 2 + t * s + s ^ 2) := by
      have a : ∀ {x : ℝ}, -1 ≤ x → x ≤ 1 → x ^ 2 ≤ 1 := fun h h' => by nlinarith
      nlinarith [a hs (hst.trans ht), a (hs.trans hst) ht, sq_nonneg (t - s)]
    nlinarith [mul_nonneg (sub_nonneg.2 hst) h]
  refine ⟨mono hs hst ht, ?_, ?_⟩
  · have := mono le_rfl (hs.trans hst) ht
    linarith
  · have := mono hs (hst.trans ht) le_rfl
    linarith

/-- **The coordinate across goes monotonely from one leg to the other.** -/
theorem antitoneOn_ovalRadius_mul_sin :
    AntitoneOn (fun φ => ovalRadius φ * sin φ) (Ioo 0 (2 * π)) := by
  have hpi := pi_pos
  have hmid : ∀ x ∈ Ioo 0 (2 * π), π / 2 ≤ x → x ≤ 3 * π / 2 → cos x ≤ 0 := fun x _ a c =>
    cos_nonpos_of_pi_div_two_le_of_le a (by linarith)
  have f : ∀ x y : ℝ, cos x ≤ cos y → frontWeight x ≤ frontWeight y := fun x y h =>
    smoothTransition.monotone (by linarith)
  have d : ∀ x y : ℝ, cos x ≤ cos y → dropWeight x ≤ dropWeight y := fun x y h =>
    smoothTransition.monotone (by linarith)
  intro x hx y hy hxy
  show ovalRadius y * sin y ≤ ovalRadius x * sin x
  rw [ovalRadius_mul_sin _ (cos_lt_one_of_mem hx), ovalRadius_mul_sin _ (cos_lt_one_of_mem hy)]
  obtain ⟨gx, gx'⟩ := frontWeight_mem x
  obtain ⟨gy, gy'⟩ := frontWeight_mem y
  obtain ⟨dx, dx'⟩ := dropWeight_mem x
  obtain ⟨dy, dy'⟩ := dropWeight_mem y
  set X := backRadius x * sin x
  set Y := backRadius y * sin y
  rcases le_or_gt x π with hx' | hx'
  · have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1.le hx'
    have hX : 0 ≤ X ∧ X ≤ 8 / 5 :=
      ⟨mul_nonneg (zero_le_one.trans (backRadius_mem x).1) hs,
        (back_mul_le (neg_one_le_sin x) le_rfl (sin_le_one x)).2.2⟩
    rw [if_pos hs]
    rcases le_or_gt y π with hy' | hy'
    · have hsy : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi hy.1.le hy'
      have hc := cos_le_cos_of_nonneg_of_le_pi hx.1.le hy' hxy
      rw [if_pos hsy]
      rcases le_or_gt x (π / 2) with hh | hh
      · rw [frontWeight_eq_one (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1], hh⟩)]
        have hY : Y ≤ 8 / 5 := (back_mul_le (neg_one_le_sin y) le_rfl (sin_le_one y)).2.2
        nlinarith
      · have hsd : sin y ≤ sin x := by
          rw [← sin_pi_sub x, ← sin_pi_sub y]
          exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have hYX : Y ≤ X := (back_mul_le (neg_one_le_sin y) hsd (sin_le_one x)).1
        nlinarith [mul_le_mul_of_nonneg_left hYX (sub_nonneg.2 gy'),
          mul_nonneg (sub_nonneg.2 (f y x hc)) (sub_nonneg.2 hX.2)]
    · have hsy : sin y < 0 := by
        rw [← sin_sub_two_pi]
        exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hy.2]) (by linarith)
      rw [if_neg (not_le.2 hsy)]
      have hY : Y ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans (backRadius_mem y).1) hsy.le
      nlinarith
  · have hy' : π < y := hx'.trans_le hxy
    have hs : ∀ z, π < z → z < 2 * π → sin z < 0 := fun z a c => by
      rw [← sin_sub_two_pi]
      exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have hsx := hs x hx' hx.2
    have hsy := hs y hy' hy.2
    rw [if_neg (not_le.2 hsx), if_neg (not_le.2 hsy)]
    have hc : cos x ≤ cos y := by
      rw [← cos_two_pi_sub x, ← cos_two_pi_sub y]
      exact cos_le_cos_of_nonneg_of_le_pi (by linarith [hy.2]) (by linarith) (by linarith)
    rcases le_or_gt y (3 * π / 2) with hh | hh
    · have hsd : sin y ≤ sin x := by
        rw [← neg_le_neg_iff, ← sin_sub_pi x, ← sin_sub_pi y]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hcy : cos y ≤ 0 := hmid y hy (by linarith) hh
      have h0 := dropWeight_eq_zero (φ := y) (by linarith)
      have h0' := dropWeight_eq_zero (φ := x) (by linarith)
      rw [h0, h0']
      obtain ⟨hYX, hX1, -⟩ := back_mul_le (neg_one_le_sin y) hsd (sin_le_one x)
      change Y ≤ X at hYX
      change -1 ≤ X at hX1
      nlinarith [mul_le_mul_of_nonneg_left hYX (sub_nonneg.2 gy'),
        mul_nonneg (sub_nonneg.2 (f x y hc)) (show 0 ≤ X + 1 by linarith)]
    · have hcy : 0 ≤ cos y := by
        rw [← cos_two_pi_sub y]
        exact cos_nonneg_of_mem_Icc ⟨by linarith [hy.2], by linarith⟩
      rw [frontWeight_eq_one hcy]
      have hX1 : -1 ≤ X := (back_mul_le (neg_one_le_sin x) le_rfl (sin_le_one x)).2.1
      nlinarith [mul_le_mul_of_nonneg_left (d x y hc) gx,
        mul_nonneg (sub_nonneg.2 gx') (show 0 ≤ X + 1 by linarith)]

/-- The coordinate across of the last shape does not increase within a full turn. -/
theorem antitoneOn_axialB : AntitoneOn axialB (Ioo 0 (2 * π)) := fun x hx y hy h => by
  simp only [axialB, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (antitoneOn_ovalRadius_mul_sin hx hy h) breadth_pos.le

/-- The bound that separates the crossings of the coordinate planes: it is short of the back
along the first axis and beyond the crossings of the second one. -/
def axialBound : ℝ := 197 / 200

/-- The axial bound is positive. -/
theorem axialBound_pos : 0 < axialBound := by norm_num [axialBound]

/-- The back of the end is beyond the bound. -/
theorem axialA_pi_lt : axialA π < -axialBound := by
  have h3 : (173 : ℝ) / 100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  simp [axialA, axialBound, ovalRadius, frontWeight_eq_zero (φ := π) (by simp; norm_num),
    backRadius, breadth]
  linarith

/-- The end passes the second axis only at the middle of the back. -/
theorem eq_pi_of_axialB_eq_zero {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) (h : axialB φ = 0) : φ = π := by
  have hR : ovalRadius φ ≠ 0 := by linarith [one_le_ovalRadius (cos_lt_one_of_mem hφ)]
  have hs : sin φ = 0 := by
    simpa [axialB, hR, breadth_pos.ne'] using h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hs
  have h0 : (0 : ℝ) < n := by
    by_contra hn0
    linarith [hφ.1, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn0) pi_pos.le]
  have h2 : (n : ℝ) < 2 := by nlinarith [hφ.2, pi_pos]
  have a : 0 < n := by exact_mod_cast h0
  have b : n < 2 := by exact_mod_cast h2
  rw [← hn, show n = 1 by omega]
  simp

/-- **Where the end is behind along the first axis it is within the bound along the second.** -/
theorem abs_axialB_lt {φ : ℝ} (hφ : φ ∈ Ioo 0 (2 * π)) (h : axialA φ ≤ 0) :
    |axialB φ| < axialBound := by
  have hpi := pi_pos
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hR := one_le_ovalRadius (cos_lt_one_of_mem hφ)
  have hs : sin (φ + π / 3) ≤ 0 := by
    rw [sin_add, cos_pi_div_three, sin_pi_div_three]
    have : 0 < ovalRadius φ / breadth := div_pos (by linarith) breadth_pos
    rw [axialA] at h
    have := nonpos_of_mul_nonpos_right h this
    linarith
  have hlo : 2 * π / 3 ≤ φ := by
    by_contra hn
    linarith [sin_pos_of_pos_of_lt_pi (x := φ + π / 3) (by linarith [hφ.1]) (by linarith)]
  have hhi : φ ≤ 5 * π / 3 := by
    by_contra hn
    have := sin_pos_of_pos_of_lt_pi (x := φ + π / 3 - 2 * π) (by linarith)
      (by linarith [hφ.2])
    rw [sin_sub_two_pi] at this
    linarith
  have htop : ovalRadius (2 * π / 3) * sin (2 * π / 3) < 197 / 200 * breadth := by
    have hc : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    have hsn : sin (2 * π / 3) = √3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
    rw [ovalRadius, frontWeight_eq_zero (by rw [hc]; norm_num), backRadius, hsn, breadth]
    have : √3 < (17321 : ℝ) / 10000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    nlinarith
  have hbot : -(197 / 200 * breadth) < ovalRadius (5 * π / 3) * sin (5 * π / 3) := by
    have hc : cos (5 * π / 3) = 1 / 2 := by
      rw [show 5 * π / 3 = 2 * π - π / 3 by ring, cos_two_pi_sub, cos_pi_div_three]
    have hsn : sin (5 * π / 3) < 0 := by
      rw [show 5 * π / 3 = 2 * π - π / 3 by ring, sin_two_pi_sub, sin_pi_div_three]
      linarith
    rw [ovalRadius, frontWeight_eq_one (by rw [hc]; norm_num), sideRadius_of_neg hsn,
      dropWeight_eq_zero (by rw [hc]; norm_num), breadth, sub_self, zero_mul, zero_add, one_mul,
      div_neg, neg_mul, div_mul_cancel₀ _ hsn.ne]
    norm_num
  have e1 := antitoneOn_ovalRadius_mul_sin
    (show 2 * π / 3 ∈ Ioo 0 (2 * π) from ⟨by linarith, by linarith⟩) hφ hlo
  have e2 := antitoneOn_ovalRadius_mul_sin hφ
    (show 5 * π / 3 ∈ Ioo 0 (2 * π) from ⟨by linarith, by linarith⟩) hhi
  simp only at e1 e2
  rw [abs_lt, axialB, axialBound, div_mul_eq_mul_div, lt_div_iff₀ breadth_pos,
    div_lt_iff₀ breadth_pos]
  constructor <;> linarith

/-! ### The start -/

/-- The cosine of the direction of the end of a turn. -/
def turnCos : ℝ := 2 / √7

/-- The cosine of the end of a turn lies between `0.75` and `0.76`. -/
theorem turnCos_bounds : 75 / 100 < turnCos ∧ turnCos < 76 / 100 := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √7 := by positivity
  rw [turnCos, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> nlinarith

/-- At the end of a turn the core has the radius `√7` and the coordinate `2` along the band. -/
theorem coreRadius_mul_turnCos {φ : ℝ} (h : cos φ = turnCos) :
    coreRadius φ = √7 ∧ coreRadius φ * cos φ = 2 := by
  have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √7 := by positivity
  have : √(cos φ ^ 2 + 3) = 5 / √7 := by
    rw [h, turnCos, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow, h7]
    norm_num
  have e : coreRadius φ = √7 := by
    rw [coreRadius, this, h, turnCos, ← add_div, div_eq_iff h0.ne']
    nlinarith
  exact ⟨e, by rw [e, h, turnCos]; field_simp⟩

/-- A point of the core is in `Re ζ ≤ 2` exactly from the end of the turn on. -/
theorem coreRadius_mul_cos_le_iff (φ : ℝ) : coreRadius φ * cos φ ≤ 2 ↔ cos φ ≤ turnCos := by
  have hb := turnCos_bounds
  set a := arccos turnCos
  have ha : cos a = turnCos := cos_arccos (by linarith) (by linarith)
  obtain ⟨-, h2⟩ := coreRadius_mul_turnCos ha
  constructor
  · intro h
    by_contra hn
    rw [not_le, ← ha] at hn
    have := Polar.coreRadius_lt hn
    nlinarith [Polar.coreRadius_pos a, Polar.coreRadius_pos φ]
  · intro h
    rcases le_or_gt (cos φ) 0 with hc | hc
    · nlinarith [Polar.coreRadius_pos φ]
    rw [← ha] at h
    rcases h.lt_or_eq with hlt | he
    · nlinarith [Polar.coreRadius_lt hlt, Polar.coreRadius_pos φ]
    · rw [coreRadius, he, ← coreRadius]; exact h2.le

/-- At the start, away from the legs, the curve is the core of the turn. -/
theorem nodeCurve_zero_eq_core (b : Bool) (k : Fin 3) {φ : ℝ} (h : cos φ ≤ 81 / 100) :
    nodeCurve b 0 k φ =
      mirrorMap b (slotRot k (polarPoint φ (coreRadius φ) (coreHeight φ))) := by
  simp [nodeCurve_eq_mirrorMap, nodeRadius_zero, nodeHeight_zero, turnRadius, legWeight_eq_zero h]

/-- **At the start the curves contain the turns.** -/
theorem nodeCurve_zero_image_turn (k : Fin 3) :
    nodeCurve false 0 k '' {φ | φ ∈ Ioo 0 (2 * π) ∧ cos φ ≤ turnCos} =
      slotRot k '' stdTurn := by
  have hb := turnCos_bounds
  have hpi := pi_pos
  have hset : stdTurn =
      (fun t : ℝ => mirrorMap false (stdTube (t, 0))) '' Icc (π / 3) (5 * π / 3) :=
    image_congr fun t _ => by simp [mirrorMap, mirrorSign]
  have hre : ∀ t : ℝ, (stdTube (t, 0)).2.re = 1 + 2 * cos t := fun t => by
    simp [stdTube, Complex.exp_ofReal_mul_I_re]
  simp only [hset, image_image]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨φ, ⟨-, hc⟩, rfl⟩
    obtain ⟨t, ht⟩ := Polar.exists_stdTube_eq φ
    set t' := toIcoMod two_pi_pos 0 t with ht'
    have hp : stdTube (t', 0) = stdTube (t, 0) :=
      Periodic.sub_zsmul_eq (f := fun t : ℝ => stdTube (t, 0))
        (fun t => stdTube_add_two_pi t 0) _
    have hI : t' ∈ Ico 0 (2 * π) := by simpa [ht'] using toIcoMod_mem_Ico two_pi_pos 0 t
    have hct : cos t' ≤ 1 / 2 := by
      have h2 := (coreRadius_mul_cos_le_iff φ).2 hc
      have := hre t'
      rw [hp, ht] at this
      simp [polarPoint, Complex.exp_ofReal_mul_I_re] at this
      linarith
    refine ⟨t', ⟨?_, ?_⟩, ?_⟩
    · by_contra hn
      rw [not_le] at hn
      have := cos_lt_cos_of_nonneg_of_le_pi hI.1 (by linarith : π / 3 ≤ π) hn
      rw [cos_pi_div_three] at this
      linarith
    · by_contra hn
      rw [not_le] at hn
      have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [hI.2] : 0 ≤ 2 * π - t')
        (by linarith : π / 3 ≤ π) (by linarith)
      rw [cos_pi_div_three, cos_two_pi_sub] at this
      linarith
    · show slotRot k (mirrorMap false (stdTube (t', 0))) = _
      rw [hp, ht, nodeCurve_zero_eq_core false k (by linarith), slotRot_mirrorMap]
  · rintro _ ⟨t, ht, rfl⟩
    set a := (stdTube (t, 0)).2.arg
    set φ := toIcoMod two_pi_pos 0 a with hφ
    have hpt : polarPoint φ (coreRadius φ) (coreHeight φ) = stdTube (t, 0) := by
      rw [← Polar.polarPoint_arg t]
      refine Periodic.sub_zsmul_eq (f := fun φ : ℝ => polarPoint φ (coreRadius φ) (coreHeight φ))
        (fun x => ?_) _
      simp only [polarPoint, Polar.periodic_coreRadius x, Polar.periodic_coreHeight x]
      push_cast
      rw [add_mul (x : ℂ), Complex.exp_periodic]
    have hct : cos t ≤ 1 / 2 := by
      rcases le_or_gt t π with h | h
      · rw [← cos_pi_div_three]
        exact cos_le_cos_of_nonneg_of_le_pi (by positivity) h ht.1
      · rw [← cos_pi_div_three, ← cos_two_pi_sub t]
        exact cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith [ht.2])
    have hc : cos φ ≤ turnCos := by
      refine (coreRadius_mul_cos_le_iff φ).1 ?_
      have := hre t
      rw [← hpt] at this
      simp [polarPoint, Complex.exp_ofReal_mul_I_re] at this
      linarith
    have hI : φ ∈ Ico 0 (2 * π) := by simpa [hφ] using toIcoMod_mem_Ico two_pi_pos 0 a
    refine ⟨φ, ⟨⟨hI.1.lt_of_ne fun e => ?_, hI.2⟩, hc⟩, ?_⟩
    · rw [← e, cos_zero] at hc; linarith
    · rw [nodeCurve_zero_eq_core false k (by linarith), hpt]
      rfl

/-- The coordinate along the band of the first shape. -/
def turnAlong (φ : ℝ) : ℝ := turnRadius φ * cos φ

/-- Along the legs the core stays within the lines of the legs. -/
theorem coreRadius_le_leg {φ : ℝ} (h : 81 / 100 ≤ cos φ) (h1 : cos φ < 1) :
    coreRadius φ ≤ 8 / 5 / |sin φ| := by
  have hs := abs_pos.2 (sin_ne_zero_of_cos h1 (by linarith))
  set s := |sin φ| with hsdef
  have hsc : s ^ 2 + cos φ ^ 2 = 1 := by rw [hsdef, sq_abs]; exact Real.sin_sq_add_cos_sq φ
  have hs2 : s ^ 2 ≤ 3439 / 10000 := by nlinarith
  have hcs2 : (cos φ * s) ^ 2 ≤ 22565 / 100000 := by
    rw [mul_pow]; nlinarith [sq_nonneg (cos φ ^ 2 - 6561 / 10000)]
  have hcs : cos φ * s ≤ 47505 / 100000 := by
    nlinarith [mul_nonneg (show 0 ≤ cos φ by linarith) hs.le]
  by_contra hn
  rw [not_le, div_lt_iff₀ hs] at hn
  have hR := Polar.coreRadius_sq φ
  -- `R s > 8/5` while `R² = 2 c R + 3`
  have h2 : (coreRadius φ * s) ^ 2 = 2 * (cos φ * s) * (coreRadius φ * s) + 3 * s ^ 2 := by
    linear_combination s ^ 2 * hR
  nlinarith

/-- Towards the middle of the band the first shape moves out along it. -/
theorem turnAlong_lt {x y : ℝ} (h : 3 / 4 ≤ cos x) (hxy : cos x < cos y) (hy : cos y < 1) :
    turnAlong x < turnAlong y := by
  have hC : coreRadius x * cos x < coreRadius y * cos y :=
    mul_lt_mul'' (Polar.coreRadius_lt hxy) hxy (Polar.coreRadius_pos x).le (by linarith)
  obtain ⟨a0, a1⟩ := legWeight_mem x
  obtain ⟨c0, c1⟩ := legWeight_mem y
  have hw : legWeight x ≤ legWeight y := smoothTransition.monotone (by linarith)
  simp only [turnAlong, turnRadius]
  set C := coreRadius x * cos x
  set C' := coreRadius y * cos y
  rw [show ∀ (φ : ℝ) (w : ℝ), ((1 - w) * coreRadius φ + w * (8 / 5 / |sin φ|)) * cos φ =
    (1 - w) * (coreRadius φ * cos φ) + w * (8 / 5 / |sin φ| * cos φ) from fun φ w => by ring,
    show ∀ (φ : ℝ) (w : ℝ), ((1 - w) * coreRadius φ + w * (8 / 5 / |sin φ|)) * cos φ =
    (1 - w) * (coreRadius φ * cos φ) + w * (8 / 5 / |sin φ| * cos φ) from fun φ w => by ring]
  rcases le_or_gt (cos y) (81 / 100) with hy' | hy'
  · rw [legWeight_eq_zero hy', legWeight_eq_zero (φ := x) (by linarith)]; linarith
  have hL' : C' ≤ 8 / 5 / |sin y| * cos y :=
    mul_le_mul_of_nonneg_right (coreRadius_le_leg hy'.le hy) (by linarith)
  rcases le_or_gt (cos x) (81 / 100) with hx' | hx'
  · rw [legWeight_eq_zero hx']
    nlinarith [mul_le_mul_of_nonneg_left hL' c0]
  have hL : C ≤ 8 / 5 / |sin x| * cos x :=
    mul_le_mul_of_nonneg_right (coreRadius_le_leg hx'.le (hxy.trans hy)) (by linarith)
  have hsy := abs_pos.2 (sin_ne_zero_of_cos hy (by linarith))
  have hsxy : |sin y| ≤ |sin x| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  have hLL : 8 / 5 / |sin x| * cos x < 8 / 5 / |sin y| * cos y :=
    mul_lt_mul' (div_le_div_of_nonneg_left (by norm_num) hsy hsxy) hxy (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hLL.le c0, mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 hL),
    mul_le_mul_of_nonneg_left hC.le (sub_nonneg.2 c1)]

/-- The interval of the angles of the strands of the upper side. -/
def strandInterval : Set ℝ := Icc (arctan (8 / 13)) (arccos turnCos)

/-- The cosine and the sine of the direction of slope `8/13`, with a lower bound for the cosine.
-/
theorem cos_arctan_strand : cos (arctan (8 / 13)) = 13 / √233 ∧
    sin (arctan (8 / 13)) = 8 / √233 ∧ 85 / 100 < cos (arctan (8 / 13)) := by
  have e : √(1 + (8 / 13 : ℝ) ^ 2) = √233 / 13 := by
    rw [show (1 + (8 / 13 : ℝ) ^ 2) = 233 / 13 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h0 : 0 < √233 := by positivity
  have hc : cos (arctan (8 / 13)) = 13 / √233 := by rw [cos_arctan, e]; field_simp
  refine ⟨hc, by rw [sin_arctan, e]; field_simp, ?_⟩
  rw [hc, lt_div_iff₀ h0]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 233 by norm_num)]

/-- The angles of the strands lie in the first quadrant, between that of the slope `8/13` and the
end of the turn. -/
theorem strand_bounds {φ : ℝ} (h : φ ∈ strandInterval) :
    turnCos ≤ cos φ ∧ cos φ ≤ cos (arctan (8 / 13)) ∧ 0 < φ ∧ φ < π / 2 := by
  have hb := turnCos_bounds
  have h0 : 0 < arctan (8 / 13) := by rw [← arctan_zero]; exact arctan_strictMono (by norm_num)
  have hlt : arccos turnCos < π / 2 := arccos_lt_pi_div_two.2 (by linarith)
  refine ⟨?_, ?_, h0.trans_le h.1, h.2.trans_lt hlt⟩
  · rw [← cos_arccos (by linarith : -1 ≤ turnCos) (by linarith)]
    exact cos_le_cos_of_nonneg_of_le_pi (by linarith [h.1]) (arccos_le_pi _) h.2
  · exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith [h.2, pi_pos]) h.1

/-- The strands at the start, in the coordinates of their slot. -/
def startStrands (b : Bool) : Set (ℝ × ℂ) :=
  (fun φ => mirrorMap b (polarPoint φ (nodeRadius 0 φ) (nodeHeight 0 φ))) '' strandInterval ∪
    (fun φ => mirrorMap b (polarPoint φ (nodeRadius 0 φ) (nodeHeight 0 φ))) ''
      ((fun φ => 2 * π - φ) '' strandInterval)

/-- The start is made of the turn and of the start strands. -/
theorem nodeCurve_zero_image_strands (b : Bool) (k : Fin 3) :
    nodeCurve b 0 k '' (strandInterval ∪ (fun φ => 2 * π - φ) '' strandInterval) =
      slotRot k '' startStrands b := by
  rw [startStrands, image_union, image_union, image_image (g := slotRot k),
    image_image (g := slotRot k)]
  rfl

/-- The radius of the turn is symmetric about the band. -/
theorem turnRadius_two_pi_sub (φ : ℝ) : turnRadius (2 * π - φ) = turnRadius φ := by
  simp only [turnRadius, legWeight, coreRadius, cos_two_pi_sub, sin_two_pi_sub, abs_neg]

/-- **At the start the curves go on from the turns as pairs of strands.** -/
theorem isStrandPair_startStrands (b : Bool) : IsStrandPair (startStrands b) := by
  have hb := turnCos_bounds
  obtain ⟨hc1, hs1, hc85⟩ := cos_arctan_strand
  have hKc : IsCompact strandInterval := isCompact_Icc
  have hmem : arctan (8 / 13) ≤ arccos turnCos := by
    rw [← arccos_cos (x := arctan (8 / 13)) (arctan_zero ▸ (arctan_strictMono (by norm_num)).le)
      (by linarith [arctan_lt_pi_div_two (8 / 13), pi_pos])]
    exact arccos_le_arccos (by linarith)
  have hcos : ∀ φ ∈ strandInterval, cos φ < 1 := fun φ h => by
    obtain ⟨-, -, h0, h1⟩ := strand_bounds h
    exact cos_lt_one_of_mem ⟨h0, by linarith [pi_pos]⟩
  have hanti : StrictAntiOn turnAlong strandInterval := fun x hx y hy hxy => by
    obtain ⟨a, -, a0, -⟩ := strand_bounds hx
    obtain ⟨c, -, -, c1⟩ := strand_bounds hy
    exact turnAlong_lt (by linarith)
      (cos_lt_cos_of_nonneg_of_le_pi a0.le (by linarith [pi_pos]) hxy) (hcos x hx)
  have hcont : ContinuousOn turnAlong strandInterval := fun φ h =>
    ((contDiffAt_turnRadius (hcos φ h)).continuousAt.mul
      continuous_cos.continuousAt).continuousWithinAt
  -- the ends
  set α := arctan (8 / 13)
  set β := arccos turnCos
  have hα : α ∈ strandInterval := ⟨le_rfl, hmem⟩
  have hβ : β ∈ strandInterval := ⟨hmem, le_rfl⟩
  have h233 : √233 ≠ 0 := by positivity
  have eα : turnAlong α = 13 / 5 := by
    rw [turnAlong, (radius_eq_leg (φ := α) (by linarith)).1, hs1, hc1,
      abs_of_pos (by positivity)]
    field_simp
  have hβc : cos β = turnCos := cos_arccos (by linarith) (by linarith)
  have eβ : turnAlong β = 2 := by
    rw [turnAlong, turnRadius, legWeight_eq_zero (by linarith)]
    linarith [(coreRadius_mul_turnCos hβc).2]
  have himg : turnAlong '' strandInterval = Icc 2 (13 / 5) := by
    refine Subset.antisymm ?_ (by rw [← eα, ← eβ]; exact intermediate_value_Icc' hmem hcont)
    rintro _ ⟨φ, hφ, rfl⟩
    rw [← eα, ← eβ]
    exact ⟨hanti.antitoneOn hφ hβ hφ.2, hanti.antitoneOn hα hφ hφ.1⟩
  -- the inverse
  set ι := invFunOn turnAlong strandInterval
  have hι : ∀ s ∈ Icc (2 : ℝ) (13 / 5), ι s ∈ strandInterval ∧ turnAlong (ι s) = s := by
    intro s hs
    rw [← himg] at hs
    exact ⟨invFunOn_mem hs, invFunOn_eq hs⟩
  have hιl : ∀ φ ∈ strandInterval, ι (turnAlong φ) = φ := fun φ h =>
    hanti.injOn.leftInvOn_invFunOn h
  have hιc : ContinuousOn ι (Icc 2 (13 / 5)) := by
    refine continuousOn_iff_isClosed.2 fun C hC =>
      ⟨turnAlong '' (strandInterval ∩ C), ((hKc.inter_right hC).image_of_continuousOn
        (hcont.mono inter_subset_left)).isClosed, Subset.antisymm ?_ ?_⟩
    · rintro s ⟨hsC, hs⟩
      exact ⟨⟨ι s, ⟨(hι s hs).1, hsC⟩, (hι s hs).2⟩, hs⟩
    · rintro s ⟨⟨φ, ⟨hφ, hC'⟩, rfl⟩, hs⟩
      exact ⟨by rw [mem_preimage, hιl φ hφ]; exact hC', hs⟩
  set F : Bool → ℝ → ℝ := fun u s =>
    mirrorSign b * nodeHeight 0 (if u then ι s else 2 * π - ι s)
  set g : Bool → ℝ → ℝ := fun u s =>
    (if u then 1 else -1) * (turnRadius (ι s) * sin (ι s))
  refine ⟨F, g, fun u => ⟨?_, ?_⟩, fun u => ?_, fun u s hs => ?_, fun s hs => ?_, ?_⟩
  · have hH : ∀ φ ∈ Ioo (0 : ℝ) (2 * π), ContinuousAt (nodeHeight 0) φ := fun φ h =>
      ((contDiffAt_nodeHeight 0 (cos_lt_one_of_mem h)).continuousAt.comp
        (f := fun x : ℝ => ((0 : ℝ), x)) (continuousAt_const.prodMk continuousAt_id))
    intro s hs
    obtain ⟨-, -, a, c⟩ := strand_bounds (hι s hs).1
    refine continuousWithinAt_const.mul ?_
    cases u
    · simp only [Bool.false_eq_true, if_false]
      exact (hH _ ⟨by linarith [pi_pos], by linarith⟩).comp_continuousWithinAt
        (continuousWithinAt_const.sub (hιc s hs))
    · exact (hH _ ⟨a, by linarith [pi_pos]⟩).comp_continuousWithinAt (hιc s hs)
  · intro s hs
    refine continuousWithinAt_const.mul ?_
    exact ((contDiffAt_turnRadius (hcos _ (hι s hs).1)).continuousAt.comp_continuousWithinAt
      (hιc s hs)).mul (continuous_sin.continuousAt.comp_continuousWithinAt (hιc s hs))
  · have e : ι 2 = β := by rw [← eβ]; exact hιl β hβ
    obtain ⟨eR, hR2⟩ := coreRadius_mul_turnCos hβc
    have h7 : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hsin : coreRadius β * sin β = √3 := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by norm_num)
        (mul_nonneg (Polar.coreRadius_pos β).le
          (sin_nonneg_of_nonneg_of_le_pi (arccos_nonneg _) (arccos_le_pi _)))]
      have := congrArg (· ^ 2) hR2
      have hR7 : coreRadius β ^ 2 = 7 := by rw [eR, h7]
      linear_combination -hR7 + this - coreRadius β ^ 2 * Real.sin_sq_add_cos_sq β
    refine ⟨?_, ?_⟩
    · have hh : ∀ θ, coreRadius θ = coreRadius β → cos θ = cos β →
          |sin θ| = |sin β| → nodeHeight 0 θ = 0 := by
        intro θ hθ hcθ hsθ
        rw [nodeHeight_zero, Polar.coreHeight, Polar.coreSurface, Polar.norm_coreRadius_sub_one]
        have hs2 : (coreRadius θ * sin θ) ^ 2 = 3 := by
          rw [hθ, mul_pow, ← sq_abs (sin θ), hsθ, sq_abs, ← mul_pow, hsin,
            Real.sq_sqrt (by norm_num)]
        have hx : coreRadius θ * cos θ = 2 := by rw [hθ, hcθ]; exact hR2
        simp [pow_succ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        grobner
      simp only [F]
      rw [e, hh _ ?_ ?_ ?_, mul_zero] <;> cases u <;>
        simp [coreRadius, cos_two_pi_sub, sin_two_pi_sub]
    · simp only [g]
      rw [e, turnRadius, legWeight_eq_zero (by linarith)]
      cases u <;> simp [hsin]
  · simp only [F, abs_mul, abs_mirrorSign, one_mul]
    refine abs_nodeHeight_lt 0 ?_
    cases u <;> simp [cos_two_pi_sub, hcos _ (hι s hs).1]
  · obtain ⟨ha, hc, a, c⟩ := strand_bounds (hι s hs).1
    set φ := ι s
    have hR := one_le_turnRadius (hcos φ (hι s hs).1)
    have hsn : 0 < sin φ := sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])
    have hlt : turnRadius φ * sin φ < 11 / 5 := by
      rcases le_or_gt (cos φ) (21 / 25) with h | h
      · have h3 := nodeRadius_lt_three 0 h
        rw [nodeRadius_zero] at h3
        have hs7 : sin φ ≤ 67 / 100 := by nlinarith [Real.sin_sq_add_cos_sq φ]
        nlinarith [mul_le_mul h3.le hs7 hsn.le (by norm_num)]
      · rw [(radius_eq_leg h.le).1, abs_of_pos hsn, div_mul_cancel₀ _ hsn.ne']; norm_num
    have hpos : 0 < turnRadius φ * sin φ := mul_pos (by linarith) hsn
    constructor <;> constructor <;> simp only [g, if_true, Bool.false_eq_true, if_false] <;>
      linarith
  · have key : ∀ φ ∈ strandInterval,
        (mirrorMap b (polarPoint φ (nodeRadius 0 φ) (nodeHeight 0 φ)) =
          (F true (turnAlong φ), (⟨turnAlong φ, g true (turnAlong φ)⟩ : ℂ))) ∧
        mirrorMap b (polarPoint (2 * π - φ) (nodeRadius 0 (2 * π - φ))
            (nodeHeight 0 (2 * π - φ))) =
          (F false (turnAlong φ), (⟨turnAlong φ, g false (turnAlong φ)⟩ : ℂ)) := by
      intro φ h
      simp only [F, g, hιl φ h, nodeRadius_zero, turnRadius_two_pi_sub]
      constructor <;> refine Prod.ext (by simp [mirrorMap, polarPoint]) (Complex.ext ?_ ?_) <;>
        simp [mirrorMap, polarPoint, turnAlong, Complex.exp_re, Complex.exp_im,
          cos_two_pi_sub, sin_two_pi_sub]
    ext p
    simp only [startStrands, mem_union, mem_image, mem_iUnion, exists_exists_and_eq_and]
    constructor
    · rintro (⟨φ, h, rfl⟩ | ⟨φ, h, rfl⟩)
      · exact ⟨true, _, himg ▸ mem_image_of_mem _ h, (key φ h).1.symm⟩
      · exact ⟨false, _, himg ▸ mem_image_of_mem _ h, (key φ h).2.symm⟩
    · rintro ⟨u, s, hs, rfl⟩
      rw [← himg] at hs
      obtain ⟨φ, h, rfl⟩ := hs
      cases u
      · exact .inr ⟨φ, h, (key φ h).2⟩
      · exact .inl ⟨φ, h, (key φ h).1⟩

end Clasper.GraphLink
