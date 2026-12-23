/-
The closed curve of half an edge in a star chart is a polar graph.
-/
import Canon.Bridge.Proofs.Clasper.Model.PlaneArm
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.FingerTube
import Canon.Bridge.Proofs.Clasper.Model.PolarRadius

/-!
# The loop of the hairpins of half an edge

The two hairpins of half an edge are the oval `b² = hairpinProfile a`, `a ≤ 6`, and its mirror in
`a = 5`.  Under `Clasper.ModelBridge.planeArm` it becomes a closed curve which turns strictly
about the middle of the constituent and meets each ray once.

## Main results

* `Clasper.ModelBridge.IsPlaneShape`, `isPlaneShape_nodeMap`, `isPlaneShape_endMap`
* `Clasper.ModelBridge.IsPlaneShape.turning`, `IsPlaneShape.eq_of_mem_ray`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (hairpinProfile profileQuot profileQuot_mul profileQuot_eq_inv profileQuot_pos
  ovalFactor ovalFactor_mul ovalFactor_symm ovalFactor_pos contDiff_sqrt_ovalFactor profile_eq_one
  profile_eq_of_le profile_le_one half_le_profile differentiable_hairpinProfile deriv_profile)
open Canon.ClaspModel (clamp clamp_props)

/-! ### The oval -/

/-- The coordinate along the axis of the point of the oval with parameter `t`. -/
def loopA (t : ℝ) : ℝ := 5 - 13 / 2 * cos t

/-- The coordinate across the axis of the point of the oval with parameter `t`. -/
def loopB (t : ℝ) : ℝ := 13 / 2 * sin t * √(ovalFactor (loopA t))

/-- The loop of half an edge in the star chart, with heights. -/
def loop (arm : V → ℝ × ℂ) (t : ℝ) : ℝ × ℂ := planeArm arm (loopA t, loopB t)

theorem loopA_bounds (t : ℝ) : -3 / 2 ≤ loopA t ∧ loopA t ≤ 23 / 2 := by
  constructor <;> simp only [loopA] <;> linarith [neg_one_le_cos t, cos_le_one t]

theorem contDiff_loopA : ContDiff ℝ ∞ loopA :=
  contDiff_const.sub (contDiff_const.mul contDiff_cos)

theorem contDiff_loopB : ContDiff ℝ ∞ loopB :=
  (contDiff_const.mul contDiff_sin).mul (contDiff_sqrt_ovalFactor.comp contDiff_loopA)

theorem periodic_loopA : Periodic loopA (2 * π) := fun t => by simp [loopA]

theorem periodic_loopB : Periodic loopB (2 * π) := fun t => by simp [loopB, periodic_loopA t]

theorem periodic_loop (arm : V → ℝ × ℂ) : Periodic (loop arm) (2 * π) := fun t => by
  simp [loop, periodic_loopA t, periodic_loopB t]

theorem loopB_sq_eq (t : ℝ) :
    loopB t ^ 2 = ovalFactor (loopA t) * (169 / 4 - (loopA t - 5) ^ 2) := by
  rw [loopB, mul_pow, Real.sq_sqrt (ovalFactor_pos _).le, loopA]
  linear_combination (169 / 4 * ovalFactor (5 - 13 / 2 * cos t)) * Real.sin_sq_add_cos_sq t

theorem loopB_sq {t : ℝ} :
    (loopA t ≤ 6 → loopB t ^ 2 = hairpinProfile (loopA t)) ∧
      (4 ≤ loopA t → loopB t ^ 2 = hairpinProfile (10 - loopA t)) := by
  refine ⟨fun h => by rw [loopB_sq_eq, ovalFactor_mul h], fun h => ?_⟩
  rw [loopB_sq_eq, ← ovalFactor_mul (a := 10 - loopA t) (by linarith), ovalFactor_symm]
  ring

theorem abs_loopB_le (t : ℝ) : |loopB t| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  rcases le_total (loopA t) 5 with h | h
  · rw [loopB_sq.1 (by linarith)]; exact profile_le_one _
  · rw [loopB_sq.2 (by linarith)]; exact profile_le_one _

theorem loopB_lt (t : ℝ) : loopB t < 103 / 50 := by linarith [(abs_le.1 (abs_loopB_le t)).2]

/-- On the straight parts the oval is at height one. -/
theorem loopB_sq_eq_one {t : ℝ} (h : -1 / 2 ≤ loopA t) (h' : loopA t ≤ 21 / 2) :
    loopB t ^ 2 = 1 := by
  rcases le_total (loopA t) 5 with h5 | h5
  · rw [loopB_sq.1 (by linarith), profile_eq_one h]
  · rw [loopB_sq.2 (by linarith), profile_eq_one (by linarith)]

theorem loopB_eventually_const {t : ℝ} (h : -1 / 2 < loopA t) (h' : loopA t < 21 / 2) :
    ∀ᶠ s in 𝓝 t, loopB s = loopB t := by
  have h1 := loopB_sq_eq_one h.le h'.le
  have hne : loopB t ≠ 0 := fun e => by simp [e] at h1
  have hopen : ∀ᶠ s in 𝓝 t, -1 / 2 < loopA s ∧ loopA s < 21 / 2 ∧ 0 < loopB s * loopB t :=
    (contDiff_loopA.continuous.continuousAt.eventually (lt_mem_nhds h)).and
      ((contDiff_loopA.continuous.continuousAt.eventually (gt_mem_nhds h')).and
        ((contDiff_loopB.continuous.mul continuous_const).continuousAt.eventually
          (lt_mem_nhds (show 0 < loopB t * loopB t from mul_self_pos.2 hne))))
  filter_upwards [hopen] with s ⟨a, b, c⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((loopB_sq_eq_one a.le b.le).trans h1.symm) with e | e
  · exact e
  · exact absurd c (by rw [e]; nlinarith)

theorem hasDerivAt_loopA (t : ℝ) : HasDerivAt loopA (13 / 2 * sin t) t := by
  exact (((hasDerivAt_cos t).const_mul (13 / 2)).const_sub 5).congr_deriv (by ring)

/-- A point of the oval is a point of the loop. -/
theorem exists_loop_param {a b : ℝ} (h : b ^ 2 = ovalFactor a * (169 / 4 - (a - 5) ^ 2)) :
    ∃ t, loopA t = a ∧ loopB t = b := by
  have hp := ovalFactor_pos a
  have hle : ((5 - a) / (13 / 2)) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by norm_num)]
    nlinarith [sq_nonneg b]
  obtain ⟨h1, h2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hle)
  set t₀ := arccos ((5 - a) / (13 / 2))
  have hc : cos t₀ = (5 - a) / (13 / 2) := cos_arccos h1 h2
  have ha : loopA t₀ = a := by rw [loopA, hc]; ring
  have hb : loopB t₀ ^ 2 = b ^ 2 := by rw [loopB_sq_eq, ha, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hb with e | e
  · exact ⟨t₀, ha, e⟩
  · refine ⟨-t₀, by simpa [loopA] using ha, ?_⟩
    have : loopB (-t₀) = -loopB t₀ := by simp [loopB, loopA]
    rw [this, e, neg_neg]

/-! ### The middle of an edge -/

theorem circScale_sq {x : ℝ} (h : |x| ≤ 7) :
    circScale x ^ 2 = 16 / 15 * (18 / 5 + 4 * x / 15) / profileQuot (-x) := by
  have h' := abs_le.1 h
  rw [circScale, Real.sq_sqrt, (clamp_props (by norm_num) (by norm_num) _).1 h]
  · ring
  · have hq := profileQuot_pos (-x)
    rw [(clamp_props (by norm_num) (by norm_num) _).1 h]
    exact div_nonneg (by nlinarith) hq.le

/-- The scaled hairpin is on the circle of radius `2` about `1`. -/
theorem circScale_circle {x y : ℝ} (h : |x| ≤ 7) (hy : y ^ 2 = hairpinProfile (-x)) :
    (13 / 5 + 4 * x / 15 - 1) ^ 2 + (circScale x * y / 2) ^ 2 = 4 := by
  rw [div_pow, mul_pow, circScale_sq h, hy, ← profileQuot_mul]
  have := (profileQuot_pos (-x)).ne'
  field_simp
  ring

theorem circScale_eq_sqrt {x : ℝ} (h1 : -7 ≤ x) (h2 : x ≤ 1 / 2) :
    circScale x = √(16 / 15 * (18 / 5 + 4 * x / 15) * (3 / 2 - x)) := by
  rw [← Real.sqrt_sq (circScale_pos x).le, circScale_sq (abs_le.2 ⟨h1, by linarith⟩),
    profileQuot_eq_inv (by linarith)]
  congr 1
  rw [div_inv_eq_mul]
  ring

theorem circScale_le {x : ℝ} (h1 : -13 / 100 ≤ x) (h2 : x ≤ 1 / 2) :
    circScale x ≤ 2 * breadth := by
  rw [circScale_eq_sqrt (by linarith) h2, Real.sqrt_le_left (by norm_num [breadth])]
  rw [breadth]
  nlinarith

/-- The coordinate across the band on the first half, outside the middle. -/
def sideScale : ℝ → ℝ := mix (-13 / 100) (-1 / 8) (fun _ => breadth) fun x => circScale x / 2

theorem ownScale_div {x : ℝ} (h : x ≤ 1 / 2) :
    ownScale x / (1 + tilt x) = sideScale x ∧ 0 < sideScale x ∧ sideScale x ≤ breadth := by
  have hp := tilt_nonneg x
  rcases le_or_gt x (-13 / 100) with hx | hx
  · simp only [ownScale, sideScale, mix_eq_left (by norm_num : (-13 / 100 : ℝ) < -1 / 8) hx]
    exact ⟨mul_div_cancel_right₀ _ (by linarith), by norm_num [breadth], le_rfl⟩
  · have ht := tilt_eq_one (by linarith : -2 ≤ x)
    have hs := circScale_le hx.le h
    have hs0 := circScale_pos x
    refine ⟨?_, ?_, mix_le le_rfl (by linarith)⟩
    · simp only [ownScale, sideScale, mix, ht]; ring
    · exact (lt_min (by norm_num [breadth] : 0 < breadth) (half_pos hs0)).trans_le
        (le_mix (min_le_left _ _) (min_le_right _ _))

/-- The plane at an edge before the clasp. -/
theorem halfStages_side {x y : ℝ} (h : x ≤ 1 / 2) (hy : |y| ≤ 1) :
    halfStages (planePoint x y) 0 = edgeU x ∧ halfStages (planePoint x y) 1 = sideScale x * y := by
  obtain ⟨h1, h2, h3⟩ := ownScale_div h
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  have hw : halfScale (planePoint x y) 1 = sideScale x * y := by
    simp [halfScale, planePoint, hz0, squeeze_eq_self hy, ← h1]
    ring
  refine ⟨by simp [halfStages, halfShear, halfScale, planePoint], ?_⟩
  have hb : |sideScale x * y| ≤ 17 / 10 := by
    rw [abs_mul, abs_of_pos h2]
    have : breadth = 249 / 200 := rfl
    nlinarith [abs_nonneg y]
  show halfShear _ 1 = _
  simp [halfShear, hw, (clamp_props (by norm_num : (0 : ℝ) ≤ 17 / 10)
      (by norm_num : (17 / 10 : ℝ) < 9 / 5) _).1 hb]

theorem exists_hasDerivAt_sideScale {x : ℝ} (h1 : -5 ≤ x) (h2 : x < 1 / 2) :
    ∃ d, d ≤ 0 ∧ HasDerivAt sideScale d x := by
  obtain ⟨s, hs0, hs, hsupp⟩ := exists_hasDerivAt_step (x := x)
    (show (-13 / 100 : ℝ) < -1 / 8 by norm_num)
  set p : ℝ → ℝ := fun x => 16 / 15 * (18 / 5 + 4 * x / 15) * (3 / 2 - x) with hp
  have hpos : 0 < p x := mul_pos (by linarith) (by linarith)
  have hpd : HasDerivAt p (16 / 15 * (4 / 15 * (3 / 2 - x) - (18 / 5 + 4 * x / 15))) x :=
    (((((hasDerivAt_id x).const_mul 4).div_const 15).const_add (18 / 5)).const_mul (16 / 15) |>.mul
      ((hasDerivAt_id x).const_sub (3 / 2))).congr_deriv (by simp only [id]; ring)
  have hc : HasDerivAt circScale (16 / 15 * (4 / 15 * (3 / 2 - x) - (18 / 5 + 4 * x / 15)) /
      (2 * √(p x))) x := by
    refine (hpd.sqrt hpos.ne').congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (-7 : ℝ) < x by linarith), gt_mem_nhds h2] with y hy hy'
    exact circScale_eq_sqrt hy.le hy'.le
  refine ⟨_, ?_, ((hs.const_sub 1).mul_const breadth).add (hs.mul (hc.div_const 2))⟩
  have hnum : 16 / 15 * (4 / 15 * (3 / 2 - x) - (18 / 5 + 4 * x / 15)) / (2 * √(p x)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h0 : 0 ≤ step (-13 / 100) (-1 / 8) x := step_nonneg
  have hm : s * (circScale x / 2 - breadth) ≤ 0 := by
    rcases eq_or_ne s 0 with e | e
    · simp [e]
    · exact mul_nonpos_of_nonneg_of_nonpos hs0
        (by linarith [circScale_le (hsupp e).1.le h2.le])
  linarith [mul_nonpos_of_nonneg_of_nonpos h0 (div_nonpos_of_nonpos_of_nonneg hnum zero_le_two)]

/-! ### The shape of the plane at a constituent -/

/-- A change of the coordinate along the next arm: it is the identity up to `1` and contracts
beyond, as far as a hairpin reaches. -/
structure IsPull (W : ℝ → ℝ) : Prop where
  monotone : Monotone W
  eq_self : ∀ x ≤ 1, W x = x
  le_self : ∀ x ≤ 141 / 100, W x ≤ x
  exists_hasDerivAt : ∀ x < 141 / 100, ∃ d, 0 < d ∧ d ≤ 1 ∧ HasDerivAt W d x

/-- The plane of a hairpin is linear in the squeezed coordinates near the middle, but for a pull
along the next arm, and keeps its lines straight and increasing along the arm. -/
structure IsPlaneShape (arm : V → ℝ × ℂ) (k m : ℝ) : Prop where
  isArmMap : IsArmMap arm
  one_le : 1 ≤ k
  le_reach : k ≤ reach
  mem_Icc : m ∈ Icc 0 (1 / 2)
  centre : ∃ W, IsPull W ∧ ∀ a b, a < 1 / 2 → b ^ 2 = hairpinProfile a →
    ∀ᶠ x : ℝ × ℝ in 𝓝 (a, b), (arm (planePoint x.1 x.2)).2 =
      ⟨k * (squeeze x.1 - m * (m * squeeze x.1 + W (squeeze x.2 - m * squeeze x.1))),
        breadth * (m * squeeze x.1 + W (squeeze x.2 - m * squeeze x.1))⟩
  side : ∀ b : ℝ, b ^ 2 = 1 → ∃ U : ℝ → ℝ, ∀ a, 0 < a → a < 6 →
    (∃ d, 0 < d ∧ HasDerivAt U d a) ∧ (arm (planePoint a b)).2 = ⟨U a, breadth * b⟩
  across : ∀ a b, 0 ≤ a → b < 103 / 50 → (arm (planePoint a b)).2.im = breadth * squeeze b

/-- The hairpin stays short of the steep part of the next arm. -/
theorem profile_along_lt {a b : ℝ} (h : b ^ 2 = hairpinProfile a) :
    squeeze b - squeeze a / 2 < 141 / 100 := by
  have ha' : -3 / 2 ≤ a := by
    by_contra hlt
    rw [profile_eq_of_le (by linarith)] at h
    nlinarith [sq_nonneg b]
  have hb1 : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).1 (h ▸ profile_le_one a)
  rw [squeeze_eq_self hb1]
  have hA := abs_lt.1 (abs_squeeze_lt a)
  rcases le_or_gt (-4 / 5) a with h45 | h45
  · have : -4 / 5 ≤ squeeze a := by
      have := strictMono_squeeze.monotone h45
      rwa [squeeze_eq_self (by norm_num)] at this
    linarith [(abs_le.1 hb1).2]
  · rcases le_or_gt a (-1) with h1 | h1
    · rw [profile_eq_of_le h1] at h
      nlinarith [sq_nonneg (b - 3 / 4)]
    · rw [squeeze_eq_self (abs_le.2 ⟨h1.le, by linarith⟩)]
      have hs0 := Real.smoothTransition.nonneg (2 * a + 2)
      have hs1 := Real.smoothTransition.monotone (show 2 * a + 2 ≤ 1 / 2 by linarith)
      rw [Canon.smoothTransition_half] at hs1
      have hb2 : b ^ 2 ≤ (a + 5 / 2) / 2 := by rw [h, hairpinProfile]; nlinarith
      nlinarith [sq_nonneg (b - 1)]

theorem isPull_nodeU : IsPull nodeU :=
  ⟨strictMono_nodeU.monotone, fun x hx => nodeU_eq_self (by linarith), fun _ => nodeU_le,
    fun x hx => by
      obtain ⟨d, hd, h⟩ := exists_hasDerivAt_nodeU x
      exact ⟨d, hd, h.deriv ▸ deriv_nodeU_le_one hx, h⟩⟩

theorem isPlaneShape_nodeMap : IsPlaneShape nodeMap reach (1 / 2) := by
  refine ⟨isArmMap_nodeMap, by linarith [reach_bounds.1], le_rfl, ⟨by norm_num, le_rfl⟩,
    ⟨nodeU, isPull_nodeU, fun a b ha h => ?_⟩, fun b hb => ?_,
    fun a b ha hb => by rw [nodeMap_plane_side ha hb]⟩
  · have hb1 : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).1 (h ▸ profile_le_one a)
    filter_upwards [continuousAt_fst.eventually (gt_mem_nhds ha),
      continuousAt_snd.eventually (gt_mem_nhds (show b < 103 / 50 by linarith [(abs_le.1 hb1).2]))]
      with x h1 h2
    rw [nodeMap_plane_centre h1 h2]
    refine Complex.ext ?_ ?_ <;> simp <;> ring_nf <;> simp
  · have hb1 : |b| ≤ 1 := (sq_le_one_iff_abs_le_one b).1 hb.le
    refine ⟨fun a => reach * nodeU (sideAlong a b), fun a ha ha' => ⟨?_, ?_⟩⟩
    · obtain ⟨d, hd, hS⟩ := exists_hasDerivAt_stretch a
      obtain ⟨s, hs0, hs, -⟩ := exists_hasDerivAt_step (x := stretch a)
        (show (21 / 10 : ℝ) < 61 / 10 by norm_num)
      have hsq : squeeze b = b := squeeze_eq_self hb1
      have hP : HasDerivAt (fun a => sideAlong a b) (d + s * d * (squeeze b / 2 + 2)) a :=
        (hS.add ((hs.comp a hS).mul_const _)).sub_const _
      obtain ⟨e, he, hU⟩ := exists_hasDerivAt_nodeU (sideAlong a b)
      refine ⟨_, ?_, (hU.comp a hP).const_mul reach⟩
      have : 0 ≤ s * d * (squeeze b / 2 + 2) :=
        mul_nonneg (mul_nonneg hs0 hd.le) (by rw [hsq]; linarith [(abs_le.1 hb1).1])
      have := reach_pos
      positivity
    · rw [nodeMap_plane_side ha.le (by linarith [(abs_le.1 hb1).2]), squeeze_eq_self hb1]

theorem isPlaneShape_endMap : IsPlaneShape endMap 1 0 := by
  refine ⟨isArmMap_endMap, le_rfl, by linarith [reach_bounds.1], ⟨le_rfl, by norm_num⟩,
    ⟨id, ⟨monotone_id, fun _ _ => rfl, fun _ _ => le_rfl,
      fun x _ => ⟨1, one_pos, le_rfl, hasDerivAt_id x⟩⟩, fun a b ha _ => ?_⟩,
    fun b hb => ⟨endU, fun a _ _ => ⟨exists_hasDerivAt_endU a, ?_⟩⟩,
    fun a b _ _ => by rw [endMap_plane]⟩
  · filter_upwards [continuousAt_fst.eventually (gt_mem_nhds (show a < 1 by linarith))] with x hx
    rw [endMap_plane, endU_eq_squeeze hx.le]
    simp
  · rw [endMap_plane, squeeze_eq_self ((sq_le_one_iff_abs_le_one b).1 hb.le)]

/-! ### Turning -/

variable {arm : V → ℝ × ℂ} {k m : ℝ}

theorem IsPlaneShape.pos (h : IsPlaneShape arm k m) : 0 < k := one_pos.trans_le h.one_le

theorem contDiff_loop (harm : IsArmMap arm) : ContDiff ℝ ∞ (loop arm) :=
  contDiff_iff_contDiffAt.2 fun t =>
    (contDiffAt_planeArm harm (x := (loopA t, loopB t)) (loopB_lt t)).comp t
      (contDiff_loopA.prodMk contDiff_loopB).contDiffAt

theorem contDiff_loop_snd (harm : IsArmMap arm) : ContDiff ℝ ∞ fun t => (loop arm t).2 :=
  contDiff_snd.comp (contDiff_loop harm)

/-- A plane curve given by two real functions near a point. -/
theorem turning_eq {z : ℝ → ℂ} {X Y : ℝ → ℝ} {t x' y' : ℝ}
    (he : z =ᶠ[𝓝 t] fun s => ⟨X s, Y s⟩) (hX : HasDerivAt X x' t) (hY : HasDerivAt Y y' t) :
    ((starRingEnd ℂ) (z t) * deriv z t).im = X t * y' - Y t * x' := by
  have hd : HasDerivAt (fun s => (⟨X s, Y s⟩ : ℂ)) ⟨x', y'⟩ t := by
    have h1 := (hX.ofReal_comp).add ((hY.ofReal_comp).mul_const Complex.I)
    have e : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := fun a b =>
      Complex.ext (by simp) (by simp)
    simp only [e]
    exact h1
  rw [he.deriv_eq, hd.deriv, he.eq_of_nhds]
  simp [Complex.mul_im]
  ring

/-- The place on the oval where the pull of the next arm is felt. -/
theorem along_bounds {m A B : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 2)) (hA : |A| < 101 / 100)
    (hB : |B| ≤ 1) (h : B - A / 2 < 141 / 100) :
    B - m * A < 141 / 100 ∧ -101 / 200 ≤ m * A ∧ m * A ≤ 101 / 200 := by
  obtain ⟨m0, m1⟩ := hm
  rw [abs_lt] at hA
  rw [abs_le] at hB
  refine ⟨?_, by nlinarith, by nlinarith⟩
  rcases le_or_gt 0 A with h0 | h0 <;> nlinarith

/-- Near the middle of the constituent the loop turns. -/
theorem turning_centre (h : IsPlaneShape arm k m) {t : ℝ} (ht : loopA t < 1 / 2) :
    ((starRingEnd ℂ) (loop arm t).2 * deriv (fun s => (loop arm s).2) t).im ≠ 0 := by
  have hk := h.pos
  have hm := h.mem_Icc
  obtain ⟨W, hW, hc⟩ := h.centre
  have hb := loopB_sq.1 (by linarith : loopA t ≤ 6)
  have hB1 := abs_loopB_le t
  have hsq : ∀ s, squeeze (loopB s) = loopB s := fun s => squeeze_eq_self (abs_loopB_le s)
  set C : ℝ → ℝ := fun s => m * squeeze (loopA s) + W (loopB s - m * squeeze (loopA s)) with hC
  have hev : (fun s => (loop arm s).2) =ᶠ[𝓝 t] fun s =>
      ⟨k * (squeeze (loopA s) - m * C s), breadth * C s⟩ := by
    filter_upwards [(contDiff_loopA.prodMk contDiff_loopB).continuous.continuousAt.eventually
        (hc _ _ ht hb),
      contDiff_loopA.continuous.continuousAt.eventually (gt_mem_nhds ht)] with s hs hs'
    rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt s)]
    simpa [hC, hsq] using hs
  obtain ⟨hx, hm1, hm2⟩ := along_bounds hm (abs_squeeze_lt (loopA t)) hB1
    (by simpa [hsq] using profile_along_lt hb)
  obtain ⟨q, hq, hQ⟩ := exists_hasDerivAt_squeeze (loopA t)
  have hA := hQ.comp t (hasDerivAt_loopA t)
  set b' := deriv loopB t
  have hB : HasDerivAt loopB b' t := (contDiff_loopB.differentiable (by simp) t).hasDerivAt
  obtain ⟨d, hd, hd1, hWd⟩ := hW.exists_hasDerivAt _ hx
  have hd0 : 0 ≤ d := hd.le
  have hCd : HasDerivAt C
      (m * (q * (13 / 2 * sin t)) + d * (b' - m * (q * (13 / 2 * sin t)))) t :=
    (hA.const_mul m).add (hWd.comp t (hB.sub (hA.const_mul m)))
  rw [turning_eq hev ((hA.sub (hCd.const_mul m)).const_mul k) (hCd.const_mul breadth)]
  intro h0
  have hbr : (0 : ℝ) < breadth := by norm_num [breadth]
  have h1 : squeeze (loopA t) * (m * (q * (13 / 2 * sin t)) + d *
      (b' - m * (q * (13 / 2 * sin t)))) =
      C t * (q * (13 / 2 * sin t)) := by
    have : k * breadth * (squeeze (loopA t) *
        (m * (q * (13 / 2 * sin t)) + d * (b' - m * (q * (13 / 2 * sin t)))) -
          C t * (q * (13 / 2 * sin t))) = 0 := by
      linear_combination h0
    have := (mul_eq_zero.1 this).resolve_left (mul_pos hk hbr).ne'
    linarith
  -- short of the next arm nothing is pulled
  have hfree : loopB t - m * squeeze (loopA t) < 1 → d = 1 ∧ C t = loopB t := fun hlt => by
    refine ⟨hWd.unique ((hasDerivAt_id _).congr_of_eventuallyEq ?_), ?_⟩
    · filter_upwards [gt_mem_nhds hlt] with y hy using hW.eq_self y hy.le
    · simp only [hC, hW.eq_self _ hlt.le]
      ring
  -- differentiate the equation of the oval
  set g' := deriv hairpinProfile (loopA t)
  have he : 2 * loopB t * b' = g' * (13 / 2 * sin t) := by
    have hl : HasDerivAt (fun s => loopB s ^ 2) (2 * loopB t * b') t :=
      (hB.pow 2).congr_deriv (by simp)
    have hr : HasDerivAt (fun s => hairpinProfile (loopA s)) (g' * (13 / 2 * sin t)) t :=
      (differentiable_hairpinProfile _).hasDerivAt.comp t (hasDerivAt_loopA t)
    refine hl.unique (hr.congr_of_eventuallyEq ?_)
    filter_upwards [contDiff_loopA.continuous.continuousAt.eventually
      (gt_mem_nhds (show loopA t < 6 by linarith))] with s hs
    exact loopB_sq.1 hs.le
  have hR := Real.sqrt_pos.2 (ovalFactor_pos (loopA t))
  rcases eq_or_ne (sin t) 0 with hs | hs
  · -- the tip
    have hb0 : loopB t = 0 := by simp [loopB, hs]
    have hc : cos t = 1 := by
      have h1 : (cos t - 1) * (cos t + 1) = 0 := by
        linear_combination Real.sin_sq_add_cos_sq t - sin t * hs
      rcases mul_eq_zero.1 h1 with h1 | h1
      · linarith
      · exfalso; simp only [loopA] at ht; nlinarith
    have ha0 : loopA t = -3 / 2 := by simp [loopA, hc]; norm_num
    have hb' : b' = 13 / 2 * √(ovalFactor (loopA t)) := by
      have hd := ((hasDerivAt_sin t).const_mul (13 / 2)).mul
        ((contDiff_sqrt_ovalFactor.differentiable (by simp) (loopA t)).hasDerivAt.comp t
          (hasDerivAt_loopA t))
      have hd' : HasDerivAt loopB _ t := hd
      rw [hB.unique hd']
      simp [hs, hc]
    have hsqa : squeeze (loopA t) < 0 := by
      have := strictMono_squeeze (show loopA t < 0 by linarith)
      rwa [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
    obtain ⟨rfl, eC⟩ := hfree (by rw [hb0]; linarith)
    rw [eC, hs, hb0, hb'] at h1
    nlinarith
  · have hb0 : loopB t ≠ 0 := by simp [loopB, hs, hR.ne']
    have key : 13 / 2 * sin t * (squeeze (loopA t) * (2 * loopB t * (m * q) * (1 - d) + d * g') -
        2 * loopB t * C t * q) = 0 := by
      linear_combination 2 * loopB t * h1 - squeeze (loopA t) * d * he
    have key' := (mul_eq_zero.1 key).resolve_left (by simpa using hs)
    have hAg : squeeze (loopA t) * g' ≤ 0 := by
      rcases le_or_gt 0 (loopA t) with ha | ha
      · rw [show g' = 0 from (deriv_profile _).2.2 (by linarith), mul_zero]
      · refine mul_nonpos_of_nonpos_of_nonneg ?_ (deriv_profile (loopA t)).1
        have := strictMono_squeeze ha
        rw [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
        exact this.le
    rcases lt_or_ge (loopB t - m * squeeze (loopA t)) 1 with hlt | hge
    · obtain ⟨rfl, eC⟩ := hfree hlt
      rw [eC] at key'
      nlinarith [mul_pos (sq_pos_of_ne_zero hb0) hq]
    · have hBpos : 0 < loopB t := by linarith
      have hW1 : 1 ≤ W (loopB t - m * squeeze (loopA t)) :=
        (hW.eq_self 1 le_rfl).symm.le.trans (hW.monotone hge)
      have hpos : 0 < W (loopB t - m * squeeze (loopA t)) + d * (m * squeeze (loopA t)) := by
        nlinarith
      simp only [hC] at key'
      nlinarith [mul_pos (mul_pos hBpos hq) hpos, mul_nonpos_of_nonneg_of_nonpos hd0 hAg]

/-- Along the arm of the constituent the loop turns. -/
theorem turning_side (h : IsPlaneShape arm k m) {t : ℝ} (h0 : 0 < loopA t) (h1 : loopA t < 6) :
    ((starRingEnd ℂ) (loop arm t).2 * deriv (fun s => (loop arm s).2) t).im ≠ 0 := by
  have hb := loopB_sq_eq_one (by linarith : -1 / 2 ≤ loopA t) (by linarith)
  obtain ⟨U, hU⟩ := h.side _ hb
  obtain ⟨⟨d, hd, hU'⟩, -⟩ := hU _ h0 h1
  have hev : (fun s => (loop arm s).2) =ᶠ[𝓝 t] fun s => ⟨U (loopA s), breadth * loopB t⟩ := by
    filter_upwards [loopB_eventually_const (by linarith) (by linarith),
      contDiff_loopA.continuous.continuousAt.eventually (lt_mem_nhds h0),
      contDiff_loopA.continuous.continuousAt.eventually (gt_mem_nhds h1)] with s hs hs0 hs1
    rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt s), hs]
    exact (hU _ hs0 hs1).2
  rw [turning_eq hev (hU'.comp t (hasDerivAt_loopA t)) (hasDerivAt_const t _)]
  have hs : sin t ≠ 0 := fun hs => by simp [loopB, hs] at hb
  have hb0 : loopB t ≠ 0 := fun e => by simp [e] at hb
  simp [breadth, hd.ne', hs, hb0]

/-- Along the edge, before the clasp, the loop turns. -/
theorem turning_edge (h : IsPlaneShape arm k m) {t : ℝ} (h0 : 5 < loopA t) (h1 : loopA t < 21 / 2) :
    ((starRingEnd ℂ) (loop arm t).2 * deriv (fun s => (loop arm s).2) t).im ≠ 0 := by
  have hb := loopB_sq_eq_one (by linarith : -1 / 2 ≤ loopA t) (by linarith)
  have hev : (fun s => (loop arm s).2) =ᶠ[𝓝 t] fun s =>
      ⟨edgeU (loopA s - 10), sideScale (loopA s - 10) * loopB t⟩ := by
    filter_upwards [loopB_eventually_const (by linarith) h1,
      contDiff_loopA.continuous.continuousAt.eventually (lt_mem_nhds h0),
      contDiff_loopA.continuous.continuousAt.eventually (gt_mem_nhds h1)] with s hs hs0 hs1
    obtain ⟨e0, e1⟩ := halfStages_side (by linarith : loopA s - 10 ≤ 1 / 2) (abs_loopB_le t)
    rw [loop, planeArm_eq_edge h.isArmMap (by linarith) (loopB_lt s), hs, planeChart_apply, e0, e1]
  obtain ⟨u', hu', hU⟩ := exists_hasDerivAt_edgeU (loopA t - 10)
  obtain ⟨w', hw', hW⟩ := exists_hasDerivAt_sideScale (x := loopA t - 10) (by linarith)
      (by linarith)
  have hA := (hasDerivAt_loopA t).sub_const 10
  rw [turning_eq hev (hU.comp t hA) ((hW.comp t hA).mul_const _)]
  have hs : sin t ≠ 0 := fun hs => by simp [loopB, hs] at hb
  have hb0 : loopB t ≠ 0 := fun e => by simp [e] at hb
  have hu : 0 < edgeU (loopA t - 10) := by
    have := strictMono_edgeU (show (-7 : ℝ) < loopA t - 10 by linarith)
    rw [edgeU_eq_outer (x := -7) (by norm_num)] at this
    linarith
  obtain ⟨-, hS, -⟩ := ownScale_div (by linarith : loopA t - 10 ≤ 1 / 2)
  intro e
  have e' : loopB t * (13 / 2 * sin t) *
      (edgeU (loopA t - 10) * w' - sideScale (loopA t - 10) * u') = 0 := by
    linear_combination e
  have := (mul_eq_zero.1 e').resolve_left (by simp [hb0, hs])
  nlinarith [mul_pos hS hu', mul_nonpos_of_nonneg_of_nonpos hu.le hw']

theorem abs_circScale_mul_le {x y : ℝ} (h : |x| ≤ 7) (hx : -1 / 5 ≤ x)
    (hy : y ^ 2 = hairpinProfile (-x)) : |circScale x * y / 2| ≤ 13 / 10 := by
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  linarith [circScale_circle h hy, show (77 / 50 : ℝ) ^ 2 ≤ (13 / 5 + 4 * x / 15 - 1) ^ 2 from
    pow_le_pow_left₀ (by norm_num) (by linarith) 2]

/-- The loop beyond the middle of the edge lies on the circle of radius `2` about `1`. -/
theorem loop_clasp (h : IsArmMap arm) {t : ℝ} (h0 : 79 / 8 ≤ loopA t) :
    (loop arm t).2 = ⟨13 / 5 + 4 * (loopA t - 10) / 15, circScale (loopA t - 10) * loopB t / 2⟩ ∧
      (13 / 5 + 4 * (loopA t - 10) / 15 - 1) ^ 2 +
        (circScale (loopA t - 10) * loopB t / 2) ^ 2 = 4 := by
  have hy : loopB t ^ 2 = hairpinProfile (-(loopA t - 10)) := by
    rw [loopB_sq.2 (by linarith), neg_sub]
  have hx : |loopA t - 10| ≤ 7 := abs_le.2 ⟨by linarith, by linarith [(loopA_bounds t).2]⟩
  have hw := abs_circScale_mul_le hx (by linarith) hy
  have hz0 : squeeze 0 = 0 := squeeze_eq_self (by norm_num)
  refine ⟨?_, circScale_circle hx hy⟩
  rw [loop, planeArm_eq_edge h (by linarith) (loopB_lt t)]
  refine Complex.ext ?_ ?_ <;>
    simp [halfStages, halfShear, halfScale, planePoint, hz0, squeeze_eq_self (abs_loopB_le t),
      edgeU_eq_middle (by linarith : -8 / 5 ≤ loopA t - 10),
      tilt_eq_one (by linarith : -2 ≤ loopA t - 10),
      ownScale_eq_circScale (by linarith : -1 / 8 ≤ loopA t - 10)]
  norm_num
  exact (clamp_props (by norm_num : (0 : ℝ) ≤ 17 / 10) (by norm_num : (17 / 10 : ℝ) < 9 / 5) _).1
      (hw.trans (by norm_num))

theorem turning_clasp (h : IsPlaneShape arm k m) {t : ℝ} (h0 : 99 / 10 < loopA t) :
    ((starRingEnd ℂ) (loop arm t).2 * deriv (fun s => (loop arm s).2) t).im ≠ 0 := by
  set X : ℝ → ℝ := fun s => 13 / 5 + 4 * (loopA s - 10) / 15
  set Y : ℝ → ℝ := fun s => circScale (loopA s - 10) * loopB s / 2
  have hev : (fun s => (loop arm s).2) =ᶠ[𝓝 t] fun s => ⟨X s, Y s⟩ := by
    filter_upwards [contDiff_loopA.continuous.continuousAt.eventually (lt_mem_nhds h0)] with s hs
    exact (loop_clasp h.isArmMap (by linarith)).1
  have hX : HasDerivAt X (4 * (13 / 2 * sin t) / 15) t :=
    ((((hasDerivAt_loopA t).sub_const 10).const_mul 4).div_const 15).const_add _
  have hc : HasDerivAt (fun s => circScale (loopA s - 10))
      (deriv circScale (loopA t - 10) * (13 / 2 * sin t)) t :=
    (contDiff_circScale.differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_loopA t).sub_const 10)
  set b' := deriv loopB t
  have hB : HasDerivAt loopB b' t := (contDiff_loopB.differentiable (by simp) t).hasDerivAt
  have hY : HasDerivAt Y ((deriv circScale (loopA t - 10) * (13 / 2 * sin t) * loopB t +
      circScale (loopA t - 10) * b') / 2) t := (hc.mul hB).div_const 2
  set y' := (deriv circScale (loopA t - 10) * (13 / 2 * sin t) * loopB t +
      circScale (loopA t - 10) * b') / 2
  have he : (X t - 1) * (4 * (13 / 2 * sin t) / 15) + Y t * y' = 0 := by
    have hl := ((hX.sub_const 1).pow 2).add (hY.pow 2)
    have hr : HasDerivAt (fun s => (X s - 1) ^ 2 + Y s ^ 2) 0 t := by
      refine (hasDerivAt_const t (4 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [contDiff_loopA.continuous.continuousAt.eventually (lt_mem_nhds h0)] with s hs
      exact (loop_clasp h.isArmMap (by linarith)).2
    have := hr.unique hl
    simp at this
    linarith
  rw [turning_eq hev hX hY]
  intro e
  have hcirc := (loop_clasp h.isArmMap (show 79 / 8 ≤ loopA t by linarith)).2
  have hXpos : 5 / 2 < X t := by simp only [X]; linarith
  rcases eq_or_ne (sin t) 0 with hs | hs
  · have hb0 : loopB t = 0 := by simp [loopB, hs]
    have hc1 : cos t ^ 2 = 1 := by
      linear_combination Real.sin_sq_add_cos_sq t - sin t * hs
    have hb' : b' = 13 / 2 * cos t * √(ovalFactor (loopA t)) := by
      have hd := ((hasDerivAt_sin t).const_mul (13 / 2)).mul
        ((contDiff_sqrt_ovalFactor.differentiable (by simp) (loopA t)).hasDerivAt.comp t
          (hasDerivAt_loopA t))
      have hd' : HasDerivAt loopB _ t := hd
      rw [hB.unique hd']
      simp [hs]
    simp [hs, y', Y, hb0, hb'] at e
    have := (circScale_pos (loopA t - 10)).ne'
    have := Real.sqrt_pos.2 (ovalFactor_pos (loopA t))
    rcases e with e | e | e | e
    · linarith
    · contradiction
    · simp [e] at hc1
    · linarith
  · -- multiply by the coordinate across the band
    have : (4 * (13 / 2 * sin t) / 15) * (X t * (X t - 1) + Y t * Y t) = 0 := by
      linear_combination -(Y t) * e + X t * he
    have hne : (4 * (13 / 2 * sin t) / 15) ≠ 0 := by simp [hs]
    have := (mul_eq_zero.1 this).resolve_left hne
    nlinarith [sq_nonneg (Y t)]

/-- **The loop turns everywhere.** -/
theorem IsPlaneShape.turning (h : IsPlaneShape arm k m) (t : ℝ) :
    ((starRingEnd ℂ) (loop arm t).2 * deriv (fun s => (loop arm s).2) t).im ≠ 0 := by
  rcases lt_or_ge (loopA t) (1 / 2) with h1 | h1
  · exact turning_centre h h1
  rcases lt_or_ge (loopA t) 6 with h2 | h2
  · exact turning_side h (by linarith) h2
  rcases lt_or_ge (loopA t) (21 / 2) with h3 | h3
  · exact turning_edge h (by linarith) h3
  · exact turning_clasp h (by linarith)

/-- The coordinate across the band is a positive multiple of that on the oval. -/
theorem IsPlaneShape.exists_im_eq (h : IsPlaneShape arm k m) (t : ℝ) :
    ∃ c, 0 < c ∧ (loop arm t).2.im = c * sin t := by
  have hR := Real.sqrt_pos.2 (ovalFactor_pos (loopA t))
  suffices ∃ c, 0 < c ∧ (loop arm t).2.im = c * loopB t by
    obtain ⟨c, hc, e⟩ := this
    exact ⟨c * (13 / 2 * √(ovalFactor (loopA t))), by positivity, by rw [e, loopB]; ring⟩
  have hbr : (0 : ℝ) < breadth := by norm_num [breadth]
  rcases lt_or_ge (loopA t) (1 / 2) with h1 | h1
  · have hm := h.mem_Icc
    obtain ⟨W, hW, hc⟩ := h.centre
    have hb := loopB_sq.1 (by linarith : loopA t ≤ 6)
    have hsq : squeeze (loopB t) = loopB t := squeeze_eq_self (abs_loopB_le t)
    obtain ⟨-, hm1, hm2⟩ := along_bounds hm (abs_squeeze_lt (loopA t)) (abs_loopB_le t)
      (by simpa [hsq] using profile_along_lt hb)
    obtain ⟨c, hc0, ec⟩ : ∃ c, 0 < c ∧
        m * squeeze (loopA t) + W (loopB t - m * squeeze (loopA t)) = c * loopB t := by
      rcases lt_or_ge (loopB t - m * squeeze (loopA t)) 1 with hlt | hge
      · exact ⟨1, one_pos, by rw [hW.eq_self _ hlt.le]; ring⟩
      · have hBpos : 0 < loopB t := by linarith
        have hW1 : 1 ≤ W (loopB t - m * squeeze (loopA t)) :=
          (hW.eq_self 1 le_rfl).symm.le.trans (hW.monotone hge)
        exact ⟨_, div_pos (by linarith) hBpos, (div_mul_cancel₀ _ hBpos.ne').symm⟩
    refine ⟨breadth * c, mul_pos hbr hc0, ?_⟩
    rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt t),
      (hc _ _ h1 hb).self_of_nhds]
    show breadth * _ = _
    rw [hsq, ec]
    ring
  rcases lt_or_ge (loopA t) 6 with h2 | h2
  · obtain ⟨U, hU⟩ := h.side _ (loopB_sq_eq_one (by linarith : -1 / 2 ≤ loopA t) (by linarith))
    refine ⟨breadth, hbr, ?_⟩
    rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt t),
      (hU _ (by linarith) h2).2]
  rcases le_or_gt (loopA t) (21 / 2) with h3 | h3
  · refine ⟨_, (ownScale_div (by linarith : loopA t - 10 ≤ 1 / 2)).2.1, ?_⟩
    rw [loop, planeArm_eq_edge h.isArmMap (by linarith) (loopB_lt t), planeChart_apply]
    exact (halfStages_side (by linarith) (abs_loopB_le t)).2
  · refine ⟨circScale (loopA t - 10) / 2, half_pos (circScale_pos _), ?_⟩
    rw [(loop_clasp h.isArmMap (by linarith)).1]
    show circScale _ * loopB t / 2 = _
    ring

/-- The point of the loop at parameter `0` is behind the constituent, that at `π` before it. -/
theorem IsPlaneShape.re_zero_pi (h : IsPlaneShape arm k m) :
    (loop arm 0).2.re < 0 ∧ 0 < (loop arm π).2.re := by
  constructor
  · have hk := h.pos
    have hm := h.mem_Icc
    obtain ⟨W, hW, hc⟩ := h.centre
    have ha : loopA 0 = -3 / 2 := by simp [loopA]; norm_num
    have hb : loopB 0 = 0 := by simp [loopB]
    have hW0 : W (-(m * squeeze (loopA 0))) = -(m * squeeze (loopA 0)) :=
      hW.eq_self _ (by nlinarith [hm.1, hm.2, (abs_lt.1 (abs_squeeze_lt (loopA 0))).1])
    rw [loop, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt 0),
      (hc _ _ (by linarith) (loopB_sq.1 (by linarith))).self_of_nhds]
    have := strictMono_squeeze (show loopA 0 < 0 by linarith)
    rw [squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)] at this
    simp [hb, hW0, squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
    exact mul_neg_of_pos_of_neg hk this
  · have ha : loopA π = 23 / 2 := by simp [loopA]; norm_num
    rw [(loop_clasp h.isArmMap (by linarith)).1, ha]
    norm_num

/-- **The loop meets each ray once.** -/
theorem IsPlaneShape.eq_of_mem_ray (h : IsPlaneShape arm k m) (s t r : ℝ) (hr : 0 < r)
    (e : (loop arm s).2 = r • (loop arm t).2) : ∃ n : ℤ, s = t + n * (2 * π) := by
  set z : ℝ → ℂ := fun t => (loop arm t).2 with hz
  have hp : Periodic z (2 * π) := fun t => congrArg Prod.snd (periodic_loop arm t)
  -- reduce to parameters in one period
  suffices H : ∀ s ∈ Ico 0 (2 * π), ∀ t ∈ Ico 0 (2 * π), z s = r • z t → s = t by
    have hs := toIcoMod_mem_Ico' two_pi_pos s
    have ht := toIcoMod_mem_Ico' two_pi_pos t
    have e1 : z s = z (toIcoMod two_pi_pos 0 s) := (hp.sub_zsmul_eq _).symm
    have e2 : z t = z (toIcoMod two_pi_pos 0 t) := (hp.sub_zsmul_eq _).symm
    have := H _ hs _ ht (by rw [← e1, ← e2]; exact e)
    refine ⟨toIcoDiv two_pi_pos 0 s - toIcoDiv two_pi_pos 0 t, ?_⟩
    have a := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 s
    have b := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 t
    simp only [zsmul_eq_mul] at a b
    push_cast
    linarith
  intro s hs t ht e
  obtain ⟨cs, hcs, es⟩ := h.exists_im_eq s
  obtain ⟨ct, hct, et⟩ := h.exists_im_eq t
  have hi := congrArg Complex.im e
  have hre := congrArg Complex.re e
  simp only [hz, Complex.real_smul, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, es, et] at hi hre
  -- no two parameters in one half give the same direction
  have key : ∀ {a b : ℝ}, (∀ u ∈ Icc a b, (z u).im ≠ 0) → a < b →
      (z a).re * (z b).im ≠ (z b).re * (z a).im := by
    intro a b hne hab he
    have hd : ∀ u, HasDerivAt z (deriv z u) u := fun u =>
      ((contDiff_loop_snd h.isArmMap).differentiable (by simp) u).hasDerivAt
    have hf : ∀ u ∈ Icc a b, HasDerivAt (fun u => (z u).re / (z u).im)
        (((deriv z u).re * (z u).im - (z u).re * (deriv z u).im) / (z u).im ^ 2) u :=
      fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hd u)).div
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hd u)) (hne u hu)
    obtain ⟨u, hu, h0⟩ := exists_hasDerivAt_eq_zero (f := fun u => (z u).re / (z u).im) hab
      (fun u hu => (hf u hu).continuousAt.continuousWithinAt)
      (by rw [div_eq_div_iff (hne a ⟨le_rfl, hab.le⟩) (hne b ⟨hab.le, le_rfl⟩)]; exact he)
      fun u hu => hf u (Ioo_subset_Icc_self hu)
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · refine h.turning u ?_
      simp only [hz] at h0
      simp [Complex.mul_im]
      linarith
    · exact hne u (Ioo_subset_Icc_self hu) (pow_eq_zero_iff two_ne_zero |>.1 h0)
  have hsin : ∀ u ∈ Ico 0 (2 * π), (0 < sin u ↔ 0 < u ∧ u < π) ∧ (sin u < 0 ↔ π < u) := by
    intro u hu
    rcases lt_trichotomy u π with h' | rfl | h'
    · rcases eq_or_lt_of_le hu.1 with rfl | h0
      · simp [Real.pi_pos.le]
      · have := sin_pos_of_pos_of_lt_pi h0 h'
        exact ⟨iff_of_true this ⟨h0, h'⟩, iff_of_false this.not_gt h'.not_gt⟩
    · simp
    · have : sin u < 0 := by
        rw [show u = (u - π) + π by ring, sin_add_pi, neg_neg_iff_pos]
        exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.2])
      exact ⟨iff_of_false this.not_gt fun h'' => h''.2.not_gt h', iff_of_true this h'⟩
  have hzero : ∀ u ∈ Ico 0 (2 * π), sin u = 0 → u = 0 ∨ u = π := by
    intro u hu h0
    rcases lt_trichotomy u π with h' | h' | h'
    · rcases eq_or_lt_of_le hu.1 with h'' | h''
      · exact .inl h''.symm
      · linarith [sin_pos_of_pos_of_lt_pi h'' h']
    · exact .inr h'
    · linarith [((hsin u hu).2).2 h']
  obtain ⟨r0, rπ⟩ := h.re_zero_pi
  rcases lt_trichotomy (sin t) 0 with hsg | hsg | hsg
  · have hsgs : sin s < 0 := by
      by_contra hc
      nlinarith [mul_nonneg hcs.le (not_lt.1 hc), mul_neg_of_pos_of_neg (mul_pos hr hct) hsg]
    have s0 := ((hsin s hs).2).1 hsgs
    have t0 := ((hsin t ht).2).1 hsg
    have hne : ∀ u ∈ Icc (min s t) (max s t), (z u).im ≠ 0 := fun u hu hu0 => by
      obtain ⟨c, hc, ec⟩ := h.exists_im_eq u
      have hlo : π < u := (lt_min s0 t0).trans_le hu.1
      have hhi : u < 2 * π := hu.2.trans_lt (max_lt hs.2 ht.2)
      have := ((hsin u ⟨by linarith [Real.pi_pos], hhi⟩).2).2 hlo
      simp only [hz, ec, mul_eq_zero] at hu0
      rcases hu0 with h' | h' <;> linarith
    rcases lt_trichotomy s t with hlt | he | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hne
      exact absurd (by simp only [hz, es, et, hre]; linear_combination (-(loop arm t).2.re) * hi)
        (key hne hlt)
    · exact he
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hne
      exact absurd (by simp only [hz, es, et, hre]; linear_combination (loop arm t).2.re * hi)
        (key hne hlt)
  · have hs0 : sin s = 0 := by
      rw [hsg, mul_zero, mul_zero] at hi
      exact (mul_eq_zero.1 hi).resolve_left hcs.ne'
    rcases hzero s hs hs0 with rfl | rfl <;> rcases hzero t ht hsg with rfl | rfl
    · rfl
    · nlinarith
    · nlinarith
    · rfl
  · have hsgs : 0 < sin s := by
      by_contra hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hcs.le (not_lt.1 hc), mul_pos (mul_pos hr hct) hsg]
    have s0 := ((hsin s hs).1).1 hsgs
    have t0 := ((hsin t ht).1).1 hsg
    have hne : ∀ u ∈ Icc (min s t) (max s t), (z u).im ≠ 0 := fun u hu hu0 => by
      obtain ⟨c, hc, ec⟩ := h.exists_im_eq u
      have hlo : 0 < u := (lt_min s0.1 t0.1).trans_le hu.1
      have hhi : u < π := hu.2.trans_lt (max_lt s0.2 t0.2)
      have := sin_pos_of_pos_of_lt_pi hlo hhi
      simp only [hz, ec, mul_eq_zero] at hu0
      rcases hu0 with h' | h' <;> linarith
    rcases lt_trichotomy s t with hlt | he | hlt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hne
      exact absurd (by simp only [hz, es, et, hre]; linear_combination (-(loop arm t).2.re) * hi)
        (key hne hlt)
    · exact he
    · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hne
      exact absurd (by simp only [hz, es, et, hre]; linear_combination (loop arm t).2.re * hi)
        (key hne hlt)

end Clasper.ModelBridge
