/-
The faces of the two-point drawing on the disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Apart
import Canon.Lemmas.DefectTQFT.FRS.Net.LineFaces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The faces of the two-point drawing

The loop with the two squares and the legs is everything of the collar over the poles, the loop
crosses the squares along their middle verticals, and what the squares leave of the inside of the
loop is a plane: the inside is star-shaped, and a square cuts it along three of its sides.

## Main results

* `DefectTQFT.TwoPointDisc.depth_squarePt`: the squares cross the loop.
* `DefectTQFT.TwoPointDisc.exists_of_depth_eq_one`: the arcs and the squares cover the loop.
* `DefectTQFT.TwoPointDisc.exists_of_proj`: the legs and the squares cover the fibres of the poles.
* `DefectTQFT.TwoPointDisc.planeFaces_inside`: the face inside is a plane.
-/

open Set Real Filter RibbonGraphB
open scoped Topology

noncomputable section

namespace DefectTQFT.TwoPointDisc

/-! ### The straight part of the loop -/

theorem depth_straight {p : ℝ × ℝ} (hx : p.1 ∈ Icc (9 / 200 : ℝ) (11 / 200))
    (hy : p.2 ∈ Icc (-(1 / 200) : ℝ) (13 / 200)) :
    (depth p = 1 ↔ p.1 = 1 / 20) ∧ (depth p < 1 ↔ 1 / 20 < p.1) ∧
      (1 < depth p ↔ p.1 < 1 / 20) := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have hlen : 3 / 2000 ≤ lenSq p := by
    unfold lenSq
    nlinarith
  have hu : sinSq p ≤ 3 / 4 := by
    rw [sinSq, div_le_iff₀ (by linarith), lenSq]
    nlinarith
  have hloop : loopSq (sinSq p) = lenSq p / (400 * p.1 ^ 2) := by
    have h1 : 1 - sinSq p = p.1 ^ 2 / lenSq p := by
      rw [sinSq, eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith), lenSq]
      ring
    rw [loopSq_of_le hu, h1]
    field_simp
    norm_num
  have key : depth p - 1 =
      lenSq p * (1 / (400 * p.1 ^ 2) - 1) / (1 - loopSq (sinSq p)) := by
    rw [depth_of_le hlen, eq_div_iff (one_sub_loopSq_pos p).ne', sub_mul,
      div_mul_cancel₀ _ (one_sub_loopSq_pos p).ne', hloop]
    ring
  have hden := one_sub_loopSq_pos p
  have h0 : 0 < 400 * p.1 ^ 2 := by nlinarith
  have hlt : depth p < 1 ↔ 1 / 20 < p.1 := by
    rw [← sub_neg, key, div_lt_iff₀ hden, zero_mul, ← neg_pos, ← mul_neg, neg_sub,
      mul_pos_iff_of_pos_left (by linarith), sub_pos, div_lt_one h0]
    constructor <;> intro h <;> nlinarith
  have hgt : 1 < depth p ↔ p.1 < 1 / 20 := by
    rw [← sub_pos, key, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left (by linarith),
      sub_pos, one_lt_div h0]
    constructor <;> intro h <;> nlinarith
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hlt, hgt⟩
  · exact le_antisymm (le_of_not_gt fun h' => (hlt.2 h').ne h)
      (le_of_not_gt fun h' => (hgt.2 h').ne' h)
  · exact le_antisymm (le_of_not_gt fun h' => (hgt.1 h').ne h)
      (le_of_not_gt fun h' => (hlt.1 h').ne' h)

/-- The squares lie in the band of the straight part. -/
theorem band_of_mem {c : Fin 2} {y : ℝ}
    (hy : y ∈ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200)) :
    y ∈ Icc (-(1 / 200) : ℝ) (13 / 200) := by
  rcases fin_two_eq c with rfl | rfl <;> norm_num [squareHeight] at hy ⊢ <;>
    constructor <;> linarith [hy.1, hy.2]

/-- **The squares cross the loop** along their middle verticals. -/
theorem depth_squarePt (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (depth (squarePt c q) = 1 ↔ q.1 = 1 / 2) ∧ (depth (squarePt c q) < 1 ↔ 1 / 2 < q.1) := by
  obtain ⟨he, hlt, -⟩ := depth_straight (squarePt_bounds hq).1
    (band_of_mem (squarePt_bounds hq).2)
  rw [he, hlt]
  simp only [squarePt]
  constructor <;> constructor <;> intro h <;> linarith

/-- A point of the plane in a square. -/
theorem mem_image_squarePt {c : Fin 2} {p : ℝ × ℝ} (hx : p.1 ∈ Icc (9 / 200 : ℝ) (11 / 200))
    (hy : p.2 ∈ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200)) :
    p ∈ squarePt c '' unitSquare := by
  refine ⟨((200 * (p.1 - 1 / 20) + 1) / 2, (1 - 200 * (p.2 - squareHeight c)) / 2),
    ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · linarith [hx.1]
  · linarith [hx.2]
  · linarith [hy.2]
  · linarith [hy.1]
  · ext <;> simp [squarePt] <;> ring

theorem mem_box_of_mem_image {c : Fin 2} {p : ℝ × ℝ} (hp : p ∈ squarePt c '' unitSquare) :
    p.1 ∈ Icc (9 / 200 : ℝ) (11 / 200) ∧
      p.2 ∈ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200) := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact squarePt_bounds hq

/-- The direction of a point. -/
theorem exists_polarPt {p : ℝ × ℝ} (hp : 3 / 2000 ≤ lenSq p) :
    ∃ t ∈ Ioc (-π) π, p = polarPt (1 - depth p) t := by
  have hd := lenSq_dir (p := p) (by linarith)
  refine ⟨Complex.arg ⟨(dir p).1, (dir p).2⟩, ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, ?_⟩
  have hn : ‖(⟨(dir p).1, (dir p).2⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]
    exact (congrArg Real.sqrt hd).trans sqrt_one
  have hne : (⟨(dir p).1, (dir p).2⟩ : ℂ) ≠ 0 := fun h => by simp [h] at hn
  rw [polarPt, Complex.cos_arg hne, Complex.sin_arg, hn, div_one, div_one]
  exact (radial_dir hp).symm

/-- **The arcs and the squares cover the loop.** -/
theorem exists_of_depth_eq_one {p : ℝ × ℝ} (h : depth p = 1) :
    (∃ b, ∃ s ∈ Icc (0 : ℝ) 1, p = arcPt b s) ∨ ∃ c, p ∈ squarePt c '' unitSquare := by
  obtain ⟨t, ht, hp⟩ := exists_polarPt
    ((by norm_num : (3 / 2000 : ℝ) ≤ 1 / 490).trans (le_lenSq_of_depth h.le))
  rw [h, sub_self] at hp
  obtain ⟨w0, w1, w2, w3, w4⟩ := arcAngle_window
  have harc : ∀ b, ∀ u ∈ Icc (arcEnds b).2 (arcEnds b).1,
      ∃ s ∈ Icc (0 : ℝ) 1, polarPt 0 u = arcPt b s := by
    intro b u hu
    have hd : (arcEnds b).2 - (arcEnds b).1 < 0 := by linarith [arcEnds_lt b]
    refine ⟨(u - (arcEnds b).1) / ((arcEnds b).2 - (arcEnds b).1),
      ⟨div_nonneg_of_nonpos (by linarith [hu.2]) hd.le,
        (div_le_one_of_neg hd).2 (by linarith [hu.1])⟩, ?_⟩
    rw [arcPt, arcAngle, mul_div_cancel₀ _ hd.ne, add_sub_cancel]
  have hsq : ∀ (c : Fin 2) (a b : ℝ), -(3 / 2) ≤ a → b ≤ 3 / 2 →
      squareHeight c - 1 / 200 ≤ a / 20 → b / 20 ≤ squareHeight c + 1 / 200 →
      t ∈ Icc (arctan a) (arctan b) → p ∈ squarePt c '' unitSquare := by
    intro c a b ha hb ha' hb' ht'
    have hlo : -(π / 2) < t := (neg_pi_div_two_lt_arctan a).trans_le ht'.1
    have hhi : t < π / 2 := ht'.2.trans_lt (arctan_lt_pi_div_two b)
    have h1 : a ≤ tan t := by
      by_contra hc
      have := arctan_strictMono (not_le.1 hc)
      rw [arctan_tan hlo hhi] at this
      linarith [ht'.1]
    have h2 : tan t ≤ b := by
      by_contra hc
      have := arctan_strictMono (not_le.1 hc)
      rw [arctan_tan hlo hhi] at this
      linarith [ht'.2]
    rw [hp, ← arctan_tan hlo hhi, loopPt_arctan (by nlinarith)]
    exact mem_image_squarePt ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
  rcases le_or_gt t (arctan (-(1 / 10))) with h1 | h1
  · obtain ⟨s, hs, e⟩ := harc false t ⟨by
      simp only [arcEnds, Bool.false_eq_true, if_false]
      linarith [ht.1, pi_pos], h1⟩
    exact .inl ⟨false, s, hs, hp.trans e⟩
  rcases le_or_gt t (arctan (1 / 10)) with h2 | h2
  · exact .inr ⟨1, hsq 1 (-(1 / 10)) (1 / 10) (by norm_num) (by norm_num)
      (by norm_num [squareHeight]) (by norm_num [squareHeight]) ⟨h1.le, h2⟩⟩
  rcases le_or_gt t (arctan (11 / 10)) with h3 | h3
  · obtain ⟨s, hs, e⟩ := harc true t ⟨h2.le, h3⟩
    exact .inl ⟨true, s, hs, hp.trans e⟩
  rcases le_or_gt t (arctan (13 / 10)) with h4 | h4
  · exact .inr ⟨0, hsq 0 (11 / 10) (13 / 10) (by norm_num) (by norm_num)
      (by norm_num [squareHeight]) (by norm_num [squareHeight]) ⟨h3.le, h4⟩⟩
  · obtain ⟨s, hs, e⟩ := harc false (t - 2 * π) ⟨by
      simp only [arcEnds, Bool.false_eq_true, if_false]
      linarith, by
      simp only [arcEnds, Bool.false_eq_true, if_false]
      linarith [ht.2, pi_pos]⟩
    exact .inl ⟨false, s, hs, hp.trans ((polarPt_sub_two_pi 0 t).symm.trans e)⟩

/-- **The legs and the squares cover the fibres of the poles.** -/
theorem exists_of_proj {p : ℝ × ℝ} (hp : lenSq p ≤ 1) (hd : depth p ≤ 1) {b : Bool}
    (hb : proj p = (0, if b then 1 else -1)) :
    (∃ s ∈ Icc (0 : ℝ) 1, p = legPt 1 b s) ∨
      p ∈ squarePt (if b then 0 else 1) '' unitSquare := by
  set δ := 1 - depth p with hδe
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [depth_nonneg hp]⟩
  have hu := lenSq_cos_sin (legAngle b δ)
  have hpos := radiusSq_pos hδ (sin_sq_mem (legAngle b δ))
  have hpp : p = polarPt δ (legAngle b δ) := by
    refine bijOn_proj_depth.injOn ⟨hp, hd⟩ ⟨?_, ?_⟩ (Prod.ext ?_ ?_)
    · rw [polarPt, lenSq_radial hu (by linarith), radiusSq]
      nlinarith [loopSq_le (sin_sq_mem (legAngle b δ)).2, hδ.2]
    · rw [polarPt, depth_radial hδ hu]
      linarith [hδ.1]
    · rw [hb]
      cases b
      · exact (proj_south hδ).symm
      · exact (proj_north hδ).symm
    · rw [polarPt, depth_radial hδ hu]
      exact (sub_sub_cancel _ _).symm
  obtain ⟨h0, h1⟩ := attachParam_mem b
  rcases le_or_gt (attachParam (legSlope b)) δ with h | h
  · have hl : log (attachParam (legSlope b)) < 0 := log_neg h0 (by linarith)
    have hδ0 : 0 < δ := h0.trans_le h
    refine .inl ⟨log δ / log (attachParam (legSlope b)),
      ⟨div_nonneg_of_nonpos (log_nonpos hδ0.le hδ.2) hl.le,
        (div_le_one_of_neg hl).2 (log_le_log h0 h)⟩, ?_⟩
    rw [legPt, legParam, div_one, div_mul_cancel₀ _ hl.ne, exp_log hδ0, one_mul]
    exact hpp
  · refine .inr ?_
    rw [hpp, legAngle_of_le b (by linarith), polarPt_arctan _ (legSlope_sq_le b)]
    set A := (1 + legSlope b ^ 2) / 400 with hA
    set w := √((δ + (1 - δ) * A) / (1 + legSlope b ^ 2))
    have hA1 : A < 1 := by
      rw [hA]
      linarith [legSlope_sq_le b]
    have hw1 : 1 / 20 ≤ w := by
      rw [le_sqrt' (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [hδ.1]
    have hw2 : w ≤ 21 / 400 := by
      refine le_trans ?_ (attachParam_spec b).le
      refine sqrt_le_sqrt ?_
      gcongr ?_ / _
      nlinarith
    refine mem_image_squarePt ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      cases b <;> simp [legSlope, squareHeight] <;> linarith

/-! ### The inside of the loop -/

/-- The homogeneous function which is `1` on the loop. -/
def loopNorm (p : ℝ × ℝ) : ℝ := √(lenSq p * gauge (sinSq p))

theorem loopNorm_smul {c : ℝ} (hc : 0 < c) (p : ℝ × ℝ) : loopNorm (c • p) = c * loopNorm p := by
  have hs : sinSq (c • p) = sinSq p := by
    simp only [sinSq, lenSq_smul, Prod.smul_snd, smul_eq_mul, mul_pow]
    exact mul_div_mul_left _ _ (by positivity)
  rw [loopNorm, lenSq_smul, hs, mul_assoc, sqrt_mul (sq_nonneg c), sqrt_sq hc.le, loopNorm]

theorem one_lt_depth_iff (p : ℝ × ℝ) : 1 < depth p ↔ loopNorm p < 1 := by
  rw [← not_le, depth_le_one_iff, not_le, loopNorm, sqrt_lt' one_pos, one_pow, loopSq,
    ← one_div, lt_div_iff₀ (gauge_pos (sinSq_mem p).2)]

theorem continuous_loopNorm : Continuous loopNorm := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hc : Continuous gauge := contDiff_gauge.continuous
  by_cases h : lenSq p = 0
  · refine (ContinuousAt.sqrt ?_)
    rw [ContinuousAt, h, zero_mul]
    refine squeeze_zero (fun q => mul_nonneg (lenSq_nonneg q) (gauge_pos (sinSq_mem q).2).le)
      (fun q => mul_le_mul_of_nonneg_left (gauge_le (sinSq_mem q).1) (lenSq_nonneg q)) ?_
    have := (contDiff_lenSq.continuous.mul_const (490 : ℝ)).tendsto p
    simpa [h] using this
  · exact (contDiff_lenSq.continuous.continuousAt.mul
      (hc.continuousAt.comp (contDiffAt_sinSq h).continuousAt)).sqrt

/-- The inside of the loop is a plane. -/
theorem nonempty_homeomorph_inside_loop :
    Nonempty ({p : ℝ × ℝ | 1 < depth p} ≃ₜ ℝ × ℝ) := by
  have hN : ∀ p : {p : ℝ × ℝ | 1 < depth p}, 0 < 1 - loopNorm p.1 := fun p =>
    sub_pos.2 ((one_lt_depth_iff p.1).1 p.2)
  have hP : ∀ q, 0 < 1 + loopNorm q := fun q => add_pos_of_pos_of_nonneg one_pos (sqrt_nonneg _)
  have hval : ∀ q, loopNorm ((1 + loopNorm q)⁻¹ • q) = (1 + loopNorm q)⁻¹ * loopNorm q :=
    fun q => loopNorm_smul (inv_pos.2 (hP q)) q
  exact ⟨{
    toFun := fun p => (1 - loopNorm p.1)⁻¹ • p.1
    invFun := fun q => ⟨(1 + loopNorm q)⁻¹ • q, (one_lt_depth_iff _).2 (by
      rw [hval, inv_mul_eq_div, div_lt_one (hP q)]
      linarith)⟩
    left_inv := fun p => by
      have := hN p
      refine Subtype.ext ?_
      show (1 + loopNorm ((1 - loopNorm p.1)⁻¹ • p.1))⁻¹ • (1 - loopNorm p.1)⁻¹ • p.1 = p.1
      rw [loopNorm_smul (inv_pos.2 this), smul_smul]
      refine (congrArg (· • p.1) ?_).trans (one_smul ℝ p.1)
      field_simp
      ring
    right_inv := fun q => by
      have := hP q
      show (1 - loopNorm ((1 + loopNorm q)⁻¹ • q))⁻¹ • (1 + loopNorm q)⁻¹ • q = q
      rw [hval, smul_smul]
      refine (congrArg (· • q) ?_).trans (one_smul ℝ q)
      field_simp
      ring
    continuous_toFun := ((continuous_const.sub
      (continuous_loopNorm.comp continuous_subtype_val)).inv₀ fun p => (hN p).ne').smul
        continuous_subtype_val
    continuous_invFun := (((continuous_const.add continuous_loopNorm).inv₀
      fun q => (hP q).ne').smul continuous_id).subtype_mk _ }⟩

/-- The three sides of a square inside the loop. -/
def cutPath (c : Fin 2) (t : ℝ) : ℝ × ℝ :=
  (1 / 20 - min 1 (2 - |t|) / 200, squareHeight c + max (-1) (min 1 t) / 200)

/-- The parameter of `cutPath` is read from its two coordinates. -/
theorem cutPath_param_injOn {s t : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) (ht : t ∈ Icc (-2 : ℝ) 2)
    (e1 : min 1 (2 - |s|) = min 1 (2 - |t|))
    (e2 : max (-1) (min 1 s) = max (-1) (min 1 t)) : s = t := by
  have key : ∀ u ∈ Icc (-2 : ℝ) 2,
      (u ≤ -1 ∧ min 1 (2 - |u|) = 2 + u ∧ max (-1) (min 1 u) = -1) ∨
        (1 ≤ u ∧ min 1 (2 - |u|) = 2 - u ∧ max (-1) (min 1 u) = 1) ∨
        (-1 < u ∧ u < 1 ∧ min 1 (2 - |u|) = 1 ∧ max (-1) (min 1 u) = u) := by
    intro u hu
    rcases le_or_gt u (-1) with h | h
    · refine .inl ⟨h, ?_, ?_⟩
      · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]
        ring
      · rw [min_eq_right (by linarith), max_eq_left h]
    rcases le_or_gt 1 u with h' | h'
    · refine .inr (.inl ⟨h', ?_, ?_⟩)
      · rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]
      · rw [min_eq_left h', max_eq_right (by norm_num)]
    · refine .inr (.inr ⟨h, h', ?_, ?_⟩)
      · rw [min_eq_left]
        linarith [abs_lt.2 ⟨h, h'⟩]
      · rw [min_eq_right h'.le, max_eq_right h.le]
  rcases key s hs with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, a', b, c⟩ <;>
    rcases key t ht with ⟨a₂, b₂, c₂⟩ | ⟨a₂, b₂, c₂⟩ | ⟨a₂, a₂', b₂, c₂⟩ <;> linarith

/-- **The face inside the loop is a plane.** -/
theorem planeFaces_inside {p : ℝ × ℝ} (hd : 1 < depth p)
    (hp : ∀ c, p ∉ squarePt c '' unitSquare) :
    Nonempty (connectedComponentIn
      ({q | 1 < depth q} \ ⋃ c, squarePt c '' unitSquare) p ≃ₜ ℝ × ℝ) := by
  set G : Set (ℝ × ℝ) := {q | depth q ≤ 1}
  have hGc : Gᶜ = {q : ℝ × ℝ | 1 < depth q} := ext fun q => not_le (a := depth q) (b := 1)
  have hG : ∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ) := by
    intro x hx
    obtain ⟨e⟩ := nonempty_homeomorph_inside_loop
    have : IsPreconnected Gᶜ := by
      rw [hGc]
      have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
      rwa [range_comp, e.symm.surjective.range_eq, image_univ, Subtype.range_coe] at this
    rw [this.connectedComponentIn hx, hGc]
    exact ⟨e⟩
  have hcont : ∀ c, Continuous (cutPath c) := fun c => by unfold cutPath; fun_prop
  have habs : ∀ {t : ℝ}, t ∈ Icc (-2 : ℝ) 2 → |t| ≤ 2 := fun ht => abs_le.2 ht
  have hbox : ∀ c, ∀ t ∈ Icc (-2 : ℝ) 2,
      (cutPath c t).1 ∈ Icc (9 / 200 : ℝ) (1 / 20) ∧
        (cutPath c t).2 ∈ Icc (squareHeight c - 1 / 200) (squareHeight c + 1 / 200) := by
    intro c t ht
    have := habs ht
    simp only [cutPath, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linarith [min_le_left 1 (2 - |t|)]
    · linarith [le_min zero_le_one (by linarith : (0 : ℝ) ≤ 2 - |t|)]
    · linarith [le_max_left (-1) (min 1 t)]
    · linarith [max_le (by norm_num : (-1 : ℝ) ≤ 1) (min_le_left 1 t)]
  have hdep : ∀ c, ∀ t ∈ Icc (-2 : ℝ) 2, cutPath c t ∈ G ↔ (t = -2 ∨ t = 2) := by
    intro c t ht
    obtain ⟨h1, h2⟩ := hbox c t ht
    have hy := band_of_mem h2
    show depth _ ≤ 1 ↔ _
    rw [← not_lt, (depth_straight ⟨h1.1, h1.2.trans (by norm_num)⟩ hy).2.2]
    simp only [cutPath, sub_lt_self_iff, div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 200),
      lt_min_iff, zero_lt_one, true_and, sub_pos, not_lt]
    rw [le_abs]
    constructor
    · rintro (h | h)
      exacts [Or.inr (le_antisymm ht.2 h), Or.inl (by linarith [ht.1])]
    · rintro (rfl | rfl) <;> norm_num
  have hinj : ∀ c, InjOn (cutPath c) (Ioo (-2) 2) := by
    intro c s hs t ht e
    simp only [cutPath, Prod.mk.injEq, sub_right_inj, add_right_inj] at e
    exact cutPath_param_injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
      (by linarith [e.1]) (by linarith [e.2])
  have hapart : ∀ t ∈ Icc (-2 : ℝ) 2, ∀ t' ∈ Icc (-2 : ℝ) 2,
      cutPath 1 t ≠ cutPath 0 t' := fun t ht t' ht' e => by
    have h1 := (hbox 1 t ht).2.2
    have h2 := (hbox 0 t' ht').2.1
    rw [e] at h1
    norm_num [squareHeight] at h1 h2
    linarith
  have h22 : (-2 : ℝ) < 2 := by norm_num
  have hends : ∀ c, cutPath c (-2) ∈ G ∧ cutPath c 2 ∈ G := fun c =>
    ⟨(hdep c _ (left_mem_Icc.2 h22.le)).2 (Or.inl rfl),
      (hdep c _ (right_mem_Icc.2 h22.le)).2 (Or.inr rfl)⟩
  have hout : ∀ c, MapsTo (cutPath c) (Ioo (-2) 2) Gᶜ := fun c t ht h =>
    ((hdep c t (Ioo_subset_Icc_self ht)).1 h).elim ht.1.ne' ht.2.ne
  have h₀ := Net.planeFaces_union_crosscut hG h22 (hcont 0).continuousOn (hinj 0) (hends 0).1
    (hends 0).2 (hout 0)
  have h₁ := Net.planeFaces_union_crosscut h₀ h22 (hcont 1).continuousOn (hinj 1)
    (Or.inl (hends 1).1) (Or.inl (hends 1).2) fun t ht h => h.elim (hout 1 ht)
      fun ⟨t', ht', e⟩ => hapart t (Ioo_subset_Icc_self ht) t' ht' e.symm
  set G' := G ∪ cutPath 0 '' Icc (-2) 2 ∪ cutPath 1 '' Icc (-2) 2
  have hsub : ∀ c, cutPath c '' Icc (-2) 2 ⊆ squarePt c '' unitSquare := by
    rintro c _ ⟨t, ht, rfl⟩
    exact mem_image_squarePt ⟨(hbox c t ht).1.1, (hbox c t ht).1.2.trans (by norm_num)⟩
      (hbox c t ht).2
  have hpG : p ∉ G' := by
    rintro ((h | h) | h)
    exacts [hd.not_ge h, hp 0 (hsub 0 h), hp 1 (hsub 1 h)]
  have hside : ∀ c q, q ∈ squarePt c '' unitSquare → q ∈ G' ∨
      q ∈ Ioo (9 / 200 : ℝ) (1 / 20) ×ˢ
        Ioo (squareHeight c - 1 / 200) (squareHeight c + 1 / 200) := by
    intro c q hq
    obtain ⟨hx, hy⟩ := mem_box_of_mem_image hq
    have hy' := band_of_mem hy
    rcases le_or_gt (1 / 20) q.1 with h | h
    · exact Or.inl (Or.inl (Or.inl (not_lt.1 fun h' =>
        h.not_gt ((depth_straight hx hy').2.2.1 h'))))
    have hmem : ∀ t ∈ Icc (-2 : ℝ) 2, q = cutPath c t → q ∈ G' := fun t ht e => by
      rcases fin_two_eq c with rfl | rfl
      exacts [Or.inl (Or.inr ⟨t, ht, e.symm⟩), Or.inr ⟨t, ht, e.symm⟩]
    rcases hx.1.eq_or_lt with h9 | h9
    · refine Or.inl (hmem (200 * (q.2 - squareHeight c))
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ ?_)
      have : |200 * (q.2 - squareHeight c)| ≤ 1 := abs_le.2
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [cutPath, min_eq_left (by linarith), min_eq_right (by linarith [hy.2]),
        max_eq_right (by linarith [hy.1])]
      ext <;> simp only <;> linarith
    rcases hy.1.eq_or_lt with h5 | h5
    · refine Or.inl (hmem (-(2 - 200 * (1 / 20 - q.1))) ⟨by linarith, by linarith⟩ ?_)
      rw [cutPath, abs_of_nonpos (by linarith), min_eq_right (a := (1 : ℝ)) (by linarith),
        min_eq_right (by linarith), max_eq_left (by linarith)]
      ext <;> simp only <;> linarith
    rcases hy.2.eq_or_lt with h6 | h6
    · refine Or.inl (hmem (2 - 200 * (1 / 20 - q.1)) ⟨by linarith, by linarith⟩ ?_)
      rw [cutPath, abs_of_nonneg (by linarith), min_eq_right (a := (1 : ℝ)) (by linarith),
        min_eq_left (by linarith), max_eq_right (by norm_num)]
      ext <;> simp only <;> linarith
    exact Or.inr ⟨⟨h9, h⟩, h5, h6⟩
  have havoid : ∀ c, connectedComponentIn G'ᶜ p ⊆ (squarePt c '' unitSquare)ᶜ := by
    intro c
    refine isPreconnected_connectedComponentIn.subset_right_of_subset_union
      (u := Ioo (9 / 200 : ℝ) (1 / 20) ×ˢ
        Ioo (squareHeight c - 1 / 200) (squareHeight c + 1 / 200))
      (isOpen_Ioo.prod isOpen_Ioo) ?_ ?_ (fun q hq => ?_) ⟨p, mem_connectedComponentIn hpG, hp c⟩
    · exact (isCompact_Icc.prod isCompact_Icc |>.image
        (contDiff_squarePt c).continuous).isClosed.isOpen_compl
    · refine disjoint_compl_right_iff_subset.2 fun q hq => ?_
      exact mem_image_squarePt ⟨hq.1.1.le, hq.1.2.le.trans (by norm_num)⟩
        ⟨hq.2.1.le, hq.2.2.le⟩
    · by_cases hm : q ∈ squarePt c '' unitSquare
      · exact Or.inl ((hside c q hm).resolve_left (connectedComponentIn_subset _ _ hq))
      · exact Or.inr hm
  have hF : p ∈ {q | 1 < depth q} \ ⋃ c, squarePt c '' unitSquare :=
    ⟨hd, fun h => (mem_iUnion.1 h).elim hp⟩
  have heq : connectedComponentIn ({q | 1 < depth q} \ ⋃ c, squarePt c '' unitSquare) p =
      connectedComponentIn G'ᶜ p := by
    refine Subset.antisymm (connectedComponentIn_mono p ?_) ?_
    · rintro q ⟨hq, hq'⟩ ((h | h) | h)
      exacts [not_le.2 (show 1 < depth q from hq) h, hq' (mem_iUnion.2 ⟨0, hsub 0 h⟩),
        hq' (mem_iUnion.2 ⟨1, hsub 1 h⟩)]
    · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hpG) fun q hq => ⟨?_, ?_⟩
      · show 1 < depth q
        exact not_le.1 fun h => connectedComponentIn_subset _ _ hq (Or.inl (Or.inl h))
      · exact fun h => (mem_iUnion.1 h).elim fun c hc => havoid c hq hc
  rw [heq]
  exact h₁ p hpG

end DefectTQFT.TwoPointDisc

end
