/-
A slanted frame along the curves of a diagram with boxes.
-/
import Canon.Knot.StateSurface.Proofs.Model.Height
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# A slanted frame along the curves

In the coordinate `v` of an undercrossing arc the frame is `(δ β v, v)` for `|v| ≤ 1/2`, the
direction of the band in the slanted section through the point, with slant one; towards the ends of
the arc it becomes `(-c, v)` with no slant, and beyond them the frame `(-1, 0)` of the rest of the
curves.

## Main definitions

* `SkeinStructure.StateSurface.slant`, `SkeinStructure.StateSurface.frameA`,
  `SkeinStructure.StateSurface.frameB`: the frame in the coordinate of an arc.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_slantFrame`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The clamp of a number to the unit interval. -/
def ramp (y : ℝ) : ℝ := max 0 (min 1 y)

/-- The slant along an arc: one in the middle half, zero beyond three quarters. -/
def slant (v : ℝ) : ℝ := ramp (3 - 4 * |v|)

/-- The share of the frame of the rest of the curves: zero up to five quarters, one beyond three
halves. -/
def fade (v : ℝ) : ℝ := ramp (4 * |v| - 5)

/-- The first function of the frame along an arc. -/
def frameA (δ c v : ℝ) : ℝ :=
  slant v * (δ * profile v) - (1 - slant v) * ((1 - fade v) * c + fade v)

/-- The second function of the frame along an arc. -/
def frameB (v : ℝ) : ℝ := v * (1 - fade v)

/-- A clamp is in the unit interval. -/
theorem ramp_mem (y : ℝ) : ramp y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The clamp is one from one on. -/
theorem ramp_eq_one {y : ℝ} (h : 1 ≤ y) : ramp y = 1 := by
  rw [ramp, min_eq_left h, max_eq_right zero_le_one]

/-- The clamp is zero up to zero. -/
theorem ramp_eq_zero {y : ℝ} (h : y ≤ 0) : ramp y = 0 := by
  rw [ramp, min_eq_right (h.trans zero_le_one), max_eq_left h]

/-- In the middle half the slant is one. -/
theorem slant_eq_one {v : ℝ} (h : |v| ≤ 1 / 2) : slant v = 1 := ramp_eq_one (by linarith)

/-- Beyond three quarters there is no slant. -/
theorem slant_eq_zero {v : ℝ} (h : 3 / 4 ≤ |v|) : slant v = 0 := ramp_eq_zero (by linarith)

/-- Up to five quarters nothing is faded. -/
theorem fade_eq_zero {v : ℝ} (h : |v| ≤ 5 / 4) : fade v = 0 := ramp_eq_zero (by linarith)

/-- Beyond three halves all is faded. -/
theorem fade_eq_one {v : ℝ} (h : 3 / 2 ≤ |v|) : fade v = 1 := ramp_eq_one (by linarith)

/-- In the middle half the first function is the height of the arc. -/
theorem frameA_eq {δ c v : ℝ} (h : |v| ≤ 1 / 2) : frameA δ c v = δ * profile v := by
  simp [frameA, slant_eq_one h]

/-- Up to five quarters the second function is the coordinate. -/
theorem frameB_eq {v : ℝ} (h : |v| ≤ 5 / 4) : frameB v = v := by simp [frameB, fade_eq_zero h]

/-- Without slant the first function is negative. -/
theorem frameA_neg {δ c v : ℝ} (hc : 0 < c) (h : 3 / 4 ≤ |v|) : frameA δ c v < 0 := by
  obtain ⟨h0, h1⟩ := ramp_mem (4 * |v| - 5)
  rw [frameA, slant_eq_zero h, zero_mul, sub_zero, one_mul, zero_sub, neg_lt_zero]
  rcases h1.lt_or_eq with hlt | heq
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hlt) hc) h0
  · rw [show fade v = 1 from heq]; simp

/-- Up to five quarters the first function is at least `-c`. -/
theorem neg_le_frameA {δ c v : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (h : |v| ≤ 5 / 4) :
    -c ≤ frameA δ c v := by
  obtain ⟨h0, h1⟩ := ramp_mem (3 - 4 * |v|)
  rw [frameA, fade_eq_zero h, sub_zero, one_mul, add_zero, slant]
  nlinarith [mul_nonneg h0 (mul_nonneg hδ (profile_nonneg v))]

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- **A slanted frame along the curves**: periodic, nowhere zero, on each undercrossing arc the
one of the coordinate of the arc, `(-1, 0)` without slant along the overcrossing arcs, and
elsewhere without slant and with negative first function. -/
theorem exists_slantFrame {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ A B K : Fin n → ℝ → ℝ, (∀ i, Continuous (A i)) ∧ (∀ i, Continuous (B i)) ∧
      (∀ i, ∃ M, LipschitzWith M (K i)) ∧
      (∀ i, Function.Periodic (A i) (2 * Real.pi)) ∧
      (∀ i, Function.Periodic (B i) (2 * Real.pi)) ∧
      (∀ i, Function.Periodic (K i) (2 * Real.pi)) ∧
      (∀ i t, A i t ^ 2 + B i t ^ 2 ≠ 0) ∧
      (∀ i t, (∀ x : D.crossings,
          i = X.underComp x → t ∉ near (X.underParam x) (3 / 4 * X.unit)) →
        A i t < 0 ∧ K i t = 0) ∧
      (∀ (x : D.crossings) (u : ℝ) (k : ℤ), |u| ≤ 3 / 2 →
        A (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = -1 ∧
        B (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0 ∧
        K (X.overComp x) (X.overParam x + X.unit * u + k * (2 * Real.pi)) = 0) ∧
      ∀ (x : D.crossings) (v : ℝ) (k : ℤ), |v| ≤ 3 / 2 →
        A (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
          frameA δ c v ∧
        B (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
          X.sgn x * frameB v ∧
        K (X.underComp x) (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) =
          slant v := by
  classical
  have := Fintype.ofFinite D.crossings
  have hu := X.unit_pos
  have hper : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hperabs : |2 * Real.pi| / 2 = Real.pi := by rw [abs_of_pos (by positivity)]; ring
  have hunit : 3 * X.unit ≤ Real.pi := by linarith [X.unit_lt, Real.pi_gt_three]
  -- the distance to an undercrossing and the signed distance, in units
  let N : D.crossings → ℝ → ℝ := fun x t =>
    ‖((t - X.underParam x : ℝ) : AddCircle (2 * Real.pi))‖ / X.unit
  let T : D.crossings → ℝ → ℝ := fun x t =>
    (‖((t - X.underParam x + 3 / 2 * X.unit : ℝ) : AddCircle (2 * Real.pi))‖ -
      ‖((t - X.underParam x - 3 / 2 * X.unit : ℝ) : AddCircle (2 * Real.pi))‖) / (2 * X.unit)
  have hlip : ∀ a : ℝ, LipschitzWith 1 fun t : ℝ => ‖((t + a : ℝ) : AddCircle (2 * Real.pi))‖ :=
    fun a => LipschitzWith.of_dist_le_mul fun s t => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← AddCircle.coe_sub, show s + a - (t + a) = s - t by ring]
      exact QuotientAddGroup.norm_mk_le_norm
  have hNc : ∀ x, Continuous (N x) := fun x => by
    have h := (hlip (-X.underParam x)).continuous
    simp only [← sub_eq_add_neg] at h
    exact h.div_const _
  have hNnn : ∀ x t, 0 ≤ N x t := fun x t => div_nonneg (norm_nonneg _) hu.le
  have hTc : ∀ x, Continuous (T x) := fun x => by
    have h1 := (hlip (-X.underParam x + 3 / 2 * X.unit)).continuous
    have h2 := (hlip (-X.underParam x - 3 / 2 * X.unit)).continuous
    simp only [← add_sub_assoc, ← add_assoc, ← sub_eq_add_neg] at h1 h2
    exact (h1.sub h2).div_const _
  have hNper : ∀ x, Function.Periodic (N x) (2 * Real.pi) := fun x t => by
    simp only [N]
    rw [show t + 2 * Real.pi - X.underParam x = t - X.underParam x + 2 * Real.pi by ring,
      AddCircle.coe_add_period]
  have hTper : ∀ x, Function.Periodic (T x) (2 * Real.pi) := fun x t => by
    simp only [T]
    rw [show t + 2 * Real.pi - X.underParam x + 3 / 2 * X.unit =
        t - X.underParam x + 3 / 2 * X.unit + 2 * Real.pi by ring,
      show t + 2 * Real.pi - X.underParam x - 3 / 2 * X.unit =
        t - X.underParam x - 3 / 2 * X.unit + 2 * Real.pi by ring,
      AddCircle.coe_add_period, AddCircle.coe_add_period]
  have hnear : ∀ x t b, N x t < b → t ∈ near (X.underParam x) (b * X.unit) := by
    intro x t b h
    refine ⟨round ((2 * Real.pi)⁻¹ * (t - X.underParam x)), ?_⟩
    simp only [N, AddCircle.norm_eq, div_lt_iff₀ hu] at h
    exact h
  have hco : ∀ {x t v}, ∀ k : ℤ, t = X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi) →
      |v| ≤ 3 / 2 → N x t = |v| ∧ T x t = X.sgn x * v := by
    intro x t v k ht hv
    set y := X.sgn x * (X.unit * v) with hy
    have habs : |y| = X.unit * |v| := by
      rw [hy, abs_mul, abs_mul, abs_of_pos hu]
      rcases X.sgn_eq x with e | e <;> rw [e] <;> simp
    have hy' : |y| ≤ 3 / 2 * X.unit := by rw [habs]; nlinarith
    have hnorm : ∀ a : ℝ, |a| ≤ 3 / 2 * X.unit →
        ‖((t - X.underParam x + a : ℝ) : AddCircle (2 * Real.pi))‖ = |y + a| := by
      intro a ha
      rw [show t - X.underParam x + a = y + a + k • (2 * Real.pi) by
        rw [zsmul_eq_mul, ht]; ring, AddCircle.coe_add, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, add_zero]
      refine (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) hper).2 ?_
      rw [hperabs]
      linarith [abs_add_le y a]
    refine ⟨?_, ?_⟩
    · have := hnorm 0 (by rw [abs_zero]; positivity)
      rw [add_zero, add_zero] at this
      simp only [N, this, habs]
      field_simp
    · simp only [T]
      rw [hnorm _ (by rw [abs_of_pos (by positivity)]),
        show t - X.underParam x - 3 / 2 * X.unit = t - X.underParam x + -(3 / 2 * X.unit) by ring,
        hnorm _ (by rw [abs_neg, abs_of_pos (by positivity)])]
      obtain ⟨y1, y2⟩ := abs_le.1 hy'
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), hy]
      field_simp
      ring
  -- at most one arc is near a parameter
  have hone : ∀ i t x y, i = X.underComp x → i = X.underComp y → N x t < 3 / 2 → N y t < 3 / 2 →
      x = y := by
    intro i t x y hx hy h1 h2
    by_contra hne
    obtain ⟨k, hk⟩ := hnear x t _ h1
    obtain ⟨l, hl⟩ := hnear y t _ h2
    have hs := X.separated (i := i) (s := X.underParam x) (t := X.underParam y)
      (by rw [hx, X.apply_under]; exact x.2) (by rw [hy, X.apply_under]; exact y.2)
      (fun h => hne (Subtype.ext (by
        have := D.apply_eq_of_sameParam h
        rwa [hx, X.apply_under, ← hx, hy, X.apply_under] at this))) (l - k)
    push_cast at hs
    rw [abs_lt] at hk hl
    rcases le_abs.1 hs with h | h <;> linarith
  set A := fun (i : Fin n) (t : ℝ) => -1 + ∑ x : D.crossings,
    if i = X.underComp x then frameA δ c (N x t) + 1 else 0 with hA
  set B := fun (i : Fin n) (t : ℝ) => ∑ x : D.crossings,
    if i = X.underComp x then T x t * (1 - fade (N x t)) else 0 with hB
  set K := fun (i : Fin n) (t : ℝ) => ∑ x : D.crossings,
    if i = X.underComp x then slant (N x t) else 0 with hK
  have hfar : ∀ x t, 3 / 2 ≤ N x t → frameA δ c (N x t) + 1 = 0 ∧
      T x t * (1 - fade (N x t)) = 0 ∧ slant (N x t) = 0 := by
    intro x t h
    have h' : 3 / 2 ≤ |N x t| := by rwa [abs_of_nonneg (hNnn x t)]
    simp [frameA, fade_eq_one h', slant_eq_zero (by linarith : 3 / 4 ≤ |N x t|)]
  have hnone : ∀ i t, (∀ x, i = X.underComp x → 3 / 2 ≤ N x t) →
      A i t = -1 ∧ B i t = 0 ∧ K i t = 0 := by
    intro i t h
    refine ⟨?_, ?_, ?_⟩
    · simp only [hA]
      rw [Finset.sum_eq_zero fun x _ => ?_, add_zero]
      split_ifs with he
      exacts [(hfar x t (h x he)).1, rfl]
    · simp only [hB]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with he
      exacts [(hfar x t (h x he)).2.1, rfl]
    · simp only [hK]
      refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with he
      exacts [(hfar x t (h x he)).2.2, rfl]
  have hsome : ∀ x t, N x t < 3 / 2 → A (X.underComp x) t = frameA δ c (N x t) ∧
      B (X.underComp x) t = T x t * (1 - fade (N x t)) ∧
      K (X.underComp x) t = slant (N x t) := by
    intro x t h
    have hoth : ∀ y, y ≠ x → X.underComp x = X.underComp y → 3 / 2 ≤ N y t := fun y hy he =>
      not_lt.1 fun hlt => hy (hone _ t y x he rfl hlt h)
    refine ⟨?_, ?_, ?_⟩
    · simp only [hA]
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl]
      · ring
      · split_ifs with he
        exacts [(hfar y t (hoth y hy he)).1, rfl]
    · simp only [hB]
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl]
      split_ifs with he
      exacts [(hfar y t (hoth y hy he)).2.1, rfl]
    · simp only [hK]
      rw [Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), if_pos rfl]
      split_ifs with he
      exacts [(hfar y t (hoth y hy he)).2.2, rfl]
  have hcont : Continuous slant ∧ Continuous fade ∧ Continuous (frameA δ c) := by
    have h1 : Continuous slant := by unfold slant ramp; fun_prop
    have h2 : Continuous fade := by unfold fade ramp; fun_prop
    have h3 := contDiff_profile.continuous
    exact ⟨h1, h2, by unfold frameA; fun_prop⟩
  refine ⟨A, B, K, fun i => continuous_const.add (continuous_finsetSum _ fun x _ => ?_),
    fun i => continuous_finsetSum _ fun x _ => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_,
    fun i t => ?_, fun i t => ?_, fun i t ht => ?_, fun x u k hu => ?_, fun x v k hv => ?_⟩
  · split_ifs
    exacts [(hcont.2.2.comp (hNc x)).add continuous_const, continuous_const]
  · split_ifs
    exacts [(hTc x).mul (continuous_const.sub (hcont.2.1.comp (hNc x))), continuous_const]
  · have hx : ∀ x : D.crossings, ∃ M, LipschitzWith M
        fun t => if i = X.underComp x then slant (N x t) else 0 := by
      intro x
      refine ⟨(4 / X.unit).toNNReal, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
      rw [Real.coe_toNNReal _ (by positivity)]
      by_cases he : i = X.underComp x
      · have h := (hlip (-X.underParam x)).dist_le_mul s t
        simp only [← sub_eq_add_neg, NNReal.coe_one, one_mul, Real.dist_eq] at h
        simp only [if_pos he, Real.dist_eq, slant, ramp, abs_of_nonneg (hNnn x _)]
        refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
        simp only [N]
        rw [show ∀ a b : ℝ, 3 - 4 * (a / X.unit) - (3 - 4 * (b / X.unit)) =
          4 / X.unit * (b - a) by intros; field_simp; ring, abs_mul,
          abs_of_pos (by positivity : 0 < 4 / X.unit), abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      · simp [if_neg he]
        positivity
    choose M hM using hx
    refine ⟨∑ x, M x, LipschitzWith.of_dist_le_mul fun s t => ?_⟩
    rw [NNReal.coe_sum, Finset.sum_mul]
    simp only [hK, Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    simpa only [Real.dist_eq] using (hM x).dist_le_mul s t
  · simp only [hA, (hNper _) t]
  · simp only [hB, (hNper _) t, (hTper _) t]
  · simp only [hK, (hNper _) t]
  · by_cases h : ∀ x, i = X.underComp x → 3 / 2 ≤ N x t
    · rw [(hnone i t h).1, (hnone i t h).2.1]; norm_num
    · push Not at h
      obtain ⟨x, rfl, hx⟩ := h
      obtain ⟨k, hk⟩ := hnear x t _ hx
      set v := X.sgn x * (t - X.underParam x - k * (2 * Real.pi)) / X.unit with hvdef
      have hvt : t = X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi) := by
        rw [hvdef]
        field_simp
        linear_combination -(t - X.underParam x - k * (2 * Real.pi)) * X.sgn_mul_sgn x
      have hv : |v| ≤ 3 / 2 := by
        rw [hvdef, abs_div, abs_mul, abs_of_pos hu, div_le_iff₀ hu]
        rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa using hk.le
      obtain ⟨hN, hT⟩ := hco k hvt hv
      rw [(hsome x t hx).1, (hsome x t hx).2.1, hN, hT]
      rw [hN] at hx
      intro h0
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff]
        at h0
      have hfade : 1 - fade |v| ≠ 0 := by
        refine (sub_pos.2 ?_).ne'
        rw [fade, ramp, abs_abs]
        exact max_lt one_pos (min_lt_iff.2 (Or.inr (by linarith)))
      have hv0 : v = 0 := by
        rcases X.sgn_eq x with e | e <;> simpa [e, hfade] using h0.2
      rw [hv0, abs_zero, frameA_eq (by norm_num)] at h0
      exact (mul_pos hδ (profile_pos (by norm_num))).ne' h0.1
  · by_cases h : ∀ x, i = X.underComp x → 3 / 2 ≤ N x t
    · rw [(hnone i t h).1, (hnone i t h).2.2]; norm_num
    · push Not at h
      obtain ⟨x, rfl, hx⟩ := h
      have h34 : 3 / 4 ≤ |N x t| := by
        rw [abs_of_nonneg (hNnn x t)]
        exact not_lt.1 fun hlt => ht x rfl (hnear x t _ hlt)
      rw [(hsome x t hx).1, (hsome x t hx).2.2]
      exact ⟨frameA_neg hc h34, slant_eq_zero h34⟩
  · refine hnone _ _ fun y hy => not_lt.1 fun hlt => ?_
    obtain ⟨l, hl⟩ := hnear y _ _ hlt
    have hs := X.separated (i := X.overComp x) (s := X.overParam x) (t := X.underParam y)
      (by rw [X.apply_over]; exact x.2) (by rw [hy, X.apply_under]; exact y.2)
      (fun hs => X.not_isOver y
        (hy ▸ (D.over_iff_of_sameParam hs).1 (X.isOver x))) (l - k)
    push_cast at hs
    rw [abs_lt] at hl
    obtain ⟨u1, u2⟩ := abs_le.1 hu
    rcases le_abs.1 hs with h | h <;> nlinarith [X.unit_pos]
  · obtain ⟨hN, hT⟩ := hco k rfl hv
    rcases hv.lt_or_eq with hlt | heq
    · obtain ⟨e1, e2, e3⟩ := hsome x _ (hN.trans_lt hlt)
      rw [e1, e2, e3, hN, hT]
      simp only [frameA, frameB, slant, fade, abs_abs, profile_abs]
      exact ⟨trivial, by ring, trivial⟩
    · have h : ∀ y, X.underComp x = X.underComp y → 3 / 2 ≤ N y
          (X.underParam x + X.sgn x * (X.unit * v) + k * (2 * Real.pi)) := by
        intro y hy
        refine not_lt.1 fun hlt => ?_
        have hxy : x ≠ y := fun e => absurd hlt (by rw [← e, hN, heq]; exact lt_irrefl _)
        obtain ⟨l, hl⟩ := hnear y _ _ hlt
        have hs := X.separated (i := X.underComp x) (s := X.underParam x) (t := X.underParam y)
          (by rw [X.apply_under]; exact x.2) (by rw [hy, X.apply_under]; exact y.2)
          (fun hs => hxy (Subtype.ext (by
            have := D.apply_eq_of_sameParam hs
            rwa [X.apply_under, hy, X.apply_under] at this))) (l - k)
        push_cast at hs
        have habs : |X.sgn x * (X.unit * v)| ≤ 3 / 2 * X.unit := by
          rw [abs_mul, abs_mul, abs_of_pos X.unit_pos, heq]
          rcases X.sgn_eq x with e | e <;> rw [e] <;> simp [mul_comm]
        rw [abs_lt] at hl
        obtain ⟨a1, a2⟩ := abs_le.1 habs
        rcases le_abs.1 hs with h | h <;> linarith [X.unit_pos]
      obtain ⟨e1, e2, e3⟩ := hnone _ _ h
      rw [e1, e2, e3, frameB, fade_eq_one heq.ge, slant_eq_zero (by linarith)]
      refine ⟨?_, by simp, rfl⟩
      simp [frameA, fade_eq_one heq.ge, slant_eq_zero (show 3 / 4 ≤ |v| by linarith)]

end BoxSystem

end SkeinStructure.StateSurface

end
