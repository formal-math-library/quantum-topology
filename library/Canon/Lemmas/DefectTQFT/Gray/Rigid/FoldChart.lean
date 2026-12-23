import Canon.Lemmas.DefectTQFT.Gray.Rigid.FoldSpots
import Canon.Lemmas.DefectTQFT.Gray.ZorroStraightening

/-!
# A chart in which the nested valleys are straight

The height `z - |w|` of the nested valleys over `[-1, 1] × [0, 1]` is sheared to a coordinate, and
three increasing maps along lines, with markers which stay apart, carry the sheared square to the
unit square: the valleys become the straight lines at the slots of the letters. A fold is thus
straightened on the square by a homeomorphism of the plane which turns its boundary.

## Main results

* `DefectTQFT.exists_valleyChart`: the chart of the valleys.
* `DefectTQFT.FoldedSequence.exists_foldChart`: the chart of a fold.
-/

open Set

noncomputable section

namespace DefectTQFT

universe u

/-- Two coordinates exchanged. -/
theorem isPiecewiseAffine_swap : IsPiecewiseAffine fun p : ℝ × ℝ => (p.2, p.1) :=
  IsPiecewiseAffine.snd.prodMk IsPiecewiseAffine.fst

/-- The shear by the distance from the middle. -/
def valleyShear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - |p.1|)
  invFun p := (p.1, p.2 + |p.1|)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isPiecewiseAffine_valleyShear :
    IsPiecewiseAffine valleyShear ∧ IsPiecewiseAffine valleyShear.symm := by
  have h : IsPiecewiseAffine fun p : ℝ × ℝ => |p.1| := by
    simpa only [abs_eq_max_neg] using IsPiecewiseAffine.fst.max IsPiecewiseAffine.fst.neg
  exact ⟨IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.snd.sub h),
    IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.snd.add h)⟩

/-- Markers whose gaps, and those of their targets, are bounded above and below are a pair. -/
theorem markerPair_of_bounds {E : Type*} {N : ℕ} {p q : ℕ → E → ℝ} {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C)
    (hp : ∀ k < N, ∀ e, c ≤ p (k + 1) e - p k e ∧ p (k + 1) e - p k e ≤ C)
    (hq : ∀ k < N, ∀ e, c ≤ q (k + 1) e - q k e ∧ q (k + 1) e - q k e ≤ C) :
    MarkerPair N p q (c / C) (C / c) where
  eps_pos := div_pos hc hC
  bound_pos := div_pos hC hc
  le k hk e := by linarith [(hp k hk e).1]
  lower k hk e := by
    refine le_trans ?_ (hq k hk e).1
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    exact mul_le_mul_of_nonneg_left (hp k hk e).2 hc.le
  upper k hk e := by
    refine (hq k hk e).2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (hp k hk e).1 hC.le

/-- The levels of the zigzag from below, between two given ends. -/
def levelMarker (n : ℕ) (lo hi : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then lo else if k ≤ n then zorroLevel n (n - k) else hi

/-- The slots from below, between the ends `0` and `1`. -/
def slotMarker (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ n then spot n ((n - k : ℕ) : ℝ) else 1

/-- The lowest level is `1 / (2 n)`, the highest `1 - 1 / (2 n)`. -/
theorem zorroLevel_bounds {n i : ℕ} (hi : i < n) :
    2 * (1 / (4 * n)) ≤ zorroLevel n i ∧ zorroLevel n i ≤ 1 - 2 * (1 / (4 * n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have h1 : ((n - 1 - i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (show n - 1 - i + 1 ≤ n by omega)
  have h2 : (0 : ℝ) ≤ ((n - 1 - i : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [zorroLevel, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> field_simp <;> linarith

/-- Distances from the middle, cut off at `1`, are piecewise affine. -/
theorem isPiecewiseAffine_min_one_abs : IsPiecewiseAffine fun w : ℝ => min 1 |w| := by
  simp only [abs_eq_max_neg]
  exact (IsPiecewiseAffine.const 1).min (IsPiecewiseAffine.id.max IsPiecewiseAffine.id.neg)

/-- The lower edge of the sheared square is flattened to `-1`, fixing everything above `δ`. -/
theorem exists_edgeMap {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ U : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine U ∧ IsPiecewiseAffine U.symm ∧
      (∀ p, (U p).2 = p.2) ∧ (∀ e, StrictMono fun r => (U (r, e)).1) ∧
      (∀ w : ℝ, |w| < 1 → (U (-|w|, w)).1 = -1 ∧ (U (1 - |w|, w)).1 = 1 - |w|) ∧
      (∀ r w : ℝ, δ ≤ r → (U (r, w)).1 = r) ∧
      ∀ r w : ℝ, 1 ≤ |w| → r ≤ -1 → (U (r, w)).1 = r := by
  let p : ℕ → ℝ → ℝ := fun k w => if k = 0 then -min 1 |w| else min δ (1 - min 1 |w|)
  let q : ℕ → ℝ → ℝ := fun k w => if k = 0 then -1 else min δ (1 - min 1 |w|)
  have hb : ∀ w : ℝ, 0 ≤ min 1 |w| ∧ min 1 |w| ≤ 1 := fun w =>
    ⟨le_min zero_le_one (abs_nonneg w), min_le_left _ _⟩
  have hhi : IsPiecewiseAffine fun w : ℝ => min δ (1 - min 1 |w|) :=
    (IsPiecewiseAffine.const δ).min
      ((IsPiecewiseAffine.const 1).sub isPiecewiseAffine_min_one_abs)
  obtain ⟨U, hU, hU', u2, um, uk, ulo, uhi⟩ := exists_markerHomeomorph
    (markerPair_of_bounds (p := p) (q := q) (N := 1) hδ two_pos
      (fun k hk w => by
        obtain rfl : k = 0 := by omega
        obtain ⟨h0, h1⟩ := hb w
        simp only [p, Nat.zero_add, if_true, if_neg one_ne_zero]
        constructor <;> grind)
      fun k hk w => by
        obtain rfl : k = 0 := by omega
        obtain ⟨h0, h1⟩ := hb w
        simp only [q, Nat.zero_add, if_true, if_neg one_ne_zero]
        constructor <;> grind)
    (fun k _ => by
      simp only [p]
      split_ifs
      exacts [isPiecewiseAffine_min_one_abs.neg, hhi])
    fun k _ => by
      simp only [q]
      split_ifs
      exacts [IsPiecewiseAffine.const _, hhi]
  have hfix : ∀ r w : ℝ, p 1 w ≤ r → (U (r, w)).1 = r := fun r w h => by
    rw [uhi r w h]
    simp [p, q]
  refine ⟨U, hU, hU', u2, um, fun w hw => ⟨?_, hfix _ _ ?_⟩, fun r w h => hfix r w ?_,
    fun r w hw hr => ?_⟩
  · have h := congrArg Prod.fst (uk 0 zero_le_one w)
    simpa [p, q, min_eq_right hw.le] using h
  · simp [p, min_eq_right hw.le]
  · exact le_trans (by simp [p]) h
  · rw [ulo r w (by simpa [p, min_eq_left hw] using hr)]
    simp [p, q, min_eq_left hw]

/-- The horizontal lines of the flattened square are stretched to `(0, 1)`; those above `1 - δ`
are only partly stretched. -/
theorem exists_stretchMap {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ U : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine U ∧ IsPiecewiseAffine U.symm ∧
      (∀ p, (U p).2 = p.2) ∧ (∀ u, StrictMono fun w => (U (w, u)).1) ∧
      (∀ w u : ℝ, ((U (w, u)).1 ∈ Ioo (0 : ℝ) 1 ∧ u < 1 - δ * min 1 |2 * (U (w, u)).1 - 1|) ↔
        (|w| < 1 ∧ u < 1 - |w|)) ∧
      ∀ w u : ℝ, u ≤ 0 → w ≤ -1 → (U (w, u)).1 = w + 1 := by
  let h : ℝ → ℝ := fun u => min 1 (max 0 (1 - u))
  let g : ℝ → ℝ := fun u => min 1 (max 0 ((1 - u) / δ))
  let p : ℕ → ℝ → ℝ := fun k u =>
    if k = 0 then -max δ (h u) else if k = 1 then -h u else if k = 2 then 0
    else if k = 3 then h u else max δ (h u)
  let q : ℕ → ℝ → ℝ := fun k u =>
    if k = 0 then 0 else if k = 1 then (1 - g u) / 2 else if k = 2 then 1 / 2
    else if k = 3 then (1 + g u) / 2 else 1
  have ph : IsPiecewiseAffine h := (IsPiecewiseAffine.const 1).min ((IsPiecewiseAffine.const 0).max
    ((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.id))
  have hdiv : ∀ {f : ℝ → ℝ}, IsPiecewiseAffine f → ∀ c : ℝ, IsPiecewiseAffine fun x => f x / c :=
    fun hf c => by simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹
  have pg : IsPiecewiseAffine g := (IsPiecewiseAffine.const 1).min ((IsPiecewiseAffine.const 0).max
    (hdiv ((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.id) δ))
  -- either the line is long, or it is stretched by `1 / (2 δ)`
  have hcase : ∀ u, (δ ≤ h u ∧ g u = 1) ∨ (h u < δ ∧ h u = δ * g u) := fun u => by
    simp only [h, g]
    rcases le_or_gt δ (1 - u) with hu | hu
    · exact .inl ⟨le_min hδ₁ (hu.trans (le_max_right _ _)),
        min_eq_left (le_max_of_le_right ((one_le_div hδ).2 hu))⟩
    · refine .inr ?_
      rcases le_total (1 - u) 0 with h0 | h0
      · rw [max_eq_left h0, max_eq_left (div_nonpos_of_nonpos_of_nonneg h0 hδ.le)]
        simpa [min_eq_right (zero_le_one' ℝ)] using hδ
      · rw [max_eq_right h0, max_eq_right (div_nonneg h0 hδ.le), min_eq_right (by linarith),
          min_eq_right ((div_le_one hδ).2 hu.le), mul_div_cancel₀ _ hδ.ne']
        exact ⟨hu, rfl⟩
  have hrange : ∀ u, g u ∈ Icc (0 : ℝ) 1 ∧ h u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  obtain ⟨U, hU, hU', u2, um, uk, ulo, -⟩ := exists_markerHomeomorph
    (p := p) (q := q) (N := 4) (ε := 1 / 2) (M := 1 / (2 * δ))
    { eps_pos := by norm_num
      bound_pos := by positivity
      le := fun k hk u => by
        obtain ⟨-, h0, -⟩ := hrange u
        interval_cases k <;> simp [p, h0]
      lower := fun k hk u => by
        obtain ⟨⟨g0, g1⟩, h0, h1⟩ := hrange u
        have hh : max δ (h u) - h u ≤ 1 - g u ∧ h u ≤ g u := by
          rcases hcase u with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [max_eq_right ha, hb]
            exact ⟨by simp, h1⟩
          · rw [max_eq_left ha.le, hb]
            constructor <;> nlinarith
        interval_cases k <;> simp [p, q] <;> linarith [hh.1, hh.2]
      upper := fun k hk u => by
        obtain ⟨⟨g0, g1⟩, h0, h1⟩ := hrange u
        have hh : δ * (1 - g u) ≤ max δ (h u) - h u ∧ δ * g u ≤ h u := by
          rcases hcase u with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [max_eq_right ha, hb]
            exact ⟨by simp, by linarith⟩
          · rw [max_eq_left ha.le, hb]
            constructor <;> linarith
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        obtain ⟨hh₁, hh₂⟩ := hh
        generalize hm : max δ (h u) = m at hh₁
        interval_cases k <;> simp [p, q, hm] <;> linarith }
    (fun k _ => by
      simp only [p]
      split_ifs
      exacts [((IsPiecewiseAffine.const δ).max ph).neg, ph.neg, IsPiecewiseAffine.const _, ph,
        (IsPiecewiseAffine.const δ).max ph])
    fun k _ => by
      simp only [q]
      split_ifs
      exacts [IsPiecewiseAffine.const _, hdiv ((IsPiecewiseAffine.const 1).sub pg) _,
        IsPiecewiseAffine.const _, hdiv ((IsPiecewiseAffine.const 1).add pg) _,
        IsPiecewiseAffine.const _]
  refine ⟨U, hU, hU', u2, um, fun w u => ?_, fun w u hu hw => ?_⟩
  · set w₁ := (U (w, u)).1 with hw₁
    have ea := congrArg Prod.fst (uk 1 (by norm_num) u)
    have eb := congrArg Prod.fst (uk 3 (by norm_num) u)
    simp [p, q] at ea eb
    have ma := (um u).lt_iff_lt (a := -h u) (b := w)
    have mb := (um u).lt_iff_lt (a := w) (b := h u)
    simp only [ea, ← hw₁] at ma
    simp only [eb, ← hw₁] at mb
    have h1 : |w| < 1 ∧ u < 1 - |w| ↔ |w| < h u := by
      simp only [h, lt_min_iff, lt_max_iff, (abs_nonneg w).not_gt, false_or]
      exact and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩
    have h2 : |2 * w₁ - 1| < g u ↔ |2 * w₁ - 1| < 1 ∧ u < 1 - δ * min 1 |2 * w₁ - 1| := by
      simp only [g, lt_min_iff, lt_max_iff, (abs_nonneg (2 * w₁ - 1)).not_gt, false_or,
        lt_div_iff₀ hδ]
      refine and_congr_right fun hlt => ?_
      rw [min_eq_right hlt.le]
      constructor <;> intro <;> linarith
    have h3 : |2 * w₁ - 1| < 1 ↔ w₁ ∈ Ioo (0 : ℝ) 1 := by
      rw [abs_lt, mem_Ioo]
      constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
    rw [h1, ← h3, ← h2, abs_lt, abs_lt, ← ma, ← mb]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  · have hh : h u = 1 := min_eq_left (le_max_of_le_right (by linarith))
    rw [ulo w u (by simpa [p, hh, max_eq_right hδ₁] using hw)]
    simp [p, q, hh, max_eq_right hδ₁]

/-- The levels are carried to the slots, and the ends of the flattened square to `0` and `1`. -/
theorem exists_levelMap {n : ℕ} (hn : 0 < n) :
    ∃ U : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine U ∧ IsPiecewiseAffine U.symm ∧
      (∀ p, (U p).2 = p.2) ∧ (∀ e, StrictMono fun r => (U (r, e)).1) ∧
      (∀ e : ℝ, (U (-1, e)).1 = 0 ∧ (U (1 - 1 / (4 * n) * min 1 |2 * e - 1|, e)).1 = 1) ∧
      (∀ i < n, ∀ e : ℝ, (U (zorroLevel n i, e)).1 = spot n i) ∧
      ∀ r e : ℝ, r ≤ -1 → (U (r, e)).1 = r + 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set δ : ℝ := 1 / (4 * n) with hδ
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 4 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hρ : ∀ i < n, 2 * δ ≤ zorroLevel n i ∧ zorroLevel n i ≤ 1 - 2 * δ := fun i hi =>
    zorroLevel_bounds hi
  let top : ℝ → ℝ := fun e => 1 - δ * min 1 |2 * e - 1|
  have ptop : IsPiecewiseAffine top := (IsPiecewiseAffine.const 1).sub
    ((isPiecewiseAffine_min_one_abs.comp ((IsPiecewiseAffine.id.const_mul 2).sub
      (IsPiecewiseAffine.const 1))).const_mul δ)
  have htop : ∀ e, 1 - δ ≤ top e ∧ top e ≤ 1 := fun e => by
    have : (0 : ℝ) ≤ min 1 |2 * e - 1| := le_min zero_le_one (abs_nonneg _)
    have : min 1 |2 * e - 1| ≤ 1 := min_le_left _ _
    constructor <;> simp only [top] <;> nlinarith
  obtain ⟨U, hU, hU', u2, um, uk, ulo, -⟩ := exists_markerHomeomorph
    (markerPair_of_bounds (p := fun k e => levelMarker n (-1) (top e) k)
      (q := fun k (_ : ℝ) => slotMarker n k) (N := n + 1) (c := δ) (C := 2) hδ₀ two_pos
      (fun k hk e => by
        obtain ⟨hlo, hhi⟩ := htop e
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · obtain ⟨a, b⟩ := hρ (n - (0 + 1)) (by omega)
          simp only [levelMarker, Nat.add_one_ne_zero, if_false, if_true,
            if_pos (show 0 + 1 ≤ n by omega)]
          constructor <;> linarith
        · simp only [levelMarker, Nat.add_one_ne_zero, if_false, if_neg hk0.ne',
            if_pos (show k ≤ n by omega)]
          obtain ⟨a, b⟩ := hρ (n - k) (by omega)
          split_ifs with h
          · have e1 : zorroLevel n (n - (k + 1)) - zorroLevel n (n - k) = 4 * δ := by
              rw [zorroLevel, zorroLevel, show n - 1 - (n - (k + 1)) = k by omega,
                show n - 1 - (n - k) = k - 1 by omega, Nat.cast_sub (by omega), hδ]
              field_simp
              ring
            rw [e1]
            constructor <;> linarith
          · constructor <;> linarith)
      fun k hk _ => by
        have e1 : slotMarker n (k + 1) - slotMarker n k = 1 / (n + 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp only [slotMarker, spot, if_pos (show 0 + 1 ≤ n by omega), Nat.add_one_ne_zero,
              if_false, if_true, Nat.cast_sub (show 0 + 1 ≤ n by omega)]
            push_cast
            field_simp
            ring
          · simp only [slotMarker, spot, Nat.add_one_ne_zero, if_false, if_neg hk0.ne',
              if_pos (show k ≤ n by omega), Nat.cast_sub (show k ≤ n by omega)]
            split_ifs with h
            · rw [Nat.cast_sub h]
              push_cast
              field_simp
              ring
            · obtain rfl : k = n := by omega
              field_simp
              ring
        rw [e1]
        refine ⟨?_, ?_⟩
        · rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        · rw [div_le_iff₀ (by positivity)]
          linarith)
    (fun k _ => by
      simp only [levelMarker]
      split_ifs
      exacts [IsPiecewiseAffine.const _, IsPiecewiseAffine.const _, ptop])
    fun k _ => IsPiecewiseAffine.const _
  refine ⟨U, hU, hU', u2, um, fun e => ⟨?_, ?_⟩, fun i hi e => ?_, fun r e hr => ?_⟩
  · simpa [levelMarker, slotMarker] using congrArg Prod.fst (uk 0 (by omega) e)
  · simpa [levelMarker, slotMarker, top] using congrArg Prod.fst (uk (n + 1) le_rfl e)
  · simpa [levelMarker, slotMarker, show n - i ≠ 0 by omega, show n - (n - i) = i by omega]
      using congrArg Prod.fst (uk (n - i) (by omega) e)
  · rw [ulo r e (by simpa [levelMarker] using hr)]
    simp [levelMarker, slotMarker]

/-- The valleys are straightened. -/
theorem exists_valleyChart {n : ℕ} (hn : 0 < n) :
    ∃ V : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine V ∧ IsPiecewiseAffine V.symm ∧
      (∀ p : ℝ × ℝ, ((V p).1 ∈ Ioo 0 1 ∧ (V p).2 ∈ Ioo 0 1) ↔
        (p.1 ∈ Ioo (-1) 1 ∧ p.2 ∈ Ioo 0 1)) ∧
      (∀ p : ℝ × ℝ, ∀ i < n, ((V p).1 < spot n i ↔ p.2 - |p.1| < zorroLevel n i) ∧
        (spot n i < (V p).1 ↔ zorroLevel n i < p.2 - |p.1|)) ∧
      (∀ i < n, ∀ p p' : ℝ × ℝ, p.2 - |p.1| = zorroLevel n i → p'.2 - |p'.1| = zorroLevel n i →
        p.1 < p'.1 → (V p).2 < (V p').2) ∧
      ∀ p : ℝ × ℝ, p.1 < -3 → p.2 ∈ Ioo 0 1 → V p = (p.2 + p.1 + 1, p.1 + 1) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ₀ : (0 : ℝ) < 1 / (4 * n) := by positivity
  have hδ₁ : (1 : ℝ) / (4 * n) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨U₀, hU₀, hU₀', u₀2, u₀m, u₀e, u₀fix, u₀far⟩ := exists_edgeMap hδ₀ hδ₁
  obtain ⟨U₁, hU₁, hU₁', u₁2, u₁m, u₁iff, u₁far⟩ := exists_stretchMap hδ₀ hδ₁
  obtain ⟨U₂, hU₂, hU₂', u₂2, u₂m, u₂e, u₂lev, u₂far⟩ := exists_levelMap hn
  let sw : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.prodComm ℝ ℝ
  have psw : IsPiecewiseAffine sw ∧ IsPiecewiseAffine sw.symm :=
    ⟨isPiecewiseAffine_swap, isPiecewiseAffine_swap⟩
  -- the chart
  let V := valleyShear.trans (sw.trans (U₀.trans (sw.trans (U₁.trans (sw.trans U₂)))))
  have hV : ∀ w z : ℝ, V (w, z) = U₂ (sw (U₁ (w, (U₀ (z - |w|, w)).1))) := fun w z => by
    show U₂ (sw (U₁ (sw (U₀ (z - |w|, w))))) = _
    rw [show sw (U₀ (z - |w|, w)) = (w, (U₀ (z - |w|, w)).1) from Prod.ext (u₀2 _) rfl]
  have hrow : ∀ w u : ℝ, sw (U₁ (w, u)) = (u, (U₁ (w, u)).1) := fun w u =>
    Prod.ext (u₁2 _) rfl
  refine ⟨V, hU₂.comp (psw.1.comp (hU₁.comp (psw.1.comp (hU₀.comp (psw.1.comp
      isPiecewiseAffine_valleyShear.1))))),
    isPiecewiseAffine_valleyShear.2.comp (psw.2.comp (hU₀'.comp (psw.2.comp (hU₁'.comp
      (psw.2.comp hU₂'))))), ?_, ?_, ?_, ?_⟩
  · rintro ⟨w, z⟩
    rw [hV, hrow, show (U₂ _).2 = _ from u₂2 _]
    set u := (U₀ (z - |w|, w)).1 with hu
    set w₁ := (U₁ (w, u)).1 with hw₁
    obtain ⟨e0, e1⟩ := u₂e w₁
    have m0 := (u₂m w₁).lt_iff_lt (a := -1) (b := u)
    have m1 := (u₂m w₁).lt_iff_lt (a := u)
      (b := 1 - 1 / (4 * n) * min 1 |2 * w₁ - 1|)
    simp only [e0] at m0
    simp only [e1] at m1
    have key := u₁iff w u
    simp only [← hw₁] at key
    have hedge : |w| < 1 → (-1 < u ↔ -|w| < z - |w|) ∧ (u < 1 - |w| ↔ z - |w| < 1 - |w|) := by
      intro hw
      obtain ⟨a, b⟩ := u₀e w hw
      have a' := (u₀m w).lt_iff_lt (a := -|w|) (b := z - |w|)
      have b' := (u₀m w).lt_iff_lt (a := z - |w|) (b := 1 - |w|)
      simp only [a, ← hu] at a'
      simp only [b, ← hu] at b'
      exact ⟨a', b'⟩
    show ((U₂ (u, w₁)).1 ∈ Ioo (0 : ℝ) 1 ∧ w₁ ∈ Ioo (0 : ℝ) 1) ↔ w ∈ Ioo (-1) 1 ∧ z ∈ Ioo 0 1
    rw [mem_Ioo (b := (1 : ℝ)) (x := (U₂ (u, w₁)).1), m0, m1]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      obtain ⟨hw, hu'⟩ := key.1 ⟨hc, hb⟩
      have := (hedge hw).1.1 ha
      have := (hedge hw).2.1 hu'
      exact ⟨abs_lt.1 hw, by linarith, by linarith⟩
    · rintro ⟨hw, hz1, hz2⟩
      have hw' : |w| < 1 := abs_lt.2 hw
      obtain ⟨hc, hb⟩ := key.2 ⟨hw', (hedge hw').2.2 (by linarith)⟩
      exact ⟨⟨(hedge hw').1.2 (by linarith), hb⟩, hc⟩
  · rintro ⟨w, z⟩ i hi
    rw [hV, hrow]
    set u := (U₀ (z - |w|, w)).1 with hu
    set w₁ := (U₁ (w, u)).1
    have efix := u₀fix (zorroLevel n i) w (by linarith [(zorroLevel_bounds hi).1])
    have a1 := (u₂m w₁).lt_iff_lt (a := u) (b := zorroLevel n i)
    have a2 := (u₂m w₁).lt_iff_lt (a := zorroLevel n i) (b := u)
    have b1 := (u₀m w).lt_iff_lt (a := z - |w|) (b := zorroLevel n i)
    have b2 := (u₀m w).lt_iff_lt (a := zorroLevel n i) (b := z - |w|)
    simp only [u₂lev i hi] at a1 a2
    simp only [efix, ← hu] at b1 b2
    exact ⟨a1.trans b1, a2.trans b2⟩
  · rintro i hi ⟨w, z⟩ ⟨w', z'⟩ hz hz' hww
    have efix : ∀ e, (U₀ (zorroLevel n i, e)).1 = zorroLevel n i := fun e =>
      u₀fix _ e (by linarith [(zorroLevel_bounds hi).1])
    simp only at hz hz' hww
    rw [hV, hV, hrow, hrow, hz, hz', efix, efix, u₂2, u₂2]
    exact u₁m _ hww
  · rintro ⟨w, z⟩ (hw : w < -3) (hz : z ∈ Ioo (0 : ℝ) 1)
    have hwabs : |w| = -w := abs_of_neg (by linarith)
    rw [hV, hrow, u₀far _ _ (by rw [hwabs]; linarith) (by rw [hwabs]; linarith [hz.2]), hwabs,
      sub_neg_eq_add, u₁far w (z + w) (by linarith [hz.2]) (by linarith)]
    exact Prod.ext (u₂far _ _ (by linarith [hz.2])) (u₂2 _)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

namespace FoldedSequence

variable {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hfold : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldLabel src tgt),
    glyph (Sum.inr x) = .crease x.letter.1)

include hfold in
/-- A fold is straightened on the square by a homeomorphism of the plane which turns the boundary
of the square, reversing the surfaces on the upper leg, and is affine preserving the orientation
on an open set. -/
theorem exists_foldChart (f : SurfaceWord A.data a b) (h0 : 0 < f.letters.length) :
    ∃ (K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (leg : ℝ × ℝ → ℝ),
      IsPiecewiseAffine K ∧ IsPiecewiseAffine K.symm ∧ IsPiecewiseAffine leg ∧
      (∀ p : ℝ × ℝ, ((K p).1 ∈ Ioo 0 1 ∧ (K p).2 ∈ Ioo 0 1) ↔ (p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1)) ∧
      (∀ p ∈ unitSquare,
        IsBentMark ((coev f).drawing glyph p.1 p.2) (f.drawing (K p).1) (leg p)) ∧
      IsLegwiseIncreasing f.letters.length K leg ∧
      ∀ p : ℝ × ℝ, p.1 < -3 → p.2 ∈ Ioo 0 1 → K p = (p.1 - p.2 + 1, p.1) := by
  set n := f.letters.length with hn
  obtain ⟨Ψ, hΨ, hΨ', hΨ2, hmono, hmark, hle, hge⟩ := exists_fold_markerHomeomorph h0
  obtain ⟨V, hV, hV', hsq, hlev, hlegs, hfar⟩ := exists_valleyChart h0
  let M : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p => ((Ψ (p.1, 4 * n * (1 - p.2))).1, 1 - p.2)
      invFun := fun r => ((Ψ.symm (r.1, 4 * n * r.2)).1, 1 - r.2)
      left_inv := fun p => by
        simp only [sub_sub_cancel]
        rw [show ((Ψ (p.1, 4 * n * (1 - p.2))).1, 4 * n * (1 - p.2)) = Ψ (p.1, 4 * n * (1 - p.2))
          from Prod.ext rfl (hΨ2 (p.1, 4 * n * (1 - p.2))).symm, Ψ.symm_apply_apply]
      right_inv := fun r => by
        simp only [sub_sub_cancel]
        have e : (Ψ.symm (r.1, 4 * n * r.2)).2 = 4 * n * r.2 := by
          rw [← hΨ2, Ψ.apply_symm_apply]
        rw [show ((Ψ.symm (r.1, 4 * n * r.2)).1, 4 * n * r.2) = Ψ.symm (r.1, 4 * n * r.2)
          from Prod.ext rfl e.symm, Ψ.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hz : IsPiecewiseAffine fun p : ℝ × ℝ => 1 - p.2 :=
    (IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.snd
  have hMw : IsPiecewiseAffine fun p : ℝ × ℝ => (Ψ (p.1, 4 * n * (1 - p.2))).1 :=
    IsPiecewiseAffine.fst.comp (hΨ.comp (IsPiecewiseAffine.fst.prodMk (hz.const_mul _)))
  have hM' : IsPiecewiseAffine M.symm := (IsPiecewiseAffine.fst.comp (hΨ'.comp
    (IsPiecewiseAffine.fst.prodMk (IsPiecewiseAffine.snd.const_mul _)))).prodMk hz
  have hw : ∀ x v, ((Ψ (x, v)).1 ∈ Ioo (-1) 1 ↔ x ∈ Ioo (0 : ℝ) 1) ∧
      (x = 0 → (Ψ (x, v)).1 = -1) ∧ (x = 1 → (Ψ (x, v)).1 = 1) := fun x v => by
    have e0 : (Ψ (0, v)).1 = -1 := by rw [hle 0 le_rfl v]; norm_num
    have e1 : (Ψ (1, v)).1 = 1 := by rw [hge 1 le_rfl v]
    refine ⟨?_, fun h => h ▸ e0, fun h => h ▸ e1⟩
    have a0 := (hmono v).lt_iff_lt (a := 0) (b := x)
    have a1 := (hmono v).lt_iff_lt (a := x) (b := 1)
    simp only [e0] at a0
    simp only [e1] at a1
    rw [mem_Ioo, mem_Ioo, a0, a1]
  have hdraw : ∀ p : ℝ × ℝ, f.drawing (V p).1 =
      stackMark A.source A.target a (placed f.letters (zorroLevel n)) (p.2 - |p.1|) := fun p => by
    show stackMark A.source A.target a (evenlySpaced f.letters) _ = _
    erw [evenlySpaced_eq]
    refine stackMark_placed_congr a (fun i _ j _ hij => spot_lt_spot _ (Nat.cast_lt.2 hij))
      (strictAntiOn_zorroLevel _) fun i hi => ?_
    exact ⟨not_lt.symm.trans ((hlev p i hi).2.not.trans not_lt),
      not_lt.symm.trans ((hlev p i hi).1.not.trans not_lt)⟩
  refine ⟨M.trans V, fun p => (M p).1 + 1, hV.comp (hMw.prodMk hz), hM'.comp hV',
    hMw.add (IsPiecewiseAffine.const 1), fun p => ?_, fun p hp => ?_, ?_, fun p hp1 hp2 => ?_⟩
  · refine (hsq (M p)).trans ?_
    show (Ψ (p.1, _)).1 ∈ Ioo (-1) 1 ∧ (1 - p.2) ∈ Ioo (0 : ℝ) 1 ↔ _
    rw [(hw _ _).1]
    simp only [mem_Ioo, sub_pos, sub_lt_self_iff]
    tauto
  · have hlen : (coev f).gens.length = n := length_gens_coevList (A := A) f.letters f.isChain
    show IsBentMark (StepSequence.drawingAt glyph (coev f) _ p.1) (f.drawing (V (M p)).1) _
    rw [hdraw]
    show IsBentMark _ (stackMark A.source A.target a _
      (1 - p.2 - |(Ψ (p.1, 4 * n * (1 - p.2))).1|)) ((Ψ (p.1, 4 * n * (1 - p.2))).1 + 1)
    erw [hlen]
    by_cases hx : p.1 ∈ Ioo (0 : ℝ) 1
    · have hτ : (1 - p.2) * (n : ℝ) ∈ Icc (0 : ℝ) n :=
        ⟨mul_nonneg (by linarith [hp.2.2]) (Nat.cast_nonneg _),
          mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [hp.2.1])⟩
      have h := isBentMark_drawingAt_coev hfold hmono (fun k hk e => by rw [hmark k hk e]) f rfl h0
        hτ (x := p.1) ((hw _ _).1.2 hx)
      rwa [show 4 * ((1 - p.2) * (n : ℝ)) = 4 * n * (1 - p.2) by ring,
        mul_div_cancel_right₀ _ (by exact_mod_cast h0.ne')] at h
    · have hz1 : 1 - p.2 ≤ 1 := by linarith [hp.2.1]
      have hout := StepSequence.drawingAt_outside glyph (coev f) ((1 - p.2) * (n : ℝ)) p.1
      have hb := (stackMark_placed_outside (f := f) (h := zorroLevel n)
        (fun i hi => zorroLevel_mem hi) (1 - p.2 - |(Ψ (p.1, 4 * n * (1 - p.2))).1|)).2
      rcases not_and_or.1 hx with h | h
      · have h' : p.1 = 0 := le_antisymm (not_lt.1 h) hp.1.1
        rw [(hw _ _).2.1 h'] at hb ⊢
        refine Or.inl ?_
        rw [if_neg (by norm_num), hout.2 h'.le, hb (by norm_num; linarith)]
      · have h' : p.1 = 1 := le_antisymm hp.1.2 (not_lt.1 h)
        rw [(hw _ _).2.2 h'] at hb ⊢
        refine Or.inl ?_
        rw [if_neg (by norm_num), hout.1 h'.ge, hb (by norm_num; linarith)]
  · intro i hi p hp p' hp' he he' hlt
    have hu : ∀ r : ℝ × ℝ, (V (M r)).1 = spot n i →
        1 - r.2 - |(M r).1| = zorroLevel n i := fun r hr => by
      obtain ⟨a1, a2⟩ := hlev (M r) i hi
      refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
      · exact absurd hr (a2.2 h).ne'
      · exact absurd hr (a1.2 h).ne
    have h1 := hu p he
    have h2 := hu p' he'
    have key := hlegs i hi
    show ((M p).1 + 1 ≤ 1 ∧ (M p').1 + 1 ≤ 1 ∨ 2 ≤ (M p).1 + 1 ∧ 2 ≤ (M p').1 + 1 →
        (V (M p)).2 < (V (M p')).2) ∧
      ((M p).1 + 1 ∈ Icc (1 : ℝ) 2 → (M p').1 + 1 ∈ Icc (1 : ℝ) 2 → (V (M p')).2 < (V (M p)).2)
    refine ⟨fun h => ?_, fun ha hb => key (M p') (M p) h2 h1 ?_⟩
    · rcases h with ⟨ha, hb⟩ | ⟨ha, -⟩
      · refine key (M p) (M p') h1 h2 ?_
        rw [abs_of_nonpos (by linarith)] at h1 h2
        linarith
      · rw [abs_of_nonneg (by linarith)] at h1
        linarith [hp.2.1, (zorroLevel_mem hi).1]
    · rw [abs_of_nonneg (by linarith [ha.1])] at h1
      rw [abs_of_nonneg (by linarith [hb.1])] at h2
      linarith
  · show V ((Ψ (p.1, 4 * n * (1 - p.2))).1, 1 - p.2) = _
    rw [hle p.1 (by linarith) _, hfar (p.1 - 1, 1 - p.2) (by simp; linarith)
      ⟨by simp; linarith [hp2.2], by simp; linarith [hp2.1]⟩]
    exact Prod.ext (by ring_nf) (by simp)

end FoldedSequence

end DefectTQFT

end
