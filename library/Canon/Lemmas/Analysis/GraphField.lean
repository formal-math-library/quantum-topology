/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothDivision
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A vertical field which carries one system of graphs to another

Let `g i` and `h i` be two systems of smooth functions on an interval, such that at every point
of the interval the values `g i x` are in the same relative positions as the values `h i x`, two
graphs of one system cross transversally, and over one abscissa at most one pair of graphs
crosses.  The straight-line path `g i x + t * (h i x - g i x)` between the two systems is then
carried by a smooth vertical field `V (t, x, y)`: at the point of the `i`-th graph of the path
over `x` at the time `t` the field has the value `h i x - g i x`.  The field is supported in a
compact part of a window which contains the graphs.

## Main results

* `GraphField.exists_field`: the field.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace GraphField

/-! ### Cut-off functions -/

/-- A smooth function equal to `1` for `|s| ≤ a` and to `0` for `b ≤ |s|`, where `a < b`. -/
def cut (a b s : ℝ) : ℝ :=
  Real.smoothTransition ((b - s) / (b - a)) * Real.smoothTransition ((b + s) / (b - a))

/-- The cut-off function is smooth. -/
theorem contDiff_cut (a b : ℝ) : ContDiff ℝ ∞ (cut a b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

/-- The cut-off function is `1` on the inner interval. -/
theorem cut_eq_one {a b s : ℝ} (hab : a < b) (hs : |s| ≤ a) : cut a b s = 1 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  rw [abs_le] at hs
  have h1 : Real.smoothTransition ((b - s) / (b - a)) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h0]; linarith [hs.2])
  have h2 : Real.smoothTransition ((b + s) / (b - a)) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ h0]; linarith [hs.1])
  rw [cut, h1, h2, mul_one]

/-- The cut-off function vanishes outside the outer interval. -/
theorem cut_eq_zero {a b s : ℝ} (hab : a < b) (hs : b ≤ |s|) : cut a b s = 0 := by
  have h0 : 0 < b - a := sub_pos.2 hab
  rcases le_abs.1 hs with h | h
  · have h1 : Real.smoothTransition ((b - s) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
    rw [cut, h1, zero_mul]
  · have h2 : Real.smoothTransition ((b + s) / (b - a)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le)
    rw [cut, h2, mul_zero]

/-- A smooth function with values at least `c / 2`, equal to the identity on `[c, ∞)`. -/
def clampPos (c s : ℝ) : ℝ :=
  c / 2 + (s - c / 2) * Real.smoothTransition ((s - c / 2) / (c / 2))

/-- The clamp is smooth. -/
theorem contDiff_clampPos (c : ℝ) : ContDiff ℝ ∞ (clampPos c) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- The clamp is the identity from `c` on. -/
theorem clampPos_of_le {c s : ℝ} (hc : 0 < c) (hs : c ≤ s) : clampPos c s = s := by
  have h1 : Real.smoothTransition ((s - c / 2) / (c / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (half_pos hc)]; linarith)
  rw [clampPos, h1]
  ring

/-- The clamp is positive. -/
theorem clampPos_pos {c : ℝ} (hc : 0 < c) (s : ℝ) : 0 < clampPos c s := by
  have h1 := Real.smoothTransition.nonneg ((s - c / 2) / (c / 2))
  rcases le_or_gt s (c / 2) with h | h
  · have h2 : Real.smoothTransition ((s - c / 2) / (c / 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hc).le)
    rw [clampPos, h2, mul_zero, add_zero]
    exact half_pos hc
  · have h3 : 0 ≤ (s - c / 2) * Real.smoothTransition ((s - c / 2) / (c / 2)) :=
      mul_nonneg (by linarith) h1
    rw [clampPos]
    linarith [half_pos hc]

/-! ### Elementary facts -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ w > 0, ∀ i, w ≤ f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, h⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, h⟩

/-- A continuous function which is positive on a compact set has a positive lower bound
there. -/
theorem exists_pos_le_of_isCompact {J : Set ℝ} (hJ : IsCompact J) {a : ℝ → ℝ}
    (ha : ContinuousOn a J) (hpos : ∀ x ∈ J, 0 < a x) : ∃ ε > 0, ∀ x ∈ J, ε ≤ a x := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  · obtain ⟨x, hx, hmin⟩ := hJ.exists_isMinOn hne ha
    exact ⟨a x, hpos x hx, fun y hy => isMinOn_iff.1 hmin y hy⟩

/-- Two real numbers with the same sign have a nonnegative product. -/
theorem mul_nonneg_of_sign_eq {a b : ℝ} (h : SignType.sign a = SignType.sign b) : 0 ≤ a * b := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [sign_neg ha] at h
    exact mul_nonneg_of_nonpos_of_nonpos ha.le (sign_eq_neg_one_iff.1 h.symm).le
  · rw [ha, zero_mul]
  · rw [sign_pos ha] at h
    exact mul_nonneg ha.le (sign_eq_one_iff.1 h.symm).le

/-- A point of the segment between two numbers of the same sign is at least as far from zero as
the nearer of the two. -/
theorem le_abs_add_mul {a b w t : ℝ} (hs : SignType.sign a = SignType.sign b) (ha : w ≤ |a|)
    (hb : w ≤ |b|) (ht : t ∈ Icc (0 : ℝ) 1) : w ≤ |a + t * (b - a)| := by
  obtain ⟨ht0, ht1⟩ := ht
  rcases lt_trichotomy a 0 with h | h | h
  · rw [sign_neg h] at hs
    have hb' : b < 0 := sign_eq_neg_one_iff.1 hs.symm
    rw [abs_of_neg h] at ha
    rw [abs_of_neg hb'] at hb
    have h1 : a + t * (b - a) < 0 := by
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left (le_max_right a b) ht0, max_lt h hb']
    rw [abs_of_neg h1]
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left hb ht0]
  · rw [h, sign_zero] at hs
    have hb' : b = 0 := sign_eq_zero_iff.1 hs.symm
    rw [h, abs_zero] at ha
    rw [h, hb', sub_zero, mul_zero, add_zero, abs_zero]
    exact ha
  · rw [sign_pos h] at hs
    have hb' : 0 < b := sign_eq_one_iff.1 hs.symm
    rw [abs_of_pos h] at ha
    rw [abs_of_pos hb'] at hb
    have h1 : 0 < a + t * (b - a) := by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.2 ht1),
        mul_le_mul_of_nonneg_left (min_le_right a b) ht0, lt_min h hb']
    rw [abs_of_pos h1]
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1),
      mul_le_mul_of_nonneg_left hb ht0]

/-- A point of the segment between two numbers of absolute value at most `w` has absolute value
at most `w`. -/
theorem abs_add_mul_le {a b w t : ℝ} (ha : |a| ≤ w) (hb : |b| ≤ w) (ht : t ∈ Icc (0 : ℝ) 1) :
    |a + t * (b - a)| ≤ w := by
  obtain ⟨ht0, ht1⟩ := ht
  rw [abs_le] at ha hb ⊢
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-! ### The straight-line path and the sums of bumps -/

variable {ι : Type*}

/-- The straight-line path between two systems of functions. -/
def node (g h : ι → ℝ → ℝ) (i : ι) (t x : ℝ) : ℝ :=
  g i x + t * (h i x - g i x)

/-- The straight-line path is smooth in the time and the abscissa. -/
theorem contDiff_node {g h : ι → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i)) (i : ι) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => node g h i p.1 p.2.1 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  exact ((hgs i).comp h1).add (contDiff_fst.mul (((hhs i).comp h1).sub ((hgs i).comp h1)))

/-- The difference of two points of the straight-line path. -/
theorem node_sub_node (g h : ι → ℝ → ℝ) (i j : ι) (t x : ℝ) :
    node g h i t x - node g h j t x =
      (g i x - g j x) + t * ((h i x - h j x) - (g i x - g j x)) := by
  simp only [node]
  ring

/-- The sum, over a finite set of indices, of the increments `h k x - g k x` times bumps of
width `w` around the points of the straight-line path. -/
def bumpSum (g h : ι → ℝ → ℝ) (w : ℝ) (S : Finset ι) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, (h k p.2.1 - g k p.2.1) * cut (1 / 2) 1 ((p.2.2 - node g h k p.1 p.2.1) / w)

/-- The sum of bumps is smooth. -/
theorem contDiff_bumpSum {g h : ι → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i)) (w : ℝ) (S : Finset ι) :
    ContDiff ℝ ∞ (bumpSum g h w S) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  refine ContDiff.sum fun k _ => ?_
  exact (((hhs k).comp h1).sub ((hgs k).comp h1)).mul
    ((contDiff_cut _ _).comp ((h2.sub (contDiff_node hgs hhs k)).div_const _))

/-- A bump of width `w` vanishes at distance at least `w` from its centre. -/
theorem cut_div_eq_zero {w y c : ℝ} (hw : 0 < w) (h : w ≤ |y - c|) :
    cut (1 / 2) 1 ((y - c) / w) = 0 := by
  refine cut_eq_zero (by norm_num) ?_
  rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
  exact h

/-- A bump of width `w` is `1` at distance at most `w / 2` from its centre. -/
theorem cut_div_eq_one {w y c : ℝ} (hw : 0 < w) (h : |y - c| ≤ w / 2) :
    cut (1 / 2) 1 ((y - c) / w) = 1 := by
  refine cut_eq_one (by norm_num) ?_
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
  linarith

/-- The sum of bumps vanishes at distance at least `w` from the points of the path. -/
theorem bumpSum_eq_zero {g h : ι → ℝ → ℝ} {w : ℝ} (hw : 0 < w) {S : Finset ι} {t x y : ℝ}
    (hsep : ∀ k ∈ S, w ≤ |y - node g h k t x|) : bumpSum g h w S (t, x, y) = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  show (h k x - g k x) * cut (1 / 2) 1 ((y - node g h k t x) / w) = 0
  rw [cut_div_eq_zero hw (hsep k hk), mul_zero]

/-- At a point of the path with index in `S`, at distance at least `w` from the other points
with index in `S`, the sum of bumps is the increment. -/
theorem bumpSum_node {g h : ι → ℝ → ℝ} {w : ℝ} (hw : 0 < w) {S : Finset ι} {t x : ℝ} {l : ι}
    (hl : l ∈ S) (hsep : ∀ k ∈ S, k ≠ l → w ≤ |node g h l t x - node g h k t x|) :
    bumpSum g h w S (t, x, node g h l t x) = h l x - g l x := by
  rw [bumpSum, Finset.sum_eq_single l]
  · show (h l x - g l x) * cut (1 / 2) 1 ((node g h l t x - node g h l t x) / w) = _
    rw [cut_div_eq_one hw (by rw [sub_self, abs_zero]; exact (half_pos hw).le), mul_one]
  · intro k hk hkl
    show (h k x - g k x) * cut (1 / 2) 1 ((node g h l t x - node g h k t x) / w) = 0
    rw [cut_div_eq_zero hw (hsep k hk hkl), mul_zero]
  · intro hl'
    exact absurd hl hl'

/-! ### The local fields -/

section Local

variable {n : ℕ} {g h : Fin n → ℝ → ℝ} {x₀ r₁ : ℝ}

/-- Near a point of the interval the points of the straight-line path with indices of different
values at the point stay apart, at all times of `[0, 1]`. -/
theorem exists_pos_eventually_sep (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i))
    (hsign : ∀ i j x, |x - x₀| ≤ r₁ →
      SignType.sign (g i x - g j x) = SignType.sign (h i x - h j x))
    {xs : ℝ} (hxs : |xs - x₀| ≤ r₁) :
    ∃ w > 0, ∀ᶠ x in 𝓝 xs, |x - x₀| ≤ r₁ → ∀ t ∈ Icc (0 : ℝ) 1, ∀ k l, g k xs ≠ g l xs →
      3 * w ≤ |node g h k t x - node g h l t x| := by
  obtain ⟨w, hw, hgap⟩ : ∃ w > 0, ∀ k l, g k xs ≠ g l xs →
      4 * w ≤ |g k xs - g l xs| ∧ 4 * w ≤ |h k xs - h l xs| := by
    have hpos : ∀ q : {q : Fin n × Fin n // g q.1 xs ≠ g q.2 xs},
        0 < min |g q.1.1 xs - g q.1.2 xs| |h q.1.1 xs - h q.1.2 xs| / 4 := by
      intro q
      have h1 : g q.1.1 xs - g q.1.2 xs ≠ 0 := sub_ne_zero.2 q.2
      have h2 : h q.1.1 xs - h q.1.2 xs ≠ 0 := by
        intro h0
        have h3 := hsign q.1.1 q.1.2 xs hxs
        rw [h0, sign_zero, sign_eq_zero_iff] at h3
        exact h1 h3
      exact div_pos (lt_min (abs_pos.2 h1) (abs_pos.2 h2)) (by norm_num)
    obtain ⟨w, hw, hle⟩ := exists_pos_le_of_finite hpos
    refine ⟨w, hw, fun k l hkl => ?_⟩
    have h1 := hle ⟨(k, l), hkl⟩
    have h2 := min_le_left |g k xs - g l xs| |h k xs - h l xs|
    have h3 := min_le_right |g k xs - g l xs| |h k xs - h l xs|
    simp only at h1
    constructor <;> linarith
  have hE1 : ∀ᶠ x in 𝓝 xs, ∀ k l, g k xs ≠ g l xs →
      3 * w ≤ |g k x - g l x| ∧ 3 * w ≤ |h k x - h l x| := by
    rw [Filter.eventually_all]
    intro k
    rw [Filter.eventually_all]
    intro l
    by_cases hkl : g k xs = g l xs
    · exact Filter.Eventually.of_forall fun x hne => absurd hkl hne
    · have c1 : ContinuousAt (fun x => |g k x - g l x|) xs :=
        ((hgs k).continuous.sub (hgs l).continuous).abs.continuousAt
      have c2 : ContinuousAt (fun x => |h k x - h l x|) xs :=
        ((hhs k).continuous.sub (hhs l).continuous).abs.continuousAt
      filter_upwards [c1.eventually (lt_mem_nhds (show 3 * w < |g k xs - g l xs| by
          linarith [(hgap k l hkl).1])),
        c2.eventually (lt_mem_nhds (show 3 * w < |h k xs - h l xs| by
          linarith [(hgap k l hkl).2]))] with x h1 h2 _
      exact ⟨h1.le, h2.le⟩
  refine ⟨w, hw, ?_⟩
  filter_upwards [hE1] with x hx hxJ t ht k l hkl
  rw [node_sub_node]
  exact le_abs_add_mul (hsign k l x hxJ) (hx k l hkl).1 (hx k l hkl).2 ht

/-- **The local field.**  Near every point of the interval there is a smooth vertical field
which carries the straight-line path. -/
theorem exists_local_field (hgs : ∀ i, ContDiff ℝ ∞ (g i)) (hhs : ∀ i, ContDiff ℝ ∞ (h i))
    (hr₁ : 0 < r₁)
    (hsign : ∀ i j x, |x - x₀| ≤ r₁ →
      SignType.sign (g i x - g j x) = SignType.sign (h i x - h j x))
    (htr : ∀ i j x, |x - x₀| ≤ r₁ → i ≠ j → g i x = g j x →
      deriv (g i) x ≠ deriv (g j) x ∧ deriv (h i) x ≠ deriv (h j) x)
    (hone : ∀ i j i' j' x, |x - x₀| ≤ r₁ → i ≠ j → i' ≠ j' → g i x = g j x →
      g i' x = g j' x → (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i))
    {xs : ℝ} (hxs : |xs - x₀| ≤ r₁) :
    ∃ (U : Set ℝ) (W : ℝ × ℝ × ℝ → ℝ), IsOpen U ∧ xs ∈ U ∧ ContDiff ℝ ∞ W ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, |x - x₀| ≤ r₁ → ∀ i,
        W (t, x, node g h i t x) = h i x - g i x := by
  classical
  obtain ⟨w, hw, hsep⟩ := exists_pos_eventually_sep hgs hhs hsign hxs
  by_cases hpair : ∃ i₀ j₀, i₀ ≠ j₀ ∧ g i₀ xs = g j₀ xs
  · -- one pair of graphs crosses over the point
    obtain ⟨i₀, j₀, hij, heq⟩ := hpair
    have huniq : ∀ k l, k ≠ l → g k xs = g l xs → (k = i₀ ∧ l = j₀) ∨ (k = j₀ ∧ l = i₀) :=
      fun k l hkl hkl' => hone i₀ j₀ k l xs hxs hij hkl heq hkl'
    have heq' : h i₀ xs = h j₀ xs := by
      have h1 := hsign i₀ j₀ xs hxs
      rw [heq, sub_self, sign_zero] at h1
      exact sub_eq_zero.1 (sign_eq_zero_iff.1 h1.symm)
    -- the Hadamard quotients of the two differences
    have hfg : ContDiff ℝ ∞ fun x => g i₀ x - g j₀ x := (hgs i₀).sub (hgs j₀)
    have hfh : ContDiff ℝ ∞ fun x => h i₀ x - h j₀ x := (hhs i₀).sub (hhs j₀)
    set G : ℝ → ℝ := SmoothDivision.hadamard (fun x => g i₀ x - g j₀ x) xs with hG
    set H : ℝ → ℝ := SmoothDivision.hadamard (fun x => h i₀ x - h j₀ x) xs with hH
    have hGs : ContDiff ℝ ∞ G := SmoothDivision.contDiff_hadamard hfg xs
    have hHs : ContDiff ℝ ∞ H := SmoothDivision.contDiff_hadamard hfh xs
    have hGm : ∀ x, (x - xs) * G x = g i₀ x - g j₀ x := by
      intro x
      have h1 := SmoothDivision.sub_mul_hadamard hfg xs x
      simp only [heq, sub_self, sub_zero] at h1
      exact h1
    have hHm : ∀ x, (x - xs) * H x = h i₀ x - h j₀ x := by
      intro x
      have h1 := SmoothDivision.sub_mul_hadamard hfh xs x
      simp only [heq', sub_self, sub_zero] at h1
      exact h1
    have hG0 : G xs ≠ 0 := by
      rw [hG, SmoothDivision.hadamard_self,
        deriv_fun_sub ((hgs i₀).differentiable (by simp) xs) ((hgs j₀).differentiable (by simp) xs)]
      exact sub_ne_zero.2 (htr i₀ j₀ xs hxs hij heq).1
    have hH0 : H xs ≠ 0 := by
      rw [hH, SmoothDivision.hadamard_self,
        deriv_fun_sub ((hhs i₀).differentiable (by simp) xs) ((hhs j₀).differentiable (by simp) xs)]
      exact sub_ne_zero.2 (htr i₀ j₀ xs hxs hij heq).2
    -- the two quotients have the same sign at the point
    have hGH : 0 < G xs * H xs := by
      by_contra hcon
      have hneg : G xs * H xs < 0 := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hG0 hH0)
      have hev : ∀ᶠ x in 𝓝 xs, G x * H x < 0 :=
        (hGs.continuous.mul hHs.continuous).continuousAt.eventually (gt_mem_nhds hneg)
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
      set η : ℝ := min (ε / 2) r₁ with hη
      have hη0 : 0 < η := lt_min (half_pos hε) hr₁
      have hη1 : η ≤ ε / 2 := min_le_left _ _
      have hη2 : η ≤ r₁ := min_le_right _ _
      obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x, x ≠ xs ∧ |x - x₀| ≤ r₁ ∧ dist x xs < ε := by
        rw [abs_le] at hxs
        rcases le_total xs x₀ with hle | hle
        · refine ⟨xs + η, by linarith, ?_, ?_⟩
          · rw [abs_le]
            constructor <;> linarith [hxs.1, hxs.2]
          · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη0]
            linarith
        · refine ⟨xs - η, by linarith, ?_, ?_⟩
          · rw [abs_le]
            constructor <;> linarith [hxs.1, hxs.2]
          · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη0]
            linarith
      have hp := hball hx3
      have hs := hsign i₀ j₀ x hx2
      rw [← hGm x, ← hHm x] at hs
      have h1 := mul_nonneg_of_sign_eq hs
      have h2 : 0 < (x - xs) ^ 2 := by positivity
      nlinarith [sub_ne_zero.2 hx1]
    -- the sign of the quotients and a positive lower bound
    set σ : ℝ := if 0 < G xs then 1 else -1 with hσ
    have hσσ : σ * σ = 1 := by
      by_cases h0 : 0 < G xs <;> simp [hσ, h0]
    have hσG : 0 < σ * G xs := by
      by_cases h0 : 0 < G xs
      · simp only [hσ, h0, if_true, one_mul]
      · simp only [hσ, h0, if_false]
        have := lt_of_le_of_ne (not_lt.1 h0) hG0
        linarith
    have hσH : 0 < σ * H xs := by
      have h1 : 0 < (σ * G xs) * (σ * H xs) := by
        have h2 : (σ * G xs) * (σ * H xs) = (σ * σ) * (G xs * H xs) := by ring
        rw [h2, hσσ, one_mul]
        exact hGH
      exact (pos_iff_pos_of_mul_pos h1).1 hσG
    set c : ℝ := min (σ * G xs) (σ * H xs) / 2 with hc
    have hc0 : 0 < c := div_pos (lt_min hσG hσH) (by norm_num)
    have hcG : c < σ * G xs := by
      have := min_le_left (σ * G xs) (σ * H xs)
      rw [hc]
      linarith [lt_min hσG hσH]
    have hcH : c < σ * H xs := by
      have := min_le_right (σ * G xs) (σ * H xs)
      rw [hc]
      linarith [lt_min hσG hσH]
    have hE3 : ∀ᶠ x in 𝓝 xs, c ≤ σ * G x ∧ c ≤ σ * H x := by
      have c1 : ContinuousAt (fun x => σ * G x) xs :=
        (continuous_const.mul hGs.continuous).continuousAt
      have c2 : ContinuousAt (fun x => σ * H x) xs :=
        (continuous_const.mul hHs.continuous).continuousAt
      filter_upwards [c1.eventually (lt_mem_nhds hcG), c2.eventually (lt_mem_nhds hcH)]
        with x h1 h2
      exact ⟨h1.le, h2.le⟩
    have hE2 : ∀ᶠ x in 𝓝 xs, |g i₀ x - g j₀ x| ≤ w ∧ |h i₀ x - h j₀ x| ≤ w := by
      have c1 : ContinuousAt (fun x => |g i₀ x - g j₀ x|) xs := hfg.continuous.abs.continuousAt
      have c2 : ContinuousAt (fun x => |h i₀ x - h j₀ x|) xs := hfh.continuous.abs.continuousAt
      have v1 : |g i₀ xs - g j₀ xs| < w := by rw [heq, sub_self, abs_zero]; exact hw
      have v2 : |h i₀ xs - h j₀ xs| < w := by rw [heq', sub_self, abs_zero]; exact hw
      filter_upwards [c1.eventually (gt_mem_nhds v1), c2.eventually (gt_mem_nhds v2)]
        with x h1 h2
      exact ⟨h1.le, h2.le⟩
    -- the field
    set S : Finset (Fin n) := Finset.univ.filter fun k => k ≠ i₀ ∧ k ≠ j₀ with hS
    set q : ℝ × ℝ × ℝ → ℝ := fun p => σ * (H p.2.1 - G p.2.1) /
      clampPos c (σ * (G p.2.1 + p.1 * (H p.2.1 - G p.2.1))) with hq
    set W : ℝ × ℝ × ℝ → ℝ := fun p => bumpSum g h w S p +
      cut (1 / 2) 1 ((p.2.2 - (node g h i₀ p.1 p.2.1 + node g h j₀ p.1 p.2.1) / 2) / w) *
        ((h i₀ p.2.1 - g i₀ p.2.1) + q p * (p.2.2 - node g h i₀ p.1 p.2.1)) with hW
    have hp1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
    have hp2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    have hqs : ContDiff ℝ ∞ q := by
      have hG1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.2.1 := hGs.comp hp1
      have hH1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => H p.2.1 := hHs.comp hp1
      refine (contDiff_const.mul (hH1.sub hG1)).div ((contDiff_clampPos c).comp
        (contDiff_const.mul (hG1.add (contDiff_fst.mul (hH1.sub hG1))))) fun p => ?_
      exact (clampPos_pos hc0 _).ne'
    have hWs : ContDiff ℝ ∞ W := by
      refine (contDiff_bumpSum hgs hhs w S).add (((contDiff_cut _ _).comp
        ((hp2.sub (((contDiff_node hgs hhs i₀).add (contDiff_node hgs hhs j₀)).div_const
          _)).div_const _)).mul ?_)
      exact (((hhs i₀).comp hp1).sub ((hgs i₀).comp hp1)).add
        (hqs.mul (hp2.sub (contDiff_node hgs hhs i₀)))
    obtain ⟨U, hU, hUo, hxsU⟩ := mem_nhds_iff.1 (hsep.and (hE2.and hE3))
    refine ⟨U, W, hUo, hxsU, hWs, fun t ht x hxU hxJ l => ?_⟩
    obtain ⟨hx1, ⟨hx2g, hx2h⟩, hx3G, hx3H⟩ := hU hxU
    have hx1' := hx1 hxJ t ht
    -- the two crossing graphs are close, the others are far
    have hclose : |node g h i₀ t x - node g h j₀ t x| ≤ w := by
      rw [node_sub_node]
      exact abs_add_mul_le hx2g hx2h ht
    have hmid_i : |node g h i₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2| ≤ w / 2 := by
      have e1 : node g h i₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2 =
          (node g h i₀ t x - node g h j₀ t x) / 2 := by ring
      rw [e1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hmid_j : |node g h j₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2| ≤ w / 2 := by
      have e1 : node g h j₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2 =
          -((node g h i₀ t x - node g h j₀ t x) / 2) := by ring
      rw [e1, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hne : ∀ k ∈ S, ∀ l', l' ≠ k → g l' xs ≠ g k xs := by
      intro k hk l' hl' heq2
      have hk' : k ≠ i₀ ∧ k ≠ j₀ := (Finset.mem_filter.1 hk).2
      rcases huniq l' k hl' heq2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hk'.2 h2
      · exact hk'.1 h2
    -- the denominator of the slope
    have hden : clampPos c (σ * (G x + t * (H x - G x))) = σ * (G x + t * (H x - G x)) := by
      refine clampPos_of_le hc0 ?_
      have e1 : σ * (G x + t * (H x - G x)) = (1 - t) * (σ * G x) + t * (σ * H x) := by ring
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_left hx3G (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left hx3H ht.1]
    have hdpos : 0 < σ * (G x + t * (H x - G x)) := by
      rw [← hden]
      exact clampPos_pos hc0 _
    have hnodes : node g h i₀ t x - node g h j₀ t x = (x - xs) * (G x + t * (H x - G x)) := by
      rw [node_sub_node, ← hGm x, ← hHm x]
      ring
    by_cases hl : l ∈ S
    · -- a graph which does not cross
      have h1 : bumpSum g h w S (t, x, node g h l t x) = h l x - g l x :=
        bumpSum_node hw hl fun k hk hkl => by
          have := hx1' l k (hne k hk l (Ne.symm hkl))
          linarith
      have h2 : w ≤ |node g h l t x - (node g h i₀ t x + node g h j₀ t x) / 2| := by
        have hl' : l ≠ i₀ ∧ l ≠ j₀ := (Finset.mem_filter.1 hl).2
        have h3 := hx1' l i₀ (Ne.symm (hne l hl i₀ (Ne.symm hl'.1)))
        have e1 : node g h l t x - (node g h i₀ t x + node g h j₀ t x) / 2 =
            (node g h l t x - node g h i₀ t x) +
              (node g h i₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2) := by ring
        have h4 := abs_sub_abs_le_abs_sub (node g h l t x - node g h i₀ t x)
          (-(node g h i₀ t x - (node g h i₀ t x + node g h j₀ t x) / 2))
        rw [abs_neg, sub_neg_eq_add, ← e1] at h4
        linarith
      show bumpSum g h w S (t, x, node g h l t x) +
        cut (1 / 2) 1 ((node g h l t x - (node g h i₀ t x + node g h j₀ t x) / 2) / w) *
          ((h i₀ x - g i₀ x) + q (t, x, node g h l t x) *
            (node g h l t x - node g h i₀ t x)) = h l x - g l x
      rw [h1, cut_div_eq_zero hw h2, zero_mul, add_zero]
    · -- one of the two crossing graphs
      have hl' : l = i₀ ∨ l = j₀ := by
        by_contra hcon
        rw [not_or] at hcon
        exact hl (Finset.mem_filter.2 ⟨Finset.mem_univ l, hcon⟩)
      have hfar : ∀ k ∈ S, w ≤ |node g h l t x - node g h k t x| := by
        intro k hk
        have hkl : l ≠ k := by
          rintro rfl
          exact hl hk
        have := hx1' l k (hne k hk l hkl)
        linarith
      have h1 : bumpSum g h w S (t, x, node g h l t x) = 0 := bumpSum_eq_zero hw hfar
      rcases hl' with rfl | rfl
      · show bumpSum g h w S (t, x, node g h l t x) +
          cut (1 / 2) 1 ((node g h l t x - (node g h l t x + node g h j₀ t x) / 2) / w) *
            ((h l x - g l x) + q (t, x, node g h l t x) *
              (node g h l t x - node g h l t x)) = h l x - g l x
        rw [h1, cut_div_eq_one hw hmid_i, sub_self, mul_zero, add_zero, one_mul, zero_add]
      · show bumpSum g h w S (t, x, node g h l t x) +
          cut (1 / 2) 1 ((node g h l t x - (node g h i₀ t x + node g h l t x) / 2) / w) *
            ((h i₀ x - g i₀ x) + q (t, x, node g h l t x) *
              (node g h l t x - node g h i₀ t x)) = h l x - g l x
        have hq' : q (t, x, node g h l t x) =
            σ * (H x - G x) / (σ * (G x + t * (H x - G x))) := by
          show σ * (H x - G x) / clampPos c (σ * (G x + t * (H x - G x))) = _
          rw [hden]
        have e1 : node g h l t x - node g h i₀ t x = -((x - xs) * (G x + t * (H x - G x))) := by
          rw [← hnodes]
          ring
        have hσ0 : σ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hσσ; exact zero_ne_one hσσ
        have hD0 : G x + t * (H x - G x) ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hdpos
          exact lt_irrefl _ hdpos
        rw [h1, cut_div_eq_one hw hmid_j, hq', e1, zero_add, one_mul]
        have e2 : σ * (H x - G x) / (σ * (G x + t * (H x - G x))) *
            -((x - xs) * (G x + t * (H x - G x))) = -((x - xs) * H x - (x - xs) * G x) := by
          rw [mul_div_mul_left _ _ hσ0, div_mul_eq_mul_div, div_eq_iff hD0]
          ring
        rw [e2, hGm x, hHm x]
        ring
  · -- no crossing over the point
    have hne : ∀ k l, k ≠ l → g k xs ≠ g l xs := fun k l hkl heq => hpair ⟨k, l, hkl, heq⟩
    obtain ⟨U, hU, hUo, hxsU⟩ := mem_nhds_iff.1 hsep
    refine ⟨U, bumpSum g h w Finset.univ, hUo, hxsU, contDiff_bumpSum hgs hhs w _,
      fun t ht x hxU hxJ l => ?_⟩
    refine bumpSum_node hw (Finset.mem_univ l) fun k _ hkl => ?_
    have := hU hxU hxJ t ht l k (hne l k (Ne.symm hkl))
    linarith

end Local

/-! ### The field -/

/-- **A vertical field which carries one system of graphs to another.**  Let `g i` and `h i` be
smooth functions whose values over the interval `|x - x₀| ≤ r₁` lie in the open interval
`|y - y₀| < r₂`, with `g i x = h i x` for `r ≤ |x - x₀|`, where `r < r₁`.  Suppose that over
every point of the interval the differences `g i x - g j x` and `h i x - h j x` have the same
sign, that two graphs of either system which meet over a point of the interval have different
slopes there, and that over one point at most one pair of graphs meets.  Then there are a
compact subset `K` of the open window `|x - x₀| < r₁`, `|y - y₀| < r₂` and a smooth function
`V (t, x, y)` which vanishes unless `(x, y)` lies in `K`, such that
`V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x` for all `t` of `[0, 1]`, all `x` of the
interval and all `i`. -/
theorem exists_field {n : ℕ} {g h : Fin n → ℝ → ℝ} (hgs : ∀ i, ContDiff ℝ ∞ (g i))
    (hhs : ∀ i, ContDiff ℝ ∞ (h i)) {x₀ y₀ r₁ r₂ r : ℝ} (hr : r < r₁)
    (hgW : ∀ i x, |x - x₀| ≤ r₁ → |g i x - y₀| < r₂)
    (hhW : ∀ i x, |x - x₀| ≤ r₁ → |h i x - y₀| < r₂)
    (hside : ∀ i x, r ≤ |x - x₀| → |x - x₀| ≤ r₁ → g i x = h i x)
    (hsign : ∀ i j x, |x - x₀| ≤ r₁ →
      SignType.sign (g i x - g j x) = SignType.sign (h i x - h j x))
    (htr : ∀ i j x, |x - x₀| ≤ r₁ → i ≠ j → g i x = g j x →
      deriv (g i) x ≠ deriv (g j) x ∧ deriv (h i) x ≠ deriv (h j) x)
    (hone : ∀ i j i' j' x, |x - x₀| ≤ r₁ → i ≠ j → i' ≠ j' → g i x = g j x →
      g i' x = g j' x → (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i)) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2))) (V : ℝ × ℝ × ℝ → ℝ), IsCompact K ∧
      K ⊆ {z | |z 0 - x₀| < r₁ ∧ |z 1 - y₀| < r₂} ∧ ContDiff ℝ ∞ V ∧
      (∀ t x y, !₂[x, y] ∉ K → V (t, x, y) = 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, |x - x₀| ≤ r₁ →
        V (t, x, g i x + t * (h i x - g i x)) = h i x - g i x := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · -- nothing moves
    refine ⟨∅, fun _ => 0, isCompact_empty, empty_subset _, contDiff_const,
      fun _ _ _ _ => rfl, fun t _ i x hx => ?_⟩
    rw [hside i x (hr0.le.trans (abs_nonneg _)) hx, sub_self]
  have hr₁ : 0 < r₁ := lt_of_le_of_lt hr0 hr
  -- a bound for the graphs over the interval
  set J : Set ℝ := {x | |x - x₀| ≤ r₁} with hJ
  have hJc : IsCompact J := by
    have h1 : J = Icc (x₀ - r₁) (x₀ + r₁) := by
      ext x
      show |x - x₀| ≤ r₁ ↔ x ∈ Icc (x₀ - r₁) (x₀ + r₁)
      rw [mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [h1]
    exact isCompact_Icc
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ∀ x ∈ J,
      ε ≤ r₂ - |g i x - y₀| ∧ ε ≤ r₂ - |h i x - y₀| := by
    have h1 : ∀ i, ∃ ε > 0, ∀ x ∈ J, ε ≤ min (r₂ - |g i x - y₀|) (r₂ - |h i x - y₀|) := by
      intro i
      have hc : Continuous fun x => min (r₂ - |g i x - y₀|) (r₂ - |h i x - y₀|) :=
        (continuous_const.sub ((hgs i).continuous.sub continuous_const).abs).min
          (continuous_const.sub ((hhs i).continuous.sub continuous_const).abs)
      exact exists_pos_le_of_isCompact hJc hc.continuousOn fun x hx =>
        lt_min (sub_pos.2 (hgW i x hx)) (sub_pos.2 (hhW i x hx))
    choose ε hε hεle using h1
    obtain ⟨ε', hε', hle⟩ := exists_pos_le_of_finite hε
    refine ⟨ε', hε', fun i x hx => ?_⟩
    have h2 := hεle i x hx
    have h3 := hle i
    have h4 := min_le_left (r₂ - |g i x - y₀|) (r₂ - |h i x - y₀|)
    have h5 := min_le_right (r₂ - |g i x - y₀|) (r₂ - |h i x - y₀|)
    constructor <;> linarith
  set ρ₂ : ℝ := r₂ - ε with hρ₂
  set ρ₂' : ℝ := r₂ - ε / 2 with hρ₂'
  set r' : ℝ := (r + r₁) / 2 with hr'
  have hρρ : ρ₂ < ρ₂' := by rw [hρ₂, hρ₂']; linarith
  have hrr : r < r' := by rw [hr']; linarith
  -- the local fields and a partition of unity
  have hloc := fun xs : J => exists_local_field hgs hhs hr₁ hsign htr hone xs.2
  choose U W hUo hxU hWs hWnode using hloc
  set s : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ∈ J} with hs
  have hp1 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have hscl : IsClosed s :=
    isClosed_le ((hp1.sub continuous_const).abs) continuous_const
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ × ℝ) hscl
    (fun xs : J => {p : ℝ × ℝ × ℝ | p.2.1 ∈ U xs}) (fun xs => (hUo xs).preimage hp1)
    (fun p hp => mem_iUnion.2 ⟨⟨p.2.1, hp⟩, hxU ⟨p.2.1, hp⟩⟩)
  set Sf : ℝ × ℝ × ℝ → ℝ := fun p => ∑ᶠ xs, f xs p • W xs p with hSf
  have hSs : ContDiff ℝ ∞ Sf :=
    contMDiff_iff_contDiff.1
      (f.contMDiff_finsum_smul fun xs p _ => (hWs xs).contMDiff.contMDiffAt)
  have hSnode : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, x ∈ J →
      Sf (t, x, node g h i t x) = h i x - g i x := by
    intro t ht i x hx
    have hp : (t, x, node g h i t x) ∈ s := hx
    have h1 : ∀ xs, f xs (t, x, node g h i t x) • W xs (t, x, node g h i t x) =
        f xs (t, x, node g h i t x) * (h i x - g i x) := by
      intro xs
      by_cases hmem : (t, x, node g h i t x) ∈ tsupport (f xs)
      · rw [hWnode xs t ht x (hf xs hmem) hx i, smul_eq_mul]
      · rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, zero_mul]
    show ∑ᶠ xs, f xs (t, x, node g h i t x) • W xs (t, x, node g h i t x) = _
    rw [finsum_congr h1, ← finsum_mul, f.sum_eq_one hp, one_mul]
  -- the field and its support
  have hx1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have hx2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hK : Continuous fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · simpa using contDiff_fst
      · simpa using contDiff_snd
    exact h2.continuous
  refine ⟨(fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))) ''
      (Icc (x₀ - r') (x₀ + r') ×ˢ Icc (y₀ - ρ₂') (y₀ + ρ₂')),
    fun p => cut r r' (p.2.1 - x₀) * cut ρ₂ ρ₂' (p.2.2 - y₀) * Sf p,
    (isCompact_Icc.prod isCompact_Icc).image hK, ?_, ?_, fun t x y hxy => ?_,
    fun t ht i x hx => ?_⟩
  · rintro z ⟨q, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
    show |(!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 0 - x₀| < r₁ ∧
      |(!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 1 - y₀| < r₂
    have e0 : (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 0 = q.1 := rfl
    have e1 : (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) 1 = q.2 := rfl
    rw [e0, e1, abs_lt, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · exact (((contDiff_cut _ _).comp (hx1.sub contDiff_const)).mul
      ((contDiff_cut _ _).comp (hx2.sub contDiff_const))).mul hSs
  · show cut r r' (x - x₀) * cut ρ₂ ρ₂' (y - y₀) * Sf (t, x, y) = 0
    by_cases hxr : r' ≤ |x - x₀|
    · rw [cut_eq_zero hrr hxr, zero_mul, zero_mul]
    · by_cases hyr : ρ₂' ≤ |y - y₀|
      · rw [cut_eq_zero hρρ hyr, mul_zero, zero_mul]
      · exfalso
        refine hxy ⟨(x, y), ⟨?_, ?_⟩, rfl⟩
        · have := abs_lt.1 (not_le.1 hxr)
          constructor <;> linarith [this.1, this.2]
        · have := abs_lt.1 (not_le.1 hyr)
          constructor <;> linarith [this.1, this.2]
  · show cut r r' (x - x₀) * cut ρ₂ ρ₂' (g i x + t * (h i x - g i x) - y₀) *
      Sf (t, x, g i x + t * (h i x - g i x)) = h i x - g i x
    have hS0 : Sf (t, x, g i x + t * (h i x - g i x)) = h i x - g i x := hSnode t ht i x hx
    rw [hS0]
    rcases le_or_gt (|x - x₀|) r with hxr | hxr
    · have hy : |g i x + t * (h i x - g i x) - y₀| ≤ ρ₂ := by
        have e1 : g i x + t * (h i x - g i x) - y₀ =
            (g i x - y₀) + t * ((h i x - y₀) - (g i x - y₀)) := by ring
        rw [e1]
        refine abs_add_mul_le ?_ ?_ ht
        · have := (hεle i x hx).1
          rw [hρ₂]
          linarith
        · have := (hεle i x hx).2
          rw [hρ₂]
          linarith
      rw [cut_eq_one hrr hxr, cut_eq_one hρρ hy, one_mul, one_mul]
    · rw [hside i x hxr.le hx, sub_self, mul_zero]

end GraphField
