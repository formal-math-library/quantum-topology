/-
The mutual position of the six cores of the flat Y-clasper in the model space.
-/
import Canon.Lemmas.Clasper.CoreWinding
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.NodeWinding
import Canon.Lemmas.Clasper.TurnOver

/-!
# The six cores of the flat Y-clasper

The cores of the flat Y-clasper are indexed by a slot `k` and a Boolean: `false` for the core at
the node, `true` for the core at the leaf.  Each is the zero set of a level `Clasper.wallLevel`,
whose real part is the signed distance, in the plane, to the circle under the core and whose
imaginary part is the height over the core.

## Main results

* `Clasper.wallLevel_false_eq_zero_iff`, `Clasper.wallLevel_true_eq_zero_iff`: the zero sets are
  the cores.
* `Clasper.im_wallLevel_lt_of_re_eq_zero`: where the circles of two consecutive slots at the node
  cross, the core of the second is below that of the first.
* `Clasper.re_wallLevel_node_pos`, `Clasper.re_wallLevel_leaf_pos`: a leaf meets only the node
  circle of its own slot, and no other leaf.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-- The level of the core with index `(k, b)`: that of the standard core in the coordinates of
the slot `k` at the node (`b = false`) or at the leaf (`b = true`). -/
def wallLevel (x : Fin 3 × Bool) (p : ℝ × ℂ) : ℂ :=
  coreLevel (if x.2 then stdFlip false (slotRot (-x.1) p) else slotRot (-x.1) p)

/-- The level at the node. -/
theorem wallLevel_false (k : Fin 3) (p : ℝ × ℂ) :
    wallLevel (k, false) p = coreLevel (slotRot (-k) p) := rfl

/-- The level at the leaf. -/
theorem wallLevel_true (k : Fin 3) (p : ℝ × ℂ) :
    wallLevel (k, true) p = coreLevel (stdFlip false (slotRot (-k) p)) := rfl

/-- The levels turn with the slots. -/
theorem wallLevel_slotRot (j : Fin 3) (x : Fin 3 × Bool) (p : ℝ × ℂ) :
    wallLevel x (slotRot j p) = wallLevel (x.1 - j, x.2) p := by
  simp only [wallLevel, slotRot_slotRot, neg_sub, ← sub_eq_neg_add]

/-- The levels are continuous. -/
theorem continuous_wallLevel (x : Fin 3 × Bool) : Continuous (wallLevel x) := by
  have hf : Continuous (stdFlip false) := by
    have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := by
      funext p
      simp [stdFlip]
    rw [h]
    fun_prop
  obtain ⟨k, b⟩ := x
  cases b
  · exact continuous_coreLevel.comp (contDiff_slotRot _).continuous
  · exact continuous_coreLevel.comp (hf.comp (contDiff_slotRot _).continuous)

/-- The level vanishes on the standard core. -/
theorem coreLevel_stdTube_zero (t : ℝ) : coreLevel (stdTube (t, 0)) = 0 := by
  refine Complex.ext ?_ ?_
  · rw [coreLevel_stdTube_re t (by norm_num)]
    norm_num
  · show (stdTube (t, (0 : ℂ))).1 + (((stdTube (t, (0 : ℂ))).2 - 1) ^ 3).im / 32 = 0
    have e : (stdTube (t, (0 : ℂ))).2 - 1 = 2 * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [stdTube_snd_sub_one]
      simp
    rw [e, im_two_mul_exp_pow_three]
    show -(Real.sin (3 * t) / 4) - (0 : ℂ).im / 20 + _ = 0
    rw [Complex.zero_im]
    ring

/-- The zeros of a level at the node are the points of the core at the node. -/
theorem wallLevel_false_eq_zero_iff (k : Fin 3) (p : ℝ × ℂ) :
    wallLevel (k, false) p = 0 ↔ ∃ t : ℝ, slotRot k (stdTube (t, 0)) = p := by
  rw [wallLevel_false]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero h
    exact ⟨t, by rw [← ht, slotRot_slotRot, add_neg_cancel, slotRot_zero]⟩
  · rintro ⟨t, rfl⟩
    rw [slotRot_slotRot, neg_add_cancel, slotRot_zero, coreLevel_stdTube_zero]

/-- The zeros of a level at the leaf are the points of the core at the leaf. -/
theorem wallLevel_true_eq_zero_iff (k : Fin 3) (p : ℝ × ℂ) :
    wallLevel (k, true) p = 0 ↔ ∃ t : ℝ, slotRot k (stdFlip false (stdTube (t, 0))) = p := by
  rw [wallLevel_true]
  have hinv : ∀ q : ℝ × ℂ, stdFlip false (stdFlip false q) = q := fun q => by simp [stdFlip]
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_eq_stdTube_of_coreLevel_eq_zero h
    exact ⟨t, by rw [← ht, hinv, slotRot_slotRot, add_neg_cancel, slotRot_zero]⟩
  · rintro ⟨t, rfl⟩
    rw [slotRot_slotRot, neg_add_cancel, slotRot_zero, hinv, coreLevel_stdTube_zero]

/-- The real part of a level at the node is the signed distance to a circle of radius `2` about
the direction of the slot. -/
theorem re_wallLevel_false (k : Fin 3) (p : ℝ × ℂ) :
    (wallLevel (k, false) p).re = ‖p.2 - slotDir k‖ - 2 := by
  show ‖slotDir (-k) * p.2 - 1‖ - 2 = _
  rw [norm_slotDir_mul_sub_one, conj_slotDir, neg_neg]

/-- The real part of a level at the leaf is the signed distance to a circle of radius `2` about
the point `21/5` in the direction of the slot. -/
theorem re_wallLevel_true (k : Fin 3) (p : ℝ × ℂ) :
    (wallLevel (k, true) p).re = ‖p.2 - slotDir k * (21 / 5)‖ - 2 := by
  have h : slotDir k * slotDir (-k) = 1 := by
    rw [← slotDir_add, add_neg_cancel, slotDir_zero]
  have hn : ‖slotDir k‖ = 1 := by
    unfold slotDir
    exact Complex.norm_exp_ofReal_mul_I _
  show ‖(stdFlip false (slotRot (-k) p)).2 - 1‖ - 2 = _
  have e : (stdFlip false (slotRot (-k) p)).2 - 1 = -(slotDir (-k) * p.2 - 21 / 5) := by
    simp [stdFlip, slotRot]
    ring
  have e2 : p.2 - slotDir k * (21 / 5) = slotDir k * (slotDir (-k) * p.2 - 21 / 5) := by
    linear_combination (-p.2) * h
  rw [e, norm_neg, e2, norm_mul, hn, one_mul]

private theorem sqrt_three_facts :
    0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 ∧ 17 / 10 < Real.sqrt 3 := by
  refine ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num), ?_⟩
  exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- In coordinates: a point of the circle of radius `2` about a point. -/
private theorem sq_of_norm_sub_eq_two {z c : ℂ} (h : ‖z - c‖ - 2 = 0) :
    (z.re - c.re) * (z.re - c.re) + (z.im - c.im) * (z.im - c.im) = 4 := by
  have h2 := Complex.sq_norm (z - c)
  rw [show ‖z - c‖ = 2 by linarith, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at h2
  linarith

/-- The crossing of the circles of the slots `0` and `1`. -/
private theorem crossing_zero_one {q : ℝ × ℂ} (h0 : (wallLevel (0, false) q).re = 0)
    (h1 : (wallLevel (1, false) q).re = 0) :
    q.2.im = Real.sqrt 3 * q.2.re ∧ 4 * (q.2.re * q.2.re) = 2 * q.2.re + 3 := by
  obtain ⟨hs, hs2, -⟩ := sqrt_three_facts
  rw [re_wallLevel_false] at h0 h1
  have e0 := sq_of_norm_sub_eq_two h0
  have e1 := sq_of_norm_sub_eq_two h1
  rw [slotDir_zero, Complex.one_re, Complex.one_im] at e0
  simp [slotDir_eq_cases] at e1
  have hy : q.2.im = Real.sqrt 3 * q.2.re := by
    have h3 : Real.sqrt 3 * (q.2.im - Real.sqrt 3 * q.2.re) = 0 := by
      linear_combination e0 - e1 + (1 / 4 - q.2.re) * hs2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hs.ne'
    · linarith
  refine ⟨hy, ?_⟩
  rw [hy] at e0
  linear_combination e0 - (q.2.re * q.2.re) * hs2

/-- The three circles at the node have no common point. -/
theorem re_wallLevel_false_ne_zero {p : ℝ × ℂ} {k : Fin 3}
    (h0 : (wallLevel (k, false) p).re = 0) (h1 : (wallLevel (k + 1, false) p).re = 0) :
    (wallLevel (k + 2, false) p).re ≠ 0 := by
  have e : ∀ j, wallLevel (k + j, false) p = wallLevel (j, false) (slotRot (-k) p) := by
    intro j
    rw [wallLevel_slotRot]
    simp [add_comm]
  rw [show k = k + 0 from (add_zero k).symm, e] at h0
  rw [e] at h1
  rw [e]
  intro h2
  obtain ⟨hy, hx⟩ := crossing_zero_one h0 h1
  rw [re_wallLevel_false] at h0 h2
  have e0 := sq_of_norm_sub_eq_two h0
  have e2 := sq_of_norm_sub_eq_two h2
  rw [slotDir_zero, Complex.one_re, Complex.one_im] at e0
  simp [slotDir_eq_cases] at e2
  obtain ⟨hs, hs2, -⟩ := sqrt_three_facts
  rw [hy] at e0 e2
  have h3 : (slotRot (-k) p).2.re = 0 := by
    linear_combination (1 / 6) * e2 - (1 / 6) * e0 +
      (-(slotRot (-k) p).2.re / 6 - 1 / 24) * hs2
  rw [h3] at hx
  norm_num at hx

/-- Where the circles of two consecutive slots at the node cross, the level of the first is below
that of the second: the first core passes over the second. -/
theorem im_wallLevel_lt_of_re_eq_zero {p : ℝ × ℂ} {k : Fin 3}
    (h0 : (wallLevel (k, false) p).re = 0) (h1 : (wallLevel (k + 1, false) p).re = 0) :
    (wallLevel (k, false) p).im < (wallLevel (k + 1, false) p).im := by
  have e : ∀ j, wallLevel (k + j, false) p = wallLevel (j, false) (slotRot (-k) p) := by
    intro j
    rw [wallLevel_slotRot]
    simp [add_comm]
  have ek : wallLevel (k, false) p = wallLevel (0, false) (slotRot (-k) p) := by
    rw [← e 0, add_zero]
  rw [ek] at h0 ⊢
  rw [e] at h1 ⊢
  generalize slotRot (-k) p = q at h0 h1 ⊢
  obtain ⟨hy, hx⟩ := crossing_zero_one h0 h1
  obtain ⟨hs, hs2, -⟩ := sqrt_three_facts
  rw [wallLevel_false, wallLevel_false, neg_zero, slotRot_zero]
  show q.1 + ((q.2 - 1) ^ 3).im / 32 <
    q.1 + ((slotDir (-1) * q.2 - 1) ^ 3).im / 32
  have e1 : (slotDir (-1 : Fin 3) : ℂ) = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := slotDir_eq_cases 2
  simp only [pow_succ, pow_zero, one_mul, e1, Complex.mul_im, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, hy]
  have ea : -1 / 2 * q.2.re - -(Real.sqrt 3 / 2) * (Real.sqrt 3 * q.2.re) - 1 = q.2.re - 1 := by
    linear_combination (q.2.re / 2) * hs2
  have eb : -1 / 2 * (Real.sqrt 3 * q.2.re) + -(Real.sqrt 3 / 2) * q.2.re - 0 =
      -(Real.sqrt 3 * q.2.re) := by ring
  have key : Real.sqrt 3 * q.2.re * (3 * (q.2.re - 1) ^ 2 - (Real.sqrt 3 * q.2.re) ^ 2) =
      -(9 * Real.sqrt 3 / 2) := by
    linear_combination (-(Real.sqrt 3 * q.2.re ^ 3)) * hs2 + (-(3 * Real.sqrt 3 / 2)) * hx
  rw [ea, eb]
  nlinarith [key, hs]

/-- A point over the closed disc of a leaf is outside the closed discs of the other two slots at
the node. -/
theorem re_wallLevel_node_pos {p : ℝ × ℂ} {k j : Fin 3} (hjk : j ≠ k)
    (h : (wallLevel (k, true) p).re ≤ 0) : 0 < (wallLevel (j, false) p).re := by
  have e : ∀ b i, wallLevel (i, b) p = wallLevel (i - k, b) (slotRot (-k) p) := by
    intro b i
    rw [wallLevel_slotRot]
    simp
  rw [e, sub_self, re_wallLevel_true, slotDir_zero, one_mul] at h
  rw [e, re_wallLevel_false]
  set n := j - k
  have hn : n ≠ 0 := sub_ne_zero.2 hjk
  have hre := slotDir_re_of_ne_zero hn
  have him : (slotDir n).re ^ 2 + (slotDir n).im ^ 2 = 1 := by
    have h2 : ‖slotDir n‖ = 1 := by
      unfold slotDir
      exact Complex.norm_exp_ofReal_mul_I _
    have h1 := Complex.sq_norm (slotDir n)
    rw [h2, Complex.normSq_apply] at h1
    linarith
  have hd : 4 < ‖(21 / 5 : ℂ) - slotDir n‖ := by
    have h1 := Complex.sq_norm ((21 / 5 : ℂ) - slotDir n)
    rw [Complex.normSq_apply] at h1
    simp [hre] at h1
    nlinarith [norm_nonneg ((21 / 5 : ℂ) - slotDir n)]
  have h3 := norm_sub_le_norm_sub_add_norm_sub (21 / 5 : ℂ) (slotRot (-k) p).2 (slotDir n)
  rw [norm_sub_rev (21 / 5 : ℂ) (slotRot (-k) p).2] at h3
  linarith

/-- A point over the closed disc of a leaf is outside the closed discs of the other leaves. -/
theorem re_wallLevel_leaf_pos {p : ℝ × ℂ} {k j : Fin 3} (hjk : j ≠ k)
    (h : (wallLevel (k, true) p).re ≤ 0) : 0 < (wallLevel (j, true) p).re := by
  have e : ∀ b i, wallLevel (i, b) p = wallLevel (i - k, b) (slotRot (-k) p) := by
    intro b i
    rw [wallLevel_slotRot]
    simp
  rw [e, sub_self, re_wallLevel_true, slotDir_zero, one_mul] at h
  rw [e, re_wallLevel_true]
  set n := j - k
  have hre := slotDir_re_of_ne_zero (sub_ne_zero.2 hjk : n ≠ 0)
  have hd : 4 < ‖(21 / 5 : ℂ) - slotDir n * (21 / 5)‖ := by
    have h1 := Complex.abs_re_le_norm ((21 / 5 : ℂ) - slotDir n * (21 / 5))
    simp [n, hre] at h1
    norm_num at h1
    linarith
  have h3 := norm_sub_le_norm_sub_add_norm_sub (21 / 5 : ℂ) (slotRot (-k) p).2
    (slotDir n * (21 / 5))
  rw [norm_sub_rev (21 / 5 : ℂ) (slotRot (-k) p).2] at h3
  linarith

end Clasper
