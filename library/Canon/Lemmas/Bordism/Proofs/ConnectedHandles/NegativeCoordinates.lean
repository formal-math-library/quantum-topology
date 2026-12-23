/-
Points of a ball with a non-zero coordinate of negative rate.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.OneMinimum

/-!
# Non-zero coordinates of negative rate

In a ball about a zero of index `i` the points with a non-zero coordinate of negative rate are
those which do not come from the zero.  They are dense for `i ≥ 1`, connected for `i ≥ 2`, and
consist of two convex halves for `i = 1`; the linear flow carries each of them back to a point at
which the Morse form is negative.

## Main results

* `HandleCalculus.isPreconnected_halfBall`, `HandleCalculus.isPreconnected_negativeBall`;
* `HandleCalculus.subset_closure_negativeBall`;
* `HandleCalculus.exists_linFlow_morseForm_neg`.
-/

noncomputable section

open Set Function Filter Canon Metric
open scoped Topology

namespace HandleCalculus

variable {n i : ℕ} {r : ℝ}

/-- The points of a ball with a coordinate of a given sign. -/
def halfBall (l : Fin (n + 1)) (r s : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ball 0 r ∩ {y | 0 < s * y l}

/-- The points of a ball with a non-zero coordinate of negative rate. -/
def negativeBall (i : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ball 0 r ∩ {y | ∃ l : Fin (n + 1), (l : ℕ) < i ∧ y l ≠ 0}

/-- A half of a ball is connected. -/
theorem isPreconnected_halfBall (l : Fin (n + 1)) (r s : ℝ) :
    IsPreconnected (halfBall l r s) :=
  ((convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage
      (s • (EuclideanSpace.proj l :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).toLinearMap))).isPreconnected

/-- With two negative rates the points of a ball with a non-zero coordinate of negative rate form
a connected set. -/
theorem isPreconnected_negativeBall (hi : 2 ≤ i) (hn : 1 ≤ n) (hr : 0 < r) :
    IsPreconnected (negativeBall (n := n) i r) := by
  let T : {l : Fin (n + 1) // (l : ℕ) < i} × Bool → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun q => halfBall q.1.1 r (if q.2 then 1 else -1)
  have hT : negativeBall (n := n) i r = ⋃ q, T q := by
    ext y
    simp only [negativeBall, mem_inter_iff, mem_ofPred_eq, mem_iUnion, T, halfBall]
    constructor
    · rintro ⟨hy, l, hl, hne⟩
      rcases hne.lt_or_gt with h | h
      · exact ⟨(⟨l, hl⟩, false), hy, by simpa using h⟩
      · exact ⟨(⟨l, hl⟩, true), hy, by simpa using h⟩
    · rintro ⟨⟨⟨l, hl⟩, b⟩, hy, h⟩
      exact ⟨hy, l, hl, fun e => by simp [e] at h⟩
  rw [hT]
  refine IsPreconnected.iUnion_of_reflTransGen (fun q => isPreconnected_halfBall _ _ _)
    fun q q' => ?_
  have hmeet : ∀ (a b : {l : Fin (n + 1) // (l : ℕ) < i}) (p p' : Bool), a ≠ b →
      (T (a, p) ∩ T (b, p')).Nonempty := fun a b p p' hab => by
    set s : Bool → ℝ := fun p => if p then 1 else -1
    have hs : ∀ p, s p * s p = 1 := fun p => by cases p <;> simp [s]
    have hne : a.1 ≠ b.1 := fun e => hab (Subtype.ext e)
    set w : (EuclideanSpace ℝ (Fin (n + 1))) := EuclideanSpace.single a.1 (s p * (r / 4)) +
      EuclideanSpace.single b.1 (s p' * (r / 4))
    have hnorm : ‖w‖ < r := by
      refine (norm_add_le _ _).trans_lt ?_
      have : ∀ p, |s p| = 1 := fun p => by cases p <;> simp [s]
      simp [this, abs_of_pos hr]
      linarith
    refine ⟨w, ⟨mem_ball_zero_iff.2 hnorm, ?_⟩, mem_ball_zero_iff.2 hnorm, ?_⟩
    · show 0 < s p * w a.1
      simp [w, hne, ← mul_assoc, hs, hr]
    · show 0 < s p' * w b.1
      simp [w, hne.symm, ← mul_assoc, hs, hr]
  obtain ⟨a, p⟩ := q
  obtain ⟨b, p'⟩ := q'
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hc⟩ : ∃ c : {l : Fin (n + 1) // (l : ℕ) < i}, c ≠ a := by
      by_cases h : (a.1 : ℕ) = 0
      · exact ⟨⟨⟨1, by omega⟩, show 1 < i by omega⟩, fun e => by
          have := congrArg (fun l : {l : Fin (n + 1) // (l : ℕ) < i} => (l.1 : ℕ)) e
          simp at this; omega⟩
      · exact ⟨⟨0, show ((0 : Fin (n + 1)) : ℕ) < i by simp; omega⟩, fun e => h (by simp [← e])⟩
    exact (Relation.ReflTransGen.single (hmeet a c p true hc.symm)).tail (hmeet c a true p' hc)
  · exact Relation.ReflTransGen.single (hmeet a b p p' hab)

/-- With a negative rate the points with a non-zero coordinate of negative rate are dense in the
ball. -/
theorem subset_closure_negativeBall (hi : 1 ≤ i) :
    ball (0 : EuclideanSpace ℝ (Fin (n + 1))) r ⊆ closure (negativeBall i r) := fun y hy => by
  have h0 : ((0 : Fin (n + 1)) : ℕ) < i := by simp; omega
  by_cases hy0 : y 0 = 0
  · refine mem_closure_of_tendsto (f := fun t : ℝ => y + t • EuclideanSpace.single 0 (1 : ℝ))
      (b := 𝓝[≠] (0 : ℝ)) ?_ ?_
    · exact ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y
        (by simp)).mono_left nhdsWithin_le_nhds
    · have hlim : Tendsto (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))
          (𝓝[≠] 0) (𝓝 y) := ((continuous_const.add (continuous_id.smul continuous_const)).tendsto'
            0 y (by simp)).mono_left nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hlim.eventually (isOpen_ball.mem_nhds hy)] with t ht hb
      exact ⟨hb, 0, h0, by simpa [hy0] using ht⟩
  · exact subset_closure ⟨hy, 0, h0, hy0⟩

/-- The linear flow carries a point near the origin with a non-zero coordinate of negative rate
back into the cube to a point with negative Morse form. -/
theorem exists_linFlow_morseForm_neg {R : ℝ} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ negativeBall i r) (hR : r ≤ R) :
    ∃ s, linFlow i s y ∈ coordBox R ∧ morseForm i (linFlow i s y) < 0 := by
  obtain ⟨hyb, l, hl, hly⟩ := hy
  have hny : ‖y‖ < R := (mem_ball_zero_iff.1 hyb).trans_le hR
  have hcoord : ∀ j, |y j| ≤ R := fun j => by
    simpa using (PiLp.norm_apply_le y j).trans hny.le
  have hR0 : 0 < R := (norm_nonneg y).trans_lt hny
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun k : Fin (n + 1) => (k : ℕ) < i) (fun k => |y k|) ⟨l, by simp [hl]⟩
  rw [Finset.mem_filter] at hk
  have hkpos : 0 < |y k| := (abs_pos.2 hly).trans_le (hkmax l (by simp [hl]))
  set s := -Real.log (R / |y k|)
  set z := linFlow i s y
  have hs : s ≤ 0 := neg_nonpos.2 (Real.log_nonneg (by rw [le_div_iff₀ hkpos, one_mul]; exact hcoord k))
  have hneg : ∀ j : Fin (n + 1), (j : ℕ) < i → |z j| = R / |y k| * |y j| := fun j hj => by
    simp [z, s, morseSign, hj, abs_mul, Real.exp_log (div_pos hR0 hkpos),
      abs_of_pos (div_pos hR0 hkpos)]
  have hpos : ∀ j : Fin (n + 1), i ≤ (j : ℕ) → |z j| ≤ |y j| := fun j hj => by
    simp only [z, linFlow_apply, morseSign, if_neg (not_lt.2 hj), one_mul, abs_mul, Real.abs_exp]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 hs)
  refine ⟨s, fun j => ?_, ?_⟩
  · rcases lt_or_ge (j : ℕ) i with hj | hj
    · rw [hneg j hj, div_mul_eq_mul_div, div_le_iff₀ hkpos]
      exact mul_le_mul_of_nonneg_left (hkmax j (by simp [hj])) hR0.le
    · exact (hpos j hj).trans (hcoord j)
  · have hkz : morseSign i k * z k ^ 2 = -R ^ 2 := by
      rw [morseSign, if_pos hk.2, neg_one_mul, ← sq_abs, hneg k hk.2,
        div_mul_cancel₀ _ hkpos.ne']
    have hle : ∑ j ∈ Finset.univ.erase k, morseSign i j * z j ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_)
        (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg (y j))
      rcases lt_or_ge (j : ℕ) i with hj | hj
      · rw [morseSign, if_pos hj, neg_one_mul]
        exact neg_le_iff_add_nonneg.2 (add_nonneg (sq_nonneg (y j)) (sq_nonneg (z j)))
      · rw [morseSign, if_neg (not_lt.2 hj), one_mul]
        exact sq_le_sq.2 (hpos j hj)
    have hlt : ‖y‖ ^ 2 < R ^ 2 := pow_lt_pow_left₀ hny (norm_nonneg _) two_ne_zero
    rw [morseForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hkz]
    linarith

end HandleCalculus
