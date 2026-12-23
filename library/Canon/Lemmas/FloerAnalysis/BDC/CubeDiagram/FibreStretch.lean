/-
A homeomorphism of the plane which moves equally spaced levels onto given graphs.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Stretching the fibres of a strip

Given finitely many graphs over `[-10, 10]`, one above the other and all above `30`, the plane
has a homeomorphism which keeps the first coordinate, is the identity below the height `30` and
takes the height `40 + 10 * j` onto the `j`-th graph.

## Main results

* `FloerAnalysis.BDC.exists_fibreStretch`.
-/

open Set Filter Topology

namespace FloerAnalysis.BDC

/-- A continuous family of increasing bijections of the line is a homeomorphism of the plane. -/
theorem exists_fibre_homeomorph {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hmono : ∀ t, StrictMono fun r => φ (t, r))
    (hsurj : ∀ t, Function.Surjective fun r => φ (t, r)) :
    ∃ Φ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ p, Φ p = (p.1, φ p) := by
  choose g hg using hsurj
  have hinv : ∀ t r, g t (φ (t, r)) = r := fun t r => (hmono t).injective (hg t _)
  refine ⟨⟨⟨fun p => (p.1, φ p), fun p => (p.1, g p.1 p.2), fun p => ?_, fun p => ?_⟩,
    continuous_fst.prodMk hφ, continuous_fst.prodMk ?_⟩, fun p => rfl⟩
  · exact Prod.ext rfl (hinv _ _)
  · exact Prod.ext rfl (hg _ _)
  · refine continuous_iff_continuousAt.2 fun p => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h : φ (p.1, a) < p.2 := (hmono p.1 ha).trans_eq (hg p.1 p.2)
      filter_upwards [(isOpen_lt (hφ.comp (continuous_fst.prodMk continuous_const))
        continuous_snd).mem_nhds h] with q hq
      exact (hmono q.1).lt_iff_lt.1 (hq.trans_eq (hg q.1 q.2).symm)
    · have h : p.2 < φ (p.1, a) := (hg p.1 p.2).symm.trans_lt (hmono p.1 ha)
      filter_upwards [(isOpen_lt continuous_snd
        (hφ.comp (continuous_fst.prodMk continuous_const))).mem_nhds h] with q hq
      exact (hmono q.1).lt_iff_lt.1 ((hg q.1 q.2).trans_lt hq)

/-- The unit ramps which start at the integers below `n` add up to one ramp of length `n`. -/
theorem sum_ramp (n : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range n, max 0 (min (x - j) 1) = max 0 (min x n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    rcases le_total x 0 with h | h
    · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_left h, max_eq_left (by linarith), add_zero]
    rcases le_total x n with h1 | h1
    · rw [min_eq_left h1, min_eq_left (by linarith), min_eq_left (by linarith), max_eq_right h,
        max_eq_left (by linarith), add_zero]
    rcases le_total x (n + 1) with h2 | h2
    · rw [min_eq_right h1, min_eq_left (by linarith), min_eq_left h2, max_eq_right hn,
        max_eq_right (by linarith), max_eq_right h]
      ring
    · rw [min_eq_right h1, min_eq_right (by linarith), min_eq_right h2, max_eq_right hn,
        max_eq_right zero_le_one, max_eq_right (by linarith)]

/-- A homeomorphism takes equally spaced levels onto graphs which lie one above the other. -/
theorem exists_fibreStretch {n : ℕ} (h : Fin n → ℝ → ℝ) (hc : ∀ j, Continuous (h j))
    (hlow : ∀ t ∈ Icc (-10 : ℝ) 10, ∀ j, 30 < h j t)
    (hmono : ∀ t ∈ Icc (-10 : ℝ) 10, StrictMono fun j => h j t) :
    ∃ Φ : ℝ × ℝ ≃ₜ ℝ × ℝ, (∀ p, (Φ p).1 = p.1) ∧ (∀ p, p.2 ≤ 30 → Φ p = p) ∧
      (∀ t, StrictMono fun r => (Φ (t, r)).2) ∧
      ∀ t ∈ Icc (-10 : ℝ) 10, ∀ j : Fin n, Φ (t, 40 + 10 * (j : ℕ)) = (t, h j t) := by
  set cl : ℝ → ℝ := fun t => max (-10) (min t 10)
  have hcl : Continuous cl := by fun_prop
  have hclmem : ∀ t, cl t ∈ Icc (-10 : ℝ) 10 := fun t =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  -- the boundaries of the intervals to be stretched
  set b : ℕ → ℝ → ℝ := fun k t => if hk : 0 < k ∧ k ≤ n then h ⟨k - 1, by omega⟩ (cl t) else 30
    with hb
  have hb0 : ∀ t, b 0 t = 30 := fun t => dif_neg (by simp)
  have hbc : ∀ k, Continuous (b k) := by
    intro k
    by_cases hk : 0 < k ∧ k ≤ n
    · simp only [hb, dif_pos hk]
      exact (hc _).comp hcl
    · simp only [hb, dif_neg hk]
      exact continuous_const
  have hbs : ∀ j : Fin n, ∀ t, b ((j : ℕ) + 1) t = h j (cl t) := fun j t => by
    simp [hb, Nat.succ_le_iff.2 j.2]
  have hgap : ∀ j < n, ∀ t, 0 < b (j + 1) t - b j t := by
    intro j hj t
    rcases j with _ | j
    · rw [hb0, hbs ⟨0, hj⟩]
      linarith [hlow _ (hclmem t) ⟨0, hj⟩]
    · rw [hbs ⟨j + 1, hj⟩, hbs ⟨j, by omega⟩, sub_pos]
      exact hmono _ (hclmem t) (show (⟨j, _⟩ : Fin n) < ⟨j + 1, hj⟩ from j.lt_succ_self)
  set ramp : ℕ → ℝ → ℝ := fun j r => max 0 (min ((r - 30) / 10 - j) 1)
  set φ : ℝ × ℝ → ℝ := fun p =>
    p.2 + ∑ j ∈ Finset.range n, (b (j + 1) p.1 - b j p.1 - 10) * ramp j p.2 with hφ
  have hφc : Continuous φ := by
    refine continuous_snd.add (continuous_finsetSum _ fun j _ => ?_)
    exact ((((hbc _).comp continuous_fst).sub ((hbc _).comp continuous_fst)).sub
      continuous_const).mul (by fun_prop)
  have hid : ∀ t r, r ≤ 30 → φ (t, r) = r := by
    intro t r hr
    have : ∀ j, ramp j r = 0 := fun j =>
      max_eq_left ((min_le_left _ _).trans (by linarith [j.cast_nonneg (α := ℝ)]))
    simp [hφ, this]
  have hlevel : ∀ t, ∀ k ≤ n, φ (t, 30 + 10 * (k : ℝ)) = b k t := by
    intro t k hk
    have h1 : ∀ j < k, ramp j (30 + 10 * (k : ℝ)) = 1 := fun j hj => by
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      simp only [ramp]
      rw [min_eq_right (by linarith), max_eq_right zero_le_one]
    have h0 : ∀ j ≥ k, ramp j (30 + 10 * (k : ℝ)) = 0 := fun j hj => by
      have : (k : ℝ) ≤ j := by exact_mod_cast hj
      simp only [ramp]
      rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    simp only [hφ]
    rw [← Finset.sum_subset (s₁ := Finset.range k) (Finset.range_mono hk)
      fun j _ hj => by rw [h0 j (by simpa using hj), mul_zero],
      Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.mem_range.1 hj), mul_one],
      Finset.sum_sub_distrib, Finset.sum_range_sub fun j => b j t, hb0]
    simp
    ring
  have hstrict : ∀ t, StrictMono fun r => φ (t, r) := by
    intro t r r' hr
    have hd : ∀ j, 0 ≤ ramp j r' - ramp j r := fun j => sub_nonneg.2
      (max_le_max le_rfl (min_le_min (by linarith) le_rfl))
    have hsum : ∑ j ∈ Finset.range n, (ramp j r' - ramp j r) ≤ (r' - r) / 10 := by
      rw [Finset.sum_sub_distrib, sum_ramp, sum_ramp]
      have key : ∀ x y N : ℝ, x ≤ y → max 0 (min y N) - max 0 (min x N) ≤ y - x :=
          fun x y N hxy => by
        rcases max_choice 0 (min y N) with h | h <;> rw [h]
        · linarith [le_max_left 0 (min x N)]
        · rcases le_total x N with h1 | h1
          · rw [min_eq_left h1]
            linarith [le_max_right 0 x, min_le_left y N]
          · rw [min_eq_right h1]
            linarith [le_max_right 0 N, min_le_right y N]
      refine (key _ _ _ (by linarith)).trans_eq ?_
      ring
    have hterm : ∀ j ∈ Finset.range n, 0 ≤ (b (j + 1) t - b j t) * (ramp j r' - ramp j r) :=
      fun j hj => mul_nonneg (hgap j (Finset.mem_range.1 hj) t).le (hd j)
    have key : φ (t, r') - φ (t, r) = ((r' - r) - 10 * ∑ j ∈ Finset.range n,
        (ramp j r' - ramp j r)) +
          ∑ j ∈ Finset.range n, (b (j + 1) t - b j t) * (ramp j r' - ramp j r) := by
      simp only [hφ, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    rcases hsum.lt_or_eq with h | h
    · linarith [Finset.sum_nonneg hterm]
    · obtain ⟨j, hj, hpos⟩ : ∃ j ∈ Finset.range n, 0 < ramp j r' - ramp j r := by
        by_contra! hno
        linarith [Finset.sum_nonpos hno]
      linarith [Finset.single_le_sum hterm hj,
        mul_pos (hgap j (Finset.mem_range.1 hj) t) hpos]
  have hsurj : ∀ t, Function.Surjective fun r => φ (t, r) := by
    intro t y
    set R : ℝ := max (30 + 10 * (n : ℝ)) (30 + 10 * n + y - b n t)
    have hhigh : φ (t, R) = b n t + (R - (30 + 10 * (n : ℝ))) := by
      rw [← hlevel t n le_rfl]
      have : ∀ j < n, ramp j R = ramp j (30 + 10 * (n : ℝ)) := fun j hj => by
        have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
        have := le_max_left (30 + 10 * (n : ℝ)) (30 + 10 * n + y - b n t)
        simp only [ramp]
        rw [min_eq_right (by linarith), min_eq_right (by linarith)]
      have hs : ∑ j ∈ Finset.range n, (b (j + 1) t - b j t - 10) * ramp j R =
          ∑ j ∈ Finset.range n, (b (j + 1) t - b j t - 10) * ramp j (30 + 10 * (n : ℝ)) :=
        Finset.sum_congr rfl fun j hj => by rw [this j (Finset.mem_range.1 hj)]
      simp only [hφ, hs]
      ring
    have hlo : φ (t, min 30 y) ≤ y := (hid t _ (min_le_left _ _)).le.trans (min_le_right _ _)
    have hhi : y ≤ φ (t, R) := by
      rw [hhigh]
      linarith [le_max_right (30 + 10 * (n : ℝ)) (30 + 10 * n + y - b n t)]
    exact intermediate_value_univ (min 30 y) R
      (hφc.comp (continuous_const.prodMk continuous_id)) ⟨hlo, hhi⟩
  obtain ⟨Φ, hΦ⟩ := exists_fibre_homeomorph hφc hstrict hsurj
  refine ⟨Φ, fun p => by rw [hΦ], fun p hp => by rw [hΦ, hid _ _ hp], fun t => ?_,
    fun t ht j => ?_⟩
  · simpa only [hΦ] using hstrict t
  · rw [hΦ, show (40 : ℝ) + 10 * (j : ℕ) = 30 + 10 * (((j : ℕ) + 1 : ℕ) : ℝ) by push_cast; ring,
      hlevel t _ j.2, hbs j t]
    simp only [cl, min_eq_left ht.2, max_eq_right ht.1]

end FloerAnalysis.BDC
