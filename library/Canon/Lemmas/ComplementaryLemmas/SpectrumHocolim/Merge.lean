import Canon.Lemmas.ComplementaryLemmas.SpectrumHocolim.Chains

/-!
# Merging the coordinates of two simplices

Points `s` and `t` of two simplices cut the unit interval into pieces. The common refinement gives
weights on the product of the two vertex sets, supported on a chain: the weights below `(i, j)`
add up to the minimum of the sums of `s` below `i` and of `t` below `j`.
-/

open CategoryTheory

universe u

namespace ComplementaryLemmas

namespace spectrumHocolim

variable {k l : ℕ}

/-- The sum of the weights below `i`. -/
def below (s : Fin k → ℝ) (i : ℕ) : ℝ := ∑ a : Fin k, if (a : ℕ) < i then s a else 0

theorem below_mono (s : stdSimplex ℝ (Fin k)) : Monotone (below s) := fun i j h =>
  Finset.sum_le_sum fun a _ => by
    split_ifs with hi hj hj
    · exact le_rfl
    · exact absurd (hi.trans_le h) hj
    · exact s.2.1 a
    · exact le_rfl

theorem below_zero (s : Fin k → ℝ) : below s 0 = 0 := by
  simp only [below, Nat.not_lt_zero, if_false, Finset.sum_const_zero]

theorem below_min (s : Fin k → ℝ) (i : ℕ) : below s (min i k) = below s i :=
  Finset.sum_congr rfl fun a _ => by simp only [lt_min_iff, a.2, and_true]

theorem below_top (s : stdSimplex ℝ (Fin k)) {i : ℕ} (h : k ≤ i) : below s i = 1 := by
  rw [← stdSimplex.sum_eq_one s]
  exact Finset.sum_congr rfl fun a _ => if_pos (a.2.trans_le h)

theorem sum_telescope (g : ℕ → ℝ) (i : ℕ) :
    (∑ a : Fin k, if (a : ℕ) < i then g (a + 1) - g a else 0) = g (min i k) - g 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    split_ifs with h
    · rw [min_eq_right h.le, min_eq_right (Nat.succ_le_of_lt h)]
      ring
    · rw [min_eq_left (not_lt.1 h), min_eq_left ((not_lt.1 h).trans (Nat.le_succ k))]
      ring

/-- The weight of `(i, j)` in the common refinement. -/
def overlap (s : Fin k → ℝ) (t : Fin l → ℝ) (i j : ℕ) : ℝ :=
  min (below s (i + 1)) (below t (j + 1)) - min (below s i) (below t (j + 1)) -
    (min (below s (i + 1)) (below t j) - min (below s i) (below t j))

theorem overlap_nonneg (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) (i j : ℕ) :
    0 ≤ overlap s t i j := by
  have hs := below_mono s i.le_succ
  have ht := below_mono t j.le_succ
  simp only [overlap, Nat.succ_eq_add_one] at *
  simp only [min_def]
  split_ifs <;> linarith

theorem min_below_zero (s : stdSimplex ℝ (Fin k)) (t : Fin l → ℝ) (i : ℕ) :
    min (below s i) (below t 0) = 0 := by
  rw [below_zero]
  exact min_eq_right ((below_zero s).symm.trans_le (below_mono s (Nat.zero_le i)))

/-- The weights below `(i, j)`. -/
theorem sum_overlap (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) (i j : ℕ) :
    (∑ p : Fin k × Fin l, if (p.1 : ℕ) < i ∧ (p.2 : ℕ) < j then overlap s t p.1 p.2 else 0) =
      min (below s i) (below t j) := by
  have h (a : Fin k) : (∑ b : Fin l, if (a : ℕ) < i ∧ (b : ℕ) < j then overlap s t a b else 0) =
      if (a : ℕ) < i then min (below s (a + 1)) (below t j) - min (below s a) (below t j)
        else 0 := by
    split_ifs with ha
    · have := sum_telescope (k := l) (fun b => min (below s (a + 1)) (below t b) -
        min (below s a) (below t b)) j
      rw [below_min, min_below_zero, min_below_zero, sub_zero, sub_zero] at this
      simpa only [overlap, ha, true_and] using this
    · simp only [ha, false_and, if_false, Finset.sum_const_zero]
  have h₀ : min (below s 0) (below t j) = 0 := by
    rw [min_comm, min_below_zero]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun a _ => h a,
    sum_telescope (fun a => min (below s a) (below t j)) i, below_min, h₀, sub_zero]

/-- Weights on a product are determined by the sums of the weights below all pairs. -/
theorem eq_of_sum_below {v w : Fin k × Fin l → ℝ}
    (h : ∀ i j : ℕ, (∑ p : Fin k × Fin l, if (p.1 : ℕ) < i ∧ (p.2 : ℕ) < j then v p else 0) =
      ∑ p : Fin k × Fin l, if (p.1 : ℕ) < i ∧ (p.2 : ℕ) < j then w p else 0) : v = w := by
  have key (w : Fin k × Fin l → ℝ) (q : Fin k × Fin l) : w q =
      (∑ p : Fin k × Fin l, if (p.1 : ℕ) < q.1 + 1 ∧ (p.2 : ℕ) < q.2 + 1 then w p else 0) -
      (∑ p : Fin k × Fin l, if (p.1 : ℕ) < q.1 ∧ (p.2 : ℕ) < q.2 + 1 then w p else 0) -
      ((∑ p : Fin k × Fin l, if (p.1 : ℕ) < q.1 + 1 ∧ (p.2 : ℕ) < q.2 then w p else 0) -
      ∑ p : Fin k × Fin l, if (p.1 : ℕ) < q.1 ∧ (p.2 : ℕ) < q.2 then w p else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine ((Finset.sum_eq_single q (fun p _ hp => ?_) fun h => absurd (Finset.mem_univ q) h).trans
      ?_).symm
    · have : (p.1 : ℕ) ≠ q.1 ∨ (p.2 : ℕ) ≠ q.2 := by
        by_contra! h
        exact hp (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      simp only [Nat.lt_succ_iff]
      split_ifs <;> first | omega | ring
    · simp
  funext q
  rw [key v, key w, h, h, h, h]

/-- The common refinement of points of two simplices. -/
def merge (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) : stdSimplex ℝ (Fin k × Fin l) :=
  ⟨fun p => overlap s t p.1 p.2, fun p => overlap_nonneg s t p.1 p.2, by
    have h := sum_overlap s t k l
    rw [below_top s le_rfl, below_top t le_rfl, min_self] at h
    rw [← h]
    exact Finset.sum_congr rfl fun p _ => (if_pos ⟨p.1.2, p.2.2⟩).symm⟩

theorem merge_apply (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) (p : Fin k × Fin l) :
    merge s t p = overlap s t p.1 p.2 := rfl

theorem continuous_merge : Continuous fun p : stdSimplex ℝ (Fin k) × stdSimplex ℝ (Fin l) =>
    merge p.1 p.2 := by
  have h (k i : ℕ) : Continuous fun s : stdSimplex ℝ (Fin k) => below s i :=
    continuous_finsetSum _ fun a _ => by
      split_ifs
      · exact (continuous_apply a).comp continuous_subtype_val
      · exact continuous_const
  refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
  exact ((((h _ _).comp continuous_fst).min ((h _ _).comp continuous_snd)).sub
    (((h _ _).comp continuous_fst).min ((h _ _).comp continuous_snd))).sub
    ((((h _ _).comp continuous_fst).min ((h _ _).comp continuous_snd)).sub
    (((h _ _).comp continuous_fst).min ((h _ _).comp continuous_snd)))

theorem overlap_swap (s : Fin k → ℝ) (t : Fin l → ℝ) (i j : ℕ) :
    overlap t s j i = overlap s t i j := by
  simp only [overlap, min_comm (below t _)]
  ring

theorem below_lt_below (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) {i j : ℕ}
    (h : overlap s t i j ≠ 0) : below t j < below s (i + 1) := by
  by_contra! hij
  have hs := below_mono s i.le_succ
  have ht := below_mono t j.le_succ
  simp only [Nat.succ_eq_add_one] at hs ht
  apply h
  rw [overlap, min_eq_left hij, min_eq_left (hs.trans hij), min_eq_left (hij.trans ht),
    min_eq_left ((hs.trans hij).trans ht), sub_self]

theorem merge_chain (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) :
    IsChain (· ≤ ·) {p | merge s t p ≠ 0} := by
  have key {p q : Fin k × Fin l} (hp : merge s t p ≠ 0) (hq : merge s t q ≠ 0)
      (h : p.1 < q.1) : p.2 ≤ q.2 := by
    by_contra! hpq
    have h₁ : below t p.2 < below s (p.1 + 1) := below_lt_below s t hp
    have h₂ : below s q.1 < below t (q.2 + 1) :=
      below_lt_below t s (by rwa [overlap_swap])
    have h₃ := below_mono s (Nat.succ_le_of_lt h)
    have h₄ := below_mono t (Nat.succ_le_of_lt hpq)
    exact absurd (((h₃.trans_lt h₂).trans_le h₄).trans h₁) (lt_irrefl _)
  intro p hp q hq _
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl ⟨h.le, key hp hq h⟩
  · exact (le_total p.2 q.2).imp (fun h' => ⟨h.le, h'⟩) fun h' => ⟨h.ge, h'⟩
  · exact Or.inr ⟨h.le, key hq hp h⟩

theorem sum_map {P Q : Type} [Fintype P] [Fintype Q] (f : Q → P) (s : stdSimplex ℝ Q)
    (A : P → Prop) [DecidablePred A] :
    (∑ p, if A p then stdSimplex.map f s p else 0) = ∑ q, if A (f q) then s q else 0 := by
  classical
  have h (p : P) : (if A p then stdSimplex.map f s p else 0) =
      ∑ q, if f q = p then (if A (f q) then s q else 0) else 0 := by
    rw [map_apply]
    split_ifs with hp
    · exact Finset.sum_congr rfl fun q _ => by
        split_ifs with hq hA
        · rfl
        · exact absurd (hq ▸ hp) hA
        · rfl
    · refine (Finset.sum_eq_zero fun q _ => ?_).symm
      split_ifs with hq hA
      · exact absurd (hq ▸ hA) hp
      · rfl
      · rfl
  rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The refinement is natural in the first simplex. -/
theorem merge_map_left {k' : ℕ} (ρ : Fin k' →o Fin k) (s : stdSimplex ℝ (Fin k'))
    (t : stdSimplex ℝ (Fin l)) :
    merge (stdSimplex.map ρ s) t = stdSimplex.map (Prod.map ρ id) (merge s t) := by
  refine stdSimplex.ext (eq_of_sum_below fun i j => ?_)
  obtain ⟨i₀, hi⟩ : ∃ i₀ : ℕ, ∀ a, (ρ a : ℕ) < i ↔ (a : ℕ) < i₀ := by
    by_cases h : ∃ a, ¬ (ρ a : ℕ) < i
    · obtain ⟨a, ha, hmin⟩ := wellFounded_lt.has_min {a | ¬ (ρ a : ℕ) < i} h
      refine ⟨a, fun b => ⟨fun hb => ?_, fun hb => not_not.1 fun h => hmin b h hb⟩⟩
      by_contra! hab
      exact ha (lt_of_le_of_lt (ρ.monotone hab) hb)
    · push Not at h
      exact ⟨k', fun a => ⟨fun _ => a.2, fun _ => h a⟩⟩
  have hb : below (stdSimplex.map ρ s) i = below s i₀ :=
    (sum_map ρ s fun a => (a : ℕ) < i).trans (Finset.sum_congr rfl fun a _ => by
      simp only [hi])
  refine (sum_overlap _ t i j).trans ?_
  rw [hb, ← sum_overlap s t]
  refine Eq.trans ?_ (sum_map (Prod.map ρ id) (merge s t)
    fun p => (p.1 : ℕ) < i ∧ (p.2 : ℕ) < j).symm
  exact Finset.sum_congr rfl fun p _ => by
    simp only [Prod.map_fst, Prod.map_snd, id, hi, merge_apply]

theorem merge_swap (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin l)) :
    stdSimplex.map Prod.swap (merge s t) = merge t s := by
  ext p
  have := map_apply_injective Prod.swap_injective (merge s t) p.swap
  rw [Prod.swap_swap] at this
  rw [this]
  exact (overlap_swap s t _ _).symm

/-- The refinement is natural in the second simplex. -/
theorem merge_map_right {l' : ℕ} (ρ : Fin l' →o Fin l) (s : stdSimplex ℝ (Fin k))
    (t : stdSimplex ℝ (Fin l')) :
    merge s (stdSimplex.map ρ t) = stdSimplex.map (Prod.map id ρ) (merge s t) := by
  rw [← merge_swap, merge_map_left, ← merge_swap, stdSimplex.map_comp_apply,
    stdSimplex.map_comp_apply]
  rfl

/-- Refining by the partition into one piece changes nothing. -/
theorem merge_unit (s : stdSimplex ℝ (Fin k)) (t : stdSimplex ℝ (Fin 1)) :
    merge s t = stdSimplex.map (fun a => (a, 0)) s := by
  refine stdSimplex.ext (eq_of_sum_below fun i j => ?_)
  refine (sum_overlap s t i j).trans (Eq.trans ?_ (sum_map (fun a => (a, (0 : Fin 1))) s
    fun p => (p.1 : ℕ) < i ∧ (p.2 : ℕ) < j).symm)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [min_below_zero]
    simp
  · rw [below_top t hj, min_eq_left]
    · exact Finset.sum_congr rfl fun a _ => by simp [hj]
    · rw [← below_top s (le_max_right i k)]
      exact below_mono s (le_max_left i k)

end spectrumHocolim

end ComplementaryLemmas
