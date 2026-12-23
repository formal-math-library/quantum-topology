/-
The band on the two sides of an edge leaving a corner.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Spots
import Canon.Lemmas.Combinatorics.FinePattern.Band.Strip

/-!
# The two sides of an edge in the band

An edge that leaves a corner cuts the band along a straight segment.  At each level strictly inside
the band the points a little later lie in the triangle of the fan after the edge and have weight on
its third vertex, and the points a little earlier in the one before it, also where the edge is the
side of a square.

## Main results

* `FinePattern.Collar.eventually_after_edge`: the side after the edge.
* `FinePattern.Collar.eventually_before_edge`: the side before it.
-/

noncomputable section

open Set Filter Topology
open AbstractSimplicialComplex (crossPoint)

namespace FinePattern.Collar

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X : Type} {b : X → V}
  {σ : Equiv.Perm X} (B : Collar G b σ) (x : X) {i : ℕ}

/-- A point of an edge that is in a set of vertices has its weights there. -/
theorem crossPoint_mem_weights {t : Finset V} {e : V × V} (h₁ : e.1 ∈ t) (h₂ : e.2 ∈ t) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : crossPoint r e ∈ weights t :=
  convex_weights t (single_mem_weights h₁) (single_mem_weights h₂) hr.1 (sub_nonneg.2 hr.2)
    (by ring)

/-- Between two crossed edges a level of the square lies on the segment between their points. -/
theorem exists_step_point (hi : i ≤ B.topSteps x) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Ioo (B.coord x ((i : ℝ), s)).1 (B.coord x (((i + 1 : ℕ) : ℝ), s)).1) :
    ∃ l ∈ Ioo (0 : ℝ) 1, B.square x (r, s) = (1 - l) • crossPoint (1 - s / 2) (B.edgeAt x i) +
      l • crossPoint (1 - s / 2) (B.edgeAt x (i + 1)) := by
  have hc : Continuous fun u : ℝ => (B.coord x (u, s)).1 :=
    continuous_fst.comp ((B.continuous_coord x).comp (continuous_id.prodMk continuous_const))
  obtain ⟨u, hu, hur⟩ := intermediate_value_Ioo (show (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) by simp)
    hc.continuousOn hr
  rw [Nat.cast_succ] at hu
  have hdom : (u, s) ∈ B.domain x :=
    ⟨⟨(Nat.cast_nonneg i).trans hu.1.le, hu.2.le.trans (by
      have : (i : ℝ) ≤ B.topSteps x := by exact_mod_cast hi
      linarith)⟩, hs.1.le, hs.2.le⟩
  refine ⟨u - i, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
  rw [show (r, s) = B.coord x (u, s) from Prod.ext hur.symm rfl, B.square_coord x hdom,
    B.cellPoint_step x hi s hu.1.le hu.2.le, B.cellPoint_natCast x (hi.trans (Nat.le_succ _)),
    B.cellPoint_natCast x (Nat.succ_le_succ hi)]

/-- Inside the band the crossings of a level follow each other forward. -/
theorem coord_lt_succ (i : ℕ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (B.coord x ((i : ℝ), s)).1 < (B.coord x (((i + 1 : ℕ) : ℝ), s)).1 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (B.turn_mono x (show (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) by simp)) (sub_nonneg.2 hs.2.le)
  have h₂ : s * ((i : ℝ) / (B.topSteps x + 1)) <
      s * (((i + 1 : ℕ) : ℝ) / (B.topSteps x + 1)) :=
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by simp) (by positivity)) hs.1
  simp only [coord]
  linarith

/-- Strictly between two points of edges a weight of either is positive. -/
theorem segment_apply_pos {e e' : V × V} {w : V} {a l : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hl : l ∈ Ioo (0 : ℝ) 1) (hw : w = e.1 ∨ w = e.2 ∨ w = e'.1 ∨ w = e'.2) :
    ((1 - l) • crossPoint a e + l • crossPoint a e') w ≠ 0 := by
  have h0 : ∀ f : V × V, 0 ≤ crossPoint a f w := fun f => by
    rw [AbstractSimplicialComplex.crossPoint_apply]
    split_ifs <;> linarith [ha.1, ha.2]
  have h1 : ∀ f : V × V, w = f.1 ∨ w = f.2 → 0 < crossPoint a f w := fun f hf => by
    rw [AbstractSimplicialComplex.crossPoint_apply]
    rcases hf with h | h <;> simp only [h, if_true] <;> split_ifs <;> linarith [ha.1, ha.2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hw with h | h | h | h
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hl.2) (h1 e (.inl h)))
      (mul_nonneg hl.1.le (h0 e'))).ne'
  · exact (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hl.2) (h1 e (.inr h)))
      (mul_nonneg hl.1.le (h0 e'))).ne'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hl.2.le) (h0 e))
      (mul_pos hl.1 (h1 e' (.inl h)))).ne'
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hl.2.le) (h0 e))
      (mul_pos hl.1 (h1 e' (.inr h)))).ne'

/-- A step of a square in a triangle, with weight on one of its crossed ends. -/
theorem step_mem_weights (hi : i ≤ B.topSteps x) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Ioo (B.coord x ((i : ℝ), s)).1 (B.coord x (((i + 1 : ℕ) : ℝ), s)).1)
    {p q w : V} (he : ∀ v : V, v = (B.edgeAt x i).1 ∨ v = (B.edgeAt x i).2 ∨
      v = (B.edgeAt x (i + 1)).1 ∨ v = (B.edgeAt x (i + 1)).2 → v ∈ ({p, q, w} : Finset V))
    (hw : w = (B.edgeAt x i).1 ∨ w = (B.edgeAt x i).2 ∨
      w = (B.edgeAt x (i + 1)).1 ∨ w = (B.edgeAt x (i + 1)).2) :
    B.square x (r, s) ∈ weights {p, q, w} ∧ B.square x (r, s) w ≠ 0 := by
  obtain ⟨l, hl, e⟩ := B.exists_step_point x hi hs hr
  have ha : 1 - s / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [e]
  refine ⟨convex_weights _ ?_ ?_ (sub_nonneg.2 hl.2.le) hl.1.le (by ring),
    segment_apply_pos ha hl hw⟩
  · exact crossPoint_mem_weights (he _ (.inl rfl)) (he _ (.inr (.inl rfl)))
      (Ioo_subset_Icc_self ha)
  · exact crossPoint_mem_weights (he _ (.inr (.inr (.inl rfl)))) (he _ (.inr (.inr (.inr rfl))))
      (Ioo_subset_Icc_self ha)

/-- The coordinate of an edge from the first corner at a level. -/
theorem coord_of_le_turnStep (hi : i ≤ B.turnStep x) (t : ℝ) :
    (B.coord x ((i : ℝ), t / 2)).1 = t * B.timeAt x i := by
  simp only [timeAt, coord, B.turn_natCast x i, if_pos hi]
  ring

/-- **Just after an edge at a corner** the band is in the next triangle of the fan. -/
theorem eventually_after_edge (hi : i ≤ B.turnStep x) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (t * B.timeAt x i),
      B.strip x (r, t / 2) ∈
          weights {b x, B.topVertex x i, (B.fan x).vertex (B.start x + i + 1)} ∧
        B.strip x (r, t / 2) ((B.fan x).vertex (B.start x + i + 1)) ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  have hiN : i ≤ B.topSteps x := hi.trans (B.turnStep_le_topSteps x)
  have hs : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlt := B.coord_lt_succ x i hs
  rw [B.coord_of_le_turnStep x hi] at hlt
  filter_upwards [Ioo_mem_nhdsGT hlt] with r hr
  have hmem : ∀ j : ℕ, j ≤ B.topSteps x + 1 →
      (B.coord x ((j : ℝ), t / 2)).1 ∈ Icc (0 : ℝ) 1 := fun j hj =>
    (B.coord_mapsTo x (B.mem_domain_natCast x hj (Ioo_subset_Icc_self hs))).1
  rw [← B.square_eq_strip x (z := (r, t / 2)) ⟨⟨?_, ?_⟩, Ioo_subset_Icc_self hs⟩]
  · refine B.step_mem_weights x hiN hs (by rw [B.coord_of_le_turnStep x hi]; exact hr) ?_ ?_
    all_goals rw [edgeAt, if_pos hi, edgeAt]
    · intro v
      split_ifs with h
      · rw [show B.topVertex x (i + 1) = (B.fan x).vertex (B.start x + i + 1) from if_pos h]
        rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [Nat.add_sub_cancel, ← (B.fan x).last,
          show (B.fan x).len = B.start x + i + 1 by simp only [turnStep] at hi h; omega]
        rintro (rfl | rfl | rfl | rfl) <;> simp
    · split_ifs with h
      · exact .inr (.inr (.inr (if_pos h).symm))
      · refine .inr (.inr (.inl ?_))
        rw [← (B.fan x).last,
          show (B.fan x).len = B.start x + i + 1 by simp only [turnStep] at hi h; omega]
  · exact ((B.coord_of_le_turnStep x hi t).symm ▸ (hmem i (hiN.trans (Nat.le_succ _))).1).trans
      hr.1.le
  · exact hr.2.le.trans (hmem (i + 1) (Nat.succ_le_succ hiN)).2

/-- **Just before an edge at a corner** the band is in the triangle of the fan before it, in the
square before if the edge is its side. -/
theorem eventually_before_edge (hi : i ≤ B.turnStep x) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[<] (t * B.timeAt x i),
      B.strip x (r, t / 2) ∈
          weights {b x, B.topVertex x i, (B.fan x).vertex (B.start x + i - 1)} ∧
        B.strip x (r, t / 2) ((B.fan x).vertex (B.start x + i - 1)) ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  have hiN : i ≤ B.topSteps x := hi.trans (B.turnStep_le_topSteps x)
  have hs : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- the square before
    rw [B.timeAt_zero, mul_zero]
    obtain ⟨x', rfl⟩ : ∃ x', σ x' = x := ⟨_, σ.apply_symm_apply x⟩
    obtain ⟨h₀', h₁'⟩ := B.start_mem x'
    have hN : B.topSteps x' = B.turnStep x' + (B.start (σ x') - 1) := rfl
    have hlt := B.coord_lt_succ x' (B.topSteps x') hs
    have h1 : (B.coord x' (((B.topSteps x' + 1 : ℕ) : ℝ), t / 2)).1 = 1 := by
      have h : B.turn x' ((B.topSteps x' + 1 : ℕ) : ℝ) = 1 := by
        rw [B.turn_natCast, if_neg (by omega)]
      simp only [coord, h]
      push_cast
      field_simp
      ring
    rw [h1] at hlt
    have h0 : 0 ≤ (B.coord x' ((B.topSteps x' : ℝ), t / 2)).1 :=
      (B.coord_mapsTo x' (B.mem_domain_natCast x' (Nat.le_succ _) (Ioo_subset_Icc_self hs))).1.1
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hlt)] with r hr
    rw [B.strip_of_mem (σ x') (n := -1) (z := (r, t / 2))
      ⟨by push_cast; linarith [hr.1], by push_cast; linarith [hr.2]⟩ (Ioo_subset_Icc_self hs)]
    rw [zpow_neg_one, show σ⁻¹ (σ x') = x' from σ.symm_apply_apply x', Int.cast_neg, Int.cast_one,
      sub_neg_eq_add]
    refine B.step_mem_weights x' le_rfl hs ⟨by linarith [hr.1], by
      rw [h1]; linarith [hr.2]⟩ ?_ ?_
    all_goals
      rw [edgeAt, edgeAt, if_neg (show ¬ B.topSteps x' + 1 ≤ B.turnStep x' by omega),
        Nat.add_sub_cancel, B.topVertex_of_ge x' (B.turnStep_le_topSteps x'),
        show 1 + (B.topSteps x' - B.turnStep x') = B.start (σ x') by omega, add_zero]
    all_goals split_ifs with h
    · intro v
      rw [show B.topVertex (σ x') 0 = (B.fan (σ x')).vertex (B.start (σ x')) from if_pos hi]
      rw [show B.start (σ x') - 1 = 0 by omega, (B.fan (σ x')).first, σ.symm_apply_apply]
      rintro (rfl | rfl | rfl | rfl) <;> simp
    · intro v
      rw [show B.topVertex (σ x') 0 = (B.fan (σ x')).vertex (B.start (σ x')) from if_pos hi,
        B.topVertex_of_ge x' (i := B.topSteps x' - 1) (by omega),
        show 1 + (B.topSteps x' - 1 - B.turnStep x') = B.start (σ x') - 1 by omega]
      rintro (rfl | rfl | rfl | rfl) <;> simp
    · refine .inl ?_
      rw [show B.start (σ x') - 1 = 0 by omega, (B.fan (σ x')).first, σ.symm_apply_apply]
    · refine .inr (.inl ?_)
      rw [B.topVertex_of_ge x' (i := B.topSteps x' - 1) (by omega),
        show 1 + (B.topSteps x' - 1 - B.turnStep x') = B.start (σ x') - 1 by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hlt := B.coord_lt_succ x k hs
    rw [B.coord_of_le_turnStep x hi] at hlt
    have hmem : ∀ j : ℕ, j ≤ B.topSteps x + 1 →
        (B.coord x ((j : ℝ), t / 2)).1 ∈ Icc (0 : ℝ) 1 := fun j hj =>
      (B.coord_mapsTo x (B.mem_domain_natCast x hj (Ioo_subset_Icc_self hs))).1
    filter_upwards [Ioo_mem_nhdsLT hlt] with r hr
    rw [← B.square_eq_strip x (z := (r, t / 2)) ⟨⟨?_, ?_⟩, Ioo_subset_Icc_self hs⟩]
    · refine B.step_mem_weights x (Nat.le_of_succ_le hiN) hs
        (by rw [B.coord_of_le_turnStep x hi]; exact hr) ?_ ?_
      all_goals
        rw [edgeAt, if_pos (show k ≤ B.turnStep x by omega), edgeAt, if_pos hi,
          show B.topVertex x k = (B.fan x).vertex (B.start x + (k + 1) - 1) from
            (if_pos (show k ≤ B.turnStep x by omega)).trans (congrArg _ (by omega))]
      · rintro v (rfl | rfl | rfl | rfl) <;> simp
      · exact .inr (.inl rfl)
    · exact (hmem k (by omega)).1.trans hr.1.le
    · exact hr.2.le.trans
        (((B.coord_of_le_turnStep x hi t).symm ▸ (hmem (k + 1) (by omega)).2))

end FinePattern.Collar

end
