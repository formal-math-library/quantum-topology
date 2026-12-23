/-
Changes of the times of the sides of a polygon come from changes of the square.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Transition

/-!
# Changes of the times of the sides of a polygon

Piecewise-linear changes of the times of the sides of a polygon come from a piecewise-linear map of
the square onto itself.

## Main results

* `BordismPresentation.StringNets.exists_sideChange`: the map of the square.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet

/-- Changes of the time on the parts of an interval make one on the interval. -/
theorem exists_isPLTimeChange_parts {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : ∀ j, IsPLTimeChange (η j)) :
    ∃ ρ, IsPLTimeChange ρ ∧
      ∀ j : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, ρ ((j + t) / n) = (j + η j t) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let c : ℝ → ℝ := fun y => max 0 (min 1 y)
  have hc : ∀ y, c y ∈ Icc (0 : ℝ) 1 := fun y => ⟨le_max_left _ _, by simp [c]⟩
  have hcmono : Monotone c := fun y z h => by simp only [c]; gcongr
  let ρ : ℝ → ℝ := fun x => (∑ j, η j (c (n * x - j))) / n
  have hval : ∀ j : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, ρ ((j + t) / n) = (j + η j t) / n := by
    intro i t ht
    have h1 : ∀ j : Fin n, η j (c (n * ((i + t) / n) - j)) =
        (if j < i then 1 else 0) + if j = i then η i t else 0 := fun j => by
      rw [mul_div_cancel₀ _ hn0.ne']
      rcases lt_trichotomy j i with h | rfl | h
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [if_pos h, if_neg h.ne, add_zero, show c (i + t - j) = 1 from by
          simp only [c]
          rw [min_eq_left (by linarith [ht.1]), max_eq_right zero_le_one], (hη j).one]
      · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, add_sub_cancel_left]
        simp [c, ht.1, ht.2]
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [if_neg h.not_gt, if_neg h.ne', add_zero, show c (i + t - j) = 0 from
          max_eq_left ((min_le_right _ _).trans (by linarith [ht.2])), (hη j).zero]
    simp only [ρ, h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hpart : ∀ x ∈ Ico (0 : ℝ) 1, ∃ j : Fin n, ∃ t ∈ Ico (0 : ℝ) 1, x = (j + t) / n :=
    fun x hx => exists_part_time hn hx
  have hmono : StrictMonoOn ρ (Icc 0 1) := fun x hx y hy hxy => by
    obtain ⟨i, t, ht, rfl⟩ := hpart x ⟨hx.1, hxy.trans_le hy.2⟩
    have h1 : ∀ j : Fin n, c (n * ((i + t) / n) - j) ≤ c (n * y - j) := fun j =>
      hcmono (by gcongr)
    refine div_lt_div_of_pos_right (Finset.sum_lt_sum
      (fun j _ => (hη j).strictMonoOn.monotoneOn (hc _) (hc _) (h1 j))
      ⟨i, Finset.mem_univ i, (hη i).strictMonoOn (hc _) (hc _) ?_⟩) hn0
    rw [mul_div_cancel₀ _ hn0.ne', add_sub_cancel_left]
    have h2 : t < n * y - i := by
      rw [div_lt_iff₀ hn0] at hxy
      linarith
    simp only [c]
    rw [min_eq_right ht.2.le, max_eq_right ht.1]
    exact lt_max_of_lt_right (lt_min ht.2 h2)
  refine ⟨ρ, ⟨hmono, ?_, ?_, ?_, ?_⟩, hval⟩
  · have := hval ⟨0, hn⟩ 0 ⟨le_rfl, zero_le_one⟩
    simpa [(hη _).zero] using this
  · have := hval ⟨n - 1, by omega⟩ 1 ⟨zero_le_one, le_rfl⟩
    have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
    simpa [(hη _).one, e, hn0.ne'] using this
  · refine Continuous.continuousOn ((continuous_finsetSum _ fun j _ =>
      (hη j).continuousOn.comp_continuous (by fun_prop) fun x => hc _).div_const _)
  · choose B hB h using fun j => (hη j).exists_breaks
    refine ⟨⋃ j : Fin n, (fun b => (j + b) / n) '' (B j ∪ {1}), finite_iUnion fun j =>
      ((hB j).union (finite_singleton _)).image _, fun x y hx hxy hy hb => ?_⟩
    obtain ⟨i, t, ht, rfl⟩ := hpart x ⟨hx, hxy.trans_le hy⟩
    rw [div_lt_iff₀ hn0] at hxy
    have hy1 : n * y - i ≤ 1 := by
      by_contra! hc
      refine hb _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ (.inr rfl)⟩) ⟨?_, ?_⟩
      · gcongr
        exact ht.2
      · rw [div_lt_iff₀ hn0]
        linarith
    obtain ⟨a, m, h⟩ := h i t (n * y - i) ht.1 (by linarith) hy1 fun b hbB hbI => by
      refine hb _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ (.inl hbB)⟩) ⟨?_, ?_⟩
      · gcongr
        exact hbI.1
      · rw [div_lt_iff₀ hn0]
        linarith [hbI.2]
    refine ⟨(i + a - i * m) / n, m, fun z hz => ?_⟩
    have h1 : n * z - i ∈ Icc t (n * y - i) := by
      constructor
      · have := (div_le_iff₀ hn0).1 hz.1
        linarith
      · have := mul_le_mul_of_nonneg_left hz.2 hn0.le
        linarith
    have := hval i (n * z - i) ⟨ht.1.trans h1.1, h1.2.trans hy1⟩
    rw [add_sub_cancel, mul_div_cancel_left₀ _ hn0.ne', h _ h1] at this
    rw [this]
    field_simp
    ring

/-- **Changes of the times of the sides of a polygon** come from a map of the square. -/
theorem exists_sideChange {n : ℕ} (hn : 0 < n) {η : Fin n → ℝ → ℝ}
    (hη : ∀ j, IsPLTimeChange (η j)) :
    ∃ κ : ℂ → ℂ, Continuous κ ∧ Function.Injective κ ∧ κ '' unitSquare = unitSquare ∧
      κ '' openUnitSquare = openUnitSquare ∧
      (∀ z, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) κ z) ∧
      (∃ A : Finset (ℂ →ᵃ[ℝ] ℂ), ∀ z, ∃ a ∈ A, κ z = a z) ∧
      ∀ j : Fin n, ∀ t ∈ Icc (0 : ℝ) 1, κ (rim ((j + t) / n)) = rim ((j + η j t) / n) := by
  obtain ⟨ρ, hρ, hval⟩ := exists_isPLTimeChange_parts hn hη
  obtain ⟨B, hB, hstraight⟩ := hρ.exists_breaks
  have hmem : ∀ x ∈ Ico (0 : ℝ) 1, ρ x ∈ Ico (0 : ℝ) 1 := fun x hx => by
    rw [← hρ.zero, ← hρ.one]
    exact ⟨hρ.strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ (Ico_subset_Icc_self hx) hx.1,
      hρ.strictMonoOn (Ico_subset_Icc_self hx) ⟨zero_le_one, le_rfl⟩ hx.2⟩
  have hsurj : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → ∀ v ∈ Ico (ρ x) (ρ y), ∃ z ∈ Ico x y, ρ z = v :=
    fun x y hx hxy hy v hv => intermediate_value_Ico hxy.le
      (hρ.continuousOn.mono (Icc_subset_Icc hx hy)) hv
  -- the marks: the corners, the breaks and what becomes a corner
  let T : Set ℝ := {x | x ∈ Ico (0 : ℝ) 1 ∧
    ((∃ m : Fin 4, x = (m.1 : ℝ) / 4) ∨ x ∈ B ∨ ∃ m : Fin 4, ρ x = (m.1 : ℝ) / 4)}
  have hm4 : ∀ m : Fin 4, (m.1 : ℝ) / 4 ∈ Ico (0 : ℝ) 1 := fun m => by
    have h : (m.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast m.2
    exact ⟨by positivity, by linarith⟩
  have hT : T.Finite := by
    have hfin : (Ico (0 : ℝ) 1 ∩ ρ ⁻¹' range fun m : Fin 4 => (m.1 : ℝ) / 4).Finite :=
      Set.Finite.of_finite_image (f := ρ) ((finite_range _).subset (by
        rintro _ ⟨x, hx, rfl⟩; exact hx.2))
        (hρ.strictMonoOn.injOn.mono (inter_subset_left.trans Ico_subset_Icc_self))
    refine ((finite_range fun m : Fin 4 => (m.1 : ℝ) / 4).union (hB.union hfin)).subset ?_
    rintro x ⟨hx, ⟨m, hm⟩ | h | ⟨m, hm⟩⟩
    · exact .inl ⟨m, hm.symm⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hx, m, hm.symm⟩)
  obtain ⟨κ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_squareChange (γ := fun x => rim (ρ x)) hT
    (fun x hx => hx.1) (fun m => ⟨hm4 m, .inl ⟨m, rfl⟩⟩)
    (fun x hx y hy h => hρ.strictMonoOn.injOn (Ico_subset_Icc_self hx.1)
      (Ico_subset_Icc_self hy.1) (rim_injOn (hmem x hx.1) (hmem y hy.1) h))
    (by rw [hρ.zero, hρ.one]; norm_num [rim])
    (fun m => by
      obtain ⟨x, hx, e⟩ := hsurj 0 1 le_rfl one_pos le_rfl ((m.1 : ℝ) / 4)
        (by rw [hρ.zero, hρ.one]; exact hm4 m)
      exact ⟨x, ⟨hx, .inr (.inr ⟨m, e⟩)⟩, by rw [e]⟩)
    fun x hx u hxu hu1 humin => by
      obtain ⟨m, hm⟩ := exists_quarter (hmem x hx.1)
      have hxI : x ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hx.1
      have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hxI.1.trans hxu.le, hu1⟩
      have hlt := hρ.strictMonoOn hxI huI hxu
      have hum : ρ u ≤ ((m.1 : ℝ) + 1) / 4 := by
        by_contra! hc
        obtain ⟨y, hy, e⟩ := hsurj x u hxI.1 hxu hu1 _ ⟨hm.2.le, hc⟩
        have hy1 : y < 1 := hy.2.trans_le hu1
        have hxy : x < y := hy.1.lt_of_ne (by rintro rfl; exact hm.2.ne e)
        have hm1 : m.1 + 1 < 4 := by
          have h := (hmem y ⟨hxI.1.trans hy.1, hy1⟩).2
          rw [e, div_lt_one (by norm_num)] at h
          exact_mod_cast h
        exact (humin y ⟨⟨hxI.1.trans hy.1, hy1⟩, .inr (.inr ⟨⟨m.1 + 1, hm1⟩, by simpa using e⟩)⟩
          hxy).not_gt hy.2
      refine ⟨⟨m, ρ x, ρ u, hm.1, hlt, hum, rfl, rfl⟩, fun w hw => ?_⟩
      obtain ⟨c, k, h⟩ := hstraight x u hxI.1 hxu hu1 fun b hb hbI =>
        (humin b ⟨⟨hxI.1.trans hbI.1.le, hbI.2.trans_le hu1⟩, .inr (.inl hb)⟩ hbI.1).not_gt hbI.2
      rw [← rim_lineMap m ⟨hm.1, hm.2.le⟩ ⟨hm.1.trans hlt.le, hum⟩ hw,
        h _ ((convex_Icc _ _).lineMap_mem (left_mem_Icc.2 hxu.le) (right_mem_Icc.2 hxu.le) hw),
        h x (left_mem_Icc.2 hxu.le), h u (right_mem_Icc.2 hxu.le)]
      congr 1
      simp only [AffineMap.lineMap_apply_ring']
      ring
  refine ⟨κ, h1, h2, h3, h4, h5, h6, fun j t ht => ?_⟩
  rw [← hval j t ht]
  simpa using h7 _ (side_time_mem j ht) 1 zero_le_one

end BordismPresentation.StringNets
