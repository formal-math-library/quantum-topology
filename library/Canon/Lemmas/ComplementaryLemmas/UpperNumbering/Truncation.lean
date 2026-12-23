/-
Herbrand's function as a sum over the group.
-/
import Canon.NumberTheory.LocalField.RamificationFiltration

/-!
# Herbrand's function as a sum over the group

Let a finite group `G` act on a discrete valuation ring `B`, with Artin's function `i`. For real
`u ≥ -1` an element `σ` lies in `G_u` exactly if `u + 1 ≤ i(σ)`, and Herbrand's function satisfies
`|G_0| (φ(u) + 1) = ∑ min(i(σ), u + 1)`.
-/

open MeasureTheory Set

namespace ComplementaryLemmas.UpperNumbering

/-- The minimum of a real number and an extended natural number, as a real number. -/
noncomputable def trunc (r : ℝ) (i : ℕ∞) : ℝ := if i = ⊤ then r else min i.toNat r

@[simp] theorem trunc_top (r : ℝ) : trunc r ⊤ = r := if_pos rfl

@[simp] theorem trunc_coe (r : ℝ) (n : ℕ) : trunc r n = min (n : ℝ) r := by
  rw [trunc, if_neg (ENat.natCast_ne_top n), ENat.toNat_natCast]

theorem trunc_le (r : ℝ) (i : ℕ∞) : trunc r i ≤ r := by
  cases i using ENat.recTopCoe with
  | top => rw [trunc_top]
  | coe n => rw [trunc_coe]; exact min_le_right _ _

theorem trunc_mono (r : ℝ) : Monotone (trunc r) := by
  intro i j h
  cases j using ENat.recTopCoe with
  | top => rw [trunc_top]; exact trunc_le r i
  | coe n =>
    lift i to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
    rw [trunc_coe, trunc_coe]
    exact min_le_min_right r (Nat.cast_le.2 (Nat.cast_le.1 h))

theorem trunc_nonneg {r : ℝ} (hr : 0 ≤ r) (i : ℕ∞) : 0 ≤ trunc r i := by
  cases i using ENat.recTopCoe with
  | top => rwa [trunc_top]
  | coe n => rw [trunc_coe]; exact le_min n.cast_nonneg hr

theorem trunc_le_trunc {r r' : ℝ} (h : r ≤ r') (i : ℕ∞) : trunc r i ≤ trunc r' i := by
  cases i using ENat.recTopCoe with
  | top => rwa [trunc_top, trunc_top]
  | coe n => rw [trunc_coe, trunc_coe]; exact min_le_min_left _ h

theorem continuous_trunc (i : ℕ∞) : Continuous fun r => trunc r i := by
  cases i using ENat.recTopCoe with
  | top => simpa only [trunc_top] using! continuous_id
  | coe n => simpa only [trunc_coe] using! continuous_const.min continuous_id

theorem trunc_min (r : ℝ) (i : ℕ∞) (n : ℕ) : trunc r (min i n) = trunc (min r n) i := by
  cases i using ENat.recTopCoe with
  | top => rw [min_eq_right le_top, trunc_coe, trunc_top, min_comm]
  | coe m =>
    rw [← Nat.mono_cast.map_min, trunc_coe, trunc_coe, Nat.cast_min, min_assoc, min_comm (n : ℝ)]

theorem ceil_le_iff {r : ℝ} {i : ℕ∞} : (⌈r⌉₊ : ℕ∞) ≤ i ↔ trunc r i = r := by
  cases i using ENat.recTopCoe with
  | top => simp
  | coe n => rw [trunc_coe, min_eq_right_iff, Nat.cast_le, Nat.ceil_le]

theorem trunc_one_eq_zero {i : ℕ∞} (h : trunc 1 i ≠ 1) : trunc 1 i = 0 := by
  cases i using ENat.recTopCoe with
  | top => exact absurd (trunc_top 1) h
  | coe n =>
    cases n with
    | zero => rw [trunc_coe, Nat.cast_zero, min_eq_left zero_le_one]
    | succ n =>
      rw [trunc_coe, Nat.cast_succ, min_eq_right (by linarith [n.cast_nonneg (α := ℝ)])] at h
      exact absurd rfl h

theorem integral_ite (i : ℕ∞) {u : ℝ} (hu : -1 ≤ u) :
    ∫ t in (0 : ℝ)..u, (if trunc (t + 1) i = t + 1 then 1 else 0 : ℝ) =
      trunc (u + 1) i - trunc 1 i := by
  have hI {P : ℝ → Prop} [DecidablePred P] {c : ℝ} (h : ∀ t, min 0 u < t → t ≤ max 0 u →
      (if P t then 1 else 0 : ℝ) = c) : ∫ t in (0 : ℝ)..u, (if P t then 1 else 0 : ℝ) = u * c := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => c)
      (ae_of_all _ fun t ht => h t ht.1 ht.2), intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  cases i using ENat.recTopCoe with
  | top =>
    rw [hI fun t _ _ => if_pos (trunc_top _), trunc_top, trunc_top, mul_one, add_sub_cancel_right]
  | coe n =>
    cases n with
    | zero =>
      rw [hI fun t ht _ => if_neg ?_, trunc_coe, trunc_coe, Nat.cast_zero,
        min_eq_left (by linarith), min_eq_left zero_le_one, mul_zero, sub_zero]
      rw [trunc_coe, min_eq_right_iff, Nat.cast_zero, not_le]
      linarith [(le_min neg_one_lt_zero.le hu).trans_lt ht]
    | succ n =>
      have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_add_left 1 n
      have hiff (t : ℝ) : trunc (t + 1) (n + 1 : ℕ) = t + 1 ↔ t ≤ n := by
        rw [trunc_coe, min_eq_right_iff, Nat.cast_succ, add_le_add_iff_right]
      rw [trunc_coe, trunc_coe, min_eq_right hn]
      rcases le_total (n : ℝ) u with h | h
      · rw [intervalIntegral.integral_congr (g := {t : ℝ | t ≤ n}.indicator fun _ => 1)
            fun t _ => if_congr (hiff t) rfl rfl,
          intervalIntegral.integral_indicator ⟨n.cast_nonneg, h⟩,
          min_eq_left (by push_cast; linarith)]
        simp
      · rw [hI fun t _ ht => if_pos ((hiff t).2 (ht.trans (max_le n.cast_nonneg h))), mul_one,
          min_eq_right (by push_cast; linarith), add_sub_cancel_right]

open IsDiscreteValuationRing IsLocalRing Ideal

variable (B : Type*) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {G : Type*} [Group G]
  [MulSemiringAction G B]

/-- Membership in the ramification groups in terms of Artin's function. -/
theorem mem_ramificationGroup_iff (σ : G) (n : ℤ) :
    σ ∈ ramificationGroup G (maximalIdeal B) n ↔ ((n + 1).toNat : ℕ∞) ≤ artinFun B σ := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible B
  rw [ramificationGroup, AddSubgroup.mem_inertia, artinFun, le_iInf_iff]
  refine forall_congr' fun b => ?_
  rw [Submodule.mem_toAddSubgroup, hϖ.maximalIdeal_eq, span_singleton_pow, mem_span_singleton,
    ← addVal_le_iff_dvd, hϖ.addVal_pow]

/-- `σ` lies in `G_t` exactly if `t + 1 ≤ i(σ)`. -/
theorem mem_lowerRamificationGroup_iff (σ : G) (t : ℝ) :
    σ ∈ lowerRamificationGroup G (maximalIdeal B) t ↔ trunc (t + 1) (artinFun B σ) = t + 1 := by
  rw [lowerRamificationGroup, mem_ramificationGroup_iff, ← ceil_le_iff, ← Int.ceil_toNat,
    Int.ceil_add_one]

/-- The order of a ramification group as a sum. -/
theorem natCard_lowerRamificationGroup [Fintype G] (t : ℝ) :
    (Nat.card (lowerRamificationGroup G (maximalIdeal B) t) : ℝ) =
      ∑ σ : G, if trunc (t + 1) (artinFun B σ) = t + 1 then 1 else 0 := by
  classical
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [mem_lowerRamificationGroup_iff]

/-- **Herbrand's function as a sum over the group.** -/
theorem sum_trunc_artinFun [Fintype G] {u : ℝ} (hu : -1 ≤ u) :
    ∑ σ : G, trunc (u + 1) (artinFun B σ) =
      Nat.card (ramificationGroup G (maximalIdeal B) 0) *
        (herbrandFun G (maximalIdeal B) u + 1) := by
  have h0 : lowerRamificationGroup G (maximalIdeal B) 0 =
      ramificationGroup G (maximalIdeal B) 0 := by rw [lowerRamificationGroup, Int.ceil_zero]
  have h1 : ∑ σ : G, trunc 1 (artinFun B σ) =
      Nat.card (ramificationGroup G (maximalIdeal B) 0) := by
    rw [← h0, natCard_lowerRamificationGroup]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [zero_add]
    split_ifs with h
    · exact h
    · exact trunc_one_eq_zero h
  have hc : (Nat.card (ramificationGroup G (maximalIdeal B) 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [herbrandFun, intervalIntegral.integral_div, mul_add, mul_div_cancel₀ _ hc, mul_one, ← h1]
  simp_rw [natCard_lowerRamificationGroup]
  rw [intervalIntegral.integral_finsetSum, ← Finset.sum_add_distrib]
  · exact Finset.sum_congr rfl fun σ _ => by rw [integral_ite _ hu, sub_add_cancel]
  · refine fun σ _ => Antitone.intervalIntegrable fun t t' ht => ?_
    simp only [← ceil_le_iff]
    split_ifs with h h' h'
    · exact le_rfl
    · exact absurd (le_trans (Nat.cast_le.2 (Nat.ceil_mono (add_le_add_left ht 1))) h) h'
    · exact zero_le_one
    · exact le_rfl

end ComplementaryLemmas.UpperNumbering
