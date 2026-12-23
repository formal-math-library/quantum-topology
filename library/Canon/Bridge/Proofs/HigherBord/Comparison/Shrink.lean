import Canon.Bridge.Proofs.HigherBord.Comparison.Room
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shrinking the intervals of a family of bordisms

The inner end points of the intervals move into the intervals by multiples of a gap which is small
against all lengths.  The box stays, the family stays a family, and at the full parameter it
becomes roomy.

## Main definitions

* `HigherBord.FamilyMember.gap`: the gap in a direction.
* `HigherBord.FamilyMember.shrink`: the shrinking.
-/

open Set Filter
open scoped Topology

namespace HigherBord

variable {n d m : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P]

namespace FamilyMember

/-- A positive number which is small against the lengths of the intervals in direction `i`. -/
noncomputable def gap (μ : FamilyMember d m k) (i : Fin d) : ℝ :=
  (2 * ((k i : ℝ) + 1) * ∑ j, (μ.hi i j - μ.lo i j)⁻¹)⁻¹

/-- The intervals moved into themselves: the `j`-th left end point by `j` gaps and the `j`-th
right one by `k - j`, times the smooth transition of the parameter. -/
noncomputable def shrink (θ : ℝ) (μ : FamilyMember d m k) : FamilyMember d m k where
  lo i j := μ.lo i j + Real.smoothTransition θ * ((j : ℕ) * μ.gap i)
  hi i j := μ.hi i j - Real.smoothTransition θ * (((k i : ℝ) - (j : ℕ)) * μ.gap i)
  part := μ.part

/-- Nothing moves at the parameter zero. -/
theorem shrink_zero (μ : FamilyMember d m k) : μ.shrink 0 = μ := by
  ext <;> simp [shrink, Real.smoothTransition.zero]

variable {μ : FamilyMember d m k} (h : ∀ i j, μ.lo i j < μ.hi i j)

include h

theorem gap_pos (i : Fin d) : 0 < μ.gap i :=
  inv_pos.2 (mul_pos (by positivity)
    (Finset.sum_pos (fun j _ ↦ inv_pos.2 (sub_pos.2 (h i j))) Finset.univ_nonempty))

theorem two_mul_gap_le (i : Fin d) (j : Fin (k i + 1)) :
    2 * ((k i : ℝ) + 1) * μ.gap i ≤ μ.hi i j - μ.lo i j := by
  have hpos := sub_pos.2 (h i j)
  have hle : (μ.hi i j - μ.lo i j)⁻¹ ≤ ∑ j', (μ.hi i j' - μ.lo i j')⁻¹ :=
    Finset.single_le_sum (f := fun j' ↦ (μ.hi i j' - μ.lo i j')⁻¹)
      (fun j' _ ↦ (inv_pos.2 (sub_pos.2 (h i j'))).le) (Finset.mem_univ j)
  have hS := (inv_pos.2 hpos).trans_le hle
  rw [gap, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact (inv_le_comm₀ hS hpos).2 hle

theorem lo_le_shrink_lo (θ : ℝ) (i : Fin d) (j : Fin (k i + 1)) :
    μ.lo i j ≤ (μ.shrink θ).lo i j :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (gap_pos h i).le))

theorem shrink_hi_le_hi (θ : ℝ) (i : Fin d) (j : Fin (k i + 1)) :
    (μ.shrink θ).hi i j ≤ μ.hi i j :=
  sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (sub_nonneg.2 (by exact_mod_cast Nat.lt_succ_iff.1 j.2)) (gap_pos h i).le))

theorem shrink_lo_lt_hi (θ : ℝ) (i : Fin d) (j : Fin (k i + 1)) :
    (μ.shrink θ).lo i j < (μ.shrink θ).hi i j := by
  have hg := gap_pos h i
  have h1 := two_mul_gap_le h i j
  have hk : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
  have hψ := Real.smoothTransition.le_one θ
  have h2 : Real.smoothTransition θ * ((k i : ℝ) * μ.gap i) ≤ (k i : ℝ) * μ.gap i :=
    mul_le_of_le_one_left (by positivity) hψ
  simp only [shrink]
  nlinarith [h1, h2, hg, mul_nonneg hk hg.le]

end FamilyMember

open FamilyMember

/-- The gap of a family varies continuously. -/
theorem ParamFamily.continuous_gap (F : ParamFamily n d m k P) (i : Fin d) :
    Continuous fun s ↦ (F.member s).gap i :=
  (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    ((F.grid.hi i j).continuous.sub (F.grid.lo i j).continuous).inv₀ fun s ↦
      (sub_pos.2 (F.grid.lo_lt_hi i j s)).ne')).inv₀
    fun s ↦ (inv_pos.1 (gap_pos (μ := F.member s) (fun i j ↦ F.grid.lo_lt_hi i j s) i)).ne'

/-- Shrinking keeps families. -/
theorem IsMemberFamily.shrink {v : P → FamilyMember d m k} (hv : IsMemberFamily n v)
    (θ : C(P, ℝ)) : IsMemberFamily n fun s ↦ (v s).shrink (θ s) := by
  obtain ⟨F, rfl⟩ := hv
  have hlt : ∀ s i j, (F.member s).lo i j < (F.member s).hi i j := fun s i j ↦
    F.grid.lo_lt_hi i j s
  have hgap := F.continuous_gap
  have hψ : Continuous fun s ↦ Real.smoothTransition (θ s) :=
    Real.smoothTransition.continuous.comp θ.continuous
  let I : ParamGrid k P :=
    { lo := fun i j ↦ ⟨fun s ↦ ((F.member s).shrink (θ s)).lo i j,
        (F.grid.lo i j).continuous.add (hψ.mul (continuous_const.mul (hgap i)))⟩
      hi := fun i j ↦ ⟨fun s ↦ ((F.member s).shrink (θ s)).hi i j,
        (F.grid.hi i j).continuous.sub (hψ.mul (continuous_const.mul (hgap i)))⟩
      lo_lt_hi := fun i j s ↦ shrink_lo_lt_hi (hlt s) (θ s) i j
      monotone_lo := fun i s j j' hj ↦
        add_le_add (F.grid.monotone_lo i s hj) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (gap_pos (hlt s) i).le)
          (Real.smoothTransition.nonneg _))
      monotone_hi := fun i s j j' hj ↦
        sub_le_sub (F.grid.monotone_hi i s hj) (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj) _)
            (gap_pos (hlt s) i).le) (Real.smoothTransition.nonneg _)) }
  have hbox : I.box = F.grid.box := by
    ext q
    simp [ParamGrid.box, I, FamilyMember.shrink, ParamFamily.member]
  refine ⟨⟨I, F.part, fun β ↦ ?_, F.disjoint⟩, rfl⟩
  obtain ⟨N, hN⟩ := F.isFamily β
  refine ⟨N, { hN with
    mem_box := fun p hp ↦ hbox ▸ hN.mem_box p hp
    isClosed := fun p hp hb ↦ hN.isClosed p hp (hbox ▸ hb)
    submersive := fun p hp i j hj ↦ hN.submersive p hp i j
      ⟨(lo_le_shrink_lo (hlt p.2) (θ p.2) i j).trans hj.1,
        hj.2.trans (shrink_hi_le_hi (hlt p.2) (θ p.2) i j)⟩ }⟩

/-- A family becomes roomy at the full parameter. -/
theorem IsMemberFamily.isRoomyFamily_shrink_one {v : P → FamilyMember d m k}
    (hv : IsMemberFamily n v) : IsRoomyFamily fun s ↦ (v s).shrink 1 := by
  obtain ⟨F, rfl⟩ := hv
  have hlt : ∀ s i j, (F.member s).lo i j < (F.member s).hi i j := fun s i j ↦
    F.grid.lo_lt_hi i j s
  refine ⟨fun s i ↦ ⟨fun j j' hj ↦ ?_, fun j j' hj ↦ ?_⟩, fun s₀ ↦ ?_⟩
  · have h1 := F.grid.monotone_lo i s hj.le
    have h2 : ((j : ℕ) : ℝ) < ((j' : ℕ) : ℝ) := by exact_mod_cast hj
    have h3 := mul_lt_mul_of_pos_right h2 (gap_pos (hlt s) i)
    simp only [FamilyMember.shrink, Real.smoothTransition.one, one_mul, ParamFamily.member] at *
    linarith
  · have h1 := F.grid.monotone_hi i s hj.le
    have h2 : (k i : ℝ) - ((j' : ℕ) : ℝ) < (k i : ℝ) - ((j : ℕ) : ℝ) :=
      sub_lt_sub_left (by exact_mod_cast hj) _
    have h3 := mul_lt_mul_of_pos_right h2 (gap_pos (hlt s) i)
    simp only [FamilyMember.shrink, Real.smoothTransition.one, one_mul, ParamFamily.member] at *
    linarith
  · obtain ⟨δ, hδ, hev⟩ : ∃ δ > 0, ∀ᶠ s in 𝓝 s₀, ∀ i, δ ≤ (F.member s).gap i := by
      rcases isEmpty_or_nonempty (Fin d) with h | h
      · exact ⟨1, one_pos, Eventually.of_forall fun _ i ↦ isEmptyElim i⟩
      · refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (F.member s₀).gap i) / 2,
          half_pos ((Finset.lt_inf'_iff _).2 fun i _ ↦ gap_pos (hlt s₀) i),
          eventually_all.2 fun i ↦ ?_⟩
        have hc := (F.continuous_gap i).continuousAt (x := s₀)
        refine (continuousAt_const.eventually_lt hc ?_).mono fun _ h ↦ h.le
        exact (half_lt_self ((Finset.lt_inf'_iff _).2 fun i _ ↦ gap_pos (hlt s₀) i)).trans_le
          (Finset.inf'_le _ (Finset.mem_univ i))
    refine ⟨δ, hδ, hev.mono fun s hs β e he i j hj ↦ ?_⟩
    obtain ⟨N, hN⟩ := F.isFamily β
    have hbox := hN.mem_box (e, s) he i
    refine hN.submersive (e, s) he i j ⟨?_, ?_⟩
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact hbox.1.le
      · have h1 : (1 : ℝ) ≤ (j : ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ hj0 (Fin.ext h)
        have := hj.1
        simp only [FamilyMember.shrink, Real.smoothTransition.one, one_mul] at this
        show (F.member s).lo i j ≤ e.2 i
        linarith [hs i, mul_le_mul_of_nonneg_right h1 (gap_pos (hlt s) i).le]
    · rcases eq_or_ne j (Fin.last (k i)) with rfl | hjk
      · exact hbox.2.le
      · have h1 : (1 : ℝ) ≤ (k i : ℝ) - (j : ℕ) := by
          have : (j : ℕ) + 1 ≤ k i := lt_of_le_of_ne (Nat.lt_succ_iff.1 j.2) fun h ↦
            hjk (Fin.ext h)
          linarith [show ((j : ℕ) : ℝ) + 1 ≤ k i by exact_mod_cast this]
        have := hj.2
        simp only [FamilyMember.shrink, Real.smoothTransition.one, one_mul] at this
        show e.2 i ≤ (F.member s).hi i j
        linarith [hs i, mul_le_mul_of_nonneg_right h1 (gap_pos (hlt s) i).le]

/-- Shrinking keeps roomy families roomy. -/
theorem IsMemberFamily.isRoomyFamily_shrink {v : P → FamilyMember d m k}
    (hv : IsMemberFamily n v) (hr : IsRoomyFamily v) (θ : P → ℝ) :
    IsRoomyFamily fun s ↦ (v s).shrink (θ s) := by
  obtain ⟨F, rfl⟩ := hv
  have hlt : ∀ s i j, (F.member s).lo i j < (F.member s).hi i j := fun s i j ↦
    F.grid.lo_lt_hi i j s
  refine ⟨fun s i ↦ ⟨fun j j' hj ↦ ?_, fun j j' hj ↦ ?_⟩, fun s₀ ↦ ?_⟩
  · exact add_lt_add_of_lt_of_le ((hr.1 s i).1 hj) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) (gap_pos (hlt s) i).le)
      (Real.smoothTransition.nonneg _))
  · exact (sub_lt_sub_right ((hr.1 s i).2 hj) _).trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sub_le_sub_left (by exact_mod_cast hj.le) _)
          (gap_pos (hlt s) i).le) (Real.smoothTransition.nonneg _)) _)
  · obtain ⟨δ, hδ, hev⟩ := hr.2 s₀
    refine ⟨δ, hδ, hev.mono fun s hs β e he i j hj ↦ hs β e he i j ⟨?_, ?_⟩⟩
    · exact (sub_le_sub_right (lo_le_shrink_lo (hlt s) (θ s) i j) δ).trans hj.1
    · exact hj.2.trans (add_le_add_left (shrink_hi_le_hi (hlt s) (θ s) i j) δ)

end HigherBord
