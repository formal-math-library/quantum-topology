import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Small smooth functions on an open set

Below every positive continuous function on an open subset of a finite-dimensional space there is
a smooth function on the whole space that is positive on the open set and whose derivative is
bounded there by the same function.

## Main results

* `CobordismProgram.Fold.exists_contDiff_small`: such a function.
-/

open Set Filter
open scoped Topology NNReal ContDiff

namespace CobordismProgram.Fold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open set is covered by a sequence of nonnegative smooth functions with compact supports
inside it. -/
private theorem exists_bumps {W : Set E} (hW : IsOpen W) :
    ∃ g : ℕ → E → ℝ, (∀ n, tsupport (g n) ⊆ W) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n x, 0 ≤ g n x) ∧ ∀ x ∈ W, ∃ n, 0 < g n x := by
  let ι := {f : E → ℝ //
    tsupport f ⊆ W ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧ ∀ x, 0 ≤ f x}
  have hcov : ⋃ f : ι, {x | 0 < f.1 x} = W := by
    refine Subset.antisymm (iUnion_subset fun f x hx => f.2.1 (subset_tsupport _ hx.ne')) ?_
    intro x hx
    obtain ⟨f, hfs, hfc, hfd, hfr, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (hW.mem_nhds hx)
    exact mem_iUnion.2 ⟨⟨f, hfs, hfc, hfd, fun y => (hfr (mem_range_self y)).1⟩,
      show 0 < f x by rw [hfx]; exact one_pos⟩
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun f : ι => {x | 0 < f.1 x})
    fun f => isOpen_lt continuous_const f.2.2.2.1.continuous
  let z : ι :=
    ⟨fun _ => 0, by simp [tsupport], HasCompactSupport.zero, contDiff_const, fun _ => le_rfl⟩
  obtain ⟨g, hg⟩ := (hT.insert z).exists_eq_range (insert_nonempty _ _)
  refine ⟨fun n => (g n).1, fun n => (g n).2.1, fun n => (g n).2.2.1, fun n => (g n).2.2.2.1,
    fun n => (g n).2.2.2.2, fun x hx => ?_⟩
  rw [← hcov, ← hTU] at hx
  obtain ⟨f, hf, hfx⟩ := mem_iUnion₂.1 hx
  obtain ⟨n, rfl⟩ : f ∈ range g := hg ▸ mem_insert_of_mem _ hf
  exact ⟨n, hfx⟩

/-- Below a function that is continuous and positive on an open set there is a smooth function,
positive on the set, whose derivative is bounded by it there as well. -/
theorem exists_contDiff_small {W : Set E} (hW : IsOpen W) {ε : E → ℝ} (hε : ContinuousOn ε W)
    (hpos : ∀ x ∈ W, 0 < ε x) :
    ∃ η : E → ℝ, ContDiff ℝ ∞ η ∧ (∀ x ∈ W, 0 < η x) ∧
      ∀ x ∈ W, η x ≤ ε x ∧ ‖fderiv ℝ η x‖ ≤ ε x := by
  obtain ⟨g, gs, gc, gd, gp, gW⟩ := exists_bumps hW
  have hm : ∀ n, ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ y ∈ tsupport (g n), m ≤ ε y := by
    intro n
    rcases (tsupport (g n)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, le_rfl, by simp [h]⟩
    · obtain ⟨y, hy, hmin⟩ := (gc n).exists_isMinOn h (hε.mono (gs n))
      exact ⟨min 1 (ε y), lt_min one_pos (hpos y (gs n hy)), min_le_left _ _,
        fun z hz => (min_le_right _ _).trans (hmin hz)⟩
  choose m mpos m1 mle using hm
  obtain ⟨δ, δpos, c, δc, hc1⟩ :
      ∃ δ : ℕ → ℝ≥0, (∀ i, 0 < δ i) ∧ ∃ c, HasSum δ c ∧ c < 1 :=
    NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hr : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ i ≤ max n 1, ∀ x, ‖iteratedFDeriv ℝ i (r • g n) x‖ ≤ δ n * m n := by
    intro n
    have hR : ∀ i : ℕ, ∃ R, ∀ x, ‖iteratedFDeriv ℝ i (g n) x‖ ≤ R := fun i =>
      let ⟨R, hR⟩ := ((gd n).continuous_iteratedFDeriv (mod_cast le_top)).norm
        |>.bddAbove_range_of_hasCompactSupport
          (((gc n).iteratedFDeriv i).comp_left norm_zero)
      ⟨R, fun x => hR (mem_range_self _)⟩
    choose R hR using hR
    let M := ((Finset.range (max n 1 + 1)).sup' ⟨0, by simp⟩ R) ⊔ 1
    have hM : 0 < M := lt_of_lt_of_le one_pos le_sup_right
    have hpos' : 0 < (δ n : ℝ) * m n := mul_pos (δpos n) (mpos n)
    refine ⟨δ n * m n / M, div_pos hpos' hM, fun i hi x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply ((gd n).contDiffAt.of_le (mod_cast le_top)), norm_smul,
      Real.norm_of_nonneg (div_pos hpos' hM).le]
    calc δ n * m n / M * ‖iteratedFDeriv ℝ i (g n) x‖ ≤ δ n * m n / M * M :=
          mul_le_mul_of_nonneg_left ((hR i x).trans (le_sup_of_le_left (Finset.le_sup' R
            (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))) (div_pos hpos' hM).le
      _ = δ n * m n := div_mul_cancel₀ _ hM.ne'
  choose r rpos hr using hr
  let f : ℕ → E → ℝ := fun n => r n • g n
  have fd : ∀ n, ContDiff ℝ ∞ (f n) := fun n => (gd n).const_smul (r n)
  have δsum : Summable fun n => (δ n : ℝ) := (NNReal.hasSum_coe.2 δc).summable
  have hle1 : ∀ n, (δ n : ℝ) * m n ≤ δ n := fun n =>
    mul_le_of_le_one_right (δ n).2 (m1 n)
  have f0 : ∀ n x, ‖f n x‖ ≤ δ n * m n := fun n x => by
    simpa only [norm_iteratedFDeriv_zero] using hr n 0 (Nat.zero_le _) x
  have f1 : ∀ n x, ‖fderiv ℝ (f n) x‖ ≤ δ n * m n := fun n x => by
    simpa only [norm_iteratedFDeriv_one] using hr n 1 (le_max_right _ _) x
  have Sf : ∀ x, Summable fun n => f n x := fun x =>
    Summable.of_norm_bounded δsum fun n => (f0 n x).trans (hle1 n)
  have bound : ∀ x ∈ W, ∀ n {u : ℝ}, u ≤ δ n * m n → (x ∉ tsupport (g n) → u = 0) →
      u ≤ δ n * ε x := fun x hx n u hu hz => by
    by_cases h : x ∈ tsupport (g n)
    · exact hu.trans (mul_le_mul_of_nonneg_left (mle n x h) (δ n).2)
    · exact (hz h).le.trans (mul_nonneg (δ n).2 (hpos x hx).le)
  have total : ∀ x ∈ W, ∑' n, (δ n : ℝ) * ε x ≤ ε x := fun x hx => by
    rw [tsum_mul_right, (NNReal.hasSum_coe.2 δc).tsum_eq]
    exact mul_le_of_le_one_left (hpos x hx).le (mod_cast hc1.le)
  refine ⟨fun x => ∑' n, f n x, ?_, fun x hx => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · refine contDiff_tsum_of_eventually fd (fun _ _ => δsum) fun i _ => ?_
    simp only [Nat.cofinite_eq_atTop, eventually_atTop]
    exact ⟨i, fun n hn x => (hr n i (hn.trans (le_max_left _ _)) x).trans (hle1 n)⟩
  · obtain ⟨n, hn⟩ := gW x hx
    exact (Sf x).tsum_pos (fun i => mul_nonneg (rpos i).le (gp i x)) n (mul_pos (rpos n) hn)
  · refine ((Sf x).tsum_le_tsum (fun n => ?_) (δsum.mul_right _)).trans (total x hx)
    exact (le_abs_self _).trans
      (bound x hx n (f0 n x) fun h => by simp [f, image_eq_zero_of_notMem_tsupport h])
  · rw [fderiv_tsum δsum (fun n => (fd n).differentiable (by simp))
      (fun n y => (f1 n y).trans (hle1 n)) (Sf x)]
    refine (tsum_of_norm_bounded (δsum.mul_right (ε x)).hasSum fun n => ?_).trans (total x hx)
    refine bound x hx n (f1 n x) fun h => ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun h' =>
      h (tsupport_smul_subset_right (fun _ => r n) (g n) h') : x ∉ tsupport (f n)), norm_zero]

end CobordismProgram.Fold
