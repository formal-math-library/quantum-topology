/-
The first difference of two series of connected diagrams.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Clauses
import Canon.Lemmas.Jacobi.LegBound
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr

/-!
# The first difference of two exponentials of connected diagrams

A connected diagram with `j` vertices has degree at most `j + 1`.  So two exponentials of
connected diagrams with vertices that agree below the degree `k + 1`, and there in the part with
fewer than `k` vertices, differ in internal degree `k` by the part with `k` vertices of their
difference in degree `k + 1`, and not below.

## Main results

* `FiniteTypeFoundations.JacobiSeries.iDegreePart_exp_sub_exp`: the first difference.
-/

noncomputable section

namespace FiniteTypeFoundations.JacobiSeries

open Jacobi

variable {C : Type}

/-- A connected diagram with `j` vertices has degree at most `j + 1`. -/
theorem keep_vertexCount_keep_connected_eq_zero {j d : ℕ} (h : j + 1 < d) {x : DiagramSpace ℚ C}
    (hd : x ∈ DiagramSpace.degreePart ℚ C d) :
    DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
      (DiagramSpace.keep ℚ DiagramSpace.connected_stable x) = 0 := by
  classical
  refine DiagramSpace.degreePart_induction (P := fun x =>
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
        (DiagramSpace.keep ℚ DiagramSpace.connected_stable x) = 0) hd (by simp)
    (fun p L _ _ G col hp => ?_)
    (fun u v hu hv => by simp only [map_add, hu, hv, add_zero])
    (fun r u hu => by simp only [map_smul, hu, smul_zero])
  rw [DiagramSpace.keep_of]
  split_ifs with hc
  swap
  · exact map_zero _
  rw [DiagramSpace.keep_of, if_neg]
  rw [Nat.card_fin]
  have := Diagram.card_legs_le_of_connected G hc
  simp only [Fintype.card_fin] at this hp ⊢
  omega

/-- The exponential of a series of i-filter `j ≥ 1` differs from `1` in it. -/
theorem exp_sub_one_mem_iFilter {j : ℕ} {y : JacobiSeries ℚ C} (hy : y ∈ iFilter ℚ C j) :
    GradedCompletion.exp y - 1 ∈ iFilter ℚ C j := by
  refine mem_iFilter_iff.mpr fun d => ?_
  rw [map_sub, GradedCompletion.component_exp, Finset.sum_range_succ', pow_zero,
    Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_smul, add_sub_cancel_right, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, mem_iFilter_iff.mp (show y ^ (n + 1) ∈ iFilter ℚ C j by
    rw [pow_succ']
    exact Nat.add_zero j ▸ iFilter_mul hy (by simp [iFilter]))]

/-- **The first difference of two exponentials of connected diagrams.** -/
theorem iDegreePart_exp_sub_exp {k : ℕ} (hk : 1 ≤ k) {y y' : JacobiSeries ℚ C}
    (hy : connectedPart ℚ C y = y) (hy' : connectedPart ℚ C y' = y')
    (hy1 : y ∈ iFilter ℚ C 1) (hy1' : y' ∈ iFilter ℚ C 1)
    (hlow : ∀ d ≤ k, GradedCompletion.component _ d (GradedCompletion.exp y) =
      GradedCompletion.component _ d (GradedCompletion.exp y'))
    (hfirst : ∀ j < k, DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
      (GradedCompletion.component _ (k + 1) (GradedCompletion.exp y - GradedCompletion.exp y')) =
        0) :
    GradedCompletion.exp y - GradedCompletion.exp y' ∈ iFilter ℚ C k ∧
      ∀ n, GradedCompletion.component _ n
          (iDegreePart ℚ C k (GradedCompletion.exp y - GradedCompletion.exp y')) =
        if n = k + 1 then DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable k)
          (GradedCompletion.component _ (k + 1)
            (GradedCompletion.exp y - GradedCompletion.exp y'))
        else 0 := by
  have h0 : ∀ x ∈ iFilter ℚ C 1, GradedCompletion.component _ 0 x = 0 := fun x hx => by
    rw [← mem_iFilter_iff.mp hx 0,
      DiagramSpace.keepGe_eq_zero (by omega) (GradedCompletion.component_mem 0 x)]
  have he0 : ∀ x ∈ iFilter ℚ C 1,
      GradedCompletion.component _ 0 (GradedCompletion.exp x) = 1 := fun x hx => by
    rw [GradedCompletion.component_exp, Finset.sum_range_one, pow_zero,
      GradedCompletion.component_one, if_pos rfl]
    simp
  have hdiff : ∀ d ≤ k + 1,
      GradedCompletion.component _ d y - GradedCompletion.component _ d y' =
        GradedCompletion.component _ d (GradedCompletion.exp y - GradedCompletion.exp y') := by
    intro d hd
    have h := GradedCompletion.component_log_sub_component_sub_mem
      (N := (⊥ : Submodule ℚ (DiagramSpace ℚ C)))
      (fun _ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, mul_zero])
      (fun _ x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, zero_mul])
      (he0 y hy1) (he0 y' hy1')
      (d := d) fun n hn => by rw [Submodule.mem_bot, hlow n (by omega), sub_self]
    rw [Submodule.mem_bot, GradedCompletion.log_exp (h0 y hy1),
      GradedCompletion.log_exp (h0 y' hy1'), sub_eq_zero] at h
    rw [map_sub]
    linear_combination (norm := abel) h
  have hbig : ∀ (x : JacobiSeries ℚ C), connectedPart ℚ C x = x → ∀ j d, j + 1 < d →
      DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
        (GradedCompletion.component _ d x) = 0 := fun x hx j d h => by
    conv_lhs => rw [← hx, connectedPart, GradedCompletion.component_mapL]
    exact keep_vertexCount_keep_connected_eq_zero h (GradedCompletion.component_mem d x)
  have hpart : ∀ j ≤ k, ∀ d, DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
      (GradedCompletion.component _ d (y - y')) =
        if d = k + 1 then DiagramSpace.keep ℚ (DiagramSpace.vertexCount_stable j)
          (GradedCompletion.component _ (k + 1)
            (GradedCompletion.exp y - GradedCompletion.exp y')) else 0 := by
    intro j hj d
    rcases lt_trichotomy d (k + 1) with hd | rfl | hd
    · rw [if_neg (by omega), map_sub, hdiff d (by omega), map_sub, hlow d (by omega), sub_self,
        map_zero]
    · rw [if_pos rfl, map_sub, hdiff _ le_rfl]
    · rw [if_neg (by omega), map_sub, map_sub, hbig y hy j d (by omega),
        hbig y' hy' j d (by omega), sub_zero]
  have hΔ : y - y' ∈ iFilter ℚ C k := by
    simp only [iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range]
    intro j hj
    refine GradedCompletion.ext fun d => ?_
    rw [iDegreePart, GradedCompletion.component_mapL, map_zero, hpart j hj.le d, hfirst j hj,
      ite_self]
  have hsplit : GradedCompletion.exp y - GradedCompletion.exp y' =
      (GradedCompletion.exp (y - y') - 1) +
        (GradedCompletion.exp y' - 1) * (GradedCompletion.exp (y - y') - 1) := by
    have e : GradedCompletion.exp y =
        GradedCompletion.exp y' * GradedCompletion.exp (y - y') := by
      rw [← GradedCompletion.exp_add (h0 y' hy1') (by rw [map_sub, h0 y hy1, h0 y' hy1', sub_self])
        (Commute.all _ _), add_sub_cancel]
    rw [e]
    ring
  have h1 := exp_sub_one_mem_iFilter hΔ
  have h2 := iFilter_mul (exp_sub_one_mem_iFilter hy1') h1
  refine ⟨?_, fun n => ?_⟩
  · rw [hsplit]
    refine add_mem h1 ?_
    simpa using iFilter_mul (show GradedCompletion.exp y' - 1 ∈ iFilter ℚ C 0 by simp [iFilter]) h1
  · conv_lhs => rw [hsplit, map_add, iDegreePart_eq_zero (by omega) h2, add_zero, map_sub,
      iDegreePart_exp hk hΔ]
    rw [iDegreePart, map_sub (GradedCompletion.component _ n), GradedCompletion.component_mapL,
      hpart k le_rfl n, GradedCompletion.component_mapL, GradedCompletion.component_one]
    rcases eq_or_ne n 0 with rfl | hn
    · rw [if_pos rfl, if_neg (by omega), DiagramSpace.one_def, DiagramSpace.keep_of, if_neg,
        sub_zero]
      rw [Nat.card_of_isEmpty]
      omega
    · rw [if_neg hn, map_zero, sub_zero]

end FiniteTypeFoundations.JacobiSeries

end
