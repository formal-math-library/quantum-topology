import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagCharts
import Canon.Lemmas.Checks.Proofs.PointedMorita.ParallelHyperplanes

/-!
# Euclidean space with two parallel marked hyperplanes is a stratified space

So constructible factorization algebras make sense there.

## Main results

* `Topology.isFilteredStratification_parallel`
-/

open TopologicalSpace

namespace Topology

/-- Every neighbourhood of a point of Euclidean space with two parallel marked hyperplanes contains
a basic neighbourhood. -/
theorem exists_isStratifiedBasicNbhd_subset {k : ℕ} {x : ULift.{0} (Fin (k + 1) → ℝ)}
    {V : Set (ULift.{0} (Fin (k + 1) → ℝ))} (hV : V ∈ nhds x) :
    ∃ U : Opens (ULift.{0} (Fin (k + 1) → ℝ)), (U : Set _) ⊆ V ∧
      IsStratifiedBasicNbhd (k + 2) (parallelStrata k) U x := by
  -- Near `x` there is no marked hyperplane that does not contain `x`.
  have hN : ∀ᶠ t in nhds (x.down 0), t = 0 ∨ t = 1 → t = x.down 0 := by
    filter_upwards [(Set.toFinite ({0, 1} \ {x.down 0})).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl] with t ht h
    exact by_contra fun h' => ht ⟨h, h'⟩
  obtain ⟨ε, hε, hN⟩ := Metric.eventually_nhds_iff.1
    ((continuous_uliftUp.continuousAt.eventually_mem hV).and
      ((continuous_apply 0).continuousAt.eventually hN))
  let U : Opens (ULift.{0} (Fin (k + 1) → ℝ)) :=
    ⟨ULift.down ⁻¹' Metric.ball x.down ε, Metric.isOpen_ball.preimage continuous_uliftDown⟩
  have hU (z : ULift.{0} (Fin (k + 1) → ℝ)) :
      z ∈ U ↔ ∀ d, x.down d - ε < z.down d ∧ z.down d < x.down d + ε := by
    refine (dist_pi_lt_iff hε).trans (forall_congr' fun d => ?_)
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hx : x ∈ U := Metric.mem_ball_self hε
  refine ⟨U, fun z hz => (hN hz).1, ?_⟩
  by_cases h : x.down 0 = 0 ∨ x.down 0 = 1
  · exact isStratifiedBasicNbhd_of_cut hU hx fun y hy =>
      if_congr ⟨fun h' => (hN hy).2 h', fun e => e ▸ h⟩ rfl rfl
  · obtain ⟨φ, -⟩ := exists_homeomorph_box hU hx
    exact isStratifiedBasicNbhd_of_homeomorph φ
      (fun y hy => if_neg fun h' => h ((hN hy).2 h' ▸ h')) hx

/-- **Euclidean space with two parallel marked hyperplanes** is a stratified space. -/
theorem isFilteredStratification_parallel (k : ℕ) :
    IsFilteredStratification (k + 2) (ULift.{0} (Fin (k + 1) → ℝ)) (parallelStrata k) := by
  have hlt (x) : parallelStrata k x < k + 2 := by
    unfold parallelStrata
    split_ifs <;> omega
  have nb (x : ULift.{0} (Fin (k + 1) → ℝ)) (V : Set (ULift.{0} (Fin (k + 1) → ℝ)))
      (hV : V ∈ nhds x) : ∃ U : Opens (ULift.{0} (Fin (k + 1) → ℝ)), (U : Set _) ⊆ V ∧
        IsBasicNbhd (fun p L _ sL => ∃ _ : p < k + 2,
          IsFilteredStratification (k + 2 - (p + 1)) L sL) (parallelStrata k) U x := by
    obtain ⟨U, hUV, hx, L, t, c, sL, e, hP, he⟩ := exists_isStratifiedBasicNbhd_subset hV
    exact ⟨U, hUV, hx, L, t, c, sL, e, ⟨hlt x, hP⟩, he⟩
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, hlt, fun p => ?_,
    nonempty_chartedSpace_of_isBasicNbhd
      fun x => (nb x Set.univ Filter.univ_mem).imp fun _ h => h.2, nb⟩
  rcases lt_trichotomy p k with h | rfl | h
  · convert isClosed_empty
    refine Set.eq_empty_of_forall_notMem fun x (hx : parallelStrata k x ≤ p) => ?_
    unfold parallelStrata at hx
    split_ifs at hx <;> omega
  · have e : {x | parallelStrata p x ≤ p} =
        (fun x : ULift.{0} (Fin (p + 1) → ℝ) => x.down 0) ⁻¹' {0, 1} := by
      ext x
      change parallelStrata p x ≤ p ↔ x.down 0 = 0 ∨ x.down 0 = 1
      unfold parallelStrata
      split_ifs with hx <;> simp [hx]
    rw [e]
    exact (Set.toFinite _).isClosed.preimage ((continuous_apply 0).comp continuous_uliftDown)
  · convert isClosed_univ
    exact Set.eq_univ_of_forall fun x => Nat.lt_succ_iff.1 ((hlt x).trans_le (by omega))

end Topology
