import Canon.Lemmas.CobordismLow.HomotopyLifting
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Sections of principal bundles over discs

A principal bundle pulled back along a map out of a closed disc has a section: the homotopy from
the constant map at the image of the centre lifts.  As the group acts freely, the element that
carries one point of a fibre to another is unique.

## Main results

* `CobordismLow.eq_of_smul_eq_smul`: uniqueness of the element carrying one point to another.
* `CobordismLow.exists_lift_closedBall`: lifts of maps out of a closed ball.
-/

open Set Metric unitInterval

namespace CobordismLow

variable {G P X : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}

/-- The element carrying one point to another is unique. -/
theorem eq_of_smul_eq_smul (h : IsPrincipalBundle G π) {g g' : G} {p : P}
    (hg : g • p = g' • p) : g = g' :=
  (inv_mul_eq_one.1 (h.eq_one_of_smul_eq (g := g'⁻¹ * g) (p := p)
    (by rw [mul_smul, hg, inv_smul_smul]))).symm

/-- A continuous map from a closed ball in a finite dimensional space to the base of a principal
bundle lifts to the total space. -/
theorem exists_lift_closedBall (h : IsPrincipalBundle G π) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] {f : V → X} (hf : ContinuousOn f (closedBall 0 1)) :
    ∃ L : closedBall (0 : V) 1 → P, Continuous L ∧ ∀ x, π (L x) = f x.1 := by
  have : CompactSpace (closedBall (0 : V) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  choose e he _ using fun x : X => h x
  have hmem : ∀ q : closedBall (0 : V) 1 × I, (q.2 : ℝ) • q.1.1 ∈ closedBall (0 : V) 1 := by
    intro q
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
    exact mul_le_one₀ q.2.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 q.1.2)
  let H : C(closedBall (0 : V) 1 × I, X) :=
    ⟨fun q => f ((q.2 : ℝ) • q.1.1), hf.comp_continuous (by fun_prop) hmem⟩
  obtain ⟨p₀, hp₀⟩ := h.surjective (f 0)
  obtain ⟨L, hL, -⟩ := exists_homotopyLift e (fun b => ⟨b, he b⟩) H (ContinuousMap.const _ p₀)
    fun z => by simp [H, hp₀]
  exact ⟨fun x => L (x, 1), L.continuous.comp (continuous_id.prodMk continuous_const),
    fun x => (hL (x, 1)).trans (by simp [H])⟩

end CobordismLow
