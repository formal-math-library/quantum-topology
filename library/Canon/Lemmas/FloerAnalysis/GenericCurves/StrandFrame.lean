/-
The variations of a disc that move one of its points each are a frame.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PointMotion
import Canon.Lemmas.FloerAnalysis.GenericCurves.StrandCoordinate

/-!
# The strands of a disc span its variations

Where a disc of a symmetric product has one point near each of `d` flat crossings, its points can be
moved independently, and the velocities of these variations span all directions.

## Main result

* `FloerAnalysis.GenericCurves.isInvertible_sum_strandField`
-/

open FloerAnalysis.TR HeegaardFloer Metric Set
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {φ : OpenPartialHomeomorph S ℂ}

/-- The coordinate of a tuple in one disc does not change when its point in another disc moves. -/
theorem coordinate_moveIn_of_disjoint {c c' : ℂ} (hc : closedBall c 1 ⊆ φ.target)
    (hd : Disjoint (closedBall c 1) (closedBall c' 1)) {s : SymmetricProductSpace S d}
    (hs : s ∈ lonePoint φ c d) {z : ℂ} (hz : ‖z‖ < 1 / 4) :
    coordinate φ c' (7 / 8) (moveIn φ c (7 / 8) z s) = coordinate φ c' (7 / 8) s := by
  classical
  obtain ⟨p, t, h, hp, hpc, ht⟩ := hs
  have hout : ∀ p' : S, p' ∈ φ.source → φ p' ∈ closedBall c 1 →
      ¬(p' ∈ φ.source ∧ ‖φ p' - c'‖ < 7 / 8) := fun p' _ hp' h' =>
    disjoint_left.1 hd hp' (mem_closedBall_iff_norm.2 (by linarith [h'.2]))
  have hpz : φ p + z ∈ closedBall c 1 := mem_closedBall_iff_norm.2 (by
    rw [add_sub_right_comm]
    linarith [norm_add_le (φ p - c) z])
  rw [coordinate, coordinate,
    points_moveIn h hp (by linarith) (fun q hq hqs => by linarith [ht q hq hqs]), h,
    Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    if_neg (hout p hp (mem_closedBall_iff_norm.2 (by linarith))),
    if_neg (hout _ (φ.map_target (hc hpz)) (by rwa [φ.right_inv (hc hpz)]))]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {a b : Fin d → Circle → S}
  {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set (SymmetricProductSpace S d)}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ} {ξ : StripSections d p}

/-- The velocities of the strands of a disc at `d` different crossings are a frame. -/
theorem isInvertible_sum_strandField (hφ : IsFlat a b φ) {f : Fin d → S}
    (hf : ∀ k, f k ∈ crossings a b) (hinj : Function.Injective f)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hξ : IsSectionOf Φ ρ ξ u) {q : ℝ × ℝ} (hq : q ∈ strip)
    (hqf : ∀ k, stripForm u q ∈ lonePoint φ (φ (f k)) d) :
    (∑ k, (strandField Ψ (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k)).IsInvertible := by
  set N := ∑ k, (strandField Ψ (fun q z => moveIn φ (φ (f k)) (7 / 8) z (stripForm u q)) q).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) k) with hN
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ContinuousLinearMap.pi fun k =>
    pointVelocity Φ φ (φ (f k)) (7 / 8) (q, CR.rep ξ q) with hD
  have key : ∀ j k z, pointVelocity Φ φ (φ (f k)) (7 / 8) (q, CR.rep ξ q)
      (strandField Ψ (fun q z => moveIn φ (φ (f j)) (7 / 8) z (stripForm u q)) q z) =
      if j = k then z else 0 := by
    intro j k z
    have hat := hφ.mem_maximalAtlas
    have hball : ∀ k, closedBall (φ (f k)) (7 / 8) ⊆ φ.target := fun k =>
      (closedBall_subset_closedBall (by norm_num)).trans (hφ.closedBall_subset _ (hf k))
    have hone := fun k => lonePoint_subset_onePoint (hqf k)
    have h1 : HasFDerivAt (fun z : ℂ => coordinate φ (φ (f k)) (7 / 8) (stripForm u q) +
        if j = k then z else 0) (if j = k then ContinuousLinearMap.id ℝ ℂ else 0) 0 := by
      refine HasFDerivAt.const_add _ ?_
      split_ifs
      · exact hasFDerivAt_id _
      · exact hasFDerivAt_const _ _
    have h2 := DFunLike.congr_fun (pointVelocity_comp_strandField h hξ hat (hball j) hat (hball k)
      hq (hone j) (hone k) (h1.congr_of_eventuallyEq ?_)) z
    · refine Eq.trans h2 ?_
      split_ifs <;> rfl
    · filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 8)] with z hz
      rw [mem_ball_zero_iff] at hz
      by_cases hjk : j = k
      · subst hjk
        rw [if_pos rfl]
        refine ((onePoint_props hat (hball j)).2.2 _ (hone j) z ?_).2.1
        obtain ⟨p, t, hpt, hp, hpc, ht⟩ := hqf j
        rw [coordinate_eq_of_lonePoint hpt hp hpc ht]
        linarith [norm_add_le (φ p - φ (f j)) z]
      · rw [if_neg hjk, add_zero]
        exact coordinate_moveIn_of_disjoint (hφ.closedBall_subset _ (hf j))
          (hφ.disjoint (hf j) (hf k) fun h => hjk (hinj h)) (hqf j) (by linarith)
  have hDN : ∀ v, D (N v) = v := fun v => funext fun k => by
    simp only [hD, hN, ContinuousLinearMap.pi_apply, sum_apply,
      ContinuousLinearMap.comp_apply, map_sum, key, ContinuousLinearMap.proj_apply]
    simp
  have hNi : Function.Injective N := fun v w hvw => by rw [← hDN v, hvw, hDN w]
  exact ⟨(LinearEquiv.ofInjectiveEndo (N : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
    hNi).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩

end FloerAnalysis.GenericCurves
