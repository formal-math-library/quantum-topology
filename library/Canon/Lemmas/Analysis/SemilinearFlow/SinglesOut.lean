/-
Conditions which single out one solution of a flow among its neighbours.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.EndGap
import Canon.Lemmas.Analysis.SemilinearFlow.LinearSolutions
import Canon.Lemmas.Analysis.SemilinearFlow.ReplacedTerm

/-!
# Conditions on solutions

A solution `y` of a semilinear flow equation belongs to a family of solutions, by translations in
the time for example.  Conditions on the paths near `y` single out `y`, up to rotations, if the
linearised equation has exactly one solution for all values of the linearised conditions.

## Main definition

* `SemilinearFlow.SinglesOut b lam J N y l κ ℓ`

## Main results

* `SemilinearFlow.SinglesOut.of_invariant`, `SemilinearFlow.SinglesOut.of_family`: conditions on the
  values at time zero.
* `SemilinearFlow.SinglesOut.of_existsUnique`: if there is exactly one solution anyway.
* `SemilinearFlow.IsHyperbolicAt.existsUnique`: the linearised equation at a rest point.
-/

open Filter Metric Set Topology
open FurtherProofs.InstantonKnot (countable_of_eigenvalues exists_isClear)
open scoped RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

namespace SemilinearFlow

variable {ι ι' H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] (b : HilbertBasis ι ℝ H) (lam : ι → ℝ) (J : H →L[ℝ] H)

/-- The conditions `κ i z = 0` on bounded paths, with the derivative `ℓ` in the limit, single out
the solution `y` of `y' + D y + N y = 0` among its neighbours, up to rotations. -/
structure SinglesOut (N : H → H) (y : ℝ →ᵇ H) (l : Filter ι') (κ : ι' → (ℝ →ᵇ H) → V)
    (ℓ : (ℝ →ᵇ H) →L[ℝ] V) : Prop where
  norm_sub_le (η : ℝ) : 0 < η → ∃ s > 0, ∀ᶠ i in l, ∀ z ∈ closedBall y s, ∀ z' ∈ closedBall y s,
    ‖κ i z - κ i z' - ℓ (z - z')‖ ≤ η * ‖z - z'‖
  tendsto : Tendsto (fun i => κ i y) l (𝓝 0)
  apply_eq_zero (i : ι') (z w : ℝ →ᵇ H) (θ : ℝ → ℝ) : (∀ t, w t = rotate J (θ t) (z t)) →
    κ i z = 0 → κ i w = 0
  existsUnique (g : ℝ →ᵇ H) (c : V) : ∃! v : ℝ →ᵇ H, IsLinearSolution b lam J N y g v ∧ ℓ v = c

variable {b lam J} {N : H → H} [CompleteSpace H]

omit [CompleteSpace H] in
/-- The values of an invariant function at time zero. -/
theorem SinglesOut.of_invariant {y : ℝ →ᵇ H} {f : H → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfJ : ∀ θ x, f (rotate J θ x) = f x)
    (hs : ∀ (g : ℝ →ᵇ H) (c : ℝ), ∃! w : ℝ →ᵇ H,
      IsLinearSolution b lam J N y g w ∧ fderiv ℝ f (y 0) (w 0) = c) (l : Filter ι') :
    SinglesOut b lam J N y l (fun _ z => f (z 0) - f (y 0))
      (fderiv ℝ f (y 0) ∘L BoundedContinuousFunction.evalCLM ℝ 0) where
  norm_sub_le η hη := by
    have h1 := (hf.contDiffAt (x := y 0)).hasStrictFDerivAt (by simp)
    have h2 := (hasStrictFDerivAt_iff_isLittleO.1 h1).bound hη
    obtain ⟨s, hs, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
    refine ⟨s / 2, half_pos hs, .of_forall fun _ z hz z' hz' => ?_⟩
    have h4 {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (s / 2)) : dist (z 0) (y 0) < s :=
      (z.dist_coe_le_dist 0).trans_lt ((mem_closedBall.1 hz).trans_lt (half_lt_self hs))
    have h5 := h3 (z 0, z' 0) (mem_ball.2 (Prod.dist_eq.trans_lt (max_lt (h4 hz) (h4 hz'))))
    rw [sub_sub_sub_cancel_right]
    exact h5.trans (mul_le_mul_of_nonneg_left ((z - z').norm_coe_le_norm 0) hη.le)
  tendsto := by simpa only [sub_self] using tendsto_const_nhds
  apply_eq_zero i z w θ h h0 := by rwa [h, hfJ]
  existsUnique := hs

omit [CompleteSpace H] in
/-- The values at time zero of functions which depend on a parameter. -/
theorem SinglesOut.of_family {F : Type*} [NormedAddCommGroup F] {y : ℝ →ᵇ H} {T : F → H → V}
    {L : H →L[ℝ] V} (hT : ∀ η > 0, ∃ r > 0, ∀ κ x x', ‖κ‖ < r → ‖x - y 0‖ < r → ‖x' - y 0‖ < r →
      ‖T κ x - T κ x' - L (x - x')‖ ≤ η * ‖x - x'‖)
    (hTJ : ∀ κ α x, T κ x = 0 → T κ (rotate J α x) = 0) {l : Filter ι'} {κ : ι' → F}
    (hκ : Tendsto κ l (𝓝 0)) (hκy : Tendsto (fun i => T (κ i) (y 0)) l (𝓝 0))
    (hs : ∀ (g : ℝ →ᵇ H) (c : V), ∃! w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w ∧ L (w 0) = c) :
    SinglesOut b lam J N y l (fun i z => T (κ i) (z 0))
      (L ∘L BoundedContinuousFunction.evalCLM ℝ 0) where
  norm_sub_le η hη := by
    obtain ⟨r, hr, h⟩ := hT η hη
    refine ⟨r / 2, half_pos hr, (hκ.norm.eventually_lt_const (by simpa using hr)).mono
      fun i hi z hz z' hz' => ?_⟩
    have h4 {z : ℝ →ᵇ H} (hz : z ∈ closedBall y (r / 2)) : ‖z 0 - y 0‖ < r := by
      rw [← dist_eq_norm]
      exact (z.dist_coe_le_dist 0).trans_lt ((mem_closedBall.1 hz).trans_lt (half_lt_self hr))
    exact (h (κ i) (z 0) (z' 0) hi (h4 hz) (h4 hz')).trans
      (mul_le_mul_of_nonneg_left ((z - z').norm_coe_le_norm 0) hη.le)
  tendsto := hκy
  apply_eq_zero i z w θ h h0 := by
    rw [h]
    exact hTJ _ _ _ h0
  existsUnique := hs

omit [CompleteSpace H] in
/-- If the linearised equation has exactly one solution, no conditions are needed. -/
theorem SinglesOut.of_existsUnique {y : ℝ →ᵇ H}
    (hon : ∀ g : ℝ →ᵇ H, ∃ w : ℝ →ᵇ H, IsLinearSolution b lam J N y g w)
    (h0 : ∀ {w : ℝ →ᵇ H}, IsLinearSolution b lam J N y (fun _ => 0) w → w = 0) (l : Filter ι') :
    SinglesOut b lam J N y l (fun _ _ => (0 : Fin 0 → ℝ)) 0 where
  norm_sub_le η hη := ⟨1, one_pos, .of_forall fun _ z _ z' _ => by
    rw [Subsingleton.elim (_ - _ - _) (0 : Fin 0 → ℝ), norm_zero]
    exact mul_nonneg hη.le (norm_nonneg (z - z'))⟩
  tendsto := tendsto_const_nhds
  apply_eq_zero _ _ _ _ _ _ := rfl
  existsUnique := existsUnique_isLinearSolution (L := 0) hon
    (fun c => ⟨0, fun k t => by simpa using hasDerivAt_const t (0 : ℝ), Subsingleton.elim _ _⟩)
    fun hw _ => h0 hw

/-- **The linearised equation at a non-degenerate rest point** has exactly one bounded solution. -/
theorem IsHyperbolicAt.existsUnique (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {x : H}
    (h : IsHyperbolicAt b lam J N x) (g : ℝ →ᵇ H) :
    ∃! v : ℝ →ᵇ H, IsLinearSolution b lam J N (fun _ => x) g v := by
  have := countable_of_eigenvalues hfin
  obtain ⟨c, hc, h1⟩ := exists_isClear (b := b) hfin
    (isCompact_singleton (x := (0 : ℝ))) fun m hm τ => hm ▸ h.2.2 τ
  have h2 := h1 0 rfl
  rw [zero_smul, sub_zero] at h2
  obtain ⟨v, hv⟩ := hasBoundedSolution hfin h2 hc g
  obtain ⟨C, -, hC⟩ := exists_norm_solution_le h2 hc
  refine ⟨v, hv, fun w hw => sub_eq_zero.1 (norm_le_zero_iff.1
    ((hC 0 (w - v) fun k t => ?_).trans_eq (by rw [norm_zero, mul_zero])))⟩
  refine (((hw k t).sub (hv k t)).congr_of_eventuallyEq (.of_forall fun s => by
    simp [inner_sub_right])).congr_deriv ?_
  simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_zero, Pi.sub_apply,
    Pi.zero_apply, map_sub, inner_sub_right, inner_zero_right]
  ring

end SemilinearFlow
