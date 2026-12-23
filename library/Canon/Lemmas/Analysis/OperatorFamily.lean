/-
Pointwise defined families of operators that are smooth in the operator norm.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Families of operators given on a dense subspace

A linear map `f` from a space `S` to functions on an open set `U`, all of whose derivatives up to
the order `k + 1` are bounded on compact subsets of `U` by a norm on `S`, extends to a family of
bounded operators on the completion that is of class `C^k` in the operator norm.

## Main results

* `ContinuousLinearMap.exists_contDiffOn_extension`: the extension and its class.
-/

open Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : Type*} [AddCommGroup S] [Module ℝ S]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {e : S →ₗ[ℝ] H}

/-- An operator is bounded by a constant that bounds it on a dense subspace. -/
theorem opNorm_le_of_denseRange (he : DenseRange e) {T : H →L[ℝ] G} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, ‖T (e u)‖ ≤ M * ‖e u‖) : ‖T‖ ≤ M :=
  T.opNorm_le_bound hM fun y => he.induction_on (p := fun y => ‖T y‖ ≤ M * ‖y‖) y
    (isClosed_le T.continuous.norm (continuous_norm.const_mul M)) h

variable {U : Set E}

/-- A value bounded on compact sets is bounded at each point. -/
theorem exists_bound_proj {k : ℕ} {f : S →ₗ[ℝ] E → G}
    (hb : ∀ j ≤ k + 1, ∀ K, IsCompact K → K ⊆ U →
      ∃ C, ∀ u, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f u) x‖ ≤ C * ‖e u‖) {x : E} (hx : x ∈ U) :
    ∃ C, ∀ u, ‖(LinearMap.proj x ∘ₗ f) u‖ ≤ C * ‖e u‖ :=
  (hb 0 (Nat.zero_le _) {x} isCompact_singleton (singleton_subset_iff.mpr hx)).imp
    fun C hC u => by simpa using hC u x rfl

variable [FiniteDimensional ℝ E]

/-- **Pointwise families of class `C^(k+1)` extend to families of operators of class `C^k`.** -/
theorem exists_contDiffOn_extension [CompleteSpace G] (k : ℕ) (hU : IsOpen U) (he : DenseRange e)
    (f : S →ₗ[ℝ] E → G) (hf : ∀ u, ContDiffOn ℝ ∞ (f u) U)
    (hb : ∀ j ≤ k + 1, ∀ K, IsCompact K → K ⊆ U →
      ∃ C, ∀ u, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f u) x‖ ≤ C * ‖e u‖) :
    ∃ L : E → H →L[ℝ] G, ContDiffOn ℝ k L U ∧ ∀ x ∈ U, ∀ u, L x (e u) = f u x := by
  induction k generalizing G with
  | zero =>
    refine ⟨fun x => (LinearMap.proj x ∘ₗ f).extendOfNorm e, ?_, fun x hx u => ?_⟩
    · rw [Nat.cast_zero, contDiffOn_zero]
      intro x hx
      obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
      obtain ⟨C, hC⟩ := hb 1 le_rfl _ (isCompact_closedBall x r) hrU
      refine (continuousAt_of_locally_lipschitz hr (max C 0) fun y hy => ?_).continuousWithinAt
      have hy' : y ∈ Metric.closedBall x r := Metric.mem_closedBall.mpr hy.le
      rw [dist_eq_norm, dist_eq_norm]
      refine opNorm_le_of_denseRange he (by positivity) fun u => ?_
      rw [sub_apply, LinearMap.extendOfNorm_eq he (exists_bound_proj hb (hrU hy')),
        LinearMap.extendOfNorm_eq he (exists_bound_proj hb hx), LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.proj_apply]
      refine ((convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hf u).differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hrU hz)))
        (fun z hz => ?_) (Metric.mem_closedBall_self hr.le) hy').trans_eq (mul_right_comm _ _ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
      simpa only [norm_iteratedFDeriv_one] using hC u z hz
    · rw [LinearMap.extendOfNorm_eq he (exists_bound_proj hb hx), LinearMap.comp_apply,
        LinearMap.proj_apply]
  | succ k ih =>
    obtain ⟨L, hL, hLe⟩ := ih f hf fun j hj => hb j (hj.trans (Nat.le_succ _))
    classical
    have hdiff : ∀ u, ∀ x ∈ U, DifferentiableAt ℝ (f u) x := fun u x hx =>
      ((hf u).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    have hdf : ∀ u, ContDiffOn ℝ ∞ (fderiv ℝ (f u)) U := fun u =>
      (hf u).fderiv_of_isOpen hU le_rfl
    set bas := Module.finBasis ℝ E
    have key : ∀ i, ∃ L' : E → H →L[ℝ] G, ContDiffOn ℝ k L' U ∧
        ∀ x ∈ U, ∀ u, L' x (e u) = fderiv ℝ (f u) x (bas i) := by
      intro i
      obtain ⟨L', hL', hLe'⟩ := ih
        { toFun := fun u => U.indicator fun x => fderiv ℝ (f u) x (bas i)
          map_add' := fun u v => funext fun x => by
            by_cases hx : x ∈ U
            · simp [hx, map_add, fderiv_add (hdiff u x hx) (hdiff v x hx)]
            · simp [hx]
          map_smul' := fun a u => funext fun x => by
            by_cases hx : x ∈ U
            · simp [hx, fderiv_const_smul (hdiff u x hx)]
            · simp [hx] }
        (fun u => (ContDiffOn.clm_apply (hdf u) (contDiffOn_const (c := bas i))).congr fun x hx => by
          simp [hx])
        (fun j hj K hK hKU => (hb (j + 1) (by omega) K hK hKU).imp' (fun C => ‖bas i‖ * C)
          fun C hC u x hx => by
            simp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [mul_assoc, ((eventuallyEq_of_mem (hU.mem_nhds (hKU hx))
              fun y hy => indicator_of_mem hy _).iteratedFDeriv ℝ j).eq_of_nhds]
            refine (norm_iteratedFDeriv_clm_apply_const ((hdf u).contDiffAt
              (hU.mem_nhds (hKU hx))) (mod_cast le_top)).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            exact norm_iteratedFDeriv_fderiv.trans_le (hC u x hx))
      refine ⟨L', hL', fun x hx u => (hLe' x hx u).trans ?_⟩
      simp [hx]
    choose L' hL' hLe' using key
    set D : E → E →L[ℝ] H →L[ℝ] G := fun x => ∑ i,
      (LinearMap.toContinuousLinearMap (bas.coord i)).smulRight (L' i x) with hD
    have hd : ∀ x ∈ U, HasFDerivAt L (D x) x := by
      intro x hx
      obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
      obtain ⟨C, hC⟩ := hb 2 (by omega) _ (isCompact_closedBall x r) hrU
      rw [hasFDerivAt_iff_isLittleO]
      refine IsBigO.trans_isLittleO (IsBigO.of_bound (max C 0) ?_)
        (isLittleO_pow_sub_sub x one_lt_two)
      filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
      rw [norm_pow, norm_norm]
      refine opNorm_le_of_denseRange he (by positivity) fun u => ?_
      have hDe : D x (y - x) (e u) = fderiv ℝ (f u) x (y - x) := by
        conv_rhs => rw [← bas.sum_repr (y - x)]
        simp [hD, hLe' _ x hx, map_sum]
      rw [sub_apply, sub_apply, hDe, hLe x hx, hLe y (hrU hy)]
      set s := Metric.closedBall x ‖y - x‖ with hs
      have hsr : s ⊆ Metric.closedBall x r :=
        Metric.closedBall_subset_closedBall ((dist_eq_norm y x).symm.trans_le hy)
      have hxs : x ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
      have hys : y ∈ s := Metric.mem_closedBall.mpr (dist_eq_norm y x).le
      refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le'
        (C := max C 0 * ‖e u‖ * ‖y - x‖) (fun z hz => ((hf u).differentiableOn
          (by simp)).differentiableAt (hU.mem_nhds (hrU (hsr hz)))) (fun z hz => ?_) hxs
        hys).trans_eq (by ring)
      refine ((convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
        (C := max C 0 * ‖e u‖) (fun w hw => (((hf u).fderiv_of_isOpen hU (m := ∞)
          le_rfl).differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hrU (hsr hw))))
        (fun w hw => ?_) hxs hz).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hC u w (hsr hw)
      · exact (dist_eq_norm z x).symm.trans_le hz
    refine ⟨L, ?_, hLe⟩
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ContDiffOn.sum fun i _ => (contDiffOn_const (c := LinearMap.toContinuousLinearMap (bas.coord i))).smulRight
      (hL' i)).congr fun x hx => (hd x hx).fderiv

end ContinuousLinearMap
