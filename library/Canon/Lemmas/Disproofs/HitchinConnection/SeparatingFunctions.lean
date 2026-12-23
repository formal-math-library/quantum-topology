/-
Smooth functions that separate points have independent differentials somewhere.
-/
import Canon.Lemmas.Goldman.Symplectic.ConstantRank
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Functions that separate points

If smooth functions on an open subset of a finite-dimensional space separate its points, then at
some point no direction is killed by all their differentials
(`Disproofs.exists_forall_fderiv_eq_zero_imp`).
-/

open Set Filter Module
open scoped Topology ContDiff

namespace Disproofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Separating functions are immersive somewhere.**  Let the smooth functions `f i` separate the
points of the non-empty open set `U`.  Then `U` has a point at which only the zero vector is killed
by the differentials of all of them. -/
theorem exists_forall_fderiv_eq_zero_imp {ι : Type*} {f : ι → E → ℂ} {U : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, (∀ i, f i x = f i y) → x = y) :
    ∃ x ∈ U, ∀ v, (∀ i, fderiv ℝ (f i) x v = 0) → v = 0 := by
  classical
  let F : ∀ S : Finset ι, E → ↥S → ℂ := fun S x i => f i x
  have hF : ∀ S, ∀ x ∈ U, ContDiffAt ℝ ∞ (F S) x := fun S x hx =>
    contDiffAt_pi.2 fun i => (hf i).contDiffAt (hU.mem_nhds hx)
  have hFd : ∀ S : Finset ι, ∀ x ∈ U, ∀ v (i : ↥S), fderiv ℝ (F S) x v i = fderiv ℝ (f i) x v :=
    fun S x hx v i => by
      have h : ∀ i : ↥S, DifferentiableAt ℝ (f i) x := fun i =>
        ((hf i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      exact congrArg (fun L : E →L[ℝ] ↥S → ℂ => L v i) (fderiv_pi h)
  let r : Finset ι → E → ℕ := fun S x => finrank ℝ (LinearMap.range (fderiv ℝ (F S) x).toLinearMap)
  let R : Set ℕ := {n | ∃ S, ∃ x ∈ U, r S x = n}
  have hR : BddAbove R := ⟨finrank ℝ E, by
    rintro _ ⟨S, x, -, rfl⟩
    exact LinearMap.finrank_range_le _⟩
  obtain ⟨S, x₀, hx₀, hmax⟩ := Nat.sSup_mem (s := R) (hne.elim fun x hx => ⟨_, ∅, x, hx, rfl⟩) hR
  have hle : ∀ S', ∀ x ∈ U, r S' x ≤ r S x₀ := fun S' x hx =>
    hmax ▸ le_csSup hR ⟨S', x, hx, rfl⟩
  refine ⟨x₀, hx₀, fun v hv => ?_⟩
  by_contra hv0
  obtain ⟨e, hxe, he0, -, hes, hlev, -⟩ := Goldman.exists_levelSet_chart (F S) x₀
    (eventually_of_mem (hU.mem_nhds hx₀) (hF S))
    (eventually_of_mem (hU.mem_nhds hx₀) fun x hx => hle S x hx)
  let w : LinearMap.ker (fderiv ℝ (F S) x₀).toLinearMap := ⟨v, funext fun i => by
    rw [Pi.zero_apply, ← hv i]
    exact hFd S x₀ hx₀ v i⟩
  have hw : w ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  -- a curve in the level set of the chosen functions
  let c : ℝ → LinearMap.range (fderiv ℝ (F S) x₀).toLinearMap ×
    LinearMap.ker (fderiv ℝ (F S) x₀).toLinearMap := fun t => (0, t • w)
  have hc : Continuous c := continuous_const.prodMk (continuous_id.smul continuous_const)
  have hc0 : c 0 = e x₀ := by simp [c, he0]
  let O : Set E := U ∩ {x | r S x₀ ≤ r S x}
  have hO : O ∈ 𝓝 x₀ := by
    refine inter_mem (hU.mem_nhds hx₀) ?_
    have h1 : ContinuousAt (fderiv ℝ (F S)) x₀ :=
      ((hF S x₀ hx₀).fderiv_right (m := ∞) le_rfl).continuousAt
    have h2 := h1.preimage_mem_nhds ((isOpen_setOfPred_nat_le_rank (r S x₀)).mem_nhds
      (show (r S x₀ : Cardinal) ≤ (fderiv ℝ (F S) x₀).toLinearMap.rank by
        rw [LinearMap.rank, ← finrank_eq_rank]))
    filter_upwards [h2] with x hx
    have h3 : (r S x₀ : Cardinal) ≤ (fderiv ℝ (F S) x).toLinearMap.rank := hx
    rw [LinearMap.rank, ← finrank_eq_rank] at h3
    exact_mod_cast h3
  have hT : c ⁻¹' (e.target ∩ e.symm ⁻¹' O) ∈ 𝓝 (0 : ℝ) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [hc0]
    refine inter_mem (e.open_target.mem_nhds (e.map_source hxe)) ?_
    refine (e.continuousAt_symm (e.map_source hxe)).preimage_mem_nhds ?_
    rwa [e.left_inv hxe]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hT
  -- every function is constant on the curve
  have hconst : ∀ i, ∀ t ∈ Metric.ball (0 : ℝ) δ, f i (e.symm (c t)) = f i x₀ := by
    intro i
    have hd : ∀ t ∈ Metric.ball (0 : ℝ) δ,
        HasFDerivAt (fun t => f i (e.symm (c t))) (0 : ℝ →L[ℝ] ℂ) t := by
      intro t ht
      obtain ⟨htt, htU, htr⟩ := hball ht
      set y := e.symm (c t) with hy
      have hγ : DifferentiableAt ℝ (fun t => e.symm (c t)) t :=
        ((hes.contDiffAt (e.open_target.mem_nhds htt)).differentiableAt (by simp)).comp t
          ((differentiableAt_const _).prodMk (differentiableAt_id.smul_const w))
      have hS : ∀ u, fderiv ℝ (F S) y (fderiv ℝ (fun t => e.symm (c t)) t u) = 0 := by
        have h1 : (fun t => F S (e.symm (c t))) =ᶠ[𝓝 t] fun _ => F S x₀ := by
          filter_upwards [hc.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds htt)] with s hs
          exact (hlev _ (e.map_target hs)).2 (by rw [e.right_inv hs])
        have h2 := ((hF S y htU).differentiableAt (by simp)).hasFDerivAt.comp t hγ.hasFDerivAt
        have h3 := h2.unique ((hasFDerivAt_const (F S x₀) t).congr_of_eventuallyEq h1)
        exact fun u => congrArg (fun L : ℝ →L[ℝ] ↥S → ℂ => L u) h3
      have hk : ∀ u, fderiv ℝ (F S) y u = 0 → fderiv ℝ (f i) y u = 0 := by
        have h1 : LinearMap.ker (fderiv ℝ (F (insert i S)) y).toLinearMap ≤
            LinearMap.ker (fderiv ℝ (F S) y).toLinearMap := fun u hu => funext fun j => by
          have h2 := congrFun hu ⟨j, Finset.mem_insert_of_mem j.2⟩
          exact (hFd S y htU u j).trans ((hFd (insert i S) y htU u
            ⟨j, Finset.mem_insert_of_mem j.2⟩).symm.trans h2)
        have h2 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (F (insert i S)) y).toLinearMap
        have h3 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (F S) y).toLinearMap
        have h4 : r (insert i S) y ≤ r S y := (hle _ y htU).trans htr
        have h5 := Submodule.eq_of_le_of_finrank_le h1 (by
          simp only [r] at h4
          omega)
        intro u hu
        have h6 : u ∈ LinearMap.ker (fderiv ℝ (F (insert i S)) y).toLinearMap := h5 ▸ hu
        exact (hFd _ y htU u ⟨i, Finset.mem_insert_self i S⟩).symm.trans (congrFun h6 _)
      refine ((((hf i).contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)).hasFDerivAt.comp t
        hγ.hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun u => hk _ (hS u)
    intro t ht
    have := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball (0 : ℝ) δ).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).fderiv) ht (Metric.mem_ball_self hδ)
    refine this.trans ?_
    rw [hc0, e.left_inv hxe]
  have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨htt, htU, -⟩ := hball ht
  have h1 := hsep _ htU _ hx₀ fun i => hconst i _ ht
  have h2 : c (δ / 2) = e x₀ := (e.right_inv htt).symm.trans (congrArg e h1)
  rw [← hc0] at h2
  have h3 := congrArg Prod.snd h2
  simp only [c, zero_smul, smul_eq_zero, hw, or_false] at h3
  linarith

end Disproofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
