/-
Sublevel sets of level functions are smooth regular neighbourhoods.
-/
import Canon.Lemmas.Checks.Tunnels.Aligned
import Canon.Lemmas.Manifold.FlatComposite
import Canon.FurtherTheorems.SmoothNeighbourhood

/-!
# Level functions and smooth regular neighbourhoods

The sublevel sets of a level function of a set in a closed three-manifold are smooth regular
neighbourhoods of this set, although the function need not be smooth on it.

## Main result

* `Checks.Tunnels.IsLevelFunction.isSmoothRegularNeighbourhood`
-/

open Set
open scoped Manifold ContDiff

namespace Checks.Tunnels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {X : Set M} {ε : ℝ} {r : M → ℝ}

/-- **The sublevel sets of a level function are smooth regular neighbourhoods.** -/
theorem IsLevelFunction.isSmoothRegularNeighbourhood (h : IsLevelFunction X ε r) :
    Supplements.IsSmoothRegularNeighbourhood 3 X {x | r x ≤ ε} := by
  obtain ⟨θ, hθ, h0, -, hm, hd, hs⟩ := Manifold.exists_flat_comp_contMDiff (I := 𝓡 3) h.continuous
    fun x hx => h.contMDiffAt x fun hX => hx.ne' ((h.eq_zero_iff x).2 hX)
  have hr : ∀ x, r x ∈ Ici (0 : ℝ) := h.nonneg
  have hε : ε ∈ Ici (0 : ℝ) := h.pos.le
  refine ⟨(isClosed_le h.continuous continuous_const).isCompact, fun x => θ (r x), θ ε,
    h0 ▸ hm self_mem_Ici hε h.pos, hs, fun x => h0 ▸ hm.monotoneOn self_mem_Ici (hr x) (hr x),
    fun x => ?_, ?_, fun x hx hX h' => ?_⟩
  · rw [← h.eq_zero_iff, ← h0, hm.injOn.eq_iff (hr x) self_mem_Ici, h0]
  · ext x
    exact (hm.le_iff_le (hr x) hε).symm
  · have hx0 : 0 < r x := (h.nonneg x).lt_of_ne' fun h1 => hX ((h.eq_zero_iff x).1 h1)
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) r x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) r x) :=
      ((h.contMDiffAt x hX).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ (r x) (fderiv ℝ θ (r x)) :=
      (hθ.differentiable (by simp) (r x)).hasFDerivAt.hasMFDerivAt
    have h3 := (h2.comp x h1).mfderiv
    have h4 : ∀ w : ℝ, fderiv ℝ θ (r x) w = 0 → w = 0 := fun w hw => by
      rw [fderiv_eq_smul_deriv] at hw
      exact (smul_eq_zero.1 hw).resolve_right (hd _ hx0).ne'
    exact h.mfderiv_ne_zero x hX hx (ContinuousLinearMap.ext fun v =>
      h4 _ ((DFunLike.congr_fun h3 v).symm.trans (DFunLike.congr_fun h' v)))

end Checks.Tunnels
