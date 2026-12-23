/-
Splitting sets relative to the boundary are locally flat.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve

/-!
# Splitting sets are locally flat

The negative side of a smooth function on a three-manifold with regular level zero is a half-space
in a smooth chart about each point of its frontier.  The lower side of a cut is such a side.

## Main results

* `Sutured.Moves.isLocallyFlat_setOf_neg`: regular sublevels are locally flat.
* `Sutured.Moves.IsRelSplittingSet.isLocallyFlat`: relative splitting sets are.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon Canon.MorseDynamics Bridge.Stable

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P]

/-- The negative side of a smooth function is locally flat if zero is a regular value. -/
theorem isLocallyFlat_setOf_neg {h : P → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → differential (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    IsLocallyFlat {y | h y < 0} := by
  intro x hx
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxc : x ∈ c.source := mem_chart_source _ x
  have h0 : h x = 0 := frontier_lt_subset_eq hh.continuous continuous_const hx
  have hL : ContDiffOn ℝ ∞ (h ∘ c.symm) c.target :=
    (hh.comp_contMDiffOn (contMDiffOn_chart_symm (x := x))).contDiffOn
  have hd : fderiv ℝ (h ∘ c.symm) (c x) ≠ 0 := fun hzero => hreg x h0 <| by
    refine ContinuousLinearMap.ext fun v => ?_
    refine (differential_apply_of_eq_comp (IsManifold.chart_mem_maximalAtlas x) hxc
      ((hL.differentiableOn (by simp)).differentiableAt (c.open_target.mem_nhds (c.map_source hxc)))
      (fun y hy => congrArg h (c.left_inv hy).symm) v).trans ?_
    rw [hzero]
    rfl
  obtain ⟨e, he, hxe, hex, hsub, hLe⟩ := exists_chart_coord (IsManifold.chart_mem_maximalAtlas x)
    c.open_target hL hxc (c.map_source hxc)
    (by rw [Function.comp_apply, c.left_inv hxc]; exact h0) hd
  refine ⟨e, he, hxe, hex, fun y hy => ?_⟩
  rw [hLe y hy, Function.comp_apply, c.left_inv (hsub hy)]
  rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {ι : P → M} {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

/-- A relative splitting set is locally flat. -/
theorem IsRelSplittingSet.isLocallyFlat {U : Set P} (hU : IsRelSplittingSet ι v₀ g f U) :
    IsLocallyFlat U := by
  obtain ⟨v, h, -, hs, -, rfl⟩ := hU
  refine isLocallyFlat_setOf_neg hs.cut.contMDiff fun x hx hzero => ?_
  have hp := hs.cut.pos x hx
  rw [hzero] at hp
  exact lt_irrefl (0 : ℝ) hp

end Sutured.Moves
