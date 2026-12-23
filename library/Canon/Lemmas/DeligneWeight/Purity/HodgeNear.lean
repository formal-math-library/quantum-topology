/-
Conditions on the types of the forms on a complex manifold near a set of points.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Types
import Canon.Lemmas.DeligneWeight.Forms.Complex
import Canon.Lemmas.DeligneWeight.Purity.Invariant
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure

/-!
# Types of forms near a set of points

A form on a complex manifold belongs near a set `S` of points to a step of the Hodge filtration if
its values at all points near `S` do so.  A form vanishes near `S` if it belongs to all steps.

## Main definitions

* `FurtherNotions.DeligneWeight.hodgeNear S a`: the forms whose part of degree `k` belongs near `S` to
  the step `a k`.

## Main results

* `FurtherNotions.DeligneWeight.deriv_mem_hodgeNear`: the exterior derivative keeps the steps.
* `FurtherNotions.DeligneWeight.signAverage_mem_hodgeNear`: so does the projection onto the forms that
  change by signs.
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure CommutesWithCharts)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]

/-- The forms whose part of degree `k` belongs to the **step `a k` of the Hodge filtration near the
points of `S`**. -/
def hodgeNear (S : Set N) (a : ℕ → ℤ) :
    Submodule ℂ (openForms (𝓡 (2 * d)) (⊤ : Opens N)) where
  carrier := {α | ∀ k, ∀ p ∈ S, ∀ᶠ q in 𝓝 p,
    (α.1 k q : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ∈
      holFiltration (complexStructure d) (a k) k}
  zero_mem' k _ _ :=
    Eventually.of_forall fun _ => zero_mem (holFiltration (complexStructure d) (a k) k)
  add_mem' h h' k p hp := by
    filter_upwards [h k p hp, h' k p hp] with q hq hq'
    exact add_mem hq hq'
  smul_mem' c α h k p hp := by
    filter_upwards [h k p hp] with q hq
    exact (holFiltration (complexStructure d) (a k) k).smul_mem c hq

variable {S S' : Set N} {a b : ℕ → ℤ} {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)}

theorem hodgeNear_anti (h : S ⊆ S') : hodgeNear (d := d) S' a ≤ hodgeNear S a :=
  fun _ hα k p hp => hα k p (h hp)

theorem hodgeNear_mono (h : ∀ k, b k ≤ a k) : hodgeNear (d := d) S a ≤ hodgeNear S b :=
  fun _ hα k p hp => (hα k p hp).mono fun _ hq => holFiltration_anti _ k (h k) hq

/-- Forms that belong to steps above their degrees vanish. -/
theorem hodgeNear_of_lt (h : ∀ k : ℕ, (k : ℤ) < a k) :
    hodgeNear S a = openForms.vanishing (𝓡 (2 * d)) (⊤ : Opens N) S :=
  Submodule.ext fun α => forall_congr' fun k => forall₂_congr fun p _ =>
    eventually_congr (Eventually.of_forall fun q => by
      rw [holFiltration_eq_bot (h k)]
      exact Submodule.mem_bot (M := EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ℂ)

theorem vanishing_le_hodgeNear :
    openForms.vanishing (𝓡 (2 * d)) (⊤ : Opens N) S ≤ hodgeNear S a := by
  rw [← hodgeNear_of_lt (a := fun k => max (k + 1) (a k)) fun k => by simp]
  exact hodgeNear_mono fun k => le_max_right _ _

/-- A form in a chart has the type that it has on the manifold. -/
theorem formInChartB_mem_holFiltration (hN : CommutesWithCharts (complexStructure d) N) {k : ℕ}
    {a : ℤ} {η : (x : N) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ} {p : N}
    {z : EuclideanSpace ℝ (Fin (2 * d))} (hz : z ∈ (extChartAt (𝓡 (2 * d)) p).target)
    (h : (η ((extChartAt (𝓡 (2 * d)) p).symm z) :
      EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ∈ holFiltration (complexStructure d) a k) :
    Manifold.formInChartB (𝓡 (2 * d)) p η z ∈ holFiltration (complexStructure d) a k :=
  compContinuousLinearMap_mem_antiLT (fun v => hN _ _ _ ((extChartAt (𝓡 (2 * d)) p).map_target hz)
    (mem_extChartAt_source _) v) h

/-- The exterior derivative at a point keeps the Hodge filtration. -/
theorem extDeriv_apply_mem_holFiltration (hN : CommutesWithCharts (complexStructure d) N) {k : ℕ}
    {a : ℤ} {η : (x : N) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ} {p : N}
    (h : ∀ᶠ q in 𝓝 p, (η q : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ∈
      holFiltration (complexStructure d) a k) :
    (Manifold.extDeriv (𝓡 (2 * d)) η p : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin (k + 1)]→L[ℝ] ℂ) ∈
      holFiltration (complexStructure d) a (k + 1) := by
  change extDerivWithin (Manifold.formInChartB (𝓡 (2 * d)) p η) (range (𝓡 (2 * d)))
    (extChartAt (𝓡 (2 * d)) p p) ∈ _
  rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ]
  refine extDeriv_mem_holFiltration ?_
  have hc : ContinuousAt (extChartAt (𝓡 (2 * d)) p).symm (extChartAt (𝓡 (2 * d)) p p) :=
    continuousAt_extChartAt_symm p
  have h1 := hc.eventually (by rwa [extChartAt_to_inv])
  filter_upwards [h1, (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)] with z hz hz'
  exact formInChartB_mem_holFiltration hN hz' hz

/-- **The exterior derivative keeps the Hodge filtration near a set.** -/
theorem deriv_mem_hodgeNear (hN : CommutesWithCharts (complexStructure d) N)
    (h : ∀ k, b (k + 1) ≤ a k) (hα : α ∈ hodgeNear S a) :
    openForms.deriv ⊤ α ∈ hodgeNear S b := fun k p hp => by
  cases k with
  | zero =>
    exact Eventually.of_forall fun _ => zero_mem (holFiltration (complexStructure d) (b 0) 0)
  | succ k =>
    filter_upwards [eventually_eventually_nhds.2 (hα k p hp)] with q hq
    rw [openForms.deriv_apply α (Opens.mem_top q)]
    exact holFiltration_anti _ _ (h k) (extDeriv_apply_mem_holFiltration hN hq)

section Action

variable {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N]

theorem smulForm_mem_hodgeNear (hS : ∀ g : G, ∀ p ∈ S, g • p ∈ S) (hα : α ∈ hodgeNear S a)
    (g : G) : smulForm d g α ∈ hodgeNear S a := fun k p hp => by
  have h1 : ContinuousAt (fun p : N => g • p) p :=
    (IsHolomorphicAction.contMDiff_smul (d := d) g).continuous.continuousAt
  filter_upwards [h1.eventually (hα k _ (hS g p hp))] with q hq
  exact compContinuousLinearMap_mem_antiLT
    (IsHolomorphicAction.mfderiv_smul_complexStructure g q) hq

/-- **The projection onto the forms that change by signs keeps the Hodge filtration** near a set
that is kept by the group. -/
theorem signAverage_mem_hodgeNear [Fintype G] {χ : G →* ℤˣ} (hS : ∀ g : G, ∀ p ∈ S, g • p ∈ S)
    (hα : α ∈ hodgeNear S a) : signAverage d χ α ∈ hodgeNear S a := by
  rw [signAverage_apply]
  exact Submodule.smul_mem _ _ (sum_mem fun g _ =>
    Submodule.smul_mem _ _ (smulForm_mem_hodgeNear hS hα g))

end Action

end FurtherNotions.DeligneWeight
