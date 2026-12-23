/-
Descending on a level inside an open set.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.FunctionChart

/-!
# Descending on a level

In a compact set `K` where, off an exceptional set `E`, every point lies in an open set `R` and
has points of `K` next to it at which a function is lower, every component of `R` that meets `K`
has a point of `K ∩ E` in its closure: a point where the function is least.  On a level of a
function such points exist wherever the two functions have independent differentials.

## Main results

* `Canon.Sutured.exists_mem_closure_component_of_descent`
* `Canon.Sutured.frequently_lt_on_level`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- In a compact set in which a function can be lowered next to every point off `E`, all of which
are in the open set `R`, the closure of a component of `R` that meets the set meets `E` there. -/
theorem exists_mem_closure_component_of_descent {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {R K E : Set X} (hR : IsOpen R) (hK : IsCompact K) {g : X → ℝ}
    (hg : ContinuousOn g K)
    (hstep : ∀ q ∈ K, q ∈ E ∨ q ∈ R ∧ ∃ᶠ y in 𝓝 q, y ∈ K ∧ g y < g q) {p : X} (hpR : p ∈ R)
    (hpK : p ∈ K) : (closure (connectedComponentIn R p) ∩ (K ∩ E)).Nonempty := by
  set C := connectedComponentIn R p
  have hKC : IsCompact (K ∩ closure C) := hK.inter_right isClosed_closure
  obtain ⟨q, ⟨hqK, hqC⟩, hmin⟩ := hKC.exists_isMinOn
    ⟨p, hpK, subset_closure (mem_connectedComponentIn hpR)⟩ (hg.mono inter_subset_left)
  rcases hstep q hqK with hE | ⟨hqR, hlow⟩
  · exact ⟨q, hqC, hqK, hE⟩
  exfalso
  have hV : connectedComponentIn R q ∈ 𝓝 q :=
    hR.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqR)
  obtain ⟨z, hzq, hzC⟩ := mem_closure_iff_nhds.1 hqC _ hV
  have hCq : connectedComponentIn R q = C :=
    (connectedComponentIn_eq hzq).trans (connectedComponentIn_eq hzC).symm
  obtain ⟨y, ⟨hyK, hlt⟩, hy⟩ := (hlow.and_eventually hV).exists
  exact (hmin ⟨hyK, subset_closure (hCq ▸ hy)⟩).not_gt hlt

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- On a level of a function, next to a point where the differential of a second function is
independent, there are points where that one is lower. -/
theorem frequently_lt_on_level {u g : N → ℝ} {U : Set N} (hU : IsOpen U) {q : N} (hq : q ∈ U)
    (hu : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ u U) (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g U)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (u y, g y)) q)) :
    ∃ᶠ y in 𝓝 q, u y = u q ∧ g y < g q := by
  obtain ⟨e, -, hqe, -, -, hev⟩ := exists_chart_two_functions hU hq hu hg hs
  set z : ℝ → EuclideanSpace ℝ (Fin 3) := fun t =>
    e q - t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hz
  have hzc : Tendsto z (𝓝[>] 0) (𝓝 (e q)) := by
    have : Continuous z := by fun_prop
    simpa [hz] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun t => e.symm (z t)) (𝓝[>] 0) (𝓝 q) := by
    have := (e.continuousAt_symm (e.map_source hqe)).tendsto.comp hzc
    rwa [e.left_inv hqe] at this
  refine hy.frequently (Eventually.frequently ?_)
  filter_upwards [hzc.eventually (e.open_target.mem_nhds (e.map_source hqe)),
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  obtain ⟨h0, h1⟩ := hev _ (e.map_target ht)
  obtain ⟨g0, g1⟩ := hev q hqe
  rw [e.right_inv ht] at h0 h1
  rw [← h0, ← h1, ← g0, ← g1]
  simp [hz, ht0]

end Canon.Sutured
