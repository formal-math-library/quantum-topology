/-
The time at which the curves of a field stop at a closed set.
-/
import Canon.Lemmas.Manifold.CurveReach

/-!
# Stopping times

Let the integral curves of a field that start in a set `K` of a compact manifold stop in a closed
set `F`: they reach it inside a closed set `N` and leave `N` at once when they go on.  Then the time
at which they stop is continuous on `K`.

## Main results

* `Checks.Handles.exists_stopTime`: the stopping time.
* `Checks.Handles.exists_flowMap`: the point reached is continuous in starting point and time.
-/

open Set Filter Function Manifold
open scoped ContDiff Topology

noncomputable section

namespace Checks.Handles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {u : ∀ x : M, TangentSpace I x} {K N F : Set M}

/-- A point on the way. -/
theorem exists_curveReaches_mid {q y : M} {s t : ℝ} (h : CurveReaches u q t y)
    (hs : s ∈ uIcc 0 t) : ∃ z, CurveReaches u q s z ∧ CurveReaches u z (t - s) y := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨c s, by simpa using CurveReaches.of_curve hc ordConnected_uIcc left_mem_uIcc hs,
    CurveReaches.of_curve hc ordConnected_uIcc hs right_mem_uIcc⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- From a point on the way to another one. -/
theorem curveReaches_between
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {x y z : M} {s t : ℝ}
    (h : CurveReaches u x s y) (h' : CurveReaches u x t z) : CurveReaches u y (t - s) z := by
  rw [sub_eq_neg_add]
  exact h.symm.trans hu h'

/-- **The stopping time** is continuous. -/
theorem exists_stopTime
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hN : IsClosed N) (hF : IsClosed F)
    (hback : ∀ x y t, 0 ≤ t → CurveReaches u x t y → y ∈ N → x ∈ N)
    (hstop : ∀ z ∈ F, ∀ y ∈ N, ∀ t, 0 < t → ¬ CurveReaches u z t y)
    (hK : ∀ x ∈ K, ∃ t, 0 ≤ t ∧ ∃ y ∈ F ∩ N, CurveReaches u x t y) :
    ∃ τ : M → ℝ, ContinuousOn τ K ∧
      ∀ x ∈ K, 0 ≤ τ x ∧ ∃ y ∈ F ∩ N, CurveReaches u x (τ x) y := by
  classical
  choose! τ hτ0 y hy hxy using hK
  refine ⟨τ, fun x hx => ?_, fun x hx => ⟨hτ0 x hx, y x, hy x hx, hxy x hx⟩⟩
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have hgx : Tendsto id (g : Filter M) (𝓝 x) := hg.trans nhdsWithin_le_nhds
  have hgK : ∀ᶠ i in (g : Filter M), i ∈ K := hg.trans inf_le_right (mem_principal_self K)
  by_cases hB : ∃ B, ∀ᶠ i in (g : Filter M), τ i ≤ B
  · obtain ⟨B, hB⟩ := hB
    obtain ⟨s, -, hs⟩ := isCompact_Icc.ultrafilter_le_nhds' (s := Icc 0 B) (g.map τ)
      (show ∀ᶠ i in (g : Filter M), τ i ∈ Icc 0 B by
        filter_upwards [hB, hgK] with i h1 h2 using ⟨hτ0 i h2, h1⟩)
    have hs : Tendsto τ (g : Filter M) (𝓝 s) := hs
    obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto hu (qs := id) (ys := y) (ts := τ)
      (hgK.mono hxy) hgx hs
    have hzN : z ∈ F ∩ N := (hF.inter hN).mem_of_tendsto hlim (hgK.mono hy)
    rcases lt_trichotomy s (τ x) with h | h | h
    · exact absurd (curveReaches_between hu hz (hxy x hx))
        (hstop z hzN.1 _ (hy x hx).2 _ (sub_pos.2 h))
    · exact h ▸ hs
    · exact absurd (curveReaches_between hu (hxy x hx) hz)
        (hstop _ (hy x hx).1 z hzN.2 _ (sub_pos.2 h))
  · have htop : Tendsto τ (g : Filter M) atTop := tendsto_atTop.2 fun B => by
      have := (not_exists.1 hB) B
      exact (Ultrafilter.eventually_not.2 this).mono fun i hi => (not_le.1 hi).le
    obtain ⟨C, hC, hC0, hlim⟩ := exists_endless_of_tendsto hu (qs := id) (ys := y) (ts := τ)
      (hgK.mono hxy) hgx htop
    have hr : 0 ≤ τ x + 1 := by linarith [hτ0 x hx]
    have hmid : ∀ᶠ i in (g : Filter M), ∃ z ∈ N, CurveReaches u i (τ x + 1) z := by
      filter_upwards [hgK, htop.eventually_ge_atTop (τ x + 1)] with i hi hle
      obtain ⟨z, h1, h2⟩ := exists_curveReaches_mid (s := τ x + 1) (hxy i hi)
        (by rw [uIcc_of_le (hτ0 i hi)]; exact ⟨hr, hle⟩)
      exact ⟨z, hback _ _ _ (sub_nonneg.2 hle) h2 (hy i hi).2, h1⟩
    let zs : M → M := fun i => if h : ∃ z ∈ N, CurveReaches u i (τ x + 1) z then h.choose else i
    have hzs : ∀ᶠ i in (g : Filter M), zs i ∈ N ∧ CurveReaches u i (τ x + 1) (zs i) := by
      filter_upwards [hmid] with i hi
      simp only [zs, dif_pos hi]
      exact hi.choose_spec
    have hCN : C (τ x + 1) ∈ N := hN.mem_of_tendsto
      (hlim _ hr zs (hzs.mono fun i hi => hi.2)) (hzs.mono fun i hi => hi.1)
    have hCr := CurveReaches.of_curve hC ordConnected_Ici self_mem_Ici (mem_Ici.2 hr)
    rw [hC0, sub_zero] at hCr
    exact absurd (curveReaches_between hu (hxy x hx) hCr)
      (hstop _ (hy x hx).1 _ hCN _ (by linarith))

/-- **The flow map.**  The point reached depends continuously on the starting point and the time. -/
theorem exists_flowMap
    (hu : ContMDiff I I.tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle I M)) {X : Type*}
    [TopologicalSpace X] {A : Set X} {x : X → M} {t : X → ℝ} (hx : ContinuousOn x A)
    (ht : ContinuousOn t A) (hA : ∀ p ∈ A, ∃ y, CurveReaches u (x p) (t p) y) :
    ∃ G : X → M, ContinuousOn G A ∧ ∀ p ∈ A, CurveReaches u (x p) (t p) (G p) := by
  classical
  let G : X → M := fun p => if h : ∃ y, CurveReaches u (x p) (t p) y then h.choose else x p
  have hG : ∀ p ∈ A, CurveReaches u (x p) (t p) (G p) := fun p hp => by
    simp only [G, dif_pos (hA p hp)]
    exact (hA p hp).choose_spec
  refine ⟨G, fun p hp => ?_, hG⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hp)
  obtain ⟨z, hz, hlim⟩ := exists_curveReaches_of_tendsto hu
    (eventually_mem_nhdsWithin.mono hG) (hx p hp) (ht p hp)
  rwa [ContinuousWithinAt, (hG p hp).eq hu hz]

end Checks.Handles

end
