/-
A holomorphic family meets the divisor of a point at isolated times.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.DivisorCount

/-!
# Isolated meetings with a divisor

A map of a compact set of the plane into a symmetric product, holomorphic in the interior, whose
boundary values avoid the divisor of a point, meets it in the interior only and at isolated times,
when the interior is connected and dense in the set.

## Main results

* `FloerAnalysis.Bubble.eventually_mem_points_or_notMem`: the local dichotomy.
* `FloerAnalysis.Bubble.mem_interior_and_isolated_of_dichotomy`: its consequence.
* `FloerAnalysis.Bubble.mem_interior_and_isolated`: the case of a holomorphic map.
-/

open Set Filter Metric Topology HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Bubble

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- **The local dichotomy.**  Near a time at which a continuous map, holomorphic nearby, meets
the divisor of `p`, the meetings fill a neighbourhood or are isolated. -/
theorem eventually_mem_points_or_notMem {f : ℂ → SymmetricProductSpace S d} {w : ℂ} {p : S}
    (hfc : ContinuousAt f w)
    (hhol : ∀ᶠ y in 𝓝 w, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f y ∧
      planeDeriv f y Complex.I = Complex.I • planeDeriv f y 1)
    (hpw : p ∈ SymmetricProductSpace.points (f w)) :
    (∀ᶠ y in 𝓝 w, p ∈ SymmetricProductSpace.points (f y)) ∨
      ∀ᶠ y in 𝓝[≠] w, p ∉ SymmetricProductSpace.points (f y) := by
  classical
  set H : Set ℂ := {w | p ∈ SymmetricProductSpace.points (f w)}
  change H ∈ 𝓝 w ∨ ∀ᶠ y in 𝓝[≠] w, y ∉ H
  set e := chartAt (Fin d → ℂ) (f w) with he
  set φ := Classical.choose
    (SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (f w))
  have hpφ : p ∈ φ.source := (mem_chart_source (Fin d → ℂ) (f w)) p hpw
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hhol
    (hfc.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source _ (f w)))))
  set F : ℂ → ℂ := fun y => CLS.value (φ p) (e (f y)) with hF
  have hd : ∀ y ∈ ball w r, DifferentiableAt ℂ F y := fun y hy => by
    obtain ⟨hmd, hCR⟩ := (hrs hy).1
    have hch := differentiableAt_chartAt_comp_of_mfderiv hmd hCR (hrs hy).2
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_pi.1 hch j).mul_const _)
  have han : AnalyticAt ℂ F w := DifferentiableOn.analyticAt
    (fun y hy => (hd y hy).differentiableWithinAt) (ball_mem_nhds w hr)
  have hiff : ∀ᶠ y in 𝓝 w, y ∈ H ↔ F y = 0 := by
    filter_upwards [ball_mem_nhds w hr] with y hy
    exact CLS.mem_points_iff (hrs hy).2 hpφ
  refine han.eventually_eq_zero_or_eventually_ne_zero.imp (fun h => ?_) fun h => ?_
  · filter_upwards [h, hiff] with y hy hy' using hy'.2 hy
  · filter_upwards [h, eventually_nhdsWithin_of_eventually_nhds hiff] with y hy hy' using
      fun hyH => hy (hy'.1 hyH)

omit [Nonempty S] in
/-- **Isolated meetings by a dichotomy.**  A map of a compact set whose boundary values avoid the
divisor of a point and whose meetings with it in the interior fill a neighbourhood or are isolated
has isolated meetings only, when the interior is connected and dense in the set. -/
theorem mem_interior_and_isolated_of_dichotomy [CompactSpace S]
    {f : ℂ → SymmetricProductSpace S d} {Q : Set ℂ}
    (hQ : IsCompact Q) (hconn : IsPreconnected (interior Q)) (hcl : Q ⊆ closure (interior Q))
    (hne : (Q \ interior Q).Nonempty) (hfc : ContinuousOn f Q) {p : S}
    (hdich : ∀ w ∈ interior Q, p ∈ SymmetricProductSpace.points (f w) →
      (∀ᶠ y in 𝓝 w, p ∈ SymmetricProductSpace.points (f y)) ∨
        ∀ᶠ y in 𝓝[≠] w, p ∉ SymmetricProductSpace.points (f y))
    (hbd : ∀ z ∈ Q, z ∉ interior Q → p ∉ SymmetricProductSpace.points (f z))
    {z : ℂ} (hz : z ∈ Q) (hpz : p ∈ SymmetricProductSpace.points (f z)) :
    z ∈ interior Q ∧ ∀ᶠ w in 𝓝[≠] z, p ∉ SymmetricProductSpace.points (f w) := by
  classical
  refine ⟨by_contra fun h => hbd z hz h hpz, ?_⟩
  set H : Set ℂ := {w | p ∈ SymmetricProductSpace.points (f w)} with hH
  replace hdich : ∀ w ∈ interior Q, w ∈ H → H ∈ 𝓝 w ∨ ∀ᶠ y in 𝓝[≠] w, y ∉ H := hdich
  have hzi : z ∈ interior Q := by_contra fun h => hbd z hz h hpz
  refine (hdich z hzi hpz).resolve_left fun hfill => ?_
  -- the meetings fill the interior, so the closure
  have hclosed : ∀ w ∈ closure (H ∩ Q), w ∈ H := by
    intro w hcl'
    have hK : IsClosed (Q ∩ f ⁻¹' {s | p ∈ SymmetricProductSpace.points s}) := by
      refine hfc.preimage_isClosed_of_isClosed hQ.isClosed ?_
      rw [← SymmetricProductSpace.isQuotientMap_mk.isClosed_preimage]
      simp only [preimage_ofPred_eq, SymmetricProductSpace.mem_points_mk]
      rw [ofPred_exists]
      exact isClosed_iUnion_of_finite fun k => isClosed_eq (continuous_apply k) continuous_const
    exact (closure_minimal (fun y hy => (⟨hy.2, hy.1⟩ : y ∈ Q ∩ f ⁻¹' _)) hK hcl').2
  have hsub : interior Q ⊆ interior H := by
    refine hconn.subset_of_closure_inter_subset isOpen_interior
      ⟨z, hzi, mem_interior_iff_mem_nhds.2 hfill⟩ ?_
    rintro w ⟨hwcl, hwi⟩
    have hwcl' : w ∈ closure (interior H ∩ interior Q) :=
      mem_closure_iff_nhds.2 fun U hU => by
        obtain ⟨y, ⟨hyU, hyQ⟩, hyH⟩ := mem_closure_iff_nhds.1 hwcl (U ∩ interior Q)
          (inter_mem hU (isOpen_interior.mem_nhds hwi))
        exact ⟨y, hyU, hyH, hyQ⟩
    have hwH : w ∈ H := hclosed w
      (closure_mono (inter_subset_inter interior_subset interior_subset) hwcl')
    refine mem_interior_iff_mem_nhds.2 ((hdich w hwi hwH).resolve_right fun hiso => ?_)
    obtain ⟨y, ⟨hy, hyw⟩, hyH⟩ : ∃ y, (y ∉ H ∧ y ≠ w) ∧ y ∈ interior H := by
      have hnew : w ∉ interior H := fun hw' => by
        obtain ⟨y, hy1, hy2⟩ := (hiso.and (eventually_nhdsWithin_of_eventually_nhds
          (mem_interior_iff_mem_nhds.1 hw'))).exists
        exact hy1 hy2
      obtain ⟨y, ⟨hy1, hy2⟩⟩ := mem_closure_iff_nhds.1 hwcl _
        (eventually_nhdsWithin_iff.1 hiso)
      exact ⟨y, ⟨hy1 fun e => hnew (e ▸ hy2), fun e => hnew (e ▸ hy2)⟩, hy2⟩
    exact hy (interior_subset hyH)
  obtain ⟨w, hwQ, hwi⟩ := hne
  exact hbd w hwQ hwi (hclosed w
    (closure_mono (fun y hy => (⟨interior_subset (hsub hy), interior_subset hy⟩ : y ∈ H ∩ Q))
      (hcl hwQ)))

/-- **Isolated meetings.** -/
theorem mem_interior_and_isolated [CompactSpace S] {f : ℂ → SymmetricProductSpace S d} {Q : Set ℂ}
    (hQ : IsCompact Q) (hconn : IsPreconnected (interior Q)) (hcl : Q ⊆ closure (interior Q))
    (hne : (Q \ interior Q).Nonempty) (hfc : ContinuousOn f Q)
    (hhol : ∀ z ∈ interior Q, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) f z ∧
      planeDeriv f z Complex.I = Complex.I • planeDeriv f z 1)
    {p : S} (hbd : ∀ z ∈ Q, z ∉ interior Q → p ∉ SymmetricProductSpace.points (f z))
    {z : ℂ} (hz : z ∈ Q) (hpz : p ∈ SymmetricProductSpace.points (f z)) :
    z ∈ interior Q ∧ ∀ᶠ w in 𝓝[≠] z, p ∉ SymmetricProductSpace.points (f w) :=
  mem_interior_and_isolated_of_dichotomy hQ hconn hcl hne hfc (fun _ hw hpw =>
    eventually_mem_points_or_notMem (hfc.continuousAt (mem_interior_iff_mem_nhds.1 hw))
      (eventually_of_mem (isOpen_interior.mem_nhds hw) hhol) hpw) hbd hz hpz

end FloerAnalysis.Bubble

end
