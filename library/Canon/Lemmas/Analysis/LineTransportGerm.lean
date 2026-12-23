/-
Near a transport curve the ends of transport curves are a smooth function.
-/
import Canon.Lemmas.Analysis.LineTransport

/-!
# The germ of transport by a smooth connection

Near the starting point of a transport curve, transport is one smooth function of the starting point
and the parameter.

## Main results

* `LineTransport.exists_contDiff_eventuallyEq_endPoint`
* `LineTransport.endPoint_zero`: transport of the vector zero does nothing.
-/

open Set Filter Topology
open scoped ContDiff

namespace LineTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  {O : Set E} {L : E → S →L[ℝ] E} {v : S} {γ : ℝ → E}

/-- Transport of the vector zero does nothing. -/
theorem endPoint_zero (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O) {x : E} (hx : x ∈ O) :
    endPoint O L x 0 = x :=
  endPoint_eq hO hL (γ := fun _ ↦ x) (fun t _ ↦ ⟨hx, by simpa using hasDerivAt_const t x⟩) rfl

/-- Near a transport curve its end is a smooth function of the starting point and the parameter. -/
theorem exists_contDiff_eventuallyEq_endPoint (hO : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hγ : IsCurve O L v γ) : ∃ G : E × S → E, ContDiff ℝ ∞ G ∧
      (fun p : E × S ↦ endPoint O L p.1 p.2) =ᶠ[𝓝 (γ 0, v)] G := by
  obtain ⟨X, hXs, hXc, hX0, N, hN, hKN, hNO, hX⟩ :=
    exists_field hO hL (isCompact_Icc.image_of_continuousOn hγ.continuousOn)
      (image_subset_iff.2 fun t ht ↦ (hγ t ht).1) v
  obtain ⟨K', C, hK', -⟩ := SmoothFlow.exists_lipschitzWith_bound (hXs.of_le (by simp)) hXc
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  have hev : ∀ᶠ p in 𝓝 ((γ 0, v) : E × S), ∀ t ∈ Icc (0 : ℝ) 1, Θ t p ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht ↦ ?_
    have h : Continuous fun q : (E × S) × ℝ ↦ Θ q.2 q.1 :=
      hΘs.continuous.comp (continuous_snd.prodMk continuous_fst)
    refine h.continuousAt.preimage_mem_nhds (hN.mem_nhds ?_)
    rw [hγ.eq_flow hK' h0 hΘ hX (fun s hs ↦ hKN ⟨⟨s, hs, rfl⟩, rfl⟩) ht]
    exact hKN ⟨⟨t, ht, rfl⟩, rfl⟩
  refine ⟨_, (hΘs.comp ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_id)).fst, ?_⟩
  filter_upwards [hev] with p hp
  -- the second component of a solution is constant, so the first one is a transport curve
  have hd : ∀ t, HasDerivAt (fun s ↦ (Θ s p).2) 0 t := fun t ↦ by
    simpa [hX0, Function.comp_def] using
      (ContinuousLinearMap.snd ℝ E S).hasFDerivAt.comp_hasDerivAt t (hΘ t p)
  have hsnd : ∀ t, (Θ t p).2 = p.2 := fun t ↦ by
    simpa [h0] using is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) t 0
  refine endPoint_eq hO hL (γ := fun t ↦ (Θ t p).1) (fun t ht ↦ ⟨(hNO (hp t ht)).1, ?_⟩)
    (by simp [h0])
  have h := (ContinuousLinearMap.fst ℝ E S).hasFDerivAt.comp_hasDerivAt t (hΘ t p)
  rw [hX _ (hp t ht), hsnd t] at h
  exact h

end LineTransport
