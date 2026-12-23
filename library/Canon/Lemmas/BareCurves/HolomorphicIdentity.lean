/-
The identity theorem on surfaces with boundary.
-/
import Canon.Lemmas.BareCurves.SimpleValue
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.RiemannSurface.BorderedInterior

/-!
# The identity theorem on surfaces with boundary

## Main results

* `BareCurves.eventually_eq_of_frequently`: a holomorphic function that is locally constant at
  points near `p` is constant near `p`.
* `BareCurves.exists_partialDeriv_ne_zero_of_injOn`: an injective function has a derivative that is
  not zero.
-/

open BorderedRiemannSurface Complex DiscBranchedCover Filter Manifold Set Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {O : Set S} {f : S → ℂ}

/-- **The identity theorem.** -/
theorem eventually_eq_of_frequently (hO : IsOpen O) (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f O)
    (hd : ∀ p ∈ O, partialDeriv f 0 p = I * partialDeriv f 1 p) {p : S} (hp : p ∈ O) {c : ℂ}
    (h : ∃ᶠ q in 𝓝 p, ∀ᶠ r in 𝓝 q, f r = c) : ∀ᶠ q in 𝓝 p, f q = c := by
  obtain ⟨U, hUO, hU, hpU, -, e, he, -, A, hA, hAo, hAc, -, hAU, hcl⟩ :=
    exists_halfDisc (hO.mem_nhds hp)
  obtain ⟨q, hq, hqU⟩ := (h.and_eventually (hU.mem_nhds hpU)).exists
  have h1 {z : ℂ} (hz : z ∈ A) : insideParam e z ∈ O :=
    hUO (hAU.subset (mem_image_of_mem _ hz)).1
  have h2 : DifferentiableOn ℂ (fun z => f (insideParam e z)) A := fun z hz =>
    (differentiableAt_param he ⟨(hA hz).1.le, (hA hz).2⟩ (hA hz).1
      ((hf.contMDiffAt (hO.mem_nhds (h1 hz))).mdifferentiableAt (by simp))
        (hd _ (h1 hz))).differentiableWithinAt
  obtain ⟨_, h3, a, ha, rfl⟩ := mem_closure_iff_nhds.1 (hcl hqU) _ (eventually_eventually_nhds.2 hq)
  have h4 : EqOn (fun z => f (insideParam e z)) (fun _ => c) A :=
    (h2.analyticOnNhd hAo).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      hAc.isPreconnected ha ((continuousAt_insideParam (hA ha).2).eventually h3)
  filter_upwards [hU.mem_nhds hpU] with r hr
  by_contra h5
  obtain ⟨_, h6, b, hb, rfl⟩ := mem_closure_iff_nhds.1 (hcl hr) _
    ((hf.continuousOn.continuousAt (hO.mem_nhds (hUO hr))).eventually_ne h5)
  exact h6 (h4 hb)

/-- A function that is injective near a point is not constant there. -/
theorem frequently_ne_of_injOn (hO : IsOpen O) (hf : InjOn f O) {p : S} (hp : p ∈ O) :
    ∃ᶠ q in 𝓝 p, f q ≠ f p := fun h => by
  have h1 : ∀ᶠ q in 𝓝[≠] p, q ≠ p ∧ f q = f p ∧ q ∈ O :=
    eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
      ((h.mono fun _ => not_not.1).and (hO.eventually_mem hp)))
  obtain ⟨q, -, hqp, hq, hqO⟩ := ((frequently_mem_interior p).and_eventually h1).exists
  exact hqp (hf hqO hp hq)

/-- An injective function has a derivative that is not zero. -/
theorem exists_partialDeriv_ne_zero_of_injOn (hO : IsOpen O) (hO' : O.Nonempty)
    (hf : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f O)
    (hd : ∀ p ∈ O, partialDeriv f 0 p = I * partialDeriv f 1 p) (hi : InjOn f O) :
    ∃ p ∈ O, partialDeriv f 1 p ≠ 0 := by
  obtain ⟨p, hp⟩ := hO'
  by_contra! h
  have key (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) (h0 : T (EuclideanSpace.single 0 1) = 0)
      (h1 : T (EuclideanSpace.single 1 1) = 0) : T = 0 := ContinuousLinearMap.ext fun v => by
    have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    rw [hv]
    simp [h0, h1]
  exact frequently_ne_of_injOn hO hi hp (by
    simpa using eventually_eq_of_mfderiv_eq_zero hO (fun q hq =>
      (hf.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)) (fun q hq =>
        key _ ((hd q hq).trans (by rw [h q hq, mul_zero])) (h q hq)) hp)

end BareCurves
