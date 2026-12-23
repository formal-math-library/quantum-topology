/-
Analytic functions vanishing on an open part of a connected fibre vanish on it.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpan

/-!
# The identity theorem on a fibre

Where a preconnected fibre of an invariant has a box at each of its points it is locally the
image of a convex slice by an analytic map.  So an analytic function of the ambient space that
vanishes on the part of the fibre in an open set meeting it vanishes on the fibre.

## Main results

* `Goldman.CompactErgodicity.Orbit.eq_zero_on_fibre`: the identity theorem.
-/

open Filter Function Set
open scoped Topology

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U M : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup M] [NormedSpace ℝ M]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {α : Type*} {H : Set V} {F : V → α} {M₀ : α}
  (hboxes : ∀ x ∈ H, F x = M₀ → ∃ (τ : U × M → V) (χ : V → U × M) (W : Set V) (I : Set U)
    (J : Set M), x ∈ W ∧ IsBox H F τ χ W I J)
  (hconn : IsPreconnected {x | x ∈ H ∧ F x = M₀})
  {f : V → Y} (hf : AnalyticOnNhd ℝ f univ) {O : Set V} (hO : IsOpen O)

include hboxes hconn hf hO in
/-- **The identity theorem on a fibre.**  An analytic function that vanishes at the points of a
preconnected fibre in an open set meeting it vanishes at all points of the fibre. -/
theorem eq_zero_on_fibre (hne : ∃ x ∈ O, x ∈ H ∧ F x = M₀)
    (hzero : ∀ x ∈ O, x ∈ H → F x = M₀ → f x = 0) {x : V} (hx : x ∈ H) (hxM : F x = M₀) :
    f x = 0 := by
  let P : Set V := {p | (p ∈ H ∧ F p = M₀) ∧ ∀ᶠ y in 𝓝 p, y ∈ H → F y = M₀ → f y = 0}
  obtain ⟨x₀, hx₀O, hx₀⟩ := hne
  have hsub : {y | y ∈ H ∧ F y = M₀} ⊆ closure P := by
    refine subset_closure_of_isPreconnected hconn (fun y hy => ?_)
      ⟨x₀, hx₀, subset_closure ⟨hx₀, mem_of_superset (hO.mem_nhds hx₀O) hzero⟩⟩
    obtain ⟨τ, χ, W, I, J, hyW, hb⟩ := hboxes y hy.1 hy.2
    refine ⟨W, hb.isOpen_source, hyW, ?_⟩
    rintro ⟨p, ⟨⟨hpH, hpM⟩, hp⟩, hpW⟩ q ⟨hq, hqW⟩
    obtain ⟨hzp, hτp⟩ := hb.right_inv p ⟨hpH, hpW⟩
    set m := (χ p).2
    have hslice : ∀ u ∈ I, τ (u, m) ∈ H ∧ F (τ (u, m)) = M₀ := fun u hu =>
      ⟨(hb.mapsTo (mk_mem_prod hu hzp.2)).1,
        by rw [hb.eq_of_snd_eq (u, m) ⟨hu, hzp.2⟩ (χ p) hzp rfl, hτp, hpM]⟩
    have hτa : ∀ u ∈ I, AnalyticAt ℝ (fun u => τ (u, m)) u := fun u hu =>
      (hb.analyticOn (u, m) ⟨hu, hzp.2⟩).comp₂ analyticAt_id analyticAt_const
    have hga : AnalyticOnNhd ℝ (fun u => f (τ (u, m))) I := fun u hu =>
      (hf _ (mem_univ _)).comp (hτa u hu)
    have hnear : ∀ᶠ u in 𝓝 (χ p).1, f (τ (u, m)) = 0 := by
      have ht : Tendsto (fun u => τ (u, m)) (𝓝 (χ p).1) (𝓝 p) := by
        have h := (hτa _ hzp.1).continuousAt.tendsto
        rwa [show τ ((χ p).1, m) = p from hτp] at h
      filter_upwards [ht.eventually hp, hb.isOpen_fst.mem_nhds hzp.1] with u hu huI
      exact hu (hslice u huI).1 (hslice u huI).2
    have hall := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero hb.convex_fst.isPreconnected
      hzp.1 hnear
    refine subset_closure ⟨hq, mem_of_superset (hb.isOpen_source.mem_nhds hqW)
      fun r hr hrH hrM => ?_⟩
    obtain ⟨hzr, hτr⟩ := hb.right_inv r ⟨hrH, hr⟩
    have hm : (χ r).2 = m := hb.snd_eq r ⟨hrH, hr⟩ p ⟨hpH, hpW⟩ (hrM.trans hpM.symm)
    have h0 : f (τ ((χ r).1, m)) = 0 := hall hzr.1
    rwa [← hm, Prod.mk.eta, hτr] at h0
  refine closure_minimal (t := f ⁻¹' {0}) ?_ ?_ (hsub ⟨hx, hxM⟩)
  · exact fun p hp => hp.2.self_of_nhds hp.1.1 hp.1.2
  · exact isClosed_singleton.preimage hf.continuous

end Goldman.CompactErgodicity.Orbit
