import Canon.Lemmas.CompleteStructure.Analytic
import Canon.Lemmas.CompleteStructure.AnalyticIsometry
import Canon.Lemmas.CompleteStructure.Developing

/-!
# Continuation of hyperbolic charts along paths

Let `p : E → X` be a covering of a space with a hyperbolic atlas, `δ` a path of `E` and `φ₀` a chart
at the point `p (δ 0)`. A continuation of `φ₀` along the path `p ∘ δ` is a family of maps `c t`,
defined near `p (δ t)`, such that `c 0` is `φ₀` near `p (δ 0)` and `c s` is `c t` near `p (δ s)` for
`s` close to `t`. A developing map `dev` of `E` gives such a continuation by charts followed by
isometries, with `dev = c t ∘ p` near `δ t`. Continuations by real analytic maps are unique near the
points of the path. So the developing map is the result of continuing one chart analytically along
all paths.

## Main results

* `ComparisonTheorems.CompleteStructure.exists_continuation`: a developing map gives continuations.
* `ComparisonTheorems.CompleteStructure.eventually_continuation_eq`: continuations are unique.
-/

open Hyperbolic Topology Filter unitInterval

namespace ComparisonTheorems.CompleteStructure

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  {atlas : Set (OpenPartialHomeomorph X UpperHalfSpace)}

/-- A property of the points of the unit interval that holds at `0`, and that holds at all points
close to a given point if and only if it holds at this point, holds everywhere. -/
theorem forall_of_eventually_iff {P : I → Prop} (h0 : P 0) (h : ∀ t, ∀ᶠ s in 𝓝 t, P s ↔ P t)
    (t : I) : P t := by
  have hc : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun t =>
    (h t).mono fun s hs => propext hs
  rw [hc.apply_eq_of_preconnectedSpace t 0]
  exact h0

/-- **Existence of continuations.** Let `dev` be a developing map on the total space of a local
homeomorphism `p : E → X` and `δ` a path of `E`. Along the path `p ∘ δ` there are maps `c t` to
hyperbolic 3-space, each of them near `p (δ t)` a chart followed by an isometry, such that `c s` is
`c t` near `p (δ s)` for `s` close to `t` and `dev` is `c t ∘ p` near `δ t`. -/
theorem exists_continuation (hp : IsLocalHomeomorph p) {dev : E → UpperHalfSpace}
    (hdev : ∀ φ ∈ atlas, ∀ e : E, p e ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ q in 𝓝 e, dev q = g (φ (p q))) (δ : C(I, E)) :
    ∃ c : I → X → UpperHalfSpace,
      (∀ t, ∀ φ ∈ atlas, p (δ t) ∈ φ.source →
        ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 (p (δ t)), c t y = g (φ y)) ∧
      (∀ t, ∀ᶠ s in 𝓝 t, ∀ᶠ y in 𝓝 (p (δ s)), c s y = c t y) ∧
      ∀ t, ∀ᶠ q in 𝓝 (δ t), dev q = c t (p q) := by
  -- local sections of `p` along the path
  choose s hsδ hps using fun t => hp (δ t)
  have hγ : ∀ t r, δ r ∈ (s t).source → p (δ r) ∈ (s t).target := fun t r hr => by
    rw [hps t]
    exact (s t).map_source hr
  have hsymm : ∀ t r, δ r ∈ (s t).source → Tendsto (s t).symm (𝓝 (p (δ r))) (𝓝 (δ r)) := by
    intro t r hr
    have h := (s t).continuousAt_symm (hγ t r hr)
    rwa [ContinuousAt, hps t, (s t).left_inv hr, ← hps t] at h
  have hinv : ∀ t r, δ r ∈ (s t).source → ∀ᶠ y in 𝓝 (p (δ r)), p ((s t).symm y) = y := by
    intro t r hr
    filter_upwards [(s t).open_target.mem_nhds (hγ t r hr)] with y hy
    rw [hps t, (s t).right_inv hy]
  refine ⟨fun t y => dev ((s t).symm y), fun t φ hφ ht => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨g, hg⟩ := hdev φ hφ (δ t) ht
    refine ⟨g, ?_⟩
    filter_upwards [(hsymm t t (hsδ t)).eventually hg, hinv t t (hsδ t)] with y h1 h2
    rw [h1, h2]
  · filter_upwards [δ.continuous.continuousAt.eventually ((s t).open_source.mem_nhds (hsδ t))]
      with r hr
    filter_upwards [(hsymm t r hr).eventually ((s r).open_source.mem_nhds (hsδ r)), hinv t r hr,
      (s r).open_target.mem_nhds (hγ r r (hsδ r))] with y h1 h2 h3
    refine congrArg dev ((s r).injOn ((s r).map_target h3) h1 ?_)
    rw [(s r).right_inv h3, ← hps r, h2]
  · filter_upwards [(s t).open_source.mem_nhds (hsδ t)] with q hq
    rw [hps t, (s t).left_inv hq]

/-- **Uniqueness of analytic continuation.** Let `f t` and `c t` be two families of maps to
hyperbolic 3-space along a path `γ`, each of them near each point of the path the same map for all
parameters close to a given one. If `f t` is real analytic at `γ t` in a chart, if `c t` is near
`γ t` a chart followed by an isometry, and if `f 0` and `c 0` agree near `γ 0`, then `f t` and `c t`
agree near `γ t` for all `t`. -/
theorem eventually_continuation_eq {γ : C(I, X)} {f c : I → X → UpperHalfSpace}
    (hf : ∀ t, ∃ φ ∈ atlas, γ t ∈ φ.source ∧ ∃ F : ℂ × ℝ → ℂ × ℝ,
      AnalyticAt ℝ F ((φ (γ t)).z, (φ (γ t)).t) ∧
        ∀ᶠ y in 𝓝 (γ t), ((f t y).z, (f t y).t) = F ((φ y).z, (φ y).t))
    (hff : ∀ t, ∀ᶠ s in 𝓝 t, ∀ᶠ y in 𝓝 (γ s), f s y = f t y)
    (hc : ∀ t, ∀ φ ∈ atlas, γ t ∈ φ.source →
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ y in 𝓝 (γ t), c t y = g (φ y))
    (hcc : ∀ t, ∀ᶠ s in 𝓝 t, ∀ᶠ y in 𝓝 (γ s), c s y = c t y)
    (h0 : ∀ᶠ y in 𝓝 (γ 0), f 0 y = c 0 y) (t : I) : ∀ᶠ y in 𝓝 (γ t), f t y = c t y := by
  refine forall_of_eventually_iff (P := fun t => ∀ᶠ y in 𝓝 (γ t), f t y = c t y) h0 (fun t => ?_) t
  obtain ⟨φ, hφ, hx, F, hF, hFf⟩ := hf t
  obtain ⟨g, hg⟩ := hc t φ hφ hx
  obtain ⟨G, hG, hGg⟩ := exists_analyticAt_isometry g
  have hcG : ∀ᶠ y in 𝓝 (γ t), ((c t y).z, (c t y).t) = G ((φ y).z, (φ y).t) :=
    hg.mono fun y hy => by
      rw [hy]
      exact hGg (φ y)
  have h := eventually_eventually_eq_iff hx hF hFf (hG _ (φ (γ t)).t_pos) hcG
  filter_upwards [hff t, hcc t, γ.continuous.continuousAt.eventually h] with s h1 h2 h3
  refine Iff.trans ⟨fun k => ?_, fun k => ?_⟩ h3
  · filter_upwards [k, h1, h2] with y k1 k2 k3
    rw [← k2, k1, k3]
  · filter_upwards [k, h1, h2] with y k1 k2 k3
    rw [k2, k1, k3]

end ComparisonTheorems.CompleteStructure
