/-
The values of the curves near a node.
-/
import Canon.Lemmas.BareCurves.ValueChange

/-!
# The values of the curves near a node

The curves near a node are smoothings, whose domains are made of that of the nodal curve by a change
near the node, or curves that move through it.  Their values are products over the components
without boundary of the nodal curve, times the factor of the other components.

## Main results

* `BareCurves.ChainSystem.eventually_valueAt_eq`: the value of the smoothings.
* `BareCurves.ChainSystem.valueAt_eq_of_isEdgeMotion`: the value of a curve that moves.
* `BareCurves.IsEdgeMotion.exists_forall`: the value before the node does not depend on the
  smoothing.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {J : ℝ → EndoField E X} {V : Type*} [AddCommGroup V] {t₀ : ℝ}

/-- The value before a node does not depend on the smoothing. -/
theorem IsEdgeMotion.exists_forall {u : BareMap L} {w : ℝ → u.carrier → X}
    (hw : IsEdgeMotion J t₀ u w) {T : ℝ × BareMap L → V} {c : ℤˣ} {B : Type*} {P : B → V → Prop}
    (h : ∀ B, ∃ y x, P B x ∧ ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap L) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
        T (t, v) = if t < t₀ then y else y + c • x) :
    ∃ y, ∀ B, ∃ x, P B x ∧ ∀ᶠ t in 𝓝[≠] t₀, ∀ (v : BareMap L) (e : u.carrier → v.carrier),
      IsEdgeHolomorphic (J t) v.toFun → IsOrientedDiffeo e → v.toFun ∘ e = w t →
        T (t, v) = if t < t₀ then y else y + c • x := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨B₀⟩⟩
  · exact ⟨0, fun B => hB.elim B⟩
  obtain ⟨y₀, x₀, -, h₀⟩ := h B₀
  refine ⟨y₀, fun B => ?_⟩
  obtain ⟨y, x, hx, h₁⟩ := h B
  obtain ⟨t, ⟨⟨h2, h3⟩, v, e, hv, he, hve⟩, ht⟩ := ((((h₀.and h₁).filter_mono
    (nhdsWithin_mono t₀ (show Iio t₀ ⊆ {t₀}ᶜ from fun t ht => ne_of_lt ht))).and
      (hw.2.2.2.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have h4 := h2 v e hv he hve
  rw [h3 v e hv he hve, if_pos ht, if_pos ht] at h4
  exact ⟨x, hx, h4 ▸ h₁⟩

variable {F : Set ℂ} {ι : Type} [Fintype ι] {part : R3 → ι} {i : thickening F → X} {R : Type*}
  [CommRing R] [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R}
  {Φ : Homfly.ClosedLink F → V} {u : BareMap (range i)} (C : ChainSystem part J i)
  (hb : IsHomotopyInvariant b)
include hb

namespace ChainSystem

/-- The value of a curve that moves. -/
theorem valueAt_eq_of_isEdgeMotion {v : BareMap (range i)} {w : ℝ → u.carrier → X}
    (hw : IsEdgeMotion J t₀ u w) {t : ℝ} {e : u.carrier → v.carrier} (he : IsOrientedDiffeo e)
    (hv : v.toFun ∘ e = w t) (q : ℝ × R3) :
    C.valueAt a z b Φ q v =
      (∏ᶠ c ∈ closedComponents ∅, closedFactor a b u
        (fun k => C.hits k q v (e '' connectedComponent (Quotient.out c))) (Quotient.out c)) •
      (z ^ (-eulerCharacteristic u.carrier) * ∏ k, a k ^ C.hits k q v (e '' (closedPart ∅)ᶜ)) •
        C.boundaryClass Φ q v := by
  refine C.valueAt_eq_of_isOrientedDiffeo hb he (H := fun p => w (t₀ + p.1 * (t - t₀)) p.2)
    ?_ ?_ ?_ q
  · exact hw.1.continuous.comp (by fun_prop : Continuous fun p : ℝ × u.carrier =>
      (t₀ + p.1 * (t - t₀), p.2))
  · exact fun p => by rw [zero_mul, add_zero, hw.2.1]
  · exact fun p => by rw [one_mul, add_sub_cancel, ← hv, Function.comp_apply]

/-- The values of the smoothings of a curve `u`: they are made of `u` by a change in the part `N`,
and their numbers of hits and the class of their boundary are constant. -/
theorem eventually_valueAt_eq [IsManifold 𝓘(ℝ, E) ∞ X] {τ : ℝ → ℝ × R3} {v : ℝ → BareMap (range i)}
    {D : ℝ → Set u.carrier} {N : Set u.carrier} {φ : ∀ r, u.carrier → (v r).carrier}
    {f : ℝ → u.carrier → X} (h : ∀ᶠ r in 𝓝[>] 0, IsChange (D r) N (φ r) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (φ r) (closedPart N) ∧
      ∀ p ∈ closedPart N, (BorderedRiemannSurface.orientation u.carrier).PreservesAt
        (BorderedRiemannSurface.orientation (v r).carrier) (φ r) p ∧ (v r).toFun (φ r p) = f r p)
    (hf : ∀ p ∈ closedPart N, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × u.carrier => f q.1 q.2) (0, p)) (hf0 : f 0 = u.toFun) {χ : ℤ}
    (hχ : ∀ᶠ r in 𝓝[>] 0, eulerCharacteristic (v r).carrier = χ) {n : ι → ℤ}
    (hn : ∀ k, ∀ᶠ r in 𝓝[>] 0, C.hits k (τ r) (v r) (openPart (v r).carrier) = n k)
    {n' : ι → ConnectedComponents u.carrier → ℤ} (hn' : ∀ k, ∀ c ∈ closedComponents N,
      ∀ᶠ r in 𝓝[>] 0, C.hits k (τ r) (v r) (φ r '' connectedComponent (Quotient.out c)) = n' k c)
    {x : V} (hx : ∀ᶠ r in 𝓝[>] 0, C.boundaryClass Φ (τ r) (v r) = x) :
    ∀ᶠ r in 𝓝[>] 0, C.valueAt a z b Φ (τ r) (v r) =
      (∏ᶠ c ∈ closedComponents N, closedFactor a b u (fun k => n' k c) (Quotient.out c)) •
        (z ^ (-χ) * ∏ k, a k ^ n k) • x := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have : Finite (ConnectedComponents u.carrier) := finite_of_compact_of_discrete
  have h1 : ∀ᶠ r in 𝓝[>] 0, ∀ k, ∀ c ∈ closedComponents N,
      C.hits k (τ r) (v r) (φ r '' connectedComponent (Quotient.out c)) = n' k c :=
    eventually_all.2 fun k => eventually_all.2 fun c => eventually_all.2 fun hc => hn' k c hc
  filter_upwards [h, h1, eventually_all.2 hn, hχ, hx, (eventually_exists_homotopy
    (isClopen_closedPart N).isClosed.isCompact hf).filter_mono nhdsWithin_le_nhds]
    with r ⟨h2, h3, h4⟩ h5 h6 h7 h8 ⟨H, hH, h9, h10⟩
  rw [C.valueAt_eq hb h2 h3 (fun p hp => (h4 p hp).1) hH (fun p hp => hf0 ▸ h9 p hp)
    (fun p hp => (h10 p hp).trans (h4 p hp).2.symm), h7, h8]
  simp only [h6]
  congr 1
  exact finprod_mem_congr rfl fun c hc => by rw [funext fun k => h5 k c hc]

end ChainSystem

end BareCurves
