/-
Low regions at both ends of a handle order.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.LowRegion
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.PlanarSystem
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Position

/-!
# Low regions at both ends of a handle order

Planar models for every number of saddles give a handle order with a low region below the lower
level and, turned upside down, one above the upper level.

## Main results

* `Canon.IsHandleOrder.exists_lowRegions_of_models`, `Canon.IsHandleOrder.exists_lowRegions`
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [T2Space W] [CompactSpace W]

/-- Planar models for every number of saddles give a handle order with low regions at both
ends. -/
theorem IsHandleOrder.exists_lowRegions_of_models
    (hmodel : ∀ k : ℕ, ∃ (c : Fin k → ℂ) (ε : ℝ) (Y : E4 → E4) (ψ : ℝ → E4 → E4) (z : Fin k → E4),
      IsLowSystem Y ψ 0 z ∧ Kirby.IsDotConfiguration (range c) ε ∧ Injective c ∧
      Kirby.squeezedHollow c ε 1 ⊆ lowBasin ψ 0 z ∧
      (∀ η ∈ Ioc (0 : ℝ) 1,
        0 ∈ Kirby.openSqueezedHollow c ε η ∧ ∀ u, z u ∈ Kirby.openSqueezedHollow c ε η) ∧
      (∀ η ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Kirby.squeezedHollow c ε η, Kirby.stretchSq η p = 1 →
        ∃ d > 0, HasDerivAt (fun t => Kirby.stretchSq η (ψ t p)) d 0) ∧
      ∀ p ∈ Kirby.squeezedHollow c ε 1, ∀ i, ‖Kirby.secondCoord p - c i‖ = ε →
        ∃ d < 0, HasDerivAt (fun t => ‖Kirby.secondCoord (ψ t p) - c i‖ ^ 2) d 0)
    {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ} (h : IsHandleOrder f X φ a b)
    (o o' : Manifold.Orientation (𝓡 4) W) :
    ∃ (f' : W → ℝ) (X' : W → E4) (φ' : ℝ → W → W) (k : ℕ) (c : Fin k → ℂ) (ε : ℝ) (Φ : E4 → W)
      (U : Set E4) (k' : ℕ) (c' : Fin k' → ℂ) (ε' : ℝ) (Φ' : E4 → W) (U' : Set E4),
      IsHandleOrder f' X' φ' a b ∧ Kirby.IsLowRegion o f' φ' a c ε Φ U ∧
        Kirby.IsLowRegion o' (fun x => -f' x) (fun t => φ' (-t)) (-b) c' ε' Φ' U' := by
  obtain ⟨c, ε, Y, ψ, z, hY, hconf, hc, hsub, hzero, hout, hin⟩ :=
    hmodel {q | IsLinearZero X q 1}.ncard
  obtain ⟨f₁, X₁, φ₁, Φ, U, h₁, -, -, hR⟩ :=
    h.exists_isLowRegion_of_model hY hconf hc hsub hzero hout hin rfl o
  obtain ⟨c', ε', Y', ψ', z', hY', hconf', hc', hsub', hzero', hout', hin'⟩ :=
    hmodel {q | IsLinearZero (fun x => -X₁ x) q 1}.ncard
  obtain ⟨g, Z, θ, Φ', U', h₂, hiff, heq, hR'⟩ :=
    h₁.neg.exists_isLowRegion_of_model hY' hconf' hc' hsub' hzero' hout' hin' rfl o'
  have hN : IsHandleOrder (fun x => -g x) (fun x => -Z x) (fun t => θ (-t)) a b := by
    simpa using h₂.neg
  have hsame : ∀ x, f₁ x ≤ b → -g x = f₁ x ∧ -Z x = X₁ x := fun x hx => by
    obtain ⟨hg, hZ⟩ := heq x (neg_le_neg hx)
    exact ⟨by rw [hg, neg_neg], by rw [hZ, neg_neg]⟩
  have hab := h₁.lt
  have hback : ∀ x, f₁ x ≤ a → ∀ t ≤ 0, θ (-t) x = φ₁ t x := fun x hx t ht => by
    have hcont : Continuous fun s => f₁ (φ₁ s x) :=
      h₁.isMorse.1.continuous.comp (h₁.isFlow.continuous.comp (Continuous.prodMk_left x))
    obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff.1
      ((hcont.tendsto 0).eventually (eventually_lt_nhds
        (show f₁ (φ₁ 0 x) < b by rw [h₁.isFlow.map_zero]; linarith)))
    refine h₁.isFlow.eqOn_of_forall_eq hN.isFlow hN.isGradientLike.1 (a := t - 1) (b := δ)
      ⟨by linarith, hδ⟩ (fun s hs => (hsame _ ?_).2) ⟨by linarith, by linarith⟩
    rcases le_total s 0 with hs0 | hs0
    · have := h₁.isGradientLike.monotone_height h₁.isFlow h₁.isMorse.1 x hs0
      simp only [h₁.isFlow.map_zero] at this
      linarith
    · exact (hδb (by simpa [Real.dist_eq, abs_of_nonneg hs0] using hs.2)).le
  have hφ := hR.congr h₁.isMorse.1.continuous (φ' := fun t => θ (-t)) h₁.isFlow.continuous
    h₁.isFlow.map_zero hN.isFlow.map_zero h₁.isFlow.map_add hN.isFlow.map_add hback
  refine ⟨fun x => -g x, fun x => -Z x, fun t => θ (-t), _, c, ε, Φ, U, _, c', ε', Φ', U', hN,
    { hφ with below := fun q hq => ?_, backward := fun η hη x hx => hφ.backward η hη x ?_ },
    by simpa using hR'⟩
  · have := hR.below q hq
    simp only [(hsame (Φ q) (by linarith)).1, this]
  · rcases le_or_gt (f₁ x) b with hb | hb
    · rwa [(hsame x hb).1] at hx
    · have := (hiff x).2 (neg_lt_neg hb)
      exact absurd hx (by simp only [not_le]; linarith)

/-- A handle order can be changed into one with low regions at both ends. -/
theorem IsHandleOrder.exists_lowRegions {f : W → ℝ} {X : W → E4} {φ : ℝ → W → W} {a b : ℝ}
    (h : IsHandleOrder f X φ a b) (o o' : Manifold.Orientation (𝓡 4) W) :
    ∃ (f' : W → ℝ) (X' : W → E4) (φ' : ℝ → W → W) (k : ℕ) (c : Fin k → ℂ) (ε : ℝ) (Φ : E4 → W)
      (U : Set E4) (k' : ℕ) (c' : Fin k' → ℂ) (ε' : ℝ) (Φ' : E4 → W) (U' : Set E4),
      IsHandleOrder f' X' φ' a b ∧ Kirby.IsLowRegion o f' φ' a c ε Φ U ∧
        Kirby.IsLowRegion o' (fun x => -f' x) (fun t => φ' (-t)) (-b) c' ε' Φ' U' :=
  h.exists_lowRegions_of_models (fun k =>
    let ⟨c, ε, Y, ψ, z, hconf, hc, hY, hsub, hzero, hout, hin⟩ := Kirby.exists_planarSystem k
    ⟨c, ε, Y, ψ, z, hY, hconf, hc, hsub, fun η _ => hzero η, fun η _ p _ => hout η p,
      fun p _ => hin p⟩) o o'

end Canon

end
