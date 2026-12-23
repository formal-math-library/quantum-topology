/-
The data of a presentation of a closed connected oriented four-manifold.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Columns
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.LowRegions
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Exists

/-!
# Handle orders in position for a presentation

A handle order with low regions at both ends is changed over the middle band, boxes are taken at
its saddles of index two, and the lower region is squeezed, until thin columns over these saddles
stand on the hollow ball off its holes.

## Main results

* `Kirby.exists_lowData`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  [CompactSpace W] [ConnectedSpace W]

/-- A closed connected oriented manifold has a handle order with low regions at both ends and
boxes at the saddles of index two whose sides leave the lower hollow ball off the holes, on thin
columns. -/
theorem exists_lowData (o : Manifold.Orientation (𝓡 4) W) :
    ∃ (f : W → ℝ) (X : W → E4) (φ : ℝ → W → W) (a b : ℝ) (k : ℕ) (c : Fin k → ℂ) (ε : ℝ)
      (Φ : E4 → W) (U : Set E4) (k' : ℕ) (c' : Fin k' → ℂ) (ε' : ℝ) (Φ' : E4 → W) (U' : Set E4)
      (m : ℕ) (B : Fin m → ℂ × ℂ → W) (δ ρ : ℝ),
      IsHandleOrder f X φ a b ∧ IsLowRegion o f φ a c ε Φ U ∧
      IsLowRegion o (fun x => -f x) (fun t => φ (-t)) (-b) c' ε' Φ' U' ∧
      IsBoxSystem f X φ a B ∧ IsColumns f φ b Φ c ε B δ ρ := by
  obtain ⟨f₀, X₀, φ₀, a, b, h₀⟩ := exists_isHandleOrder (M := W)
  obtain ⟨f, X₁, φ₁, k, c, ε, Φ, U, k', c', ε', Φ', U', h₁, hR₁, hR₁'⟩ :=
    h₀.exists_lowRegions o o
  obtain ⟨A, hA, hAc, -, hAmem⟩ := hR₁.exists_curves h₁
  obtain ⟨X, φ, h, heq, hdesc⟩ := h₁.exists_descendsOff hA hAc
  have hfc := h.isMorse.1
  have hlo : IsFlowPairBelow f X₁ X φ₁ φ a :=
    ⟨hfc, h₁.isGradientLike, h.isGradientLike, h₁.isFlow, h.isFlow,
      fun x hx => heq x fun hI => hI.1.not_ge hx⟩
  have hhi : IsFlowPairBelow (fun x => -f x) (fun x => -X₁ x) (fun x => -X x) (fun t => φ₁ (-t))
      (fun t => φ (-t)) (-b) :=
    ⟨hfc.neg, h₁.neg.isGradientLike, h.neg.isGradientLike, h₁.neg.isFlow, h.neg.isFlow,
      fun x hx => congrArg Neg.neg (heq x fun hI => hI.2.not_ge (neg_le_neg_iff.1 hx))⟩
  have hR := hR₁.congr hfc.continuous h₁.isFlow.continuous h₁.isFlow.map_zero h.isFlow.map_zero
    h₁.isFlow.map_add h.isFlow.map_add fun x hx t ht => hlo.flow_eq hx ht
  have hR' := hR₁'.congr hfc.continuous.neg h₁.neg.isFlow.continuous h₁.neg.isFlow.map_zero
    h.neg.isFlow.map_zero h₁.neg.isFlow.map_add h.neg.isFlow.map_add
    fun x hx t ht => hhi.flow_eq hx ht
  obtain ⟨m, B, hbox, hdisj, hcen, -, hside, honce, -, -⟩ := h.exists_boxes o.toOther hA hdesc
  have hB : IsBoxSystem f X φ a B :=
    ⟨hbox, hdisj, hcen, fun j u w hu hw => (hside j u w hu hw).imp fun t ht => ht.1,
      fun i j p p' h1 h2 h3 h4 =>
        honce i j p (mem_closedSide.2 ⟨h1, h2⟩) p' (mem_closedSide.2 ⟨h3, h4⟩)⟩
  have hne : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ a := fun p hp => h.ne_low hp
  have hAs : ∀ i t s, f (φ s (Φ (holeCircle (c i) ε t))) = a →
      φ s (Φ (holeCircle (c i) ε t)) ∈ A := fun i t s hs => by
    set p := Φ (holeCircle (c i) ε t)
    have hp : f p < a := hR.below _ (hR.hollow_subset (hR.holeCircle_mem i t).1)
    have hs0 : 0 ≤ s := le_of_not_gt fun hlt => by
      have := h.isGradientLike.monotone_height h.isFlow hfc p hlt.le
      simp only [h.isFlow.map_zero, hs] at this
      exact hp.not_ge this
    have e : φ₁ s p = φ s p := by
      have h1 := hlo.flow_eq (y := φ s p) hs.le (neg_nonpos.2 hs0)
      rw [← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero] at h1
      conv_lhs => rw [h1, ← h₁.isFlow.map_add, add_neg_cancel, h₁.isFlow.map_zero]
    rw [← e] at hs ⊢
    exact hAmem i t s hs
  obtain ⟨η, hη, havoid⟩ := hR.exists_squeeze h hB (A := A) hAs fun j u w t hu hw ht => by
    obtain ⟨t', ht', hoff⟩ := hside j u w hu (hw.trans one_le_two)
    rwa [← h.isGradientLike.levelTime_eq h.isFlow hfc hne ht,
      h.isGradientLike.levelTime_eq h.isFlow hfc hne ht']
  obtain ⟨Ψ, V, hRs, hΨ⟩ := hR.exists_squeezed h.isFlow.continuous h.isFlow.map_zero hη
  obtain ⟨δ, ρ, hC⟩ := hB.exists_columns h hRs fun j u w t hu hw p hp hpe i => by
    have := havoid j u w t hu hw (squeezeMap η p) ⟨?_, fun l => ?_⟩ ((hΨ p).symm.trans hpe) i
    · rwa [secondCoord_squeezeMap] at this
    · simpa using (stretchSq_squeezeMap (η' := 1) hη.1.ne' p).trans_le hp.1
    · rw [secondCoord_squeezeMap]
      exact hp.2 l
  exact ⟨f, X, φ, a, b, k, c, ε, Ψ, V, k', c', ε', Φ', U', m, B, δ, ρ, h, hRs, hR', hB, hC⟩

end Kirby

end
