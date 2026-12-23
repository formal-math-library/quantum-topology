/-
The triangulation of the surface of a cut, oriented from the minus end.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.MinusRule

/-!
# The oriented base of a cut

The triangulation that a cut has of its surface can be oriented so that both rules of the left
sides are read from the minus end of each lifted surface: at a trace and at the rim.  The
triangulation placed above a band is oriented in step with this one.

## Main results

* `Manifold3.Pattern.Cut.exists_oriented_base`: the base with its rules.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open AbstractSimplicialComplex (closedFace)

namespace Manifold3.Pattern.Cut

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  [T2Space X] [CompactSpace X'] [LocallyPathConnectedSpace W] [ConnectedSpace X]
  {m : Marking X} {m' : Marking X'} {p : W → X} (c : Cut m m') (hp : Canon.IsUniversalCover p)
  (hX : IsTopologicalManifold 3 X) (w₀ : W)

include hX in
/-- **The base of a cut oriented from the minus end:** its rim and trace edges, and the two rules
of the left sides along them. -/
theorem exists_oriented_base :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (L : AbstractSimplicialComplex ι)
      (e₀ : L.stdRealization ≃ₜ c.C.surface) (R T : Set (Finset ι)) (O : ι → ι → ι → Prop),
      (∀ s ∈ R ∪ T, s ∈ L.faces ∧ s.card = 2) ∧ Disjoint R T ∧
      Subtype.val '' (e₀ '' complexPart R) = c.C.surface ∩ boundary 3 X ∧
      m'.traces = closure (c.q ⁻¹' (m.traces \ c.C.surface)) ∪
        c.q ⁻¹' (Subtype.val '' (e₀ '' complexPart T)) ∧
      c.q '' (m'.vertices ∩ (c.A ∪ c.B)) ⊆ range (fun i => (e₀ (L.vertex i) : X)) ∧
      (∀ s ∈ R, ∀ i ∈ s, (e₀ (L.vertex i) : X) ∈ m.vertices) ∧
      FinePattern.IsOrientation L.faces O ∧ (∀ a b d d', O a b d → O a b d' → d = d') ∧
      (∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
        (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
        Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
        StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
        (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
        (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
          if side then c.C.minus d else c.C.plus d) →
        g 0 = a midTime → ({i, j} : Finset ι) ∈ T →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
          (g t).1.2 ∈ hp.pieceSet w₀ d ∧ ∃ z : L.stdRealization, p (g t).1.2 = (e₀ z : X) ∧
            (z : ι → ℝ) ∈ closedFace {i, j, k} ∧ (z : ι → ℝ) k ≠ 0) →
        ((fun t => (a t).1.1, fun t => (g t).1.1) ∈ m'.left ↔ side) ∧
          ((fun t => (a (unitInterval.symm t)).1.1, fun t => (g t).1.1) ∈ m'.left ↔
            side = false)) ∧
      (∀ i j k, O i j k → ∀ (d : Canon.Piece (p w₀) c.C.surface) (side : Bool)
        (α : unitInterval → L.stdRealization) (a g : unitInterval → LiftedCut c.q p),
        Continuous a → Continuous g → (∀ t, (α t : ι → ℝ) ∈ closedFace {i, j}) →
        StrictMono (fun t => (α t : ι → ℝ) j) → (∀ t, p (a t).1.2 = (e₀ (α t) : X)) →
        (∀ t, (a t).1.2 ∈ hp.pieceSet w₀ d) →
        (∀ t, c.splitting.vertex hp w₀ c.isManifold (a t) =
          if side then c.C.minus d else c.C.plus d) →
        g 0 = a midTime → ({i, j} : Finset ι) ∈ R → (∀ t, (g t).1.1 ∈ boundary 3 X') →
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → p (g t).1.2 ∉ c.C.surface) →
        ((fun t => p (a t).1.2, fun t => p (g t).1.2) ∈ m.left ↔ side = false)) := by
  classical
  obtain ⟨ι, hι, L, e₀, R, T, hRT, hd, hR, hT, hV, hv, Q, hQ, hco, hrule⟩ := c.exists_triangulation
  obtain ⟨O, hO, hcoO, h⟩ := c.exists_minus_rule hp hX w₀ e₀ hQ hco hrule
  refine ⟨ι, hι, inferInstance, L, e₀, R, T, O, hRT, hd, hR, hT, hV, hv, hO, hcoO,
    fun i j k hk d side α a g h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (h i j k hk d side α a g h₁ h₂ h₃ h₄ h₅
      h₆ h₇ h₈).1,
    fun i j k hk d side α a g h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => (h i j k hk d side α a g h₁ h₂ h₃ h₄ h₅
      h₆ h₇ h₈).2⟩

end Manifold3.Pattern.Cut

end
