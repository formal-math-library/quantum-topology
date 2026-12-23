import Canon.BordismPresentation.StringNet.Value
import Canon.Lemmas.BordismPresentation.StringNet.Value.Pieces

/-!
# Graphs in general position with a piece of a disc

A graph is in general position with a piece when
no vertex lies on the frontier and every edge at the frontier runs straight into the interior on
one side and leaves the piece on the other.

## Main definitions

* `BordismPresentation.StringNets.IsTransverse`: it is in general position with the piece.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- No vertex is on the frontier of the piece and an edge at the frontier runs straight into the
interior on one side and out of the piece on the other. -/
def IsTransverse (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) : Prop :=
  (interior Q).Nonempty ∧ (∀ z ∈ frontier Q, ∀ v, G.vertex v ≠ h z) ∧
    ∀ e, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ frontier Q, G.edge e τ = h z →
      ∃ (d : ℂ) (σ ε : ℝ), 0 < ε ∧ (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Ioc (0 : ℝ) ε,
        z + (s : ℂ) * d ∈ interior Q ∧ G.edge e (τ + σ * s) = h (z + (s : ℂ) * d) ∧
          G.edge e (τ - σ * s) ∉ h '' Q

end BordismPresentation.StringNets
