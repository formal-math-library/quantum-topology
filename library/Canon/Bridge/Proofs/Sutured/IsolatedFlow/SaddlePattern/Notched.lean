/-
Sheet flows with three saddles and two notches in each strip.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.StripFamily
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Subdivided

/-!
# Notched sheet flows

A sheet flow is notched at a family of strips when its field is the changed field, its saddles are
those of the model, with the coordinates of the strips, and its sign is turned on the rim next to
`u = -ε/2` at the first end and next to `u = ε/2` at the other.

## Main definitions

* `Canon.Sutured.SheetFlow.centre`, `Canon.Sutured.SheetFlow.StripFamily.IsNotched`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s s' : N → ℝ}
  {φ : N → ℂ} {G : SheetFlow o P.height s φ}

/-- The three centres `-1`, `0`, `1`. -/
def centre (k : Fin 3) : ℝ := (k : ℕ) - 1

/-- The flow `G'` is the changed flow of width `ε` with a notch at each end of each strip. -/
structure StripFamily.IsNotched (F : StripFamily G) (ε : ℝ) (G' : SheetFlow o P.height s' φ)
    (e : Fin G.size × Fin 3 ≃ Fin G'.size) : Prop where
  /-- The width fits. -/
  fits : F.Fits ε
  /-- The field is the changed field. -/
  field_eq : G'.field = F.field ε
  /-- The saddles are those of the model. -/
  saddle_eq : ∀ z k, G'.saddle (e (z, k)) = (F.strip z).chart (point (ε * centre k) 0 0)
  /-- The coordinates at a saddle are those of its strip, moved to it. -/
  chart_eq : ∀ z k, ∀ q ∈ (G'.chart (e (z, k))).source, q ∈ (F.strip z).chart.target ∧
    G'.chart (e (z, k)) q = (F.strip z).chart.symm q - point (ε * centre k) 0 0
  /-- The notch at the first end. -/
  top_notch : ∀ z, ∃ α β, -(3 * ε / 4) < α ∧ α < β ∧ β < -(ε / 4) ∧
    ∀ u, |u| ≤ 2 * ε →
      (0 < s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) ↔ u ∈ Ioo α β) ∧
      (s' ((F.strip z).chart (point u ((F.strip z).top u) 0)) = 0 ↔ u = α ∨ u = β)
  /-- The notch at the other end. -/
  bot_notch : ∀ z, ∃ α β, ε / 4 < α ∧ α < β ∧ β < 3 * ε / 4 ∧
    ∀ u, |u| ≤ 2 * ε →
      (0 < s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) ↔ u ∈ Ioo α β) ∧
      (s' ((F.strip z).chart (point u ((F.strip z).bot u) 0)) = 0 ↔ u = α ∨ u = β)

end Canon.Sutured.SheetFlow
