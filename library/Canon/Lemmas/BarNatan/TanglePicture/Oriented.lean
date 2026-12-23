/-
Pictures of oriented tangle diagrams in a based disc.
-/
import Canon.BarNatan.OrientedTangleDiagram
import Canon.Lemmas.BarNatan.TanglePicture.Parts

/-!
# Pictures of oriented tangle diagrams

The crossings of a tangle diagram cut its strands into pieces.  An orientation of the diagram
directs every piece, so that the strands go straight on at the crossings.

## Main definitions

* `BarNatan.OrientedTanglePicture s`: the oriented tangle diagrams in the closed unit disc whose
  ends run into the disc and out of it as the string `s` says.
* `BarNatan.OrientedTanglePicture.Isotopic`: planar isotopy.
* `BarNatan.OrientedTangleDiagram.Draws`: the oriented tangle diagrams that a record draws.
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

/-- The pieces into which the crossings cut the strands of a tangle diagram. -/
def TanglePicture.pieces {k : ℕ} (D : TanglePicture k) : Set (Set ℂ) :=
  connectedComponentIn (D.curve \ D.crossings) '' (D.curve \ D.crossings)

/-- An oriented tangle diagram in the closed unit disc with the base point `1`.  The crossings cut
the strands into pieces.  A piece that is not closed runs from its first part, which consists of its
points in the set `starts`, to its last part; a closed piece runs counterclockwise or clockwise.  In
suitable coordinates both strands at a crossing run along the axes in the positive direction.  The
ends on the unit circle are numbered counterclockwise from the base point, and the strand runs into
the disc at the end number `q` if the symbol number `q` of the string `s` is in, `true`, and out of
it otherwise.

See more: bar-natan-tangles-cobordisms p.22
Convention: only the points of `starts` near the crossings and at the ends matter. -/
structure OrientedTanglePicture (s : List Bool) extends TanglePicture s.length where
  /-- The first parts of the pieces of strands between the crossings. -/
  starts : Set ℂ
  /-- The closed strands without crossings that run counterclockwise. -/
  counterclockwise : Set (Set ℂ)
  exists_directed_axes : ∀ p ∈ crossings, ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧
    ∀ z ∈ e.source, (z ∈ curve ↔ (e z).im = 0 ∨ (e z).re = 0) ∧ (z ∈ overpasses ↔ (e z).im = 0) ∧
      (z ∈ starts ↔ z ∈ curve ∧ 0 < (e z).re + (e z).im)
  exists_ends : ∃ θ : Fin s.length → ℝ, StrictMono θ ∧ ∀ q, θ q ∈ Ioo 0 (2 * π) ∧
    (Circle.exp (θ q) : ℂ) ∈ curve ∧ ((Circle.exp (θ q) : ℂ) ∈ starts ↔ s.get q)
  closed_or_directed : ∀ A ∈ toTanglePicture.pieces,
    IsJordanCurve A ∨ IsConnected (A ∩ starts) ∧ IsConnected (A \ starts)
  counterclockwise_subset : counterclockwise ⊆ {A ∈ toTanglePicture.pieces | IsJordanCurve A}

namespace OrientedTanglePicture

variable {s : List Bool}

/-- The homeomorphism `h` is the end of a planar isotopy that carries one oriented tangle diagram to
another one, with the directions of the strands. -/
def IsIsotopic (D D' : OrientedTanglePicture s) (h : ℂ ≃ₜ ℂ) : Prop :=
  D.toTanglePicture.IsIsotopic D'.toTanglePicture h ∧
    (∀ p ∈ D.crossings, ∀ᶠ z in 𝓝 p, h z ∈ D'.starts ↔ z ∈ D.starts) ∧
      (h '' ·) '' D.counterclockwise = D'.counterclockwise

/-- Planar isotopy of oriented tangle diagrams in the based disc. -/
def Isotopic (D D' : OrientedTanglePicture s) : Prop := ∃ h, D.IsIsotopic D' h

end OrientedTanglePicture

/-- The record `T` draws the oriented tangle diagram `D`: without the orientations it does, the
pieces of strands run away from the marked points where `T` says so, and the region that `T` puts on
the left of a closed piece lies inside it if and only if it runs counterclockwise. -/
def OrientedTangleDiagram.Draws {s : List Bool} (T : OrientedTangleDiagram s)
    (D : OrientedTanglePicture s) : Prop :=
  ∃ P : T.toTangleDiagram.Drawing, P.picture = D.toTanglePicture ∧
    (∀ x, T.start x ↔ ∀ᶠ z in P.tip x, z ∈ D.starts) ∧
      ∃ (L : Fin T.arcs.loops → Set ℂ) (R : Fin T.regions → Set ℂ),
        P.IsNumbering T.toTangleDiagram.outside L R ∧
          ∀ l, R (T.left l) ⊆ inside (L l) ↔ L l ∈ D.counterclockwise

end BarNatan
