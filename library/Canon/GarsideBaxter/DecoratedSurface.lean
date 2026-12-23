import Canon.Surface.Basic
import Canon.TopManifold.Boundary

/-!
# Admissible decorated surfaces

Goncharov and Shen work on a compact surface with finitely many marked points: punctures inside
and special points on the boundary.  They call it admissible when it is not one of a few small
surfaces.

## Main definitions

* `GarsideBaxter.IsDecoratedSurface`: the surface with its marked points is a decorated surface.
* `GarsideBaxter.IsAdmissibleDecoratedSurface`: it is an admissible one.
-/

namespace GarsideBaxter

/-- The compact surface `M` of genus `g` with `b` boundary circles is a **decorated surface** with
the marked points `P`: there is at least one marked point, and each boundary circle carries one.
The punctures are the marked points inside, the special points those on the boundary.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.2
Convention: connected, as one genus g(S) presupposes (a cut surface that falls apart is a disjoint union of such), and compact, the punctures kept as points of it, so g is the genus with punctures filled and holes capped; orientable, an orientation and isotopy being separate data. -/
def IsDecoratedSurface (M : Type*) [TopologicalSpace M] (g b : ℕ) (P : Finset M) : Prop :=
  Surface.IsOfType M g b 0 ∧ P.Nonempty ∧
    ∀ x ∈ TopManifold.boundary 2 M,
      ∃ p ∈ P, p ∈ connectedComponentIn (TopManifold.boundary 2 M) x

/-- The decorated surface `M` of genus `g` with `b` boundary circles and the marked points `P`,
`μ` in number, is **admissible**: either `g + μ ≥ 3` or it is an annulus with one special point
on each boundary circle, and if it has no boundary it has at least two punctures.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.2
See more: goncharov-shen-donaldson-thomas-trasnsformations p.3
Convention: the annulus with two special points is the one with one on each circle; having no special points is having no boundary, as each circle carries one. -/
def IsAdmissibleDecoratedSurface (M : Type*) [TopologicalSpace M] (g b : ℕ) (P : Finset M) :
    Prop :=
  IsDecoratedSurface M g b P ∧
    (3 ≤ g + P.card ∨
      (g = 0 ∧ b = 2 ∧ P.card = 2 ∧ (P : Set M) ⊆ TopManifold.boundary 2 M)) ∧
    (b = 0 → 2 ≤ P.card)

end GarsideBaxter
