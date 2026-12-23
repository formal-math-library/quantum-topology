/-
Incidences of strata in stratified bordisms with standard neighbourhoods of lines.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Collared
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.List.Cycle

/-!
# Walls, lines and their neighbourhoods

In a stratified oriented 3-manifold a wall chart puts a surface stratum on the plane `y₀ = 0`
between the two bulk strata next to it, and a star chart puts a line stratum on the axis of a
book whose `p` pages stand at the angles `2πα/p`. The charts are charts of the manifold that
preserve its orientation and are smooth along each stratum.

## Main definitions

* `OrientedStratified.Stratification.strataOfDim`: the set of strata of one dimension.
* `OrientedStratified.Stratification.IsWallChart`, `IsStarChart`: the two standard charts.
* `OrientedStratified.Stratification.IsAdmissible`: no points, standard charts everywhere, bulk
  strata oriented as the manifold.
* `OrientedStratified.Stratification.IsSourceTarget`, `IsFolding`: the incidences that these
  charts show between strata.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

namespace OrientedStratified.Stratification

/-- The coordinates of the point `y` in the chart `e`. -/
def coords {X : Type u} [TopologicalSpace X] {j : ℕ} {C : Set (Fin j → ℝ)}
    (e : OpenPartialHomeomorph X (SignedModel C)) (y : X) : Fin j → ℝ :=
  (e y).2

/-- The angle of page `α` of a book with `p` pages. -/
def pageAngle {p : ℕ} (α : Fin p) : ℝ := 2 * Real.pi * α / p

/-- The point lies on page `α` of the book with `p` pages around the last axis. -/
def OnPage {p : ℕ} (α : Fin p) (v : Fin 3 → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ v 0 = r * Real.cos (pageAngle α) ∧ v 1 = r * Real.sin (pageAngle α)

/-- The coordinates on page `α`: the distance from the axis and the height. -/
def pageCoords {p : ℕ} (α : Fin p) (v : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![v 0 * Real.cos (pageAngle α) + v 1 * Real.sin (pageAngle α), v 2]

/-- The word read on a positive loop around the axis of a book: page `α`, whose frame (radius,
height) has sign `ε α`, is met with sign `-(ε α * η)` when the axis is oriented upwards with sign
`η`, counterclockwise for `η = 1` and clockwise otherwise. -/
def loopWord {A : Type*} {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ) (T : Fin p → A) : Cycle (A × ℤˣ) :=
  let l := List.ofFn fun α => (T α, -(ε α * η))
  if η = 1 then ↑l else ↑l.reverse

variable {X : Type u} [TopologicalSpace X]

/-- The strata of dimension `j`: the components of the difference of two steps. -/
def strataOfDim {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} (S : Stratification C n X) (j : ℕ) :
    Set (Set X) :=
  {T | ∃ x ∈ S.stratum j, T = connectedComponentIn (S.stratum j) x}

/-- Near `x` the map `q` gives coordinates on the strata of dimension `j` whose frame has the sign
`σ` for the chosen orientation. -/
def HasCoordinates {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} (S : Stratification C n X) (j : ℕ) (σ : ℤˣ)
    (q : X → Fin j → ℝ) (x : X) : Prop :=
  ∃ hx : x ∈ S.stratum j, ∃ c ∈ (S.strataAtlas j).charts, ⟨x, hx⟩ ∈ c.source ∧
    ∀ᶠ y in 𝓝 (⟨x, hx⟩ : S.stratum j), (c y).1 = σ ∧ ((c y).2 : Fin j → ℝ) = q y

variable (S : Stratification halfSpace 3 X)

/-- The chart `e` is defined at `x` and preserves the orientation of the manifold. -/
def IsPositiveChart (x : X) (e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))) : Prop :=
  e ∈ S.orientation.charts ∧ x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = 1

/-- A wall chart at the point `x` of a surface stratum: the surface strata are the plane
`y₀ = 0`, with `(y₁, y₂)` coordinates of sign `σ` on them, and the bulk is the rest, on which the
chart gives positive coordinates. -/
def IsWallChart (σ : ℤˣ) (x : X) (e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))) :
    Prop :=
  S.IsPositiveChart x e ∧ x ∈ S.stratum 2 ∧ ∀ y ∈ e.source,
    (y ∈ S.stratum 2 ↔ coords e y 0 = 0) ∧ (y ∈ S.stratum 3 ↔ coords e y 0 ≠ 0) ∧
      (y ∈ S.stratum 2 → S.HasCoordinates 2 σ (fun z => ![coords e z 1, coords e z 2]) y) ∧
      (y ∈ S.stratum 3 → S.HasCoordinates 3 1 (coords e) y)

/-- A star chart at the point `x` of a line stratum: the line strata are the axis, with the height
a coordinate of sign `η`, the surface strata are the `p` pages, with (radius, height) coordinates
of sign `ε α` on page `α`, and the bulk is the rest, on which the chart gives positive
coordinates.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.11
Convention: the cylinder is plane × half line, any open piece serving; as used for 3-strata oriented by the manifold, the chart is positive and the last sign of the disc is +, reflections bringing the other charts to this case; a page of sign + has the frame (outward, upward). -/
structure IsStarChart {p : ℕ} (ε : Fin p → ℤˣ) (η : ℤˣ) (x : X)
    (e : OpenPartialHomeomorph X (SignedModel (halfSpace 3))) : Prop where
  positive : S.IsPositiveChart x e
  mem_axis : coords e x 0 = 0 ∧ coords e x 1 = 0
  line_iff : ∀ y ∈ e.source, y ∈ S.stratum 1 ↔ coords e y 0 = 0 ∧ coords e y 1 = 0
  sheet_iff : ∀ y ∈ e.source, y ∈ S.stratum 2 ↔ ∃ α : Fin p, OnPage α (coords e y)
  bulk_iff : ∀ y ∈ e.source, y ∈ S.stratum 3 ↔
    ¬(coords e y 0 = 0 ∧ coords e y 1 = 0) ∧ ∀ α : Fin p, ¬ OnPage α (coords e y)
  line_coords : ∀ y ∈ e.source, y ∈ S.stratum 1 →
    S.HasCoordinates 1 η (fun z => ![coords e z 2]) y
  sheet_coords : ∀ y ∈ e.source, ∀ α : Fin p, OnPage α (coords e y) →
    S.HasCoordinates 2 (ε α) (fun z => pageCoords α (coords e z)) y
  bulk_coords : ∀ y ∈ e.source, y ∈ S.stratum 3 → S.HasCoordinates 3 1 (coords e) y

/-- A stratified oriented 3-manifold with boundary is admissible when it has no 0-strata, each
point of a 1-stratum has a neighbourhood isomorphic to a cylinder over a star-like disc, each point
of a 2-stratum has a flat chart, and every 3-stratum carries the orientation of the manifold.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.11
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.8
Convention: strata are locally flat, a surface being a plane in a chart; cylinder charts are stated point by point, as closed lines need, and in a half space, whose boundary serves both closed ends of the interval; charts preserve the orientation of the manifold, to which a reflection always brings them. -/
structure IsAdmissible : Prop where
  stratum_zero : S.stratum 0 = ∅
  exists_wallChart : ∀ x ∈ S.stratum 2, ∃ σ e, S.IsWallChart σ x e
  exists_starChart : ∀ x ∈ S.stratum 1,
    ∃ (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ), ∃ e, S.IsStarChart ε η x e
  bulk_oriented : ∀ x ∈ S.stratum 3,
    ∃ e, S.IsPositiveChart x e ∧ S.HasCoordinates 3 1 (coords e) x

/-- The bulk strata `β` and `γ` are the source and the target of the surface stratum `T` taken
with the sign `σ`: in some wall chart in which the frame `(y₁, y₂)` is positive for `T` taken
with that sign, `β` is on the side `y₀ < 0` and `γ` on the side `y₀ > 0`, so that an arrow from
`β` to `γ` followed by a positive frame of the surface is a positive frame of the manifold. -/
def IsSourceTarget (σ : ℤˣ) (T β γ : Set X) : Prop :=
  T ∈ S.strataOfDim 2 ∧ β ∈ S.strataOfDim 3 ∧ γ ∈ S.strataOfDim 3 ∧
    ∃ x ∈ T, ∃ e, S.IsWallChart σ x e ∧
      ∀ᶠ y in 𝓝 x, (coords e y 0 < 0 → y ∈ β) ∧ (0 < coords e y 0 → y ∈ γ)

/-- `w` is what a small positive loop around the line stratum `s` reads: the bulk stratum around
it if it meets no surface, and otherwise the cyclic list of the surface strata it crosses, each
with sign `+` exactly when its positive frame followed by the tangent of the loop is positive; the
loop is read in a star chart and turns right-handedly about the oriented line. -/
def IsFolding (s : Set X) (w : Set X ⊕ Cycle (Set X × ℤˣ)) : Prop :=
  s ∈ S.strataOfDim 1 ∧ ∃ x ∈ s, ∃ (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ), ∃ e,
    S.IsStarChart ε η x e ∧
      ((p = 0 ∧ ∃ β ∈ S.strataOfDim 3, w = .inl β ∧ ∀ᶠ y in 𝓝 x, y ∈ S.stratum 3 → y ∈ β) ∨
        (p ≠ 0 ∧ ∃ T : Fin p → Set X, (∀ α, T α ∈ S.strataOfDim 2) ∧ w = .inr (loopWord ε η T) ∧
          ∀ᶠ y in 𝓝 x, ∀ α, OnPage α (coords e y) → y ∈ T α))

end OrientedStratified.Stratification

namespace OrientedStratified

open Stratification

variable {n : ℕ}

/-- A star disc chart at the point `x` of a stratified surface: an orientation-preserving chart
that is centred at `x`, in which the point strata are the centre, the edges are the `p` rays at
the angles `2πα/p`, with the radius as coordinate of sign `ε α` on ray `α`, and the regions are
the rest, with the coordinates of the chart of sign `ζ`. -/
def IsStarDiscChart (M : Mfd.{u} 2) {p : ℕ} (ε : Fin p → ℤˣ) (ζ : ℤˣ) (x : M.carrier)
    (e : OpenPartialHomeomorph M.carrier (SignedModel (fullSpace 2))) : Prop :=
  e ∈ M.strat.orientation.charts ∧ x ∈ e.source ∧ coords e x = 0 ∧ (∀ y ∈ e.source, (e y).1 = 1) ∧
    ∀ y ∈ e.source,
      let v : Fin 3 → ℝ := ![coords e y 0, coords e y 1, 0]
      (y ∈ M.strat.stratum 0 ↔ coords e y = 0) ∧
        (y ∈ M.strat.stratum 1 ↔ ∃ α : Fin p, OnPage α v) ∧
        (y ∈ M.strat.stratum 2 ↔ coords e y ≠ 0 ∧ ∀ α : Fin p, ¬ OnPage α v) ∧
        (∀ α : Fin p, OnPage α v → M.strat.HasCoordinates 1 (ε α)
          (fun z => ![coords e z 0 * Real.cos (pageAngle α) +
            coords e z 1 * Real.sin (pageAngle α)]) y) ∧
        (y ∈ M.strat.stratum 2 → M.strat.HasCoordinates 2 ζ (coords e) y)

/-- A stratified surface is an object of the category of defect bordisms when every point stratum
of it has a chart to a star-like disc, chosen to preserve the orientation of the surface, to which
a reflection always brings it. -/
def Closed.HasStarDiscs (M : Closed.{u} 2) : Prop :=
  ∀ x ∈ M.strat.stratum 0, ∃ (p : ℕ) (ε : Fin p → ℤˣ) (ζ : ℤˣ), ∃ e,
    IsStarDiscChart M.toMfd ε ζ x e

end OrientedStratified
