import Canon.Knot.Framed
import Canon.Manifold.Orientation.Euclidean
import Canon.Skein.Module.RibbonCoefficients
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ribbon graphs in Euclidean space near a twist wall

Closed coloured ribbon graphs in `ℝ³`, the twist wall and the full twists about the vertical
axis inside it, straight bundles of strands, unions of a graph with a framed link, and the
picture in a cube of a circle that encircles a bundle.

## Main definitions

* `Export.twistWall`, `Export.wallTwist`: the wall and the full twists inside it.
* `Export.IsImageUnder`: a graph is the image of a graph under a map of space.
* `Export.IsStraightBundle`: inside a vertical cylinder a graph is a bundle of straight strands.
* `Export.IsUnionWithLink`: the union of a graph and a framed link with coloured components.
* `Export.IsEncirclingPicture`: a graph shows, in the standard chart, a bundle with a circle
  round it in the model cube and the rest of its graph outside.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

/-- The twist wall: the closed vertical cylinder `x² + y² = 1`, `|z| ≤ 1` of `ℝ³`.

See more: standard textbooks
Convention: the unit circle times the heights from -1 to 1, both ends included, the vertical axis being the third. -/
def twistWall : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1}

/-- The `k`-fold **full twist along the unit disc**, a map of the complement of the twist wall:
inside the open vertical cylinder over the unit disc the horizontal plane at the height `z` is
turned by the angle `2πk τ((z + 1) / 2)`, where `τ` is Mathlib's smooth transition from `0` to
`1`; outside the cylinder nothing moves.  Off the wall it is smooth and has the inverse twist by
`-k`; below the height `-1` and above the height `1` it is the identity, and for positive `k` it
turns the first axis towards the second.

See more: standard textbooks
See more: kegel-legendrian-knot-complement p.3
See more: kegel-legendrian-knot-complement p.4
Convention: the unknot is the horizontal unit circle and the wall is what is removed round it: the disc thickened to the heights from -1 to 1, cut and reglued by the turns; the map is meant off the wall only and put equal to the identity on it; `k > 0` is right-handed, as `RibbonDiagramB.twist`. -/
def wallTwist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p 0 ^ 2 + p 1 ^ 2 < 1 then
    !₂[Real.cos (2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2)) * p 0 -
        Real.sin (2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2)) * p 1,
      Real.sin (2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2)) * p 0 +
        Real.cos (2 * Real.pi * k * Real.smoothTransition ((p 2 + 1) / 2)) * p 1, p 2]
  else p

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}

/-- The ribbon graph `T'` of `ℝ³` is the image of the ribbon graph `T` under the map `f`: points
move by `f`, tangent and framing vectors by its differential, coupons by composition, and colours
are kept.

See more: standard textbooks
Convention: the map is used only on the graph, near which it is meant to be smooth and injective; framings are carried by the differential, up to the multiples that a figure records. -/
def IsImageUnder (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (T T' : RibbonGraphB.InManifold C (Manifold.Orientation.euclidean 3)) : Prop :=
  RibbonGraphB.InManifold.IsImage f T T'

/-- The position on the second axis of the strand `j` of a bundle of `m` strands: the points
`σ (-1/2 + (j + 1) / (m + 1))`, equally spaced and in increasing order. -/
def bundleLane (σ : ℝ) (m j : ℕ) : ℝ :=
  σ * (-(1 / 2) + ((j : ℝ) + 1) / ((m : ℝ) + 1))

/-- In the vertical cylinder over the set `D` of the horizontal plane between the heights `a` and
`b` the ribbon graph `T` is a trivial bundle of parallel straight strands with the sequence of
ends `s` in the lanes of scale `σ`: it has no coupon there, and its points there are those of
vertical segments over the points `(0, σ (-1/2 + (j + 1) / (m + 1)))`, one for each of the `m`
ends, coloured as the end, directed up for a positive end and down for a negative one, all facing
the side of the first axis direction `e₁`: the normal to the band is `e₁`, for either direction.

See more: standard textbooks
Convention: strands stand in the lanes on the second axis in the order of `s`; a framing vector is a normal to the band, as in ribbon diagrams, so one sign `+e₁` for both directions is a flat bundle facing one side, where a vector in the band changes sign with the direction. -/
def IsStraightBundle (T : RibbonGraphB.InManifold C (Manifold.Orientation.euclidean 3))
    (s : List (C × Bool)) (D : Set (ℝ × ℝ)) (σ a b : ℝ) : Prop :=
  (∀ z ∈ T.strands, (z.1 0, z.1 1) ∈ D → z.1 2 ∈ Icc a b →
    ∃ j : Fin s.length, z.1 0 = 0 ∧ z.1 1 = bundleLane σ s.length j ∧ z.2.2.2 = (s.get j).1 ∧
      (∃ x > (0 : ℝ), (z.2.1 : EuclideanSpace ℝ (Fin 3)) =
        (x * RibbonGraphB.outward (s.get j).2) • EuclideanSpace.single 2 (1 : ℝ)) ∧
      ∃ y > (0 : ℝ), ∃ w : ℝ, (z.2.2.1 : EuclideanSpace ℝ (Fin 3)) =
        y • EuclideanSpace.single 0 (1 : ℝ) + w • EuclideanSpace.single 2 (1 : ℝ)) ∧
    (∀ j : Fin s.length, ∀ h ∈ Icc a b,
      ∃ z ∈ T.strands, z.1 = !₂[0, bundleLane σ s.length j, h]) ∧
    ∀ w ∈ T.coupons, ∀ q, ¬((w.1 q 0, w.1 q 1) ∈ D ∧ w.1 q 2 ∈ Icc a b)

/-- The ribbon graph `U` of `ℝ³` is the union `T ∪ L` of the ribbon graph `T` and the framed link
`L` that misses it, the `i`-th component added as a loop coloured `c i`, directed as it is
parametrised and framed by the field of `L`.

See more: standard textbooks
Convention: equality of figures in `ℝ³`: tangents count up to positive multiples and framings also up to multiples of the tangent, as in `RibbonGraphB.InManifold`; the framing vector is a normal to the band. -/
def IsUnionWithLink (T : RibbonGraphB.InManifold C (Manifold.Orientation.euclidean 3))
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → C)
    (U : RibbonGraphB.InManifold C (Manifold.Orientation.euclidean 3)) : Prop :=
  (∀ i t, L.toFun i t ∉ T.support) ∧ U.coupons = T.coupons ∧
    U.strands = T.strands ∪ {z | ∃ i t, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ⟨L.toFun i t, x • deriv (L.toFun i) t,
        y • L.framing i t + w • deriv (L.toFun i) t, c i⟩}

/-- The standard chart of a bundle: `(x, y, z) ↦ (3x/4, 3y/4, 2z/3)`, which takes the cylinder
over the disc of radius `4/3` between the heights `± 3/2` into the model cube `[-1, 1]³`. -/
def modelChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 4 * p 0, 3 / 4 * p 1, 2 / 3 * p 2]

/-- The elementary tangle in which the strands of the row `X` pass through a circle coloured `U`:
the circle is born right of the row, its leg directed upwards crosses the row twice, with two
positive crossings for `o = true` and two negative ones otherwise, and after one twist that
makes its framing zero it is closed. -/
def encirclingTangle (o : Bool) (U : C) (X : FreeMonoidalCategory (C × Bool)) :
    RibbonDiagramB C X X :=
  open RibbonDiagramB in
  (struct (ρ_ X).inv).comp
    (((RibbonDiagramB.id X).tensor (cup U)).comp
      ((struct (α_ X (FreeMonoidalCategory.of (U, true))
          (FreeMonoidalCategory.of (U, false))).inv).comp
        (((if o then
            (crossing X (FreeMonoidalCategory.of (U, true))).comp
              (crossing (FreeMonoidalCategory.of (U, true)) X)
          else
            (crossingInv (FreeMonoidalCategory.of (U, true)) X).comp
              (crossingInv X (FreeMonoidalCategory.of (U, true)))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (U, false)))).comp
          ((struct (α_ X (FreeMonoidalCategory.of (U, true))
              (FreeMonoidalCategory.of (U, false))).hom).comp
            (((RibbonDiagramB.id X).tensor
              (((twist (FreeMonoidalCategory.of (U, true))).tensor
                  (RibbonDiagramB.id (FreeMonoidalCategory.of (U, false)))).comp
                ((crossing (FreeMonoidalCategory.of (U, true))
                    (FreeMonoidalCategory.of (U, false))).comp (cap U)))).comp
              (struct (ρ_ X).hom))))))

/-- The open model cube `(-1, 1)³`. -/
def openModelCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∀ i, |p i| < 1}

/-- The map `(x, y, t) ↦ (2x - 1, g y, 2t - 1)` that takes the cube of ribbon diagrams onto the
model cube when `g` increases from `-1` to `1`. -/
def cubeToModel (g : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1]

/-- The ribbon graph `S` is a **picture of the bundle `R` encircled by a circle** coloured `U` of
orientation `o`, in the standard chart `(x, y, z) ↦ (3x/4, 3y/4, 2z/3)`:

* in the box `[-4/3, 4/3]² × [-3/2, 3/2]`, which the chart takes onto the model cube `[-1, 1]³`,
  the graph `R` consists of the straight strands with the ends `s` and of nothing else;
* the part of `S` outside the open cube is that of the image of `R` under the chart;
* the part in the closed cube, in place of these straight strands, is the image, under a map
  `(x, y, t) ↦ (2x - 1, g y, 2t - 1)` with `g` increasing from `-1` to `1`, of a ribbon diagram
  that deforms with fixed ends into the drawing of the same strands passing through the circle.

For `o = true` the circle runs counterclockwise seen from above, with linking number `+1` with
an upward axis.

See more: standard textbooks
Convention: a relation between two ribbon graphs of space, before any skein relation; heights run along the third axis and rows along the second; `g` carries the places of the drawn row to the lanes; the circle is drawn as a cup, two crossings, a twist that makes its framing zero, and a cap. -/
def IsEncirclingPicture (o : Bool) (U : C) (s : List (C × Bool))
    (R S : RibbonGraphB.InManifold C (Manifold.Orientation.euclidean 3)) : Prop :=
  IsStraightBundle R s (Icc (-(4 / 3)) (4 / 3) ×ˢ Icc (-(4 / 3)) (4 / 3)) 1 (-(3 / 2)) (3 / 2) ∧
  (∃ R', IsImageUnder modelChart R R' ∧
    RibbonGraphB.ManifoldFigure.part S.figure openModelCubeᶜ =
      RibbonGraphB.ManifoldFigure.part R'.figure openModelCubeᶜ) ∧
  ∃ (g : ℝ → ℝ)
    (A : FreeMonoidalCategory (C × Bool))
    (E E' : RibbonGraphB.Diagram (RibbonDiagramB.boundary A) (RibbonDiagramB.boundary A)),
    A = s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit ∧
    ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧ g 0 = -1 ∧ g 1 = 1 ∧
    E.IsDeformableTo E' ∧ E'.figure = (encirclingTangle o U A).figure ∧
    RibbonGraphB.ManifoldFigure.part S.figure {p | ∀ i, |p i| ≤ 1} =
      RibbonGraphB.Figure.image (𝓡 3) (cubeToModel g) E.figure

end Export

end
