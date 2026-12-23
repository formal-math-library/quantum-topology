/-
Surgery presentations of a ribbon graph in a closed oriented 3-manifold, the colouring that a
cohomology class induces on such a presentation, and computable surgery presentations.
-/
import Canon.CGP.CompatibleTriple
import Canon.Manifold3.SurgeryMap
import Canon.Manifold.Orientation.Sphere
import Canon.Knot.Stereographic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Surgery presentations of triples

Let `T` be a coloured ribbon graph in a closed oriented 3-manifold `M`.  A surgery presentation
of `(M, T)` is a framed link `L` in the 3-sphere, on which surgery gives `M`, together with a
ribbon graph in the complement of `L` which the surgery carries onto `T`.  The union `L ∪ T` is
then a ribbon graph in the 3-sphere; read in `ℝ³`, the complement of a point, it is a closed
ribbon diagram `Λ` in the cube, whose annuli over the components of `L` carry the framing of the
surgery.

## Main definitions

* `CGP.sphereChart`: the inverse stereographic projection on `ℝ × ℝ × ℝ`.
* `CGP.IsAnnulusOf τ Λ ρ`: the ribbon `ρ` of the diagram `Λ`, read in the 3-sphere, is the
  framed knot `τ`.
* `CGP.IsSurgeryPresentation Tb φ Λ κ T`: the diagram `Λ`, with the annuli `κ i` over the
  components of the link, is a surgery presentation of the ribbon graph `T`, through the
  surgery map `φ` of the 3-sphere to the manifold.
* `CGP.IsPresentationColouring Tb φ Λ κ T w g`: `g` is the colouring of the ribbons of the
  surgery presentation `Λ` of `T` induced by the class `w`.
* `CGP.IsComputablePresentation T w Tb φ Λ κ g`: a computable surgery presentation of the
  triple `(M, T, w)`, with the induced colouring `g`.
-/

universe u

open CategoryTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology Metric

/-- The inverse stereographic projection, on `ℝ × ℝ × ℝ`: the point `(x, y, t)` goes to the
point of the unit sphere of `ℝ⁴` which `Knot.stereoInv` attaches to the point of `ℝ³` with these
coordinates.  It identifies space with the complement of a point of the 3-sphere and preserves
orientation. -/
def sphereChart (p : ℝ × ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv !₂[p.1, p.2.1, p.2.2]

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {G : Type*} [AddCommGroup G] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The ribbon `ρ` of the ribbon diagram `Λ` of the cube, read in the 3-sphere through the
inverse stereographic projection, is the framed knot `τ`, a map of the pairs of an angle and a
disc coordinate to the 3-sphere: for some `ε > 0`, the point at the fraction `c` of the segment
from the point of parameter `s` of the ribbon to its push-off by `ε` times the framing vector is
the point of `τ` with the angle `2πs` and the disc coordinate `c`, for `0 ≤ c ≤ 1`.  So the core
of the ribbon runs once along the core of `τ`, and the band swept by its framing vectors is the
band of `τ` between the core and its parallel. -/
def IsAnnulusOf (τ : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    {A B : RibbonGraphB.Boundary C} (Λ : RibbonGraphB.Diagram A B) (ρ : Fin Λ.graph.ribbons) :
    Prop :=
  ∃ ε > (0 : ℝ), ∀ s : ℝ, ∀ c ∈ Icc (0 : ℝ) 1,
    sphereChart (Λ.strand ρ s + (c * ε) • Λ.framing ρ s) = τ (2 * Real.pi * s, (c : ℂ))

/-- The closed ribbon diagram `Λ` in the cube, with its annuli `κ i`, is a surgery presentation
of the ribbon graph `T` of the oriented manifold `(M, o)`, through the tube `Tb` of the link `L`
of the 3-sphere and the map `φ` of the 3-sphere to `M`.

* The map `φ`, restricted to the complement of `L`, exhibits `(M, o)` as the result of the
  surgery on the 3-sphere, with its standard orientation, along the tube `Tb` with coefficients
  `0 / 1`: the surgery on `L` framed by the parallels of `Tb`.
* The ribbons `κ i` of `Λ` are distinct annuli, directed as their parametrization.  Read in the
  3-sphere through the inverse stereographic projection, the annulus `κ i` is the `i`-th
  component of `L`, and the band swept by its framing vectors is the band of the tube `Tb`
  between the component and its parallel: for some `ε > 0`, the point at the fraction `c` of
  the segment from a point of the annulus to its push-off by `ε` times the framing vector is
  the point of the tube with the same angle and disc coordinate `c`, for `0 ≤ c ≤ 1`.  So the
  framing of the annulus is the framing of the surgery.
* The rest of `Λ`, its other ribbons and its coupons, read in the 3-sphere, is carried onto `T`
  by `φ`: the figure of `T`, its ribbons and coupons in `M`, is the image of the figure of the
  rest of `Λ` under the inverse stereographic projection followed by `φ`
  (`RibbonGraphB.Figure.image`), with the colours, directions and framings of the ribbons and
  the colours and bases of the coupons.

So `Λ` is the ribbon graph `L ∪ T` of the 3-sphere, read in `ℝ³`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.10
Convention: the framed link is a link with a tube, whose parallels are the framing; surgery is `Manifold3.IsSurgeryMap` with coefficients `0 / 1`, the values of `φ` on the link playing no role; the 3-sphere is `ℝ³` with one point added, by `Knot.stereoInv`; the colours of the annuli over the link are not used. -/
def IsSurgeryPresentation (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (T : RibbonGraphB.InManifold C o) : Prop :=
  Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧
  Function.Injective κ ∧
  (∀ i, Λ.graph.annular (κ i) = true ∧ Λ.graph.dir (κ i) = true ∧
    IsAnnulusOf (fun x => Tb i x) Λ (κ i)) ∧
  T.figure = RibbonGraphB.Figure.image I (φ ∘ sphereChart)
    ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2)

/-- The `G`-colouring `g` of the ribbons of the surgery presentation `Λ` of the ribbon graph `T`
is induced by the class `w` of `H¹(M ∖ T; G)`: the closed ribbon diagram `Λ`, with its annuli
`κ i`, is a surgery presentation of `T` through the tube `Tb` of the link and the surgery map
`φ`, and for every ribbon `ρ` of `Λ`, a component of the link or a ribbon of the graph, `w` takes
the value `g ρ` on the meridians of `ρ`.  A meridian is the boundary of a flat disc of the
drawing which the drawing meets in one point, a point of `ρ`, with intersection number `+1`
with the directed ribbon; it is read in the 3-sphere through the inverse stereographic
projection and carried to the complement of `T` in `M` by the surgery map `φ`.

See more: bcgp-non-semisimple-tqft p.8
See more: costantino-geer-patureau-surgery-non-semisimple p.11
Convention: a relation between class and colouring, asked of every meridian of every ribbon of the drawing; the class is one of singular cohomology, its value on a closed curve being the value of a cocycle of the class on the singular simplex that runs once around the curve, as in `CGP.IsCompatible`. -/
def IsPresentationColouring (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons) (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    (g : Fin Λ.graph.ribbons → G) : Prop :=
  IsSurgeryPresentation Tb φ Λ κ T ∧
  ∀ (ρ : Fin Λ.graph.ribbons) (p a b : ℝ × ℝ × ℝ), Λ.IsMeridianDisc ρ p a b →
    ∀ μ : C(Circle, ↥(T.support)ᶜ),
      (∀ z : Circle, (μ z : M) = φ (sphereChart (p + (z : ℂ).re • a + (z : ℂ).im • b))) →
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g ρ

/-- The link `L` of the 3-sphere, with its tube `Tb`, the surgery map `φ` and the diagram `Λ`
of `L ∪ T` with the annuli `κ i` over the components of `L`, is a computable surgery
presentation of the triple `(M, T, w)`, where `T` is a ribbon graph in the oriented manifold `M`
and `w` a class of `H¹(M ∖ T; ℂ/2ℤ)`, and `g` is the `ℂ/2ℤ`-colouring `g_w` of `L ∪ T` induced
by `w`:

* `Λ` is a surgery presentation of `T` through `Tb` and `φ`, and `g` is the colouring of the
  ribbons of this presentation induced by `w`;
* either `L` is not empty and `g` takes on each component of `L` a value in
  `(ℂ/2ℤ) ∖ (ℤ/2ℤ)`, or `L` is empty and some edge of `T` is coloured by a projective module.

See more: bcgp-non-semisimple-tqft p.8
Convention: the colouring `g_w` is a parameter, determined by the rest; `ℤ/2ℤ` is the image of `ℤ` in `ℂ/2ℤ`; a projective module is a projective object of the category of colours; when `L` is empty the edges of `T` are the ribbons of `Λ`; compatibility of the triple is not asked. -/
def IsComputablePresentation (T : RibbonGraphB.InManifold C o)
    (w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
    (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty)
    (κ : Fin n → Fin Λ.graph.ribbons)
    (g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) : Prop :=
  IsPresentationColouring Tb φ Λ κ T w g ∧
    ((n ≠ 0 ∧ ∀ i (k : ℤ), g (κ i) ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) ∨
      (n = 0 ∧ ∃ ρ, Projective (Λ.colouring.ribbon ρ)))

end CGP
