/-
Surgery on an oriented manifold along a family of framed solid tori, as a relation between the
manifold, a second oriented manifold and the maps which present the second one as the result.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Surgery along framed solid tori

Surgery on an oriented 3-manifold `M` along a framed link removes a tubular neighbourhood of each
component and glues a solid torus back in, so that the framing curve of the component bounds a
meridian disc of the new solid torus.  The result is the union of two open pieces: the complement
of the link, and the new open solid tori.  They overlap in the punctured tubes around the
components, where the gluing exchanges the two angular coordinates.

The framed link is given here by solid tori around its components, `Clasper.IsFramedTubes`: a
solid torus is parametrised by `ℝ × ℂ`, the first coordinate being an angle along the core and
the second one the coordinate of a meridian disc; the components of the link are the cores
`t ↦ κ x (t, 0)`, and their framing curves are the parallels `t ↦ κ x (t, w)`.

The result is not built here as a quotient.  Instead `Clasper.IsFramedSurgery` is the relation
saying that an oriented manifold `M'` is a result of the surgery: it is given with a map
`f : M → M'`, used on the complement of the link, and with maps `ν x : ℝ × ℂ → M'`, used on the
open solid tori `‖v‖ < 1`, which embed the two pieces, preserving orientation, agree on the
overlap through the gluing, and together cover `M'` (`Clasper.IsTubeRegluing`).

## Main definitions

* `Clasper.GraphClasper.tubeCores`: the union of the cores of a family of solid tori.
* `Clasper.IsFramedTubes`: a finite family of disjoint solid tori, embedded in an oriented
  manifold compatibly with the orientation.
* `Clasper.IsTubeRegluing`: a map and new solid tori present an oriented manifold as the given
  one with the solid tori cut out along their cores and glued back with the angles exchanged.
* `Clasper.IsFramedSurgery`: an oriented manifold, with a map into it and new solid tori in it,
  is the result of surgery along a framed link given by its solid tori.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- The cores of a family of solid tori `κ x`: the union of the closed curves
`t ↦ κ x (t, 0)`. -/
def GraphClasper.tubeCores {ι : Type*} (κ : ι → ℝ × ℂ → M) : Set M :=
  ⋃ x, Set.range fun t : ℝ => κ x (t, 0)

/-- The maps `κ x : ℝ × ℂ → M` are **framed solid tori** in the oriented manifold `(M, o)`:
finitely many disjoint embedded solid tori `S¹ × D²`, which present a framed link with a tubular
neighbourhood of each component.

The solid torus of `x` is the image of the points `(t, w)` with `‖w‖ ≤ 1`, the first coordinate
being an angle.  The conditions: the index type is finite; each `κ x` is smooth on the solid
torus `‖w‖ ≤ 1` and preserves orientation on the open solid torus `‖w‖ < 1`; and two points of
the solid tori have the same image exactly when they belong to the same solid torus, have the
same disc coordinate `w`, and their angles agree modulo `2π`.  So every `κ x` has period `2π` in
the angle and is otherwise injective, and different solid tori are disjoint.  The components of
the link are the cores `t ↦ κ x (t, 0)`, and the framing of a component is given by the
parallels `t ↦ κ x (t, w)`, `w ≠ 0`. -/
def IsFramedTubes {ι : Type*} (o : Manifold.Orientation I M) (κ : ι → ℝ × ℂ → M) : Prop :=
  Finite ι ∧
    (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ (κ x) (Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1)) ∧
    (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o (κ x) q) ∧
    ∀ x x', ∀ q ∈ Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1,
      ∀ q' ∈ Set.univ ×ˢ Metric.closedBall (0 : ℂ) 1,
      κ x q = κ x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)

/-- The map `f : M → M'` and the maps `ν x : ℝ × ℂ → M'` present the oriented manifold
`(M', o')` as the oriented manifold `(M, o)` with the solid tori `κ x` cut out along their cores
and glued back with the two angular coordinates exchanged:

* on the complement of the cores, `f` is smooth, injective and orientation preserving;
* each `ν x` is smooth and orientation preserving on the open solid torus `‖v‖ < 1`, and two
  points of these open solid tori have the same image exactly when they belong to the same one,
  have the same disc coordinate, and their angles agree modulo `2π`: the `ν x` embed the new
  open solid tori `S¹ × int D²` disjointly;
* the cores `s ↦ ν x (s, 0)` of the new solid tori are not in the image of `f`, and this image
  and the new solid tori cover `M'`;
* `f (κ x (t, r e^{iφ})) = ν x (-φ, r e^{it})` for `0 < r < 1`: the punctured solid torus around
  a core goes onto the punctured new one with the two angles exchanged, so that the parallels
  become meridians.

The values of `f` on the cores play no role. -/
def IsTubeRegluing {ι : Type*} (o : Manifold.Orientation I M) (κ : ι → ℝ × ℂ → M)
    (o' : Manifold.Orientation I' M') (f : M → M') (ν : ι → ℝ × ℂ → M') : Prop :=
  ContMDiffOn I I' ∞ f (GraphClasper.tubeCores κ)ᶜ ∧ Set.InjOn f (GraphClasper.tubeCores κ)ᶜ ∧
    (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, o.PreservesAt o' f p) ∧
    (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I' ∞ (ν x) (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) ∧
    (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt o' (ν x) q) ∧
    (∀ x x', ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1, ∀ q' ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
      ν x q = ν x' q' ↔ x = x' ∧ q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
    (∀ x (s : ℝ), ν x (s, 0) ∉ f '' (GraphClasper.tubeCores κ)ᶜ) ∧
    (f '' (GraphClasper.tubeCores κ)ᶜ ∪ ⋃ x, ν x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) =
      Set.univ ∧
    ∀ (x : ι) (t φ r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
      f (κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
        ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))

/-- The oriented manifold `(M', o')` is the result of **surgery** on the oriented manifold
`(M, o)` along the framed link given by the solid tori `κ x`; the map `f : M → M'` and the maps
`ν x : ℝ × ℂ → M'` present it as such.

The framed link is given by finitely many disjoint solid tori, embedded compatibly with the
orientation (`Clasper.IsFramedTubes`): its components are the cores `t ↦ κ x (t, 0)`, framed by
the parallels `t ↦ κ x (t, w)`.  Surgery removes the cores and glues in, for each, a solid torus
whose meridian discs the parallels bound.  The result is the union of the complement of the link
and the new open solid tori, and the relation says what an identification of it with `M'` does
on each piece (`Clasper.IsTubeRegluing`): the map `f` embeds the complement of the link and the
maps `ν x` embed the new open solid tori, smoothly and preserving orientation; the two kinds of
pieces cover `M'`, the new cores lying outside the image of `f`; and
`f (κ x (t, r e^{iφ})) = ν x (-φ, r e^{it})` for `0 < r < 1`, so that the parallels of the solid
torus `κ x` become meridians of the new one.

See more: gompf-scharlemann-thompson-property-2r p.3 ; habiro-claspers p.8
Convention: a relation, not a construction: each `(M', o')` with such `f`, `ν` is a result; the framed link is given by its solid tori `κ x`, the framing being that of the parallels; `ℝ × ℂ` is oriented by the line followed by the counterclockwise orientation of the plane. -/
def IsFramedSurgery {ι : Type*} (o : Manifold.Orientation I M) (κ : ι → ℝ × ℂ → M)
    (o' : Manifold.Orientation I' M') (f : M → M') (ν : ι → ℝ × ℂ → M') : Prop :=
  IsFramedTubes o κ ∧ IsTubeRegluing o κ o' f ν

end Clasper
