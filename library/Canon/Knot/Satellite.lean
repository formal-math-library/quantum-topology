/-
Satellite knots in the 3-sphere, built from a pattern and a companion.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Knot.Tame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Satellite knots

A knot in the `3`-sphere is identified with its image, a subset of the unit sphere of Euclidean
`4`-space.  The model solid torus is `S¹ × D²`, the product of the unit circle with the closed
unit disc of the complex plane; its core is the circle `S¹ × {0}`.

A satellite knot is obtained from two pieces of data.

* A *pattern*: a tame knot in the model solid torus, one with a tube there, that is essential in
  the sense that no ball of the solid torus contains it and no ambient isotopy of the solid torus
  moves it onto the core.  A set with a tube in the solid torus lies in its interior.
* A *companion*: a non-trivial knot of the sphere together with a tube around it, a tubular
  neighbourhood parametrised by the model solid torus, whose core circle goes to the companion.

The satellite is the image of the pattern under the tube.

## Main definitions

* `Knot.IsKnotted C`: the subset `C` of the `3`-sphere is a non-trivial knot.
* `Knot.IsPattern P`: the subset `P` of the solid torus is a pattern.
* `Knot.IsSatellite K`: the subset `K` of the `3`-sphere is a satellite knot.

Everything is topological: tubes and balls are topological embeddings of the models, a knot is
trivial when a homeomorphism of the sphere maps it onto the round circle, isotopies of the solid
torus are ambient isotopies through homeomorphisms, and no orientation is recorded.
-/

namespace Knot

/-- A subset `C` of the `3`-sphere is a *non-trivial knot*, or is *knotted*, when it is a tame
knot that is not equivalent to the unknot `Knot.sphereUnknot`: no homeomorphism of the sphere
onto itself maps `C` onto the round circle.

See more: clay-rolfsen-ordered-groups p.42
Convention: a knot is a tame subset of the 3-sphere, the unit sphere of ℝ⁴. The homeomorphism is not asked to preserve the orientation of the sphere: a reflection maps the round circle `Knot.sphereUnknot` onto itself, so the trivial knots are the same either way. -/
def IsKnotted (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  IsTame C ∧ ¬ CoarseEquivalent C sphereUnknot

/-- A subset `S` of a space lies in a ball when some embedded closed `3`-ball of the space
contains `S` in its interior, the image of the open unit ball. -/
def LiesInBall {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
    Topology.IsEmbedding b ∧ S ⊆ b '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}

/-- A *pattern* is a tame knot `P` in the model solid torus `S¹ × D²` that lies in no ball of the
solid torus and is not ambient isotopic, inside the solid torus, to the core circle `S¹ × {0}`.
Tame means that it has a tube in the solid torus, so it lies in the interior of the solid torus.

See more: purcell-hyperbolic-knot-theory p.163
Convention: the solid torus is the model S¹ × D², D² the closed unit disc of ℂ; the knot is tame there; a ball is an embedded closed 3-ball with the knot in its interior; isotopic means ambient isotopic in the solid torus, through homeomorphisms. -/
def IsPattern (P : Set (Circle × Metric.closedBall (0 : ℂ) 1)) : Prop :=
  (∃ ν, IsTube P ν) ∧ ¬ LiesInBall P ∧ ¬ AmbientIsotopic P {p | (p.2 : ℂ) = 0}

/-- A subset `K` of the `3`-sphere is a *satellite knot* when it is a tame knot that is the image
`e '' P` of a pattern `P` under a tube `e` of a non-trivial knot, the companion: the image of `e`
is a tubular neighbourhood of the companion, the image of the core circle, and `e` carries the
pattern knot (in no ball, not isotopic to the core) into the sphere.

Replacing the tube of the companion by the solid torus that contains the pattern, with meridian
discs glued to meridian discs, gives back the sphere, and the embedding `e` is this
identification: it maps each disc `{z} × D²` of the model onto a disc of the tube that spans a
meridian of the companion.  The tube is arbitrary, so every such gluing occurs.

See more: purcell-hyperbolic-knot-theory p.163
See more: purcell-hyperbolic-knot-theory p.164
Convention: the description by pattern and companion is the definition (the one by incompressible tori is then a theorem); knots are subsets of the sphere without orientation, pattern, companion and satellite are tame, and the tube is a topological one. -/
def IsSatellite (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ (e : Circle × Metric.closedBall (0 : ℂ) 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (P : Set (Circle × Metric.closedBall (0 : ℂ) 1)),
    IsTube (e '' {p | (p.2 : ℂ) = 0}) e ∧ IsKnotted (e '' {p | (p.2 : ℂ) = 0}) ∧ IsPattern P ∧
      IsTame (e '' P) ∧ K = e '' P

end Knot
