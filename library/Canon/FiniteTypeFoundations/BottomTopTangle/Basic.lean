/-
Bottom-top tangles, after Cheptea–Habiro–Massuyeau, A functorial LMO invariant for Lagrangian
cobordisms, §2.3.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Cube
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.AlgebraicTopology.HomologySphere
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Bottom-top tangles

A bottom-top tangle of type `(g, f)` lives in a cobordism `B` from the square to itself.  It has
`g` top and `f` bottom framed oriented components, the `j`-th top one from `pⱼ × 1` to `qⱼ × 1`
and the `j`-th bottom one from `qⱼ × (-1)` to `pⱼ × (-1)`.

A framed component is recorded by a parametrised solid cylinder around it: the core is the
component and the line of disc coordinate `1` is its parallel.

## Main definitions

* `FiniteTypeFoundations.Cobordism.IsHomologyCube`: a cobordism of squares has the homology of
  the cube.
* `FiniteTypeFoundations.BottomTopTangle g f`: the bottom-top tangles of type `(g, f)`.
* `FiniteTypeFoundations.BottomTopTangle.Equivalent`: their equivalence.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

/-- A cobordism `B` from the square `F_0` to itself is a **homology cube** when its integral
homology is that of the cube, that is, of a point.

See more: chm-functorial-lmo-invariant p.13 -/
def Cobordism.IsHomologyCube (B : Cobordism 0 0) : Prop :=
  AlgebraicTopology.HasHomologyOfPoint ℤ B.carrier

/-- The space of parameters of a solid cylinder around a component: the parameter along the
component and the disc coordinate, of modulus at most `2`.  The tube which is dug consists of the
points of modulus less than `1`; the rest is a margin that makes it tame. -/
abbrev TubeDomain : Type :=
  unitInterval × Metric.closedBall (0 : ℂ) 2

/-- A point of the disc of radius `2` as a parameter. -/
def TubeDomain.of (t : unitInterval) (w : ℂ) (hw : ‖w‖ ≤ 2 := by norm_num) : TubeDomain :=
  (t, ⟨w, by simpa using hw⟩)

/-- A **bottom-top tangle** of type `(g, f)`: a cobordism `B` between two squares and a framed
oriented tangle in it with `g` top components, the `j`-th running from `pⱼ × 1` to `qⱼ × 1`, and
`f` bottom components, the `j`-th running from `qⱼ × (-1)` to `pⱼ × (-1)`.

Each component comes as a solid cylinder around it, the cylinders being disjoint and meeting `∂B`
only in their end discs, which are the standard ones: the core `t ↦ (t, 0)` is the component and
its parallel `t ↦ (t, 1)` gives the framing, which points to the viewer at both ends.

See more: chm-functorial-lmo-invariant p.10
Convention: a couple (B, γ) represents the source's tangle, its class being under `Equivalent`; each framed component is given as a parametrised tube with standard end discs, so it is locally flat (no wild arcs); disc `1` is `-y` at the ends (blackboard framing) and direction then disc is positive. -/
structure BottomTopTangle (g f : ℕ) extends Cobordism 0 0 where
  /-- The solid cylinders around the components, indexed by top and then bottom ones. -/
  tube : ArcIndex g f → C(TubeDomain, carrier)
  /-- The cylinders are disjointly embedded. -/
  isEmbedding_tube : Topology.IsEmbedding fun p : ArcIndex g f × TubeDomain => tube p.1 p.2
  /-- The initial disc is the standard one. -/
  tube_zero : ∀ a w, tube a (0, w) = param (endPoint a false w)
  /-- The final disc is the standard one. -/
  tube_one : ∀ a w, tube a (1, w) = param (endPoint a true w)
  /-- Between its ends a cylinder misses the boundary. -/
  tube_notMem : ∀ a t w, t ≠ 0 → t ≠ 1 → tube a (t, w) ∉ TopManifold.manifoldBoundary 3 carrier

namespace BottomTopTangle

variable {g f : ℕ}

/-- Two bottom-top tangles are **equivalent** when a homeomorphism of the cobordisms compatible
with the parametrisations of the boundaries carries one framed tangle to the other.

See more: chm-functorial-lmo-invariant p.10
Convention: the homeomorphism carries the parametrised cylinders to each other; by uniqueness of tubular neighbourhoods relative to the boundary this is carrying the framed oriented components to each other. -/
def Equivalent (T T' : BottomTopTangle g f) : Prop :=
  ∃ F : T.carrier ≃ₜ T'.carrier,
    (∀ q, F (T.param q) = T'.param q) ∧ T.orientation.PreservesOn T'.orientation F univ ∧
      ∀ a p, F (T.tube a p) = T'.tube a p

variable (T : BottomTopTangle g f)

/-- The open tube around the component `a`. -/
def openTube (a : ArcIndex g f) : Set T.carrier :=
  T.tube a '' {p | ‖(p.2 : ℂ)‖ < 1}

/-- The exterior of a bottom-top tangle: the complement of the open tubes. -/
def exterior : Set T.carrier :=
  (⋃ a, T.openTube a)ᶜ

/-- The top (`true`) or bottom (`false`) surface of the exterior: what is left of that face,
with the sides of the tubes around the components ending on it. -/
def dugFace (top : Bool) : Set T.carrier :=
  (T.param '' {q | (q : Space) 2 = faceHeight top} ∩ T.exterior) ∪
    ⋃ (a : ArcIndex g f) (_ : ArcIndex.isTop a = top), T.tube a '' {p | ‖(p.2 : ℂ)‖ = 1}

end BottomTopTangle

end FiniteTypeFoundations
