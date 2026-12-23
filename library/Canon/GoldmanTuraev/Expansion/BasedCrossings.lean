/-
Crossings of based loops on a planar surface.
-/
import Canon.Diagram.Plane
import Canon.GoldmanTuraev.PlanarSurface
import Mathlib.Topology.Subpath

/-!
# Crossings of based loops

Beside the base point `*` of a planar surface we take a second point `•` of the outer circle, from
which an arc `ν` of the circle runs to `*`.  The crossings of a loop at `•` with a loop at `*` cut
both into pieces that join to two loops at `*`, and the self-crossings of a path from `•` to `*`
cut off a free loop and leave a loop at `*`.

## Main definitions

* `GoldmanTuraev.IsImmersedPath`: the smoothly immersed paths of the surface.
* `GoldmanTuraev.MeetTransversally`, `GoldmanTuraev.IsSelfTransverse`: paths in general position.
* `GoldmanTuraev.crossingSum`, `GoldmanTuraev.selfCrossingSum`: the sums over the crossings.
-/

open scoped ContDiff unitInterval
open Set

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ}

namespace PlanarSurface

variable (P : PlanarSurface n)

/-- The point `•` of the outer circle, at the angle `δ` before the base point. -/
def sidePoint (δ : ℝ) : P.carrier :=
  ⟨circlePoint P.centre P.radius (P.baseAngle - δ), P.circlePoint_mem_carrier _⟩

/-- The arc `ν` of the outer circle from `•` to the base point, counterclockwise, as the boundary
of the surface is oriented. -/
def sideArc (δ : ℝ) : Path (P.sidePoint δ) P.basePoint where
  toFun t := ⟨circlePoint P.centre P.radius (P.baseAngle - (1 - t) * δ),
    P.circlePoint_mem_carrier _⟩
  continuous_toFun := by unfold circlePoint; fun_prop
  source' := by simp [sidePoint]
  target' := by simp [basePoint]

variable {P}

/-- The element of `π` given by a loop at the base point. -/
def element (c : Path P.basePoint P.basePoint) : P.Pi :=
  MulOpposite.op (FundamentalGroup.fromPath (.mk c))

end PlanarSurface

open PlanarSurface

variable {P : PlanarSurface n} {p q p' q' : P.carrier}

/-- The velocity of a path of the surface. -/
def velocity (c : Path p q) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  derivWithin (fun u => (c.extend u : EuclideanSpace ℝ (Fin 2))) (Icc 0 1) t

/-- The path of the surface is a smooth immersion of the unit interval. -/
def IsImmersedPath (c : Path p q) : Prop :=
  ContDiffOn ℝ ∞ (fun u => (c.extend u : EuclideanSpace ℝ (Fin 2))) (Icc 0 1) ∧
    ∀ t : I, velocity c t ≠ 0

/-- The part of a path up to a parameter. -/
def initialPart (c : Path p q) (t : I) : Path p (c t) :=
  (c.subpath 0 t).cast c.source.symm rfl

/-- The part of a path from a parameter on. -/
def finalPart (c : Path p q) (t : I) : Path (c t) q :=
  (c.subpath t 1).cast rfl c.target.symm

/-- The local intersection number of two paths: `1` where the velocity of the first followed by
that of the second is a positive basis of the plane, `-1` where it is a negative one. -/
def localSign (c : Path p q) (d : Path p' q') (s t : ℝ) : ℤ :=
  SignType.sign (Diagram.planeDet (velocity c s) (velocity d t))

/-- At every common point the two paths are at inner parameters and cross transversally. -/
def MeetTransversally (c : Path p q) (d : Path p' q') : Prop :=
  ∀ s t : I, c s = d t → (s : ℝ) ∈ Ioo 0 1 ∧ (t : ℝ) ∈ Ioo 0 1 ∧ localSign c d s t ≠ 0

/-- At every double point the path is at inner parameters and crosses itself transversally. -/
def IsSelfTransverse (c : Path p q) : Prop :=
  ∀ s t : I, s ≠ t → c s = c t → (s : ℝ) ∈ Ioo 0 1 ∧ localSign c c s t ≠ 0

variable (K : Type*) [Field K]

/-- The sum over the crossings `p` of a loop `α` at `•` with a loop `β` at `*` of the local
intersection number times `β_{*p} α_{p•} ν ⊗ ν̄ α_{•p} β_{p*}`. -/
def crossingSum {δ : ℝ} (α : Path (P.sidePoint δ) (P.sidePoint δ))
    (β : Path P.basePoint P.basePoint) : P.Pi × P.Pi →₀ K :=
  ∑ᶠ z : {z : I × I // α z.1 = β z.2}, Finsupp.single
    (element ((initialPart β z.1.2).trans
        (((finalPart α z.1.1).cast z.2.symm rfl).trans (P.sideArc δ))),
      element ((P.sideArc δ).symm.trans
        ((initialPart α z.1.1).trans ((finalPart β z.1.2).cast z.2 rfl))))
    (localSign α β z.1.1 z.1.2 : K)

/-- The sum over the self-crossings `p` of a path `γ` from `•` to `*`, at the parameters `s < t`, of
the local intersection number times `|γ_{st}| ⊗ ν̄ γ_{0s} γ_{t1}`. -/
def selfCrossingSum {δ : ℝ} (γ : Path (P.sidePoint δ) P.basePoint) :
    Goldman.FreeLoopClass P.carrier × P.Pi →₀ K :=
  ∑ᶠ z : {z : I × I // z.1 < z.2 ∧ γ z.1 = γ z.2}, Finsupp.single
    (Goldman.freeClassOf (.mk ((γ.subpath z.1.1 z.1.2).cast rfl z.2.2)),
      element ((P.sideArc δ).symm.trans
        ((initialPart γ z.1.1).trans ((finalPart γ z.1.2).cast z.2.2 rfl))))
    (localSign γ γ z.1.1 z.1.2 : K)

end GoldmanTuraev

end
