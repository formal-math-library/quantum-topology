import Canon.Geometry.Manifold.Foliation.Hyperbolic
import Canon.Topology.Lamination.Basic
import Canon.Geometry.Manifold.GeometricStructure.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.MetricSpace.DilationEquiv

/-!
# Morse–Smale foliations of a surface

Fock and Goncharov call a measured foliation of a surface with holes a Morse–Smale foliation if it is
transverse to the boundary and has negative winding numbers at its singular points. They use these
foliations to describe the real laminations of the surface.

## Main definitions

* `Lamination.HasWindingNumberAt`: the winding number of a foliation at a puncture.
* `MorseSmaleFoliation`: a Morse–Smale foliation of a surface.
* `MorseSmaleFoliation.IsSingularLeaf`: the leaves that end at a singular point.
-/

open Set Filter Topology Manifold Real

/-- The similarities of Euclidean `d`-space, as a group of permutations. -/
noncomputable def similarityGroup (d : ℕ) : Subgroup (Equiv.Perm (EuclideanSpace ℝ (Fin d))) :=
  (DilationEquiv.toPerm : (EuclideanSpace ℝ (Fin d) ≃ᵈ EuclideanSpace ℝ (Fin d)) →* _).range

/-- A **similarity structure** on `M`: charts in Euclidean `d`-space that differ by similarities. -/
abbrev SimilarityStructure (d : ℕ) (M : Type*) [TopologicalSpace M] : Type _ :=
  GXStructure (similarityGroup d) (EuclideanSpace ℝ (Fin d)) M

/-- A field of lines in the plane. The line through a point is given by the square of a unit vector
along it, which does not depend on the choice of this vector. -/
abbrev PlaneLineField : Type := ℂ → Circle

namespace PlaneLineField

/-- The lines of `L` make `w` full turns along the circle with centre `c` and radius `r`. The angle of
the square makes two turns when the line makes one. -/
def IsWindingNumberAlong (L : PlaneLineField) (c : ℂ) (r w : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ t : ℝ, L (c + r * Complex.exp (t * Complex.I)) = Circle.exp (θ t)) ∧
    θ (2 * π) - θ 0 = 4 * π * w

/-- The line field `L` has **winding number** `w` at `c`: its lines make `w` full turns along every
small circle around `c`. -/
def HasWindingNumberAt (L : PlaneLineField) (c : ℂ) (w : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), L.IsWindingNumberAlong c r w

end PlaneLineField

namespace Lamination

variable {Y : Type*} [TopologicalSpace Y]

/-- In the coordinate `κ` on `U`, the lines of `L` are the tangents of the leaves of `F`. -/
def IsTangentLineField (F : Lamination Y 1 1) (U : Set Y) (κ : Y → ℂ) (L : PlaneLineField) :
    Prop :=
  ∀ φ ∈ F.atlas, ∀ y ∈ φ.source ∩ U, ∃ v : ℂ, v ≠ 0 ∧
    HasDerivAt (fun s : ℝ => κ (φ.symm (fun _ => s, (φ y).2))) v ((φ y).1 0) ∧
    (L (κ y) : ℂ) = (v / (‖v‖ : ℂ)) ^ 2

/-- In the coordinate `κ` on `U`, the leaves of `F` have **winding number** `w` at the point `c`: their
tangents make `w` full turns along every small circle around `c`. Rays from `c` and circles around
`c` have winding number `1`. -/
def HasWindingNumberAt (F : Lamination Y 1 1) (U : Set Y) (κ : Y → ℂ) (c : ℂ) (w : ℝ) : Prop :=
  ∃ L : PlaneLineField, F.IsTangentLineField U κ L ∧ L.HasWindingNumberAt c w

end Lamination

/-- A **Morse–Smale foliation** of the surface `S`, in the sense of Fock and Goncharov: a foliation of
the complement of finitely many points, the singular points. It carries a transverse measure, its
leaves cross the boundary of `S` transversally, and its winding number at each singular point is
negative.

This is a measured foliation. In dynamics the name means something else, a foliation whose closed
leaves are finite in number and attract or repel the leaves nearby. None of this is asked for here.

See more: fock-goncharov-moduli-local-systems p.204
Convention: the transverse measure is positive on nonempty open transversals. The source's surfaces have holes; here `S` is any surface, also one without boundary, such as a torus foliated by parallel circles. -/
structure MorseSmaleFoliation (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] where
  /-- The singular points. -/
  singularPoints : Finset S
  singularPoints_subset : ∀ p ∈ singularPoints, p ∈ (𝓡∂ 2).interior S
  /-- The foliation of the other interior points. -/
  foliation : Lamination {x : S // x ∈ (𝓡∂ 2).interior S ∧ x ∉ singularPoints} 1 1
  support_eq : foliation.support = univ
  /-- The transverse measure. -/
  transverseMeasure : foliation.TransverseMeasure
  transverseMeasure_pos : ∀ φ : foliation.atlas, ∀ V : Set (Fin 1 → ℝ), IsOpen V →
    (V ∩ Prod.snd '' φ.1.target).Nonempty →
      0 < transverseMeasure.measure φ (V ∩ Prod.snd '' φ.1.target)
  /-- Near a boundary point the leaves are the lines perpendicular to the edge of a half-plane. -/
  transverse_boundary : ∀ x ∈ (𝓡∂ 2).boundary S, ∃ ψ : PartialHomeomorph S (ℝ × ℝ),
    x ∈ ψ.source ∧ IsOpen ψ.source ∧ ψ.target = {q | 0 ≤ q.2} ∧
    (∀ y ∈ ψ.source, (ψ y).2 = 0 ↔ y ∈ (𝓡∂ 2).boundary S) ∧
    (∀ y ∈ ψ.source, y ∉ singularPoints) ∧
    ∀ φ ∈ foliation.atlas, ∀ y ∈ φ.source, (y : S) ∈ ψ.source →
      ∀ᶠ z in 𝓝 y, ((φ z).2 = (φ y).2 ↔ (ψ z).1 = (ψ y).1)
  /-- The winding number at each singular point is negative. -/
  winding_neg : ∀ p ∈ singularPoints, ∃ (κ : OpenPartialHomeomorph S ℂ) (w : ℝ),
    p ∈ κ.source ∧ κ p = 0 ∧ w < 0 ∧
    foliation.HasWindingNumberAt {y | (y : S) ∈ κ.source} (fun y => κ y) 0 w

namespace MorseSmaleFoliation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A leaf is **singular** if it ends at a singular point: a path in the leaf leads to that point. -/
def IsSingularLeaf (F : MorseSmaleFoliation S)
    (ℓ : Set {x : S // x ∈ (𝓡∂ 2).interior S ∧ x ∉ F.singularPoints}) : Prop :=
  ℓ ∈ F.foliation.leaves ∧ ∃ p ∈ F.singularPoints, ∃ γ : ℝ → S, ContinuousOn γ (Icc 0 1) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ Subtype.val '' ℓ) ∧ γ 1 = p

end MorseSmaleFoliation
