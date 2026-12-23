/-
The indices of the singularities of generic maps from a surface, or a surface times an interval.
-/
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The index of a singularity

Generic maps from a surface `Σ` to the plane, and from `Σ × I` to `ℝ² × I`, have finitely many
types of singularities. Near a singular point of each type the map has a normal form in suitable
coordinates, and for most types this normal form comes in several versions that differ in signs.
These versions are the indices of the type.

The projections `ℝ² × I → ℝ × I → I` and `ℝ² → ℝ` are part of the setting: coordinates of the
target are changed only by maps that cover changes of coordinates of the images of the
projections and that keep all the orientations. The swallowtail is an exception: such changes do
not bring every swallowtail to its normal form, and it is read in all coordinates that keep the
orientations of the images of the projections.

## Main definitions

* `GenericMap.SingularityKind n`: the singularity types of the two settings, `n = 2` and `n = 3`,
  with their indices (`SingularityKind.Index`) and their normal forms
  (`SingularityKind.normalForm`).
* `GenericMap.IsTriangularChartAt`: the changes of coordinates of the target compatible with the
  projections.
* `ComplementaryLemmas.IsOrientedChartAt`: those that keep the orientations of the images of the
  projections; `ComplementaryLemmas.IsTargetChartAt`: those in which a given type is read.
* `GenericMap.HasIndexAt`: a map has, at a point, a singularity of a given type and index.
-/

namespace GenericMap

open scoped Manifold ContDiff Topology

/-- The types of singularities of generic maps from a surface to the plane (`n = 2`) and from a
surface times an interval to the plane times the interval (`n = 3`). The local diffeomorphism,
which is the type of the regular points, is counted as a type of each setting; it is the one type
without an index.

See more: schommer-pries-thesis-2d-extended-tqft p.70
See more: schommer-pries-thesis-2d-extended-tqft p.49
Convention: the two dimensions are one family indexed by `n`; the types of the other dimensions are empty; only types of single singular points are listed, not those of multijets. -/
inductive SingularityKind : ℕ → Type
  /-- The local diffeomorphism of maps of a surface to the plane. -/
  | localDiffeo₂ : SingularityKind 2
  /-- The local diffeomorphism of maps of a surface times an interval. -/
  | localDiffeo : SingularityKind 3
  /-- The fold of maps of a surface to the plane. -/
  | fold₂ : SingularityKind 2
  /-- The cusp of maps of a surface to the plane. -/
  | cusp₂ : SingularityKind 2
  /-- The 2D Morse singularity of maps of a surface to the plane. -/
  | morse₂ : SingularityKind 2
  /-- The fold (1D Morse) swept along a path. -/
  | fold : SingularityKind 3
  /-- The 2D Morse singularity swept along a path. -/
  | morse2D : SingularityKind 3
  /-- The 2D Morse relation: two 2D Morse singularities are born or die. -/
  | morse2DRelation : SingularityKind 3
  /-- The cusp inversion. -/
  | cuspInversion : SingularityKind 3
  /-- The path of cusps (1D Morse relation). -/
  | cusp : SingularityKind 3
  /-- The cusp flip. -/
  | cuspFlip : SingularityKind 3
  /-- The swallowtail. -/
  | swallowtail : SingularityKind 3

namespace SingularityKind

/-- The indices of a singularity type: the choices of signs in its normal form. A local
diffeomorphism has none. -/
def Index : {n : ℕ} → SingularityKind n → Type
  | _, localDiffeo₂ => Empty
  | _, localDiffeo => Empty
  | _, fold₂ => ℤˣ
  | _, cusp₂ => ℤˣ
  | _, morse₂ => ℤˣ × ℤˣ
  | _, fold => ℤˣ
  | _, morse2D => ℤˣ × ℤˣ
  | _, morse2DRelation => ℤˣ × ℤˣ × ℤˣ
  | _, cuspInversion => ℤˣ × ℤˣ
  | _, cusp => ℤˣ
  | _, cuspFlip => ℤˣ × ℤˣ
  | _, swallowtail => ℤˣ × ℤˣ

/-- The normal form of a singularity type in the version of a given index, in coordinates
centred at the singular point and at its image; in dimension `3` the last coordinate is that of
the interval. The functions that parametrise the critical values in the printed forms of the
non-isolated types are absorbed by the coordinates of the target. -/
def normalForm : {n : ℕ} → (k : SingularityKind n) → k.Index → (Fin n → ℝ) → Fin n → ℝ
  | _, localDiffeo₂, (ε : Empty), _ => ε.elim
  | _, localDiffeo, (ε : Empty), _ => ε.elim
  | _, fold₂, (ε : ℤˣ), x => ![((ε : ℤ) : ℝ) * x 0 ^ 2, x 1]
  | _, cusp₂, (ε : ℤˣ), x => ![x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1, x 1]
  | _, morse₂, (ε : ℤˣ × ℤˣ), x =>
      ![x 0, ((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2]
  | _, fold, (ε : ℤˣ), x => ![((ε : ℤ) : ℝ) * x 0 ^ 2, x 1, x 2]
  | _, morse2D, (ε : ℤˣ × ℤˣ), x =>
      ![x 0, ((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2, x 2]
  | _, morse2DRelation, (ε : ℤˣ × ℤˣ × ℤˣ), x =>
      ![x 0, ((ε.1 : ℤ) : ℝ) * x 1 ^ 2 + ((ε.2.1 : ℤ) : ℝ) * x 0 * x 2
        + ((ε.2.2 : ℤ) : ℝ) * x 0 ^ 3, x 2]
  | _, cuspInversion, (ε : ℤˣ × ℤˣ), x =>
      ![x 0 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 2 * x 0 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 0, x 1, x 2]
  | _, cusp, (ε : ℤˣ), x => ![x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1, x 1, x 2]
  | _, cuspFlip, (ε : ℤˣ × ℤˣ), x =>
      ![x 0, x 1 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 2, x 2]
  | _, swallowtail, (ε : ℤˣ × ℤˣ), x =>
      ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2, x 1, x 2]

end SingularityKind

/-- A change of coordinates of `ℝⁿ` near `b` compatible with the projections that forget the
first coordinates one after the other: it is smooth near `b` with invertible derivative at `b`,
its `i`-th component depends only on the coordinates from the `i`-th on, and its diagonal partial
derivatives at `b` are positive, so that it keeps the orientation of every image of a
projection. -/
def IsTriangularChartAt {n : ℕ} (ψ : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n → ℝ) : Prop :=
  (∃ U ∈ 𝓝 b, ContDiffOn ℝ ∞ ψ U) ∧
  (∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), HasFDerivAt ψ (e : _ →L[ℝ] _) b) ∧
  (∀ (i : Fin n) (y y' : Fin n → ℝ), (∀ j, i ≤ j → y j = y' j) → ψ y i = ψ y' i) ∧
  ∀ i : Fin n, 0 < fderiv ℝ ψ b (Pi.single i 1) i

end GenericMap

namespace ComplementaryLemmas

open GenericMap
open scoped Manifold ContDiff Topology

/-- A change of coordinates `ȳ = ψ(y)` of `ℝⁿ` near `b` that keeps the orientations of `ℝⁿ` and of
its images under the projections that forget the first coordinates one after the other: it is smooth
near `b` with invertible derivative at `b`, and for each `i` the images of the coordinate vectors
`∂/∂ȳ_j`, `j ≥ i`, at `b` form a positively oriented basis of the space of the coordinates `y_j`,
`j ≥ i`. Each component of `ψ` may depend on all coordinates. -/
def IsOrientedChartAt {n : ℕ} (ψ : (Fin n → ℝ) → Fin n → ℝ) (b : Fin n → ℝ) : Prop :=
  (∃ U ∈ 𝓝 b, ContDiffOn ℝ ∞ ψ U) ∧
  ∃ e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), HasFDerivAt ψ (e : _ →L[ℝ] _) b ∧
    ∀ i : Fin n, 0 < (Matrix.of fun j k : {j // i ≤ j} => e.symm (Pi.single k.1 1) j.1).det

/-- The changes of coordinates of the target in which a singularity of a given type is read. For
the swallowtail they are all those that keep the orientations of the images of the projections:
coordinates compatible with the projections do not bring every swallowtail to the normal form. For
the other types they are compatible with the projections. -/
def IsTargetChartAt : {n : ℕ} → SingularityKind n →
    ((Fin n → ℝ) → Fin n → ℝ) → (Fin n → ℝ) → Prop
  | _, .swallowtail => IsOrientedChartAt
  | _, _ => IsTriangularChartAt

end ComplementaryLemmas

namespace GenericMap

open scoped Manifold ContDiff Topology

/-- The *index of a singularity*: the map `f` has at the point `p` a singularity of the type `k`
and of index `i`, where `k` is one of the types of singularities of generic maps from a surface
to the plane or from a surface times an interval to the plane times the interval, and `i` is one
of the forms of the normal coordinates of that type. This asks for smooth local coordinates of
the source centred at `p` and coordinates of the target at `f p` in which `f` takes the form `i`
near `p`. The coordinates of the target are compatible with the projections, except that for the
swallowtail they need only keep the orientations of the images of the projections. They are centred
at `f p`, the normal forms vanishing at the origin.

See more: standard textbooks
Convention: types: Schommer-Pries's critical ones, both families; `ℝ² × I` read in `ℝ³`; target charts triangular for the projections with positive diagonal, absorbing critical-value functions, but for the swallowtail any that keep the three orientations; source charts translated to `p`, identified linearly with `ℝⁿ`, boundary allowed; `f` need not be generic. -/
def HasIndexAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (k : SingularityKind n) (i : k.Index) (f : M → Fin n → ℝ) (p : M) :
    Prop :=
  ∃ φ ∈ IsManifold.maximalAtlas I ∞ M, p ∈ φ.source ∧
    ∃ (e : E ≃L[ℝ] (Fin n → ℝ)) (ψ : (Fin n → ℝ) → Fin n → ℝ),
      ComplementaryLemmas.IsTargetChartAt k ψ (f p) ∧
      ∀ᶠ x in 𝓝 p, ψ (f x) = k.normalForm i (e (φ.extend I x - φ.extend I p))

end GenericMap
