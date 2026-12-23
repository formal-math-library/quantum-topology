/-
Oriented framed links in manifolds, as sets of tangent vectors.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Oriented framed links as sets of vectors

A link that is the trace of a surface on a sphere comes without a parametrisation and without a
numbering of its components.  We record such an oriented framed link by two sets of tangent
vectors of the ambient manifold: the vectors that point in the direction of the link and the
vectors of its framing field.  Both sets together determine the link, its orientation and its
framing field, and equality of links is equality of these sets.

## Main definitions

* `Lasagna.OrientedFramedLink I M`: oriented framed links in the manifold `M`.
* `Lasagna.OrientedFramedLink.carrier`: the points of a link.
* `Lasagna.OrientedFramedLink.IsMappedTo f K K'`: the map `f` carries `K` to `K'`.
-/

open scoped Manifold ContDiff

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An oriented framed link in the manifold `M`, given by sets of tangent vectors.

* `tangents` is the set of positive multiples of the velocity at the points of the link.
* `framing` is the set of vectors of a framing field, one at each point of the link: the field
  is smooth and is nowhere tangent to the link.

The two sets come from some parametrisation by finitely many circles, and do not depend on how
the components are numbered or parametrised.  The link may be empty.

See more: mww-invariants-4-manifolds p.25
See more: mww-invariants-4-manifolds p.22
Convention: a framing is a nowhere-tangent smooth field, kept as an actual field (homotopic fields give isotopic links); unnumbered, unparametrised components; the ambient manifold is arbitrary, the source's case being a 3-sphere. -/
@[ext]
structure OrientedFramedLink (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The tangent vectors that point in the direction of the link. -/
  tangents : Set (TangentBundle I M)
  /-- The vectors of the framing field. -/
  framing : Set (TangentBundle I M)
  /-- Some parametrised link with a nowhere-tangent field gives the two sets. -/
  exists_parametrization' : ∃ (n : ℕ) (K : Knot.Link I M n) (ν : Fin n → ℝ → TangentBundle I M),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (ν i)) ∧
    (∀ i, Function.Periodic (ν i) (2 * Real.pi)) ∧
    (∀ i t, (ν i t).proj = K i t) ∧
    (∀ i t (c : ℝ), ν i t ≠ ⟨K i t, c • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩) ∧
    tangents =
      {v | ∃ i t, ∃ a : ℝ, 0 < a ∧ v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩} ∧
    framing = {v | ∃ i t, v = ν i t}

namespace OrientedFramedLink

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The set of points of a link. -/
def carrier (K : OrientedFramedLink I M) : Set M :=
  Bundle.TotalSpace.proj '' K.tangents

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']

/-- The differential of `f` carries the link `K` to the link `K'`, with orientation and framing
field.

See more: mww-invariants-4-manifolds p.22
Convention: equality of links is meant, not isotopy; the direction vectors are mapped onto each other, so orientations agree. -/
def IsMappedTo (f : M → M') (K : OrientedFramedLink I M) (K' : OrientedFramedLink I' M') : Prop :=
  tangentMap I I' f '' K.tangents = K'.tangents ∧ tangentMap I I' f '' K.framing = K'.framing

end OrientedFramedLink

/-- Oriented framed links in the standard 3-sphere, the boundary of the unit ball of `ℝ⁴`. -/
abbrev SphereLink : Type :=
  OrientedFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

end Lasagna
