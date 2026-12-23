/-
Riemannian metrics as isomorphisms from vectors to covectors, the normalized geodesic flow, and the
boundary of a set of covectors at infinity.
-/
import Canon.Geometry.Manifold.AlmostComplex.Conical
import Canon.Geometry.Manifold.CotangentBundle.SymplecticForm
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# The normalized geodesic flow

A metric on a manifold `M` is given here by the isomorphisms `g x` from tangent vectors to
covectors. They define the length `|ξ|` of covectors (`CotangentSpace.covectorNorm`).

## Main definitions

* `ComplementaryLemmas.IsRiemannianMetric g`: the isomorphisms `g` are those of a smooth metric.
* `ComplementaryLemmas.IsNormalizedGeodesicFlow g γ`: the maps `γ t` are the normalized geodesic flow.
* `ComplementaryLemmas.boundaryAtInfinity hg L`: the boundary `L^∞` of a set `L` of covectors.
-/

open Set Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (g : ∀ x : M, TangentSpace I x ≃ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ))

/-- The isomorphisms `g x` from tangent vectors to covectors are those of a smooth Riemannian
metric on `M`: the covector `g x v` is the scalar product with `v`.

See more: standard textbooks -/
def IsRiemannianMetric : Prop :=
  ∃ G : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x,
    ∀ x v w, G.inner x v w = g x v w

/-- The maps `γ t` of the cotangent bundle are the normalized geodesic flow of the Riemannian metric
`g`: off the zero section, the Hamiltonian flow of the length `|ξ|` of covectors.

See more: nadler-zaslow-constructible-fukaya p.26
Convention: on the zero section, which the source leaves out, the maps `γ t` are the identity. -/
structure IsNormalizedGeodesicFlow (γ : ℝ → CotangentBundle I M → CotangentBundle I M) : Prop where
  /-- `g` is a Riemannian metric. -/
  isRiemannianMetric : IsRiemannianMetric g
  /-- Off the zero section `γ` is the Hamiltonian flow of the length of covectors. -/
  mem_hamiltonianFlow : ∀ t p, p.2 ≠ 0 →
    (p, γ t p) ∈ hamiltonianFlow I (fun q => CotangentSpace.covectorNorm (g q.proj) q.2) t
  /-- The covectors `0` do not move. -/
  eq_self : ∀ t p, p.2 = 0 → γ t p = p

variable {g}

/-- The boundary `L^∞` at infinity of a set `L` of covectors, for a Riemannian metric `g`, as a set
of covectors of length `1`: the limits of the directions `ξ / |ξ|` of covectors `ξ` of `L` whose
length tends to infinity. In the source it is the part at infinity of the closure of `L` in the
compactification of `T*M` by the directions of covectors.

See more: nadler-zaslow-constructible-fukaya p.39
See more: nadler-zaslow-constructible-fukaya p.26
Convention: a direction at infinity is given by its covector of length `1` for the metric. -/
def boundaryAtInfinity (_ : IsRiemannianMetric g) (L : Set (CotangentBundle I M)) :
    Set (CotangentBundle I M) :=
  {q | MapClusterPt q
    (comap (fun p : CotangentBundle I M => CotangentSpace.covectorNorm (g p.proj) p.2) atTop ⊓ 𝓟 L)
    fun p => ⟨p.proj, (CotangentSpace.covectorNorm (g p.proj) p.2)⁻¹ • p.2⟩}

end ComplementaryLemmas
