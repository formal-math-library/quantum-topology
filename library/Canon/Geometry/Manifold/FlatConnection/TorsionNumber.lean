import Canon.Geometry.Manifold.FlatConnection.TorsionDuality

open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  {o : HQFT.ManifoldOrientation (𝓡 3) M}

/-- The volume `ιMulti 0` of `det H⁰(M, d_A) = ⋀^{h⁰_A} H⁰(M, d_A)`: the wedge of the zero family.
When `H⁰(M, d_A) = 0`, as it is for an irreducible connection, `h⁰_A = 0`, and this is the empty
wedge, the canonical generator of `⋀⁰ H⁰ = ℝ`: the volume that needs no choice. When
`H⁰(M, d_A)` has positive finite dimension it is the zero vector. (When `H⁰(M, d_A)` is not
finite-dimensional, `h⁰_A` is read as `0` and this is again the non-zero empty wedge; then `H⁰`
has no basis indexed by `Fin 0`, so `IsPoincareDualForm` is never met.) That junk value is never
used as a volume:
`IsTorsionSqrtNumber` asks `v ≠ 0`, and `IsTorsionNumber` asks `H⁰ = 0`.

See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §7.2, pdf p. 103.
Catalogue: qt-con-reidemeister-torsion-as-a-positive-real. -/
def trivialVolume (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G) :
    Module.detLine ℝ (twistedCohomology I (𝓡 3) A 0) :=
  exteriorPower.ιMulti ℝ _ 0

variable [BoundarylessManifold (𝓡 3) M] [LieGroup I ∞ G]

/-- `t` is the Reidemeister torsion `τ_M(A)` of the flat connection `A` on the closed oriented
3-manifold `(M, o)`, as a positive real. Both `H⁰(M, d_A) = 0` (an irreducible connection) and
`H¹(M, d_A) = 0` (Freed and Gompf's assumption) hold, and `t = r²`, where `r > 0` is the
number `τ_M(A)^{1/2}` against the canonical volume `trivialVolume A` of `det H⁰`. `V` is the
oriented volume and `B` the invariant form on `𝔤` that the duality pairings use. So `t` is the
coordinate of the Poincaré-duality form `(det H⁰ ⊗ (det H¹)^*)^{⊗2}` of `τ_M(A)` against the
square of the canonical generator. Positivity is a reading, not printed in the source: it is read
from the print's well-defined number `τ_M(A)^{1/2}`, taken real. The conjunct `H⁰ = 0` follows from
the root clause and is kept to show the print's clause. The conjunct `H⁰(M, d_A) = 0` is implied by the root clause; it renders
the print's clause in plain sight.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §7.2, pdf p. 103.
Catalogue: qt-con-reidemeister-torsion-as-a-positive-real. -/
def IsTorsionNumber (V : ChernSimons.OrientedVolume M o) (B : LinearMap.BilinForm ℝ E)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] GroupLieAlgebra I G) (t : ℝ) : Prop :=
  Subsingleton (twistedCohomology I (𝓡 3) A 0) ∧
    ∃ r : ℝ, IsTorsionSqrtNumber V B A (trivialVolume A) r ∧ r ^ 2 = t

end LieGroup
