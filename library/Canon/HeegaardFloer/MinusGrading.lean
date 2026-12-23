/-
The absolute rational grading of the minus complex at a vertex of the system of a based
three-manifold.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.HeegaardFloer.AbsoluteGrading

/-!
# The grading of the minus complex

For a `Spin^c` structure with torsion first Chern class the absolute grading of Heegaard Floer
homology gives the pair `[x, i]` of `CF^∞` the degree of `x` plus `2 i`.  The inclusion of `CF⁻`,
the pairs with `i < 0`, keeps degrees, so that `HF⁻(S³)` is topped in degree `-2`.  At a vertex
this grading is recorded by an integral grading of the pairs and a rational shift.

## Main definitions

* `FloerAnalysis.FloerVertex.IsMinusGrading deg n gr c`: `gr + c` is this grading.
* `FloerAnalysis.FloerVertex.HasDegree deg n n' k φ`: the map of complexes has degree `k`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

namespace FloerAnalysis

variable {X X' : BasedThreeManifold} {f : Flavour}
  {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {s' : Manifold.VectorFieldClass (𝓡 3) X'.carrier}

/-- The degree of the pair `[x, i]` of `CF^∞` of the diagram `D`: that of `x` plus `2 i`. -/
def FloerVertex.IsMinusGrading.pairDegree (deg : DegreeFamily) (D : AnalyticDiagram X.orientation)
    (x : D.Generator) (i : ℤ) : ℚ :=
  deg D x + 2 * i

/-- The integral function `gr` on the pairs `[x, i]` with `i < 0`, shifted by the rational `c`, is
the *absolute grading of* `CF⁻(Y, s)` at the vertex `n`: the structure `s` has torsion first Chern
class, `deg` is the absolute `ℚ`-grading of the generators, it lifts a relative `ℤ`-grading `M` as
`deg x = M x + c`, and `gr [x, i] + c` is the degree of `[x, i]` in `CF^∞`.  So the inclusion of
`CF⁻` keeps degrees, and `HF⁻(S³)` is topped in degree `-2`.

The source characterises its absolute grading by properties, which are those of
`FloerAnalysis.IsAbsoluteGrading`.  On diagrams of positive genus just one grading has them, by
`AdditionalLemmas.AbsoluteGrading.exists_isAbsoluteGrading_and_eq`, and it grades the minus complexes of
torsion structures, by `FloerTheory.TorsionGrading.exists_isAbsoluteGrading_isMinusGrading`.  So the
pairs `[x, i]` at a vertex of such a structure have exactly one absolute grading:
`AdditionalLemmas.AbsoluteGrading.existsUnique_minusDegree`.

See more: ozsvath-szabo-absolutely-graded-floer p.12 ; hendricks-manolescu-involutive-heegaard-floer p.5
See more: ozsvath-szabo-holomorphic-disks p.34
Convention: the absolute grading is an argument, its existence and uniqueness being theorems, and `gr` is an integral form of the relative grading that it lifts; in genus zero, where `IsAbsoluteGrading` leaves degrees free, the generator has degree zero, as `ĤF(S³)`. -/
def FloerVertex.IsMinusGrading (deg : DegreeFamily) (n : FloerVertex X f s)
    (gr : n.diagram.spinGenerators s × f.levels → ℤ) (c : ℚ) : Prop :=
  f.levels = Set.Iio 0 ∧ HasTorsionChernClass X.orientation s ∧ IsAbsoluteGrading deg ∧
    (n.diagram.genus = 0 → ∀ x ∈ n.diagram.spinGenerators s, deg n.diagram x = 0) ∧
    (∃ M, IsLiftedGrading deg n.diagram s M c) ∧
    ∀ p, (gr p : ℚ) + c = IsMinusGrading.pairDegree deg n.diagram p.1 p.2

/-- The linear map `φ` of the complexes at two vertices *has degree* `k` in the grading given by
the degrees `deg`, in which `[x, i]` has the degree of `x` plus `2 i` up to one constant: each
pair in the image of a pair has its degree plus `k`.

See more: hendricks-manolescu-involutive-heegaard-floer p.12 ; ozsvath-szabo-absolutely-graded-floer p.12
Convention: a rational `k`, any vertices and any flavour; the zero map has every degree. -/
def FloerVertex.HasDegree (deg : DegreeFamily) (n : FloerVertex X f s)
    (n' : FloerVertex X' f s') (k : ℚ) (φ : n.Chains →ₗ[ZMod 2] n'.Chains) : Prop :=
  ∀ (p : n.diagram.spinGenerators s × f.levels) (p' : n'.diagram.spinGenerators s' × f.levels),
    p' ∈ (φ (Finsupp.single p 1)).support →
      deg n'.diagram p'.1.1 + 2 * ((p'.2 : ℤ) : ℚ) = deg n.diagram p.1.1 + 2 * ((p.2 : ℤ) : ℚ) + k

end FloerAnalysis
