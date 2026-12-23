/-
The cup product pairing on cocycles of a surface group and the fundamental class in the bar
complex.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Manifold.FundamentalCycle
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# The Goldman pairing in group cohomology

For cochains `u`, `v` of a group `π` with values in a Lie algebra twisted by `Ad ∘ φ`, an
invariant bilinear form `B` turns the cup product `u ∪ v` into a 2-cochain with scalar values,
which is evaluated on 2-chains of the bar complex.  For a closed oriented surface the fundamental
class is carried to the bar complex of the fundamental group by the edge loops of the singular
simplices.

## Main definitions

* `Goldman.cupPairing I B φ c u v`: the value `∑ c (a, b) B (u a, Ad (φ a) (v b))`.
* `Goldman.edgeLoop q e`: the loop at the base point through a singular 1-simplex.
* `Goldman.IsFundamentalGroupCycle o x c`: the bar 2-chain `c` represents the fundamental class.
-/

open CategoryTheory Simplicial AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {π : Type*} [Group π]

/-- The cup product of the 1-cochains `u` and `v` of `π` in the Lie algebra twisted by `Ad ∘ φ`,
paired by the bilinear form `B` and evaluated on the 2-chain `c` of the bar complex: the sum
`∑ c (a, b) B (u a, Ad (φ a) (v b))`.

See more: goldman-symplectic-nature p.25
See more: goldman-symplectic-nature p.6
See more: goldman-symplectic-nature p.9
Convention: the cochain formula of p.25, for any form, cochains and integer 2-chain; for an invariant symmetric form, cocycles and a fundamental cycle it is the product `ω ([u], [v])`, and the tests show that only the classes matter; `(u ∪ v) (a, b) = u a ⊗ a • v b`. -/
def cupPairing (B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)) (φ : π →* G)
    (c : π × π →₀ ℤ) (u v : π → GroupLieAlgebra I G) : 𝕜 :=
  c.sum fun ab n => n • B (u ab.1) (LieGroup.adRepresentation I G (φ ab.1) (v ab.2))

/-- The loop at `x` that runs along the chosen path `q` to the first vertex of a singular
1-simplex, along the simplex, and back along the chosen path of its second vertex, as an element
of the fundamental group with the product that runs through the first factor first. -/
def edgeLoop {S : Type*} [TopologicalSpace S] {x : S} (q : ∀ y, Path x y)
    (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌) : (FundamentalGroup S x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((q _).trans ((Hurewicz.simplexPath e).trans (q _).symm))))

/-- The 2-chain `c` of the bar complex of the fundamental group `π₁(S, x)` represents the
fundamental class of the oriented manifold `S`: for some singular fundamental cycle `z` and some
paths `q` from the base point to all points, it differs by a boundary from the chain that puts
the pair (loop of the edge `01`, loop of the edge `12`) in the place of each singular simplex
of `z`.

See more: goldman-symplectic-nature p.9
Convention: the product of the fundamental group runs through the first loop first (the opposite of Mathlib's); the pair `(g, h)` stands for the triangle with edges `g`, `h` and `g h`, whose boundary is `h - g h + g`, and the fundamental class is `Manifold.IsFundamentalCycle`. -/
def IsFundamentalGroupCycle {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {S : Type} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J 1 S]
    (o : Manifold.Orientation J S) (x : S)
    (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) : Prop :=
  ∃ (z : singularChain S 2) (q : ∀ y, Path x y),
    Manifold.IsFundamentalCycle o z ∧
      c - Finsupp.mapDomain (fun τ => (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ),
          edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ))) z ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ)

end Goldman
