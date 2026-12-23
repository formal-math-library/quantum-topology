/-
The exponentiated Chern–Simons action of a connection on a three-manifold with boundary.
-/
import Canon.ChernSimons.Classical.Line
import Canon.Manifold.OrientedBoundary

/-!
# The exponentiated Chern–Simons action

A classifying map `F` of a connection `A` on a bundle over an oriented three-manifold `X` and a
relative fundamental chain `x` give the number `exp (2πi h(F̄_* x))`. These numbers are the
values of an element of the line of the restriction of `A` to the boundary.

## Main definition

* `ChernSimons.UniversalData.IsExponentiatedAction`: an element of the boundary line is
  `e^{2πi CS(A)}`.
* `ChernSimons.UniversalData.IsClosedActionValue`: an element of `ℝ/ℤ` is `CS(A)` for a manifold
  without boundary.
-/

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y] {oY : Manifold.Orientation IY Y}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]

/-- The element `s` of the line of `A'` is the exponentiated action `e^{2πi CS(A)}` of the
connection `A` on a bundle `P` over a compact oriented three-manifold `X`.  The oriented surface
`Y` is the boundary of `X` by `j`, with the induced orientation, and the bundle map `ψ` over `j`
restricts `A` to the connection `A'` on the bundle over `Y`, so for a classifying map `F` of `A`
the map `F ∘ ψ` is its restriction `∂F`.  The condition: whenever `x` is a relative fundamental
chain of `X` with `∂x = j_* y`, the entry of `s` at `(∂F, y)` is `exp (2πi h(F̄_* x))`.  Only a
three-dimensional `X` has such chains: in other dimensions, outside the domain of the action, the
condition holds of every element.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-quinn-finite-gauge-group p.7
See more: freed-classical-chern-simons p.17
Convention: for compact Lie groups classifying maps pull the universal connection back, `α̂` is `h` mod ℤ; discrete: connection, Chern–Weil form vanish: all equivariant maps, `α̂` an ℝ/ℤ cocycle. `∂X`, `∂P`: abstract, with `j`, `ψ`. Given by entries; existence, uniqueness: the theorem. Vacuous unless dim X = 3. -/
def IsExponentiatedAction [CompactSpace X] (o : Manifold.Orientation IX X) {j : Y → X}
    (hj : ContMDiff IY IX ∞ j) (ψ : Q.E → P.E)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    (_hbd : oY.IsBoundary j o) (_hψ : ψ ∈ PrincipalBundle.connectionMaps A A')
    (_hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)) (s : D.line oY A') : Prop :=
  ∀ (F : PrincipalBundle.connectionMaps D.connection A)
    (F' : PrincipalBundle.connectionMaps D.connection A')
    (x : Manifold.SmoothFundamentalCycle o 3) (y : Manifold.SmoothFundamentalCycle oY 2)
    (f : X → D.B) (hf : ContMDiff IX D.IB ∞ f),
    F'.1 = F.1 ∘ ψ → Manifold.chainBoundary 2 x.chain = Manifold.pushChain hj 2 y.chain →
    (∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) →
      s.1 F' y = D.cochainPhase (Manifold.pushChain hf 3 x.chain)

/-- The element `CS` of `ℝ/ℤ` is the Chern–Simons invariant `CS(A)` of the connection `A` on a
manifold `X` without boundary: some classifying map and fundamental cycle of `X` exist, and for
every classifying map `F` and every fundamental cycle `x` the residue of `h(F̄_* x)` modulo the
integers is `CS`.

See more: freed-quinn-finite-gauge-group p.6
See more: freed-quinn-finite-gauge-group p.7
See more: standard textbooks
Convention: classifying maps and `α̂` are as in `IsExponentiatedAction`; as the value is in `ℝ/ℤ`, it is the page's `S_X(P, F)` for an empty boundary, and the existence of a finite fundamental cycle makes `X` compact. -/
def IsClosedActionValue (o : Manifold.Orientation IX X)
    (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G) (CS : AddCircle (1 : ℝ)) :
    Prop :=
  IX.boundary X = ∅ ∧
    (∃ (F : PrincipalBundle.connectionMaps D.connection A)
      (_ : Manifold.SmoothFundamentalCycle o 3) (f : X → D.B),
      ContMDiff IX D.IB ∞ f ∧ ∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) ∧
    ∀ (F : PrincipalBundle.connectionMaps D.connection A)
      (x : Manifold.SmoothFundamentalCycle o 3) (f : X → D.B) (hf : ContMDiff IX D.IB ∞ f),
      (∀ p, f (P.proj p) = D.bundle.proj (F.1 p)) →
        (D.cochain (Manifold.pushChain hf 3 x.chain) : AddCircle (1 : ℝ)) = CS

end ChernSimons.UniversalData
