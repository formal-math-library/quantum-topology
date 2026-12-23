/-
The Chern–Simons cochain with values in the circle group on the base of a universal connection.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The Chern–Simons cochain of a universal connection

Let `G` be a compact Lie group and let a level in `H⁴(BG; ℤ)` be given.  The universal data of the
level (`ChernSimons.UniversalData`) consist of a universal bundle with a connection `A_u` over a
manifold model `B` of `BG`, an integral four-cocycle `c` of the level on `B`, and a real
three-cochain `β` with `δβ = Ω(F_u) - c`, where `Ω(F_u)` is the Chern–Weil four-form of the
connection, read as a cochain by integration over simplices.  The reduction of `β` modulo the
integers is a three-cochain `α` with values in `ℝ/ℤ`.

## Main definitions

* `SmoothChain.IntegralLift.chernSimonsCochain`: the cochain `α`.
* `SmoothChain.IntegralLift.chernSimonsCocycle`: its pull-back `α_A` along a classifying map of a
  connection `A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace SmoothChain.IntegralLift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

/-- The cochain `α ∈ C³(BG; ℝ/ℤ)` of a compact Lie group `G`, a universal connection `A_u` and a
class in `H⁴(BG; ℤ)`: the image under `ℝ → ℝ/ℤ` of a real three-cochain `β` whose coboundary is
the Chern–Weil four-form of `A_u`, integrated over simplices, less the integral four-cocycle of
the class.  Any such `β` may be used, for example the cochain recorded in the universal data; `α`
depends on it, and it need not be closed: on the boundary of a four-chain it is the integral of
the four-form modulo the integers.

See more: standard textbooks
Convention: `BG` with its universal connection is represented by the base `D.B` of universal data, a manifold, maybe infinite-dimensional, from which every connection over a manifold of dimension at most four is pulled back, and cochains are smooth singular cochains on it. -/
def chernSimonsCochain [CompactSpace G] (D : ChernSimons.UniversalData I G ξ lam)
    (β : (Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ ℝ)
    (_hβ : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ, β (Manifold.chainBoundary 3 C) =
      Manifold.chainIntegral D.IB D.chernWeilForm C - (D.cocycle.1 C : ℝ)) :
    (Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp β

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]

/-- The cocycle `α_A = γ^*α` of a connection `A` on a smooth bundle over a three-manifold `M` and
a classifying map `γ` with `A = γ^*A_u`: a three-chain `C` of `M` goes to `α(γ_* C)`. Its value on
a cycle does not depend on `γ`, and on a fundamental cycle it is the topological action.

See more: standard textbooks
Convention: `γ` is the map of bases of a bundle map pulling `A_u` back to `A`; the cochain depends on `γ` and on `β`; `M` may have boundary and need be neither compact, oriented nor Hausdorff, though the source's is closed and oriented; cochains are smooth singular cochains. -/
def chernSimonsCocycle [CompactSpace G] (D : ChernSimons.UniversalData I G ξ lam)
    (β : (Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ ℝ)
    (hβ : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ, β (Manifold.chainBoundary 3 C) =
      Manifold.chainIntegral D.IB D.chernWeilForm C - (D.cocycle.1 C : ℝ))
    (_hdim : Module.finrank ℝ EM = 3) (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)
    {hP : P.IsSmooth IM I IP} (_hA : P.IsConnection I IP hP A) {γ : M → D.B}
    (hγ : ContMDiff IM D.IB ∞ γ)
    (_hγA : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ (P.proj p) = D.bundle.proj (F p)) :
    (Manifold.SmoothSimplex IM M 3 →₀ ℤ) →+ AddCircle (1 : ℝ) :=
  (chernSimonsCochain D β hβ).comp (Manifold.pushChain hγ 3).toAddMonoidHom

end SmoothChain.IntegralLift

end
