/-
The Wess–Zumino three-form of a Lie group and the Wess–Zumino terms of maps from closed surfaces.
-/
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Geometry.Manifold.SmoothSingularChains.IntegralCohomology
import Canon.Lemmas.FurtherTheory.ChernSimons.SecondHomology
import Canon.Manifold.FundamentalCycle
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Wess–Zumino terms

Let `G` be a Lie group with Maurer–Cartan form `θ = g⁻¹ dg` and an invariant symmetric bilinear
form `Tr` on its Lie algebra. The Wess–Zumino three-form is `Φ = (1/48π²) Tr(θ ∧ [θ ∧ θ])`, which
is `(1/24π²) Tr(g⁻¹dg)³` when `Tr` is the trace in a representation. For a smooth map `g` from a
closed oriented surface `Σ` to `G` a Wess–Zumino term is an element of `ℝ/ℤ` obtained from the
integral of `Φ` over a chain bounded by the image of `Σ`, or from a differential character with
curvature `Φ`.

A three-manifold with boundary `Σ` and a map of it to `G` enter through the image of a smooth
singular chain: a `LieGroup.WessZuminoFilling` is a smooth fundamental cycle `σ` of `Σ` with a
smooth chain `W` in `G` such that `∂W = n • g_* σ` for the order `n` of the class of `g_* σ`.

## Main definitions

* `LieGroup.WessZuminoFilling`: the fillings of a map.
* `LieGroup.differentialCharacterWessZuminoTerm`: the term `⟨g^*α, [Σ]⟩` of a differential
  character `α`.
* `LieGroup.semisimpleWessZuminoTerm`: the term `(1/n) (∫_W Φ - ⟨φ, W⟩) mod 1` of a semisimple
  group.
* `LieGroup.simplyConnectedWessZuminoTerm`: the term `k ∫_W ĝ^*Φ mod 1` of a simply connected
  group.
-/

open CategoryTheory
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator

universe u v

noncomputable section

namespace LieGroup

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type u} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable {S : Type v} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A filling of a smooth map `g : Σ → G` of an oriented surface for which the class `g_* [Σ]` in
`H₂(G; ℤ)` has order `n`: a smooth singular chain `σ` of `Σ` that is a fundamental cycle and a
smooth singular chain `W` of `G` with `∂W = n • g_* σ`, such as the image of a three-manifold
bounded by `n` copies of `Σ`.

See more: standard textbooks
Convention: the order of the class is the least positive `m` such that `m • g_* σ` is the boundary of a smooth singular chain of `G`. -/
structure WessZuminoFilling (o : Manifold.Orientation (𝓡 2) S) {g : S → G}
    (hg : ContMDiff (𝓡 2) I ∞ g) (n : ℕ) where
  /-- The smooth fundamental cycle `σ` of the surface. -/
  cycle : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ
  /-- The chain `σ` represents the fundamental class. -/
  isFundamentalCycle : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 cycle)
  /-- The chain `W` in the group. -/
  chain : Manifold.SmoothSimplex I G 3 →₀ ℤ
  /-- The boundary of `W` is `n • g_* σ`. -/
  boundary_chain : Manifold.chainBoundary 2 chain = n • Manifold.pushChain hg 2 cycle
  /-- The number `n` is the order of the class of `g_* σ`. -/
  isLeast_order : IsLeast {m : ℕ | 0 < m ∧ ∃ B : Manifold.SmoothSimplex I G 3 →₀ ℤ,
    Manifold.chainBoundary 2 B = m • Manifold.pushChain hg 2 cycle} n

/-- A smooth singular chain of a surface that is a fundamental cycle has boundary zero. -/
theorem chainBoundary_eq_zero_of_isFundamentalCycle {o : Manifold.Orientation (𝓡 2) S}
    {σ : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ}
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ)) :
    Manifold.chainBoundary 1 σ = 0 := by
  have h : AlgebraicTopology.singularChainBoundary S (1 + 1)
      (Manifold.toSingularChain (1 + 1) σ) ∈
      AlgebraicTopology.singularChainsIn S ((𝓡 2).boundary S) 1 := hσ.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty,
    Manifold.singularChainBoundary_toSingularChain] at h
  obtain ⟨c, hc⟩ := h
  have hinj : Function.Injective
      (Manifold.SmoothSimplex.toSingular (I := 𝓡 2) (M := S) (k := 1)) := fun a b hab =>
    Subtype.ext (funext fun x => by
      rw [← Manifold.SmoothSimplex.toSingular_apply, hab, Manifold.SmoothSimplex.toSingular_apply])
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of (∅ : Set S))).obj
      (Opposite.op (SimplexCategory.mk 1))) :=
    ⟨fun s => ((TopCat.of (∅ : Set S)).toSSetObjEquiv _ s (stdSimplex.vertex 0)).2⟩
  refine Finsupp.mapDomain_injective hinj ?_
  rw [Finsupp.mapDomain_zero]
  refine hc.symm.trans ?_
  rw [Subsingleton.elim c 0, map_zero]

/-- The image `g_* σ` of a smooth fundamental cycle of a surface, as a cycle of `G`. -/
def pushFundamentalCycle {o : Manifold.Orientation (𝓡 2) S} {g : S → G}
    (hg : ContMDiff (𝓡 2) I ∞ g) (σ : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ)) :
    ((Manifold.smoothSingularChainComplex I G).cycles 2 : ModuleCat.{u} ℤ) :=
  Manifold.cycleOfChain (Manifold.pushChain hg 2 σ) (by
    rw [Manifold.chainBoundary_pushChain, chainBoundary_eq_zero_of_isFundamentalCycle hσ,
      map_zero])

/-- The Wess–Zumino term `S(g) = ⟨g^*α, [Σ]⟩ ∈ ℝ/ℤ` of a smooth map `g` of a closed oriented
surface `Σ` to a compact Lie group `G`. The data are an integer level `k`, a unitary
representation `ρ` of `G` with its trace, which give the closed three-form
`Φ = (k/24π²) Tr((g⁻¹dg)³)`, an integral class `φ ∈ H³(G; ℤ)` whose real image is the class of
`Φ`, and a differential character `α` of degree two whose associated pair is `(Φ, φ)`; `S(g)` is
the value of `α` on the image `g_*σ` of a smooth fundamental cycle `σ` of `Σ`.

See more: standard textbooks
Convention: the integral class is one of smooth singular cochains; the pair of a differential character is that of a real cochain `T` lifting it, with `δT = Φ - c` for a cocycle `c` of the class; this form of the term is that for every compact group and agrees with the integral over a filling where one exists. -/
def differentialCharacterWessZuminoTerm [FiniteDimensional ℝ E] [CompactSpace G] [CompactSpace S]
    [T2Space S] {N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
    (k : ℤ) (φ : Manifold.smoothCohomology I G 2) (α : Manifold.differentialCharacters I G 2)
    (_hα : Manifold.HasCharacteristicPair α
      ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm φ)
    (o : Manifold.Orientation (𝓡 2) S) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g)
    (σ : Manifold.SmoothSimplex (𝓡 2) S 2 →₀ ℤ)
    (hσ : Manifold.IsFundamentalCycle o (Manifold.toSingularChain 2 σ)) : AddCircle (1 : ℝ) :=
  α.1 (pushFundamentalCycle hg σ hσ)

/-- The Wess–Zumino term `S(g) = (1/n) (∫_W Φ - ⟨φ, W⟩) mod ℤ` of a smooth map `g` of a closed
oriented surface `Σ` to a compact semisimple Lie group `G`. As for
`differentialCharacterWessZuminoTerm`, the three-form is `Φ = (k/24π²) Tr((g⁻¹dg)³)` for an
integer level `k` and the trace in a unitary representation `ρ`. The class `φ ∈ H³(G; ℤ)` has the
class of `Φ` as real image and is represented by the cocycle `c`, the number `n` is the order of
the class of `g_*σ` for a fundamental cycle `σ` of `Σ`, and `W` is a smooth chain with
`∂W = n • g_*σ`.

See more: standard textbooks
Convention: chains, cycles and cochains are smooth singular ones; the order of the class of `g_*σ` is the least positive `n` such that `n • g_*σ` is the boundary of a smooth chain. -/
def semisimpleWessZuminoTerm [FiniteDimensional ℝ E] [LieGroup I (minSmoothness ℝ 3) G]
    [CompactSpace G] [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra I G)] [CompactSpace S]
    [T2Space S] {N : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (hρ : ContMDiff I 𝓘(ℝ, Matrix (Fin N) (Fin N) ℂ) ∞
      fun g => (ρ g : Matrix (Fin N) (Fin N) ℂ))
    (k : ℤ) (φ : Manifold.smoothCohomology I G 2)
    (_hφ : Manifold.HasRealImage φ ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm)
    (c : Manifold.smoothCocycles I G 2) (_hc : Manifold.smoothCohomology.mk c = φ)
    (o : Manifold.Orientation (𝓡 2) S) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g)
    {n : ℕ} (W : WessZuminoFilling o hg n) : AddCircle (1 : ℝ) :=
  (((Manifold.chainIntegral I ((k : ℝ) • unitaryTraceForm I ρ hρ).wessZuminoThreeForm W.chain -
    (c.1 W.chain : ℝ)) / n : ℝ) : AddCircle (1 : ℝ))

end General

section SimplyConnected

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [SimplyConnectedSpace G]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A smooth map `g` of a closed oriented surface to a compact simply connected Lie group has a
filling, and the order of `g_* [Σ]` is one: every smooth two-cycle of the group bounds. -/
theorem WessZuminoFilling.nonempty_of_simplyConnected (o : Manifold.Orientation (𝓡 2) S)
    {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g) : Nonempty (WessZuminoFilling o hg 1) := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface o
  obtain ⟨W, hW⟩ := FurtherTheory.SecondHomology.exists_chainBoundary_eq_of_simplyConnected
    (Manifold.pushChain hg 2 y.chain) (by
      rw [Manifold.chainBoundary_pushChain,
        chainBoundary_eq_zero_of_isFundamentalCycle y.isFundamentalCycle, map_zero])
  have h := hW.trans (one_nsmul _).symm
  exact ⟨⟨y.chain, y.isFundamentalCycle, W, h, ⟨one_pos, W, h⟩, fun _ hm => hm.1⟩⟩

/-- The Wess–Zumino term `S(g) = k ∫_W ĝ^*Φ mod ℤ` of a smooth map `g` of a closed oriented
surface `Σ` to a compact simply connected Lie group `G`, at the integer level `k`. `Φ` is the
three-form of an invariant trace form normalised so that `Φ` has integral periods, and `W` is a
filling of `g`, the image in `G` of a three-manifold with boundary `Σ`. There is a filling by
`WessZuminoFilling.nonempty_of_simplyConnected`, and all of them give the same term.

See more: standard textbooks
Convention: the invariant trace form is an invariant symmetric bilinear form on the Lie algebra; the integral over `W` of the pull-back by `ĝ` is that over the smooth singular chain `ĝ_*W` of `G`, any smooth chain with boundary `g_*Σ` being allowed; integral periods are those on smooth singular cycles. -/
def simplyConnectedWessZuminoTerm (P : InvariantQuadraticForm I G)
    (_hP : Manifold.HasIntegralPeriods I P.wessZuminoThreeForm) (k : ℤ)
    (o : Manifold.Orientation (𝓡 2) S) {g : S → G} (hg : ContMDiff (𝓡 2) I ∞ g) :
    AddCircle (1 : ℝ) :=
  let W := (WessZuminoFilling.nonempty_of_simplyConnected o hg).some
  ((k * Manifold.chainIntegral I P.wessZuminoThreeForm W.chain : ℝ) : AddCircle (1 : ℝ))

end SimplyConnected

end LieGroup
