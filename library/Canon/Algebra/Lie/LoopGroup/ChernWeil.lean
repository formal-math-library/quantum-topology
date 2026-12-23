import Canon.ChernSimons.Classical.UniversalData
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere

/-!
# Characteristic classes on the group of based loops

An invariant polynomial on the Lie algebra of a compact Lie group `K` gives a characteristic class
of the `K`-bundle on `S² × Ω` that is glued along the evaluation of the based loops, and so, by
integration along the sphere, a primitive class on the group `Ω` of based loops.

## Main definitions

* `ComplementaryLemmas.basedLoops`: the based loops in a topological group.
* `ComplementaryLemmas.IsGluedAlong`: a bundle on `S² × M` glued along a family of based loops.
* `Representation.LoopGroupChernWeil`: the map from invariant polynomials to classes on `Ω`.
-/

noncomputable section

open AlgebraicTopology MulOpposite
open scoped ContDiff Manifold

namespace ComplementaryLemmas

/-- The group `Ω` of based loops in a topological group `K`: the continuous maps from the circle to
`K` that take `1` to `1`, multiplied pointwise. -/
def basedLoops (K : Type*) [TopologicalSpace K] [Group K] [IsTopologicalGroup K] :
    Subgroup C(Circle, K) where
  carrier := {γ | γ 1 = 1}
  one_mem' := rfl
  mul_mem' {γ δ} hγ hδ := by
    show γ 1 * δ 1 = 1
    rw [hγ, hδ, mul_one]
  inv_mem' {γ} hγ := by
    show (γ 1)⁻¹ = 1
    rw [hγ, inv_one]

/-- The multiplication `Ω × Ω → Ω` of based loops. -/
def basedLoops.mulMap (K : Type*) [TopologicalSpace K] [Group K] [IsTopologicalGroup K] :
    C(basedLoops K × basedLoops K, basedLoops K) where
  toFun p := p.1 * p.2
  continuous_toFun := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- The `K`-bundle `Q` on `S² × M` is glued along the family of loops `f : M → Ω`: it has continuous
sections `s` over the product of `M` with the upper half of the sphere and `t` over the product with
the lower half, and `t = s · f(m)(u)` over the point `u` of the equator and the point `m` of `M`. -/
def IsGluedAlong {K M : Type*} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]
    [TopologicalSpace M] (f : C(M, basedLoops K))
    (Q : PrincipalBundle K (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M)) : Prop :=
  ∃ s t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M → Q.E,
    ContinuousOn s {p | 0 ≤ p.1.1 2} ∧ (∀ p, 0 ≤ p.1.1 2 → Q.proj (s p) = p) ∧
    ContinuousOn t {p | p.1.1 2 ≤ 0} ∧ (∀ p, p.1.1 2 ≤ 0 → Q.proj (t p) = p) ∧
    ∀ p (u : Circle), (u : ℂ) = p.1.1 0 + p.1.1 1 * Complex.I → t p = op ((f p.2).1 u) • s p

end ComplementaryLemmas

/-- Ginzburg's map `c : P ↦ c(P)` from the invariant polynomials on the Lie algebra of the compact
Lie group `K` to the cohomology of its group `Ω` of based loops. The evaluation `S¹ × Ω → K` glues
a `K`-bundle on `S² × Ω`, and `c(P)` is the integral along `S²` of its characteristic class of `P`.
This is said by periods: for a family of loops `f : M → Ω` over a closed oriented manifold, a smooth
bundle on `S² × M` glued along `f` and a connection on it with curvature `F`, the integral of the
form `P(F)` over `S² × M` is the value of `f^* c(P)` on the fundamental class of `M`. The source has
polynomial loops, which are homotopy equivalent to the continuous loops for semisimple `K`, and
complex coefficients; here the polynomials and the classes are the real ones.
See more: ginzburg-perverse-loop-group, diagram (1.7.4), §1.7.
Catalogue: rt-con-maps-c-c-g-g-prim-d-c-g. -/
structure Representation.LoopGroupChernWeil {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (K : Type)
    [TopologicalSpace K] [ChartedSpace H K] [Group K] [LieGroup I ∞ K] [IsTopologicalGroup K]
    [CompactSpace K] where
  /-- The map `P ↦ c(P)`, for `P` of degree `d + 1`; then `c(P)` has degree `2 deg P - 2 = 2d`. -/
  transgression (d : ℕ) : LieGroup.invariantForms I K (d + 1) →ₗ[ℝ]
    singularCohomologyB ℝ (ComplementaryLemmas.basedLoops K) ℝ (2 * d)
  /-- The class `c(P)` is primitive: under the multiplication `Ω × Ω → Ω` it pulls back to the sum
  of its pull-backs under the two projections. -/
  transgression_mul (d : ℕ) (P : LieGroup.invariantForms I K (d + 1)) :
    singularCohomologyB.map ℝ ℝ (2 * d) (ComplementaryLemmas.basedLoops.mulMap K) (transgression d P) =
      singularCohomologyB.map ℝ ℝ (2 * d) .fst (transgression d P) +
        singularCohomologyB.map ℝ ℝ (2 * d) .snd (transgression d P)
  /-- The integral over `S² × M` of the form `P(F)` is the value of `f^* c(P)` on the class of
  `M`. -/
  chainIntegral_eq (d : ℕ) (P : LieGroup.invariantForms I K (d + 1))
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]
    [IsManifold (𝓡 (2 * d)) ∞ M] [CompactSpace M] [T2Space M]
    (o : Manifold.Orientation (𝓡 (2 * d)) M) (f : C(M, ComplementaryLemmas.basedLoops K))
    {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    (IQ : ModelWithCorners ℝ EQ HQ)
    (Q : PrincipalBundle.{0} K (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M))
    [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
    (hQ : Q.IsSmooth ((𝓡 2).prod (𝓡 (2 * d))) I IQ)
    (Θ : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I K)
    (χ : (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) →
      TangentSpace ((𝓡 2).prod (𝓡 (2 * d))) x [⋀^Fin (2 * (d + 1))]→L[ℝ] ℝ)
    (z : Manifold.SmoothSimplex ((𝓡 2).prod (𝓡 (2 * d)))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × M) (2 * (d + 1)) →₀ ℤ)
    (y : singularChain M (2 * d)) (α : singularCocyclesB ℝ M ℝ (2 * d)) :
    ComplementaryLemmas.IsGluedAlong f Q → Q.IsConnection I IQ hQ Θ →
      Manifold.pullback IQ ((𝓡 2).prod (𝓡 (2 * d))) Q.proj χ =
        LieGroup.invariantForms.chernWeilForm I IQ P Θ →
      Manifold.IsFundamentalCycle ((Manifold.sphereOrientation 2).prod o)
        (Manifold.toSingularChain (2 * (d + 1)) z) →
      Manifold.IsFundamentalCycle o y →
      (Submodule.Quotient.mk α : singularCohomologyB ℝ M ℝ (2 * d)) =
        singularCohomologyB.map ℝ ℝ (2 * d) f (transgression d P) →
      Manifold.chainIntegral ((𝓡 2).prod (𝓡 (2 * d))) χ z = y.sum fun σ m => m * α.1 σ
