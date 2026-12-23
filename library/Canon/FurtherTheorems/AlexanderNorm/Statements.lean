/-
The Alexander norm of a fibred class of a 3-manifold with first Betti number one.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.Orientation
import Canon.Manifold3.AlexanderNorm
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.ThurstonNormOfHom
import Canon.Topology.FiberBundle.Classical

/-!
# The Alexander norm of a fibred generator: statement

`M` is a compact, connected, oriented 3-manifold whose boundary is the union of `k` tori, empty
when `k = 0`, with first Betti number one.  McMullen's bound for a generator `φ` of `H¹(M; ℤ)` is
`‖φ‖_A ≤ ‖φ‖_T + 1 + b₃(M)`.

* `FurtherTheorems.AlexanderNorm.alexanderNorm_eq_thurstonNormOfHom_add`: the bound is an equality
  when `φ` is represented by a fibration over the circle whose fibres have non-positive Euler
  characteristic.
-/

open scoped Manifold ContDiff
open Manifold3

namespace FurtherTheorems.AlexanderNorm

/-- **McMullen's bound for first Betti number one is an equality on fibred classes.**  Let a
locally trivial bundle `f : M → S¹` with a compact surface `F` as fibre represent a generator `φ`
of `H¹(M; ℤ)`.  Then `F` has non-positive Euler characteristic exactly when `M` is homeomorphic
neither to `S¹ × S²` nor to `S¹ × D²`.  If it has, an Alexander polynomial of `M` exists, and the
Alexander norm, read from any of them, satisfies `‖φ‖_A = ‖φ‖_T + 1 + b₃(M)`.

Catalogue: qt-thm-w-part-mcmullen-alexander-norm-1
Convention: orientable is rendered by a given orientation; a generator of `H¹(M; ℤ)` is a homomorphism `π₁(M) → ℤ` whose powers give all of them; a fibration is a locally trivial bundle, smooth or not, which represents the class that it induces on fundamental groups, `π₁(S¹)` being identified with `ℤ` by the winding number. -/
theorem alexanderNorm_eq_thurstonNormOfHom_add
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ} (hbd : Nonempty (BoundaryTori M k)) (x₀ : M)
    (hb : AlgebraicTopology.bettiNumber 1 M = 1)
    (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (hφ : Subgroup.zpowers φ = ⊤)
    {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] (f : C(M, Circle)) (hf : Bundle.IsFiberBundle F f)
    (hfφ : ∀ γ : FundamentalGroup M x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    (AlgebraicTopology.eulerCharacteristic F ≤ 0 ↔
      ¬ Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
        ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1)) ∧
    (AlgebraicTopology.eulerCharacteristic F ≤ 0 →
      (∃ Δ, IsAlexanderPolynomial x₀ Δ) ∧
      ∀ Δ, ∀ hΔ : IsAlexanderPolynomial x₀ Δ,
        ∃ m b : ℕ, thurstonNormOfHom φ = m ∧ AlgebraicTopology.bettiNumber 3 M = b ∧
          alexanderNorm hΔ (realClass φ) = m + 1 + b) := sorry

end FurtherTheorems.AlexanderNorm
