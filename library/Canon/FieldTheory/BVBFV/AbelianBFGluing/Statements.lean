import Canon.FieldTheory.BVBFV.AbelianBFState
import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.FieldTheory.BVBFV.GluedState
import Canon.FieldTheory.BVBFV.ReducedFields

/-!
# Gluing of the states of abelian BF theory

Cattaneo, Mnev and Reshetikhin: the states of two polarised manifolds paired along a common
boundary component give, after a fibre BV integral over redundant residual fields, the state of
the glued manifold up to equivalence.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BVBFV

/-- **Gluing of perturbative states of abelian BF theory.**  Let `P` be glued from `P₁` and `P₂`
along `Σ ⊂ ∂₂M₁`, `Σ̄ ⊂ ∂₁M₂`.

* The boundary operator of `M` squares to zero.
* The BV pairings of the residual fields are uniquely defined and odd symplectic, gauge fixings
  exist and each has exactly one perturbative state; for all of them the state of `M` is a state
  solving the modified quantum master equation.
* The glued state exists, is unique, is a state and solves the equation for `M`.
* Its quadratic part `σ ∫_Σ b₂ a₁` defines a differential of square zero; embeddings of `V_M` as a
  reduced space exist, and each carries the form of `V_M` to that of the pieces; its image is the
  cohomology, with symplectic complement `V''` acyclic.
* Lagrangians of `V''` with nondegenerate form exist, and for each the fibre BV integral is defined
  uniquely and is equivalent to the state of `M`.

Catalogue: qt-thm-w-gluing-of-perturbative-bv-bfv-states-abelian-bf
First proved or stated (we believe): Cattaneo, Mnev, Reshetikhin (2015), Perturbative quantum gauge theories on manifolds with boundary.
See more: cmr-perturbative-quantum-gauge p.42
See more: cmr-perturbative-quantum-gauge p.9
Convention: dimension `d = n + 1` and `k = 1`; torsion is the Reidemeister torsion that the source's formula uses, the analytic one not being compatible with gluing; existence of the data is asserted rather than assumed; equivalence is proved in the finer sense of exactness up to sign. -/
theorem abelianBF_gluing {n : ℕ} {ħ : ℝ} (hħ : 0 < ħ) {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) :
    (∃! b₁, IsResidualPairing P₁ b₁) ∧ (∃! b₂, IsResidualPairing P₂ b₂) ∧
    (∃! b, IsResidualPairing P b) ∧
    (∀ f ∈ formalFunctions (stateFields P) ℂ,
      abelianBoundaryOperator P ħ (abelianBoundaryOperator P ħ f) = 0) ∧
    ∀ b₁ b₂ b, IsResidualPairing P₁ b₁ → IsResidualPairing P₂ b₂ → IsResidualPairing P b →
      IsOddSymplectic b₁ ∧ IsOddSymplectic b₂ ∧ IsOddSymplectic b ∧
      Nonempty (GaugeFixing P₁) ∧ Nonempty (GaugeFixing P₂) ∧ Nonempty (GaugeFixing P) ∧
      (∀ G₁ : GaugeFixing P₁, ∃! ψ₁, IsAbelianState G₁ ħ ψ₁) ∧
      (∀ G₂ : GaugeFixing P₂, ∃! ψ₂, IsAbelianState G₂ ħ ψ₂) ∧
      (∀ G₀ : GaugeFixing P, ∃! ψ, IsAbelianState G₀ ħ ψ) ∧
      ∀ (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (G₀ : GaugeFixing P) ψ₁ ψ₂ ψ,
        IsAbelianState G₁ ħ ψ₁ → IsAbelianState G₂ ħ ψ₂ → IsAbelianState G₀ ħ ψ →
        IsState ψ ∧ SolvesMasterEquation b ħ ψ ∧
        (∃! Ψ, IsGluedState G ħ ψ₁ ψ₂ Ψ) ∧
        ∀ Ψ, IsGluedState G ħ ψ₁ ψ₂ Ψ →
          IsState Ψ ∧ SolvesMasterEquation (pairForm b₁ b₂) ħ Ψ ∧
          (∃! D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) ∧
          (∃ Φ, IsReducedEmbedding G Φ) ∧
          ∀ D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D →
            (∀ g k l, (D k l).comp (D g k) = 0) ∧
            ∀ Φ, IsReducedEmbedding G Φ →
              (∀ g h v w, pairForm b₁ b₂ g h (Φ g v) (Φ h w) = b g h v w) ∧
              let V'' := orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)
              (∀ g, Function.Injective (Φ g) ∧
                LinearMap.ker (D g (g - 1)) =
                  LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g) ∧
                Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)) ∧
                IsCompl (LinearMap.range (Φ g)) (V'' g) ∧
                V'' g ⊓ LinearMap.ker (D g (g - 1)) = (V'' (g + 1)).map (D (g + 1) g)) ∧
              (∃ L, IsLagrangianIn (pairForm b₁ b₂) L V'' ∧
                ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0) ∧
              ∀ L, IsLagrangianIn (pairForm b₁ b₂) L V'' →
                (∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0) →
                (∃! Ψ₀, IsBVPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) (√ħ : ℂ) Ψ Ψ₀) ∧
                ∀ Ψ₀, IsBVPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) (√ħ : ℂ) Ψ Ψ₀ →
                  AreEquivalent b ħ ψ Ψ₀ := sorry

end BVBFV
