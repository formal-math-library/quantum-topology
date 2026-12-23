/-
Universal data on the frames of `ℓ²`, from their homotopies and periods.
-/
import Canon.Lemmas.ChernSimons.Universal.Assembly
import Canon.Lemmas.ChernSimons.Universal.BundleMap
import Canon.Lemmas.ChernSimons.Universal.Maps
import Canon.Lemmas.VonNeumann.Separability
import Mathlib.Topology.Metrizable.Basic

/-!
# Universal data on the frames of `ℓ²`

The frames of `ℓ²` form a regular second countable space, and their connection pulls back every
connection, so the frame bundle gives universal data once its homotopies and periods are known.

## Main results

* `ChernSimons.Universal.nonempty_universalData_frameBundle`: the universal data.
-/

open Bundle MulOpposite AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

/-- `ℓ²` is second countable. -/
theorem secondCountableTopology_ellTwo : SecondCountableTopology EllTwo :=
  UniformSpace.secondCountable_of_separable EllTwo

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **Universal data on the frames of `ℓ²`.** The frame bundle with its connection gives universal
data at a level when two connection maps in dimension at most three are joined by a family and the
periods of one of its Chern–Weil forms are the values of the level. -/
theorem nonempty_universalData_frameBundle (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : singularCohomologyB ℤ BG ℤ 4) (R : FrameRep I G)
    (hhom : ∀ {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
      [FiniteDimensional ℝ EX] [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type}
      [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
      [IsManifold IX ∞ X],
      HasDimensionAtMost EX 3 → ∀ {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
      [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ) (Q : PrincipalBundle.{0} G X)
      [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E] (hQ : Q.IsSmooth IX I IQ)
      (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G),
        Q.IsConnection I IQ hQ A →
        ∀ F₀ ∈ PrincipalBundle.connectionMaps (P := frameBundle R EllTwo)
          (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) (frameConnection R EllTwo) A,
        ∀ F₁ ∈ PrincipalBundle.connectionMaps (P := frameBundle R EllTwo)
          (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) (frameConnection R EllTwo) A,
          ∃ K : ℝ × Q.E → (frameBundle R EllTwo).E,
            PrincipalBundle.IsConnectionFamily (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
              𝓘(ℝ, ℝ) (frameConnection R EllTwo) A K ∧
            (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q)
    (pol : LieGroup.InvariantQuadraticForm I G)
    (hper : ∀ (Ω : (b : frameBase R EllTwo) →
        TangentSpace 𝓘(ℝ, frameModel R EllTwo) b [⋀^Fin 4]→L[ℝ] ℝ),
      Manifold.IsSmoothForm 𝓘(ℝ, frameModel R EllTwo) Ω →
      Manifold.pullback 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)
          𝓘(ℝ, frameModel R EllTwo) (frameBundle R EllTwo).proj Ω =
        LieGroup.invariantForms.chernWeilForm I
          𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) pol (frameConnection R EllTwo) →
      ∀ γ : C(frameBase R EllTwo, BG),
        (letI : MulAction G (frameBundle R EllTwo).E :=
          MulAction.compHom (frameBundle R EllTwo).E (MulEquiv.inv' G).toMonoidHom
         IsPrincipalBundle.IsClassifyingMap G ξ (frameBundle R EllTwo).proj γ) →
        ∀ α : singularCocyclesB ℤ BG ℤ 4,
          (Submodule.Quotient.mk α : singularCohomologyB ℤ BG ℤ 4) = lam →
          ∀ z : SmoothSimplex 𝓘(ℝ, frameModel R EllTwo) (frameBase R EllTwo) 4 →₀ ℤ,
            chainBoundary 3 z = 0 →
            chainIntegral 𝓘(ℝ, frameModel R EllTwo) Ω z =
              (pulledCochain 𝓘(ℝ, frameModel R EllTwo) γ α.1 z : ℝ)) :
    Nonempty (UniversalData I G ξ lam) := by
  have := secondCountableTopology_ellTwo
  have : RegularSpace (frameBundle R EllTwo).E :=
    (FrameSpace.isOpenEmbedding_coe (R := R) (K := EllTwo)).isInducing.regularSpace
  have : SecondCountableTopology (frameBundle R EllTwo).E :=
    inferInstanceAs (SecondCountableTopology (FrameSpace R EllTwo))
  exact nonempty_universalData_of_periods (P := frameBundle R EllTwo)
    (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
    (Θ := frameConnection R EllTwo) hξ lam (frameBundle_isSmooth R EllTwo)
    (isConnection_frameConnection R EllTwo)
    (by intros; exact connectionMaps_frameBundle_nonempty R ‹_›)
    hhom pol hper

end ChernSimons.Universal
