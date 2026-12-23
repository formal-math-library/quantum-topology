/-
The Chern–Simons lines descend to a prequantum line bundle on the moduli space of flat
connections.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.ChernSimons.Classical.PrequantumBundle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The prequantum line bundle: statement
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Let `λ` be a class in the fourth integral cohomology of the classifying space `BG`, the base
of a universal bundle `ξ : EG → BG`. Universal data of the level `λ` exist, the invariant form
whose Chern–Weil class is the real image of `λ` is unique, and for any such data
the Chern–Simons lines of the connections on a bundle over a closed oriented surface form a
smooth Hermitian line bundle with a lifted gauge action and an invariant unitary connection,
given by the actions of cylinders, of curvature `2πi w` for the closed form
`w(a, b) = 2 ∫ ⟨a ∧ b⟩`, so that `i/2π` times the curvature is `-w`, the form of (3.18); over the
flat connections with smallest stabiliser acting trivially the bundle and the connection descend
to a prequantum line bundle on the manifold of classes, whose tangent spaces are the first
cohomologies `H¹(Σ; ad A)`.

Catalogue: qt-thm-w-chernsimons-lines-descend-to-the-prequantum-line
First proved or stated (we believe): Ramadas, Singer, Weitsman (1989), Some comments on Chern–Simons gauge theory (SU(2), irreducible flat connections); Freed (1995), Classical Chern–Simons theory, Part 1 (connected simply connected groups); Gomi (2001), The formulation of the Chern–Simons action for general compact Lie groups using Deligne cohomology (general compact groups, over the mapping space). -/
theorem chernSimons_prequantumLineBundle (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧
    -- the form of the level is unique
    (∃! pol : LieGroup.InvariantQuadraticForm I G, IsFormOfLevel I G ξ lam pol) ∧
    ∀ (D : UniversalData I G ξ lam) (P : SurfaceBundle I G),
    let L := fun A : P.Connection => D.line (P.field A).surface.orientation (P.field A).connection
    let U : ∀ A, Set (L A) := fun A => {u : L A | IsUnitVector D u}
    ∃ w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ,
    -- the two-form
    (IsAtiyahBottForm P D.form (-w) ∧ P.IsClosedTwoForm (fun _ => w) ∧
      (IsNondegenerateForm D.form → w.SeparatingLeft)) ∧
    -- the smooth Hermitian line bundle
    P.IsSmoothHermitianLineBundle (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) ∧
    -- the connection, the lifted action of the gauge group and the curvature `2πi w`
    IsUnitaryConnection P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
      (IsTransport D P) ∧
    IsInvariantLift P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
      (IsTransport D P) (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) ∧
    HasCurvatureForm P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
      (IsTransport D P) (fun _ => -w) ∧
    -- stabilisers
    ((∀ A : P.Connection, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
        ∃ χ : P.Gauge → Circle,
          (∀ φ, P.IsPullback φ A A →
            IsGaugeLift D P φ (A' := A) (A := A) ((χ φ : ℂ) • LinearMap.id)) ∧
          (∀ φ ψ θ : P.Gauge, P.IsPullback φ A A → P.IsPullback ψ A A →
            (∀ q, θ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q)) →
              χ θ = χ φ * χ ψ) ∧
          ∀ φ, P.IsStabiliserHomotopic A φ → χ φ = 1) ∧
      (∀ φ : P.Gauge, P.IsLocallyConstantCentral φ → ∀ A, P.IsPullback φ A A) ∧
      (SimplyConnectedSpace G → ∀ A : P.Connection,
        A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth →
        (∀ φ, P.IsPullback φ A A ↔ P.IsLocallyConstantCentral φ) →
          ∀ φ, P.IsPullback φ A A → ActsTrivially D P φ A) ∧
      ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ flatStar D P → A' ∈ flatStar D P) ∧
    -- the moduli space
    ∃ (n : ℕ) (_ : TopologicalSpace (StarModuli D P)) (_ : T2Space (StarModuli D P))
      (_ : SecondCountableTopology (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P))
      (_ : IsManifold (𝓡 n) ∞ (StarModuli D P))
      (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A))
      (wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ)
      (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, L A.1 ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)),
      -- its tangent spaces, and (b) the line bundle with connection descends
      IsPrequantumQuotient D P dπ B Φ (-wbar) ∧
      -- (a) the two-form descends
      (Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
        (∀ (A : flatStar D P) (a b : P.Variation),
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
            wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
        (IsNondegenerateForm D.form → ∀ m v, (∀ u, wbar m ![v, u] = 0) → v = 0)) ∧
      -- (c) the curvature is `2πi wbar`
      B.HasCurvature (-wbar) :=
  sorry

end ChernSimons
