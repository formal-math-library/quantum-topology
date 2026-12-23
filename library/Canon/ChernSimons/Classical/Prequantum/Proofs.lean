/-
The Chern–Simons lines descend to a prequantum line bundle: the proof.
-/
import Canon.ChernSimons.Classical.Prequantum.Statements
import Canon.Lemmas.ChernSimons.FormUnique
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Moduli
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Quotient
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.TwoFormNondegenerate

/-!
# The prequantum line bundle: proof

The two-form `2 ∫ ⟨a ∧ b⟩`, the lines with the connection given by cylinders and the manifold of
classes are put together.

## Main results

* `ChernSimons.chernSimons_prequantumLineBundle_of_data`
* `ChernSimons.chernSimons_prequantumLineBundle_proved`: the same, with the existence of
  universal data.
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
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The Chern–Simons lines descend to a prequantum line bundle on the moduli space of flat
connections.

Route: where the published proof takes the properties of the action (its Theorem 2.19), the
transports are cylinder phases of classifying maps (`exists_isTransport`, `connection_clauses`)
and the lifted action is `exists_isGaugeLift` with `IsTransport.comp_isGaugeLift`.  Departures:
no connection one-form in the trivialisation of a section of the bundle is used, as the bundle
need not be trivial; the curvature is read on squares (`square_transport`, by the Chern–Weil form
of a family) and gives radial sections (`exists_radialSection`).  Instead of a moment map and a
symplectic quotient, the manifold of classes is built from representations of the surface groups
(`StarModuli.exists_moduli`, with the Goldman quotient), the stabilisers act by
`exists_stabiliserPhase`, the lifts commute with transports along gauge equivalent families
(`exists_gaugeFamily`, `StarModuli.lineData_gaugeLiftMap`), and the two-form descends because it
kills exact variations (`IsAtiyahBottForm.eq_zero_of_isExactVariation`); for its nondegeneracy,
cited in the source, the cup product of periods is used
(`IsAtiyahBottForm.isExactVariation_of_forall_eq_zero`). -/
theorem chernSimons_prequantumLineBundle_of_data (P : SurfaceBundle I G) :
    ∃ w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ,
    (IsAtiyahBottForm P D.form (-w) ∧ P.IsClosedTwoForm (fun _ => w) ∧
      (IsNondegenerateForm D.form → w.SeparatingLeft)) ∧
    P.IsSmoothHermitianLineBundle (fun A => D.line (P.field A).surface.orientation
        (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation
          (P.field A).connection | IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) ∧
    IsUnitaryConnection P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) ∧
    IsInvariantLift P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P)
      (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) ∧
    HasCurvatureForm P (fun A => D.line (P.field A).surface.orientation (P.field A).connection)
      (fun A => {u : D.line (P.field A).surface.orientation (P.field A).connection |
          IsUnitVector D u})
      (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ) (IsTransport D P) (fun _ => -w) ∧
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
    ∃ (n : ℕ) (_ : TopologicalSpace (StarModuli D P)) (_ : T2Space (StarModuli D P))
      (_ : SecondCountableTopology (StarModuli D P))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (StarModuli D P))
      (_ : IsManifold (𝓡 n) ∞ (StarModuli D P))
      (dπ : ∀ A : flatStar D P, P.Variation →ₗ[ℝ] TangentSpace (𝓡 n) (StarModuli.mk D P A))
      (wbar : (m : StarModuli D P) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ)
      (B : Manifold.HermitianLineConnection (𝓡 n) (StarModuli D P))
      (Φ : ∀ A : flatStar D P, D.line (P.field A.1).surface.orientation (P.field A.1).connection
          ≃ₗ[ℂ] B.Line (StarModuli.mk D P A)),
      IsPrequantumQuotient D P dπ B Φ (-wbar) ∧
      (Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
        (∀ (A : flatStar D P) (a b : P.Variation),
          a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
          b.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth A.1.1 →
            wbar (StarModuli.mk D P A) ![dπ A a, dπ A b] = w a b) ∧
        (IsNondegenerateForm D.form → ∀ m v, (∀ u, wbar m ![v, u] = 0) → v = 0)) ∧
      B.HasCurvature (-wbar) := by
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨n, top, ht2, hsc, hch, hman, dπ, hbase⟩ := StarModuli.exists_moduli D P
  obtain ⟨wbar, B, Φ, hquot⟩ := FurtherTheory.ChernSimons.exists_isPrequantumQuotient hw hbase
  have hu := isUnitaryConnection_isTransport hw
  exact ⟨w, ⟨hw, isClosedTwoForm_neg hw, fun hD _ h => hw.eq_zero_of_forall hD h⟩, hu.1, hu,
    FurtherTheory.ChernSimons.isInvariantLift_isTransport D P, hasCurvatureForm_isTransport hw,
    stabiliser_clauses D P, n, top, ht2, hsc, hch, hman, dπ, wbar, B, Φ, hquot⟩

end ChernSimons

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- The lines descend to a prequantum line bundle, universal data exist, and the form of the
level is unique.

Route: universal data exist by `ChernSimons.Universal.nonempty_universalData`. The source takes
simply connected groups, for which bundles have sections; for a level of any compact group, as here,
the general construction starts from a universal connection, in the manner of Narasimhan and
Ramanan: the frames of `ℓ²` of a faithful unitary representation pull back every connection
(`ChernSimons.Universal.connectionMaps_frameBundle_nonempty`) and two pull backs are homotopic
(`ChernSimons.Universal.exists_connectionFamily_frameBundle`). Departures: the base is not
finite-dimensional, and the form of the level is not taken from the Chern–Weil isomorphism: on the
frames of each `ℂ^N` de Rham's theorem (`Manifold.PeriodRealisation.exists_closedForm_of_isCompact`)
and a transgression (`ChernSimons.Universal.exists_transgression`) give an invariant form with the
periods of the level, and one form serves all `N` (`ChernSimons.Universal.exists_form_periods`), so
the cochain refinement exists because `ℝ` is divisible. The form of the level is unique by
`ChernSimons.IsFormOfLevel.eq`: the periods of bundles of one-parameter subgroups on the torus
determine it. For given data the proof is that of
`ChernSimons.chernSimons_prequantumLineBundle_of_data`. -/
theorem chernSimons_prequantumLineBundle_proved (hξ : IsUniversalPrincipalBundle G ξ)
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
  have h := Universal.nonempty_universalData I hξ lam
  ⟨h, h.elim fun D => ⟨D.form, D.isFormOfLevel, fun _ hpol => hpol.eq D.isFormOfLevel⟩,
    chernSimons_prequantumLineBundle_of_data⟩

end ChernSimons
