/-
Proof of the moment map of the Chern–Simons lines and the symplectic quotient.
-/
import Canon.ChernSimons.Classical.Prequantum.Proofs
import Canon.Lemmas.FurtherTheorems.ChernSimonsMomentMap.SmallStabilisers
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvatureMomentMap
import Canon.FurtherTheorems.ChernSimonsMomentMap.Statements

/-!
# The moment map of the Chern–Simons lines: proof

* `FurtherTheorems.ChernSimonsMomentMap.exists_momentMap_proved`: the moment map that the Chern–Simons
  lines induce is the curvature; its symplectic quotients consist of classes of flat connections.
-/

open Bundle Set ChernSimons
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ChernSimonsMomentMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- Proof of `FurtherTheorems.ChernSimonsMomentMap.exists_momentMap`.

Route: as in the source, the lift of a path of gauge transformations is compared with the transport
along the path of connections that it gives, and the vertical part at the start is `2πi` times
`2 ∫ ⟨Ω(A) ∧ ζ⟩` (`IsCurvatureMomentMap.isInducedMomentMap`, from
`ClassicalChernSimons.gaugeLift_eq_exp_smul`). Departures: the bundle need not have a section, so
instead of the cocycle and the connection form in the trivialisation of a section, the phase of a
cylinder is computed from two classifying maps and a map that interpolates them
(`ClassicalChernSimons.exists_interpolation`); that the curvature is a moment map for the two-form
is proved directly (`ClassicalChernSimons.hasDerivAt_integral_curvaturePairing`); and the classes of
flat connections are made a manifold by representations of the surface groups
(`ChernSimons.StarModuli.exists_moduli`), of which the quotient for a smaller set of connections is
an open part (`ClassicalChernSimons.exists_symplecticQuotient`). -/
theorem exists_momentMap_proved (hξ : IsUniversalPrincipalBundle G ξ)
    (lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4) :
    Nonempty (UniversalData I G ξ lam) ∧ ∀ (D : UniversalData I G ξ lam) (P : SurfaceBundle I G),
    let L := fun A : P.Connection => D.line (P.field A).surface.orientation (P.field A).connection
    let U : ∀ A, Set (L A) := fun A => {u : L A | IsUnitVector D u}
    ∃ (w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ)
      (μ : P.Connection → infinitesimalGauge P →ₗ[ℝ] ℝ),
      -- the two-form
      (IsAtiyahBottForm P D.form w ∧ (IsNondegenerateForm D.form → w.SeparatingLeft) ∧
        HasCurvatureForm P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
          (IsTransport D P) fun _ => w) ∧
      -- the lifted action
      IsInvariantLift P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
        (IsTransport D P) (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) ∧
      -- the induced moment map
      (IsInducedMomentMap P (fun A => L A) U (fun _ _ _ _ γ σ => IsSmoothSection D P γ σ)
          (IsTransport D P) (fun φ _ _ Ψ => IsGaugeLift D P φ Ψ) μ ∧
        IsMomentMap w μ ∧ IsCurvatureMomentMap P D.form μ) ∧
      -- the symplectic quotients
      (IsNondegenerateForm D.form →
        (∀ A, μ A = 0 ↔ A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth) ∧
        ∃ S₀, ActsFreelyOn P S₀ ∧ IsSymplecticManifold w μ S₀ ∧ ∀ S, ActsFreelyOn P S → S ⊆ S₀ ∧
          ((∀ (k : ℕ) (γ : EuclideanSpace ℝ (Fin k) → P.Connection), P.IsSmoothFamily γ →
            (∀ v, γ v ∈ S₀ ∧ μ (γ v) = 0) → IsOpen (γ ⁻¹' S)) → IsSymplecticManifold w μ S)) := by
  refine ⟨Universal.nonempty_universalData I hξ lam, fun D P => ?_⟩
  obtain ⟨w, hw, -⟩ := exists_atiyahBottForm P D.form
  obtain ⟨μ, hμ⟩ := exists_isCurvatureMomentMap P D.form
  have hind := hμ.isInducedMomentMap
  have hfree : ActsFreelyOn P {A | P.HasSmallestStabiliser A} :=
    ⟨fun _ _ _ h hA => hasSmallestStabiliser_of_isPullback h hA, fun _ hA => hA⟩
  refine ⟨-w, μ, ⟨hw, fun hnd a ha => hw.eq_zero_of_forall hnd fun b => neg_eq_zero.1 (ha b),
    hasCurvatureForm_isTransport hw⟩, hind.1, ⟨hind, hμ.isMomentMap hw, hμ⟩, fun hnd =>
    ⟨hμ.eq_zero_iff hnd, {A | P.HasSmallestStabiliser A}, hfree,
      hμ.isSymplecticManifold hξ hnd hw hfree fun _ γ _ _ h => ?_, fun S hS => ⟨hS.2, fun h =>
        hμ.isSymplecticManifold hξ hnd hw hS fun k γ hγ h0 hst => h k γ hγ fun v => ⟨hst v, h0 v⟩⟩⟩⟩
  rw [show γ ⁻¹' {A | P.HasSmallestStabiliser A} = univ from eq_univ_of_forall h]
  exact isOpen_univ

end FurtherTheorems.ChernSimonsMomentMap
