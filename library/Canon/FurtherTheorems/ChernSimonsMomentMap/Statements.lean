/-
The moment map of the gauge group on the Chern–Simons lines and the symplectic quotient.
-/
import Canon.FurtherTheorems.ChernSimonsMomentMap

/-!
# The moment map of the Chern–Simons lines: statement

* `FurtherTheorems.ChernSimonsMomentMap.exists_momentMap`: the moment map that the Chern–Simons lines
  induce is the curvature, and its symplectic quotients consist of classes of flat connections.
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

/-- **The moment map and the symplectic quotient.**  Let `λ` be a class in the fourth integral
cohomology of the classifying space of the compact Lie group `G`, `⟨·, ·⟩` its invariant form, and
`P` a principal `G`-bundle over a closed oriented surface `Σ`.

* The two-form `ω(a, b) = -2 ∫ ⟨a ∧ b⟩` on the space of connections of `P` is `i/2π` times the
  curvature of the Chern–Simons lines with the connection given by the actions of cylinders.  It is
  symplectic if `⟨·, ·⟩` is nondegenerate.
* The gauge group acts on the connections, and the action lifts to the Chern–Simons lines with their
  metric and connection.  The moment map that the lift induces is `μ_ζ(A) = 2 ∫ ⟨Ω(A) ∧ ζ⟩` with the
  curvature `Ω(A)` of `A`.
* If `⟨·, ·⟩` is nondegenerate, the zeros of `μ` are the flat connections, so that the symplectic
  quotient `μ⁻¹(0)/𝒢` over a set of connections consists of gauge classes of flat connections.
  There is a largest set `S₀` over which the gauge group acts freely, and its symplectic quotient is
  a symplectic manifold with the form induced by `ω`.  The same holds for every set `S` over which
  the gauge group acts freely and whose quotient is open in this manifold, that is, if in every
  smooth family of flat connections in `S₀` the members of `S` have an open set of parameters.

Universal data of the level `λ`, from which the Chern–Simons lines are made, exist.

Catalogue: qt-thm-w-part-freed-classical-chern-simons-2 -/
theorem exists_momentMap (hξ : IsUniversalPrincipalBundle G ξ)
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
            (∀ v, γ v ∈ S₀ ∧ μ (γ v) = 0) → IsOpen (γ ⁻¹' S)) → IsSymplecticManifold w μ S)) :=
  sorry

end FurtherTheorems.ChernSimonsMomentMap
