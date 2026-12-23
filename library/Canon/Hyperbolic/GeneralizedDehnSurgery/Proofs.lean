import Canon.Bridge.Proofs.Hyperbolic.AnalyticSurgery
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Ends
import Canon.Bridge.Proofs.Hyperbolic.Filling
import Canon.Bridge.Proofs.Hyperbolic.Truncation
import Canon.Hyperbolic.GeneralizedDehnSurgery.Statements
import Canon.Lemmas.Manifold3.DehnFillingManifold

/-!
# Hyperbolic structures on generalized Dehn surgeries: proofs

Both theorems are read off a horoball truncation of the orbit space of the complete structure at
the given basis of the cusps.

## Main results

* `Hyperbolic.exists_hasDehnSurgeryCoefficient_nhds_infty_proved`
* `Hyperbolic.exists_analytic_parametrisation_complexLengths_proved`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups Manifold ContDiff

namespace Hyperbolic

universe u

/- The statements are read with the instances that are found in
`Canon.Hyperbolic.GeneralizedDehnSurgery.Statements`, which come through the normed field `ℂ`; the
analysis imported here would give others, equal by definition but not in form. -/
attribute [local instance 2000] NormedField.toNormedCommRing InnerProductSpace.toNormedSpace
  NormedAlgebra.id Pi.normedSpace
attribute [local instance 2100] Real.normedCommRing

/-- The coefficients of deformed structures fill a neighbourhood of `(∞, …, ∞)`, ends with the
coefficient `∞` are cusps, and at primitive coefficients the completion is a structure on the
filling.

Route: Thurston's scheme. The orbit space is truncated at the given basis
(`CompleteStructure.CuspBasis.exists_isHoroballTruncationBy`); the deformed structures, their
coefficients and their completions come from `exists_nhds_deformed_of_truncation`, which puts
together `Canon.IsCuspData.exists_deformedStructures`,
`Canon.CoefficientMap.exists_coefficientChart` and
`Canon.DeformedEnd.IsDeformationFamily.exists_isCompletedBy`; a manifold with this interior and
one boundary torus for each cusp is compact
(`CompleteStructure.CuspBasis.exists_equiv_boundaryTori`), and its filling is a filling of the
truncation (`CompleteStructure.exists_filling_homeomorph`). Departures: the dimension of the
space of deformations comes from infinitesimal rigidity (`Canon.IsCoreCover.exists_eq_sub_adjoint`)
and the inverse function theorem, not from counting equations and Mostow rigidity. -/
theorem exists_hasDehnSurgeryCoefficient_nhds_infty_proved {X : Type u} [TopologicalSpace X]
    [NoncompactSpace X] (S : CompleteStructure X) {k : ℕ} (c : S.CuspBasis k) :
    ∃ U ∈ nhds (fun _ : Fin k => (OnePoint.infty : OnePoint (ℝ × ℝ))),
      ∀ d ∈ U, ∃ (P : DevelopingPair S.universalCovering.homeomorph)
        (φ : Path S.developingPair P) (u v : unitInterval → Fin k → ℂ),
        Continuous u ∧ Continuous v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        (∀ s i, ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (φ s).IsComplexLength (c.meridian i) (c.longitude i) g L ∧
            L (1, 0) = u s i ∧ L (0, 1) = v s i) ∧
        (∀ i, (d i = OnePoint.infty → P.IsCuspEnd (c.meridian i) (c.longitude i)) ∧
          P.HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) (d i) ∧
          ∀ a b : ℝ, d i = ((a, b) : ℝ × ℝ) →
            a * u 1 i + b * v 1 i = 2 * Real.pi * Complex.I) ∧
        ∀ x : Fin k → ℤ × ℤ,
          (∀ i, d i = OnePoint.infty ∨ (IsCoprime (x i).1 (x i).2 ∧
            d i = ((((x i).1 : ℝ), ((x i).2 : ℝ)) : ℝ × ℝ))) →
          ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
            [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
            (T : Manifold3.BoundaryTori N k) (ι : X → N)
            (κ : {i // d i ≠ OnePoint.infty} → Circle → N),
            Topology.IsEmbedding ι → Set.range ι = (𝓡∂ 3).interior N →
            (∀ j, S.HasSlope ι (κ j) (c.meridian j) (c.longitude j) (x j).1 (x j).2) →
            ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
              [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y],
              Manifold3.IsDehnFilling N
                (fun j : {i // d i ≠ OnePoint.infty} => Set.range (T.torus j)) κ Y →
              ∃ (S' : CompleteStructure ((𝓡∂ 3).interior Y)) (f : X → (𝓡∂ 3).interior Y),
                IsMetricCompletion P.hyperbolicEDist S'.developingPair.hyperbolicEDist f := by
  classical
  obtain ⟨g, a, b, M₀, e, H, -, hm, hl, -⟩ := c.exists_isHoroballTruncationBy
  obtain ⟨U, hU, hd⟩ := exists_nhds_deformed_of_truncation S H c.meridian c.longitude hm hl
  refine ⟨U, hU, fun d hdU => ?_⟩
  obtain ⟨P, φ, u, v, h₁, h₂, h₃, h₄, h₅, h₆, hfill⟩ := hd d hdU
  refine ⟨P, φ, u, v, h₁, h₂, h₃, h₄, h₅, h₆,
    fun x hx N _ _ _ _ _ T ι κ hι hr hκ Y _ _ _ _ _ hY => ?_⟩
  let d' : Fin k → Canon.PrimitiveSurgeryCoefficient := fun i =>
    if h : d i = OnePoint.infty then none else some ⟨x i, ((hx i).resolve_left h).1⟩
  have hreal : ∀ i, d i = (d' i).toReal := fun i => by
    by_cases h : d i = OnePoint.infty
    · simp [d', h, Canon.PrimitiveSurgeryCoefficient.toReal]
    · simp [d', Canon.PrimitiveSurgeryCoefficient.toReal, ((hx i).resolve_left h).2]
  have : CompactSpace N := (c.exists_equiv_boundaryTori T hι hr (Or.inr rfl)).1
  obtain ⟨N', _, hN', ⟨ψ⟩⟩ := CompleteStructure.exists_filling_homeomorph T H hι hr hm hl
    (fun j : {i // d i ≠ OnePoint.infty} => j.1) (fun j => (x j.1).1) (fun j => (x j.1).2)
    (fun j => (hκ j).represents) hY d' (fun j => ⟨((hx j.1).resolve_left j.2).1, dif_neg j.2⟩)
    (fun i hi => dif_pos (by_contra fun h => hi ⟨⟨i, h⟩, rfl⟩))
  exact hfill d' hreal N' hN' _
    ((Homeomorph.setCongr (by
      rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary])).trans ψ)

/-- The structures near the complete one are parametrised analytically by the complex lengths of
the meridians and by their coefficients.

Route: Thurston's deformations of the holonomy, with one complex parameter for each cusp, are
`Canon.IsCuspData.exists_deformedStructures`, and near infinity the coefficients are coordinates by
`Canon.CoefficientMap.exists_coefficientChart`; on the truncation at the given basis they are put
together in `exists_parametrisation_of_truncation`. The group preserves orientation
(`CompleteStructure.exists_cuspBasis_interior`), and a filling along all the tori is a filling of
the truncation (`CompleteStructure.exists_filling_homeomorph`). Departure: the ideal triangulations
of Neumann and Zagier are not used; smoothness and the coordinates come from infinitesimal rigidity
(`Canon.IsCoreCover.exists_eq_sub_adjoint`). -/
theorem exists_analytic_parametrisation_complexLengths_proved
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) {k : ℕ}
    (c : S.CuspBasis k) :
    ∃ (U : Set (Fin k → ℂ))
      (ρ : (Fin k → ℂ) → DevelopingPair S.universalCovering.homeomorph)
      (v : (Fin k → ℂ) → Fin k → ℂ) (d : (Fin k → ℂ) → Fin k → ℝ × ℝ)
      (D : (Fin k → ℂ) → Fin k → OnePoint (ℝ × ℝ))
      (σ : (Fin k → OnePoint (ℝ × ℝ)) → DevelopingPair S.universalCovering.homeomorph),
      (IsOpen U ∧ 0 ∈ U ∧ (∀ u ∈ U, ∀ i, Function.update u i (-u i) ∈ U) ∧
        ρ 0 = S.developingPair ∧ ContinuousOn ρ U ∧
        (∀ u ∈ U, HolonomyAnalyticAt ℂ (fun u' => (ρ u').hol) u) ∧
        (∀ u ∈ U, ∀ i, ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (ρ u).IsComplexLength (c.meridian i) (c.longitude i) g L ∧
            L (1, 0) = u i ∧ L (0, 1) = v u i) ∧
        AnalyticOnNhd ℂ v U ∧ v 0 = 0 ∧
        (∀ u ∈ U, ∀ i, v (Function.update u i (-u i)) i = -v u i) ∧
        (∃ W ∈ nhds S.developingPair, ∀ P ∈ W, ∃ u ∈ U, IsHolonomyConj P.hol (ρ u).hol) ∧
        ∀ u ∈ U, ∀ u' ∈ U, IsHolonomyConj (ρ u).hol (ρ u').hol ↔ ∀ i, u' i = u i ∨ u' i = -u i) ∧
      ((∀ u ∈ U, ∀ i,
          (ρ u).HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) (D u i)) ∧
        (∀ u ∈ U, ∀ i, u i = 0 → D u i = OnePoint.infty) ∧
        ∀ u ∈ U, ∀ i, u i ≠ 0 → D u i = ((d u i : ℝ × ℝ) : OnePoint (ℝ × ℝ)) ∧
          (d u i).1 * u i + (d u i).2 * v u i = 2 * Real.pi * Complex.I ∧
          (∀ p q : ℝ, p * u i + q * v u i = 2 * Real.pi * Complex.I → (p, q) = d u i) ∧
          AnalyticAt ℝ (fun u' => d u' i) u) ∧
      Topology.IsEmbedding (fun u : U => D u) ∧
        D '' U ∈ nhds (fun _ : Fin k => (OnePoint.infty : OnePoint (ℝ × ℝ))) ∧
        (∀ u ∈ U, σ (D u) = ρ u) ∧ ContinuousOn σ (D '' U) ∧
        (∀ x : Fin k → ℝ × ℝ, (fun i => ((x i : ℝ × ℝ) : OnePoint (ℝ × ℝ))) ∈ D '' U →
          HolonomyAnalyticAt ℝ
            (fun y : Fin k → ℝ × ℝ => (σ fun i => ((y i : ℝ × ℝ) : OnePoint (ℝ × ℝ))).hol) x) ∧
        ∀ u ∈ U, ∀ x : Fin k → ℤ × ℤ,
          (∀ i, IsCoprime (x i).1 (x i).2 ∧
            D u i = ((((x i).1 : ℝ), ((x i).2 : ℝ)) : ℝ × ℝ)) →
          ∀ (T : Manifold3.BoundaryTori M k) (κ : Fin k → Circle → M),
            (∀ i, S.HasSlope Subtype.val (κ i) (c.meridian i) (c.longitude i)
              (x i).1 (x i).2) →
            ∀ (Y : Type u) [TopologicalSpace Y],
              Manifold3.IsDehnFilling M (fun i => Set.range (T.torus i)) κ Y →
              ∃ S' : CompleteStructure Y, (ρ u).HasHolonomyGroup S'.Γ := by
  classical
  have hΓ := (S.exists_cuspBasis_interior hor hvol).1
  obtain ⟨g, a, b, M₀, e, H, -, hm, hl, -⟩ := c.exists_isHoroballTruncationBy
  obtain ⟨U, ρ, v, d, D, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hfill⟩ :=
    exists_parametrisation_of_truncation S H c.meridian c.longitude hm hl
      (S.exists_toIsometryEquiv_eq_of_le hΓ)
  refine ⟨U, ρ, v, d, D, σ, h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun u hu x hx T κ hκ Y _ hY => ?_⟩
  let d' : Fin k → Canon.PrimitiveSurgeryCoefficient := fun i => some ⟨x i, (hx i).1⟩
  have : CompactSpace M :=
    (c.exists_equiv_boundaryTori T IsEmbedding.subtypeVal Subtype.range_coe (Or.inr rfl)).1
  have hYm := hY.isTopologicalManifold_filling
  have := hYm.t2Space
  have := hYm.secondCountableTopology
  obtain ⟨N', _, hN', ⟨ψ⟩⟩ := CompleteStructure.exists_filling_homeomorph T H
    IsEmbedding.subtypeVal Subtype.range_coe hm hl id (fun i => (x i).1) (fun i => (x i).2)
    (fun i => (hκ i).represents) hY d' (fun i => ⟨(hx i).1, rfl⟩) (fun i hi => absurd ⟨i, rfl⟩ hi)
  have hempty : TopManifold.boundary 3 Y = ∅ := hY.boundary_eq_empty
    (T.iUnion_range.trans TopManifold.boundary_eq_modelBoundary.symm)
  exact hfill u hu d' (fun i => (hx i).2) N' hN' Y
    (((Homeomorph.Set.univ Y).symm.trans
      (Homeomorph.setCongr (by rw [hempty, compl_empty]))).trans ψ)

end Hyperbolic

end
