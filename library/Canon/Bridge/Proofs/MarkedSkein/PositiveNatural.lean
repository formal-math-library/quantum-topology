/-
The positive natural basis of bracelets, from smooth models.
-/
import Canon.Bridge.Proofs.MarkedSkein.Positivity
import Canon.Lemmas.MarkedSurface.BraceletNaturality
import Canon.MarkedSurface.Lamination.Proofs

/-!
# The bracelets are a positive natural basis, given smooth models

The bracelets are a basis, products of bracelets are sums of bracelets once smooth models and
isotopy extension are given, and homeomorphisms and mapping classes permute them.

## Main results

* `Canon.MarkedSurface.bracelets_positive_and_natural_of_model`: all clauses of the theorem.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.MarkedSurface

/-- The positive natural basis, given smooth models of configurations of curves and ambient
isotopy of isotopic smooth diagrams. -/
theorem bracelets_positive_and_natural_of_model
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S)
    {M : Set S} (hSM : _root_.MarkedSurface.IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1)
    (hmodel : ∀ {n : ℕ} (C : Fin n → Set S),
      (∀ i, _root_.MarkedSurface.IsIrreducible M (C i) ∧ IsConnected (C i \ M)) →
      (Pairwise fun i j => _root_.MarkedSurface.Transverse M (C i) (C j)) →
      _root_.MarkedSurface.IsCurveDiagram M (⋃ i, C i) →
      ∃ (T : MarkedSurface) (h : T.carrier ≃ₜ S), h '' (T.marked : Set T.carrier) = M ∧
        ∀ i, ∃ D : CurveDiagram T, D.numCurves = 1 ∧ D.IsCrossingless ∧ h '' D.image = C i)
    (hiso : ∀ (T : MarkedSurface) (D D' : CurveDiagram T), D.IsIsotopic D' →
      _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) D.image D'.image) :
    Module.Free ℤ (_root_.MarkedSurface.SkeinAlgebra M) ∧
      Algebra.IsPositiveBasis ℤ
        (fun b : ↥(_root_.MarkedSurface.bracelet M ''
            {μ | _root_.MarkedSurface.IsIntegerLamination M μ}) =>
          (b : _root_.MarkedSurface.SkeinAlgebra M)) ∧
      (∃ ρ : Surface.Mod o M →*
          (_root_.MarkedSurface.SkeinAlgebra M ≃ₐ[ℤ] _root_.MarkedSurface.SkeinAlgebra M),
        (∀ (f : Surface.diffeoGroup o M) (K : Set S), _root_.MarkedSurface.IsCurveDiagram M K →
          ρ (QuotientGroup.mk f) (_root_.MarkedSurface.SkeinAlgebra.mk M K) =
            _root_.MarkedSurface.SkeinAlgebra.mk M ((f : S ≃ₜ S) '' K)) ∧
        ∀ φ : Surface.Mod o M, ∀ b ∈ _root_.MarkedSurface.bracelet M ''
            {μ | _root_.MarkedSurface.IsIntegerLamination M μ},
          ρ φ b ∈ _root_.MarkedSurface.bracelet M ''
            {μ | _root_.MarkedSurface.IsIntegerLamination M μ}) ∧
      ∀ f : S ≃ₜ S, f '' M = M →
        ∃ φ : _root_.MarkedSurface.SkeinAlgebra M ≃ₐ[ℤ] _root_.MarkedSurface.SkeinAlgebra M,
          (∀ K : Set S, _root_.MarkedSurface.IsCurveDiagram M K →
            φ (_root_.MarkedSurface.SkeinAlgebra.mk M K) =
              _root_.MarkedSurface.SkeinAlgebra.mk M (f '' K)) ∧
          ∀ b ∈ _root_.MarkedSurface.bracelet M ''
              {μ | _root_.MarkedSurface.IsIntegerLamination M μ},
            φ b ∈ _root_.MarkedSurface.bracelet M ''
              {μ | _root_.MarkedSurface.IsIntegerLamination M μ} := by
  obtain ⟨hli, hspan, -⟩ := _root_.MarkedSurface.bangles_bands_bracelets_basis_proved o hSM hS
    (_root_.MarkedSurface.bracelet M) (Or.inr (Or.inr rfl))
  refine ⟨Module.Free.of_basis (Module.Basis.mk hli ?_), ⟨hli, ?_, ?_⟩,
    _root_.MarkedSurface.exists_mod_action_bracelet o hSM.finite, fun f hf => ?_⟩
  · simp only [id_eq, Subtype.range_coe, hspan, le_refl]
  · simp only [Subtype.range_coe, hspan]
  · rintro ⟨_, μ, hμ, rfl⟩ ⟨_, ν, hν, rfl⟩
    exact exists_nonneg_combination
      (bracelet_mul_bracelet_mem_closure_of_model hSM.finite hS hmodel hiso hμ hν)
  · obtain ⟨φ, h1, h2⟩ := _root_.MarkedSurface.exists_algEquiv_image_bracelet f hf
    exact ⟨φ, fun K _ => h1 K, h2⟩

end Canon.MarkedSurface
