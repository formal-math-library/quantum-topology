/-
The simple factors of a compact simply connected group, numbered, and its Verlinde asymptotics.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.DirectSumEquiv
import Canon.Lemmas.FurtherProofs.CompactFactors.RelabelSerre
import Canon.Lemmas.FurtherProofs.CompactFactors.RelabelVerlinde
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Mass

/-!
# The factors of a compact simply connected group, numbered

The complexified Lie algebra of a compact simply connected group is a sum of simple Lie algebras
of Cartan matrices, and any sequence of dimensions that are products of their Verlinde numbers
grows as Witten's mass says.  Here the factors and their simple roots carry numbers, so that
they are given by a finite list of Cartan matrices.

## Main results

* `Goldman.exists_factors_fin`
-/

open scoped Manifold ContDiff ENNReal TensorProduct DirectSum
open Filter Module QuantumGroup Real

noncomputable section

namespace Goldman

/-- **Witten's mass is the leading Verlinde coefficient**, for simple factors and simple roots
with numbers. -/
theorem exists_factors_fin
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ))) :
    ∃ (r : ℕ) (I : Fin r → ℕ) (C : ∀ j, CartanDatum (Fin (I j))),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
      ∀ g : ℕ, 2 ≤ g → ∀ V : ℝ≥0∞, V = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
          Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
            ^ (2 * g - 2) * (ENNReal.ofReal ((2 * π) ^ (2 * ((g - 1) * finrank ℝ E))))⁻¹ *
          Representation.wittenZeta G (2 * g - 2) →
        ∀ d : ℕ → ℕ, (∀ k, (d k : ℂ) = ∏ j, Verlinde.number (C j) k g) →
          (fun k : ℕ => (d k : ℝ) - V.toReal * (k : ℝ) ^ ((g - 1) * finrank ℝ E)) =O[atTop]
            fun k : ℕ => (k : ℝ) ^ ((((g - 1) * finrank ℝ E : ℕ) : ℤ) - 1) := by
  classical
  obtain ⟨J, _, I, _, _, C, hC, ⟨ψ⟩, h⟩ :=
    FurtherProofs.VerlindeVolume.exists_factors_isBigO B e H he hB
  let ε := (Fintype.equivFin J).symm
  choose C' hC' using fun j : Fin (Fintype.card J) =>
    (C (ε j)).exists_isRelabelled (Fintype.equivFin (I (ε j))).symm
  obtain ⟨φ⟩ := DirectSum.nonempty_lieEquiv_of_equiv (R := ℂ) ε
    (L := fun j => Matrix.ToLieAlgebra ℂ (C j).cartan)
    (N := fun j => Matrix.ToLieAlgebra ℂ (C' j).cartan)
    fun j => (hC' j).nonempty_toLieAlgebra_lieEquiv
  refine ⟨_, _, C', fun j => ⟨(hC' j).isFiniteType (hC _).1, (hC' j).isIndecomposable (hC _).2⟩,
    ⟨ψ.trans φ⟩, fun g hg V hV d hd => h g hg V hV d fun k => ?_⟩
  rw [hd, ← ε.prod_comp]
  exact Finset.prod_congr rfl fun j _ => (hC' j).verlindeNumber_eq k g

end Goldman
