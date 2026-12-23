/-
The basic line bundle for a simple factor of a compact group.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.BigCell
import Canon.Lemmas.FurtherProofs.CompactFactors.Proofs.SerreFactor
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.FurtherProofs.VerlindeVolume.Proofs.Dimension

/-!
# The basic line bundle for a simple factor

The complexification of a simply connected compact group with a simple Lie algebra has a basic line
bundle on the stack of its bundles on a curve.  It is an ample generator, and the dimensions of the
spaces of sections of its powers are the Verlinde numbers.

## Main results

* `Goldman.exists_factorBundle`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra StackVerlinde.Bridge
open StatementNotions
open ClassicalLanglands.Picard (TwoChartCover)
open LieAlgebra.IsKilling FurtherProofs FurtherProofs.CompactFactors
open scoped Matrix.Norms.L2Operator

attribute [local instance] isAffineHom_asOver flat_asOver locallyOfFinitePresentation_asOver

namespace Goldman

variable (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]

/-- A curve has a cover by two charts with a disc around the missing point. -/
theorem exists_disc : ∃ C : TwoChartCover X.hom, Nonempty C.toTwoChartCurve.Disc := by
  obtain ⟨x, -⟩ := exists_ratPlace_eq
    (Classical.arbitrary (CurveField.Complex.Surface (RationalFunctions X)))
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  obtain ⟨C, d, -⟩ := exists_twoChartCover_disc ht
  exact ⟨C, ⟨d⟩⟩

variable {X} {g : ℕ} {S : Type} [TopologicalSpace S]

/-- **The basic line bundle for a simple factor** is an ample generator, and its powers have the
Verlinde numbers of sections. -/
theorem exists_factorBundle (hS : Surface.IsOfType S g 0 0) (hX : Nonempty (analyticPoints X ≃ₜ S))
    {n : ℕ} {K : Subgroup (Matrix.unitaryGroup (Fin n) ℂ)} [CompactSpace K] {N : ℕ}
    {C : QuantumGroup.CartanDatum (Fin N)} (hC : C.IsFiniteType ∧ C.IsIndecomposable)
    {φ : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hφ : IsSimplyConnectedCompactForm
      (K.toSubmonoid.map (Matrix.unitaryGroup (Fin n) ℂ).subtype) φ) :
    ∃ (B : Type) (_ : CommRing B) (_ : HopfAlgebra ℂ B) (_ : Algebra.FiniteType ℂ B)
      (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
      (η : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ PointDerivation ℂ B)
      (β : LinearMap.BilinForm ℂ (PointDerivation ℂ B)), IsComplexification κ ∧
      (∃ H : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
        H.IsLongRootNormalized (β.compl₁₂ η.toLinearMap η.toLinearMap)) ∧
      IsCoveredByAffineSpaces (Bun.toBase : Bun X _ ⥤ _)
        (Bun.trivialPoint X ((Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))) ∧
      ∃ ℒ : StackModule (Bun.toBase (C := X)
          (G := (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of ℂ)))),
        Bun.IsBasicLineBundle X β ℒ ∧ IsAmpleGenerator Bun.IsSemistable ℒ ∧ ∀ h : ℕ,
          Module.Finite Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections ∧
          (Module.finrank Γ(Spec (CommRingCat.of ℂ), ⊤) (ℒ.tensorPow h).sections : ℂ) =
            Verlinde.number C h g := by
  have := LowDimensionalTopology.SerreSimple.isSimple_toLieAlgebra hC.1 hC.2
  have := VerlindeVolume.isKilling_toLieAlgebra hC.1
  have := VerlindeVolume.finiteDimensional_toLieAlgebra hC.1
  obtain ⟨H, _, _, b, e, he, hint⟩ := exists_isFactorDecomposition hφ hC.1 hC.2 LieEquiv.refl
  obtain ⟨B, i₁, i₂, i₃, κ, η, β, hκ, hβ, hB, ℒ, hℒ, -, h⟩ :=
    VerlindeRow.exists_ampleLineBundle K _ φ hφ H b N C e he hint g S hS X hX
  exact ⟨B, i₁, i₂, i₃, κ, η, β, hκ, ⟨H, hβ⟩, hB, ℒ, hℒ, h⟩

end Goldman

end
