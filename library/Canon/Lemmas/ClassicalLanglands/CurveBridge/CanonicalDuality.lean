import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.CurveBridge.SerreDuality

/-!
# Serre duality into the canonical bundle

The canonical bundle of a smooth projective connected curve is the line of differentials with the
regular forms as lattices, so its rational sections have the divisors of differentials, residues
give its first cohomology and the cup products into it are perfect pairings.

## Main results

* `CurveBridge.finrank_fibre_canonicalBundle`, `CurveBridge.exists_isDivisorOf_canonicalBundle`.
* `CurveBridge.exists_trace_isPerfPair_cup`.
-/

universe w w' u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (tensorObj dual dualEvalTwist cohomologyModule cohomologyFunctor cupLeft
  cupRight)

/-- The generic fibre of the canonical bundle is a line. -/
theorem finrank_fibre_canonicalBundle {k : Type u} [Field k] {X : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] :
    finrank X.functionField (GenericFibre (Scheme.canonicalBundle f)) = 1 := by
  obtain ⟨U, hx, hU, ⟨b⟩⟩ := exists_omegaChart f (genericPoint X)
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact (finrank_eq_card (isFrame_toOmega f hU b)).trans Fintype.card_unit

section

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

/-- The canonical bundle has frames of one section. -/
theorem hasLineFrames_canonicalBundle : HasLineFrames (Scheme.canonicalBundle f) :=
  hasLineFrames_of_finrank_eq_one (hasFrames_canonicalBundle f)
    (finrank_fibre_canonicalBundle f)

/-- **Some rational section of the canonical bundle has the divisor of a differential.** -/
theorem exists_isDivisorOf_canonicalBundle [IsAlgClosed k] [CharZero k] :
    letI := functionFieldAlgebra f
    haveI := isCurveField f
    ∃ η : Ω[X.functionField⁄k], η ≠ 0 ∧
      ∃ v : GenericFibre (Scheme.canonicalBundle f), v ≠ 0 ∧
        IsDivisorOf f (Scheme.canonicalBundle f) v (CurveField.formDivisor η) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨v, hv⟩ : ∃ v : GenericFibre (Scheme.canonicalBundle f), v ≠ 0 := by
    have := Module.nontrivial_of_finrank_pos (R := X.functionField)
      (M := GenericFibre (Scheme.canonicalBundle f))
      (by rw [(hasLineFrames_canonicalBundle f).finrank_eq_one]; exact one_pos)
    exact exists_ne 0
  refine ⟨omegaFibre f v, (omegaFibre f).map_ne_zero_iff.2 hv, v, hv, fun P g ↦ ?_⟩
  rw [mem_lattice_canonicalBundle_iff, map_smul,
    CurveField.smul_mem_regularForms_iff P ((omegaFibre f).map_ne_zero_iff.2 hv),
    CurveField.divisorLattice, CurveField.formDivisor_apply]

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] [AlgebraicGeometry.IsIntegral X]
  [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]

/-- **Serre duality on a curve.** -/
theorem exists_trace_isPerfPair_cup :
    ∃ e : cohomologyModule f (Scheme.canonicalBundle f) 1 ≃ₗ[k] k,
      ∀ (r : ℕ) (E : X.Modules), Scheme.Modules.IsLocallyFreeOfRank r E →
        (∃ B : cohomologyModule f E 0 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (Scheme.canonicalBundle f)) 1 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (Scheme.canonicalBundle f))
              (cupLeft f a (tensorObj (dual E) (Scheme.canonicalBundle f)) 1 b))) ∧
        (∃ B : cohomologyModule f E 1 →ₗ[k]
            cohomologyModule f (tensorObj (dual E) (Scheme.canonicalBundle f)) 0 →ₗ[k] k,
          B.IsPerfPair ∧ ∀ a b,
            B a b = e ((cohomologyFunctor f 1).map (dualEvalTwist E (Scheme.canonicalBundle f))
              (cupRight f E b 1 a))) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  refine ⟨cohomologyTrace (hasFrames_canonicalBundle f) (finrank_fibre_canonicalBundle f) f
    (omegaFibre f) (mem_lattice_canonicalBundle_iff f), fun r E hE ↦ ?_⟩
  exact ⟨exists_isPerfPair_cupLeft (hasFrames_of_isLocallyFreeOfRank hE) _ _ f _ _,
    exists_isPerfPair_cupRight (hasFrames_of_isLocallyFreeOfRank hE) _ _ f _ _⟩

end ClassicalLanglands.CurveBridge

end
