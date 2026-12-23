/-
The root of determinant bundles for the standard representation of the special linear group.
-/
import Canon.Lemmas.FurtherNotions.VacuumVerlinde.SlDatum
import Canon.Lemmas.QuantumRep.SemistableSections.SpecialLinearCell
import Canon.Lemmas.FurtherProofs.VerlindeGroup.LineBundle
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.RealSurface

/-!
# The line bundles on the stack of bundles with trivial determinant

On the stack of bundles of rank at least two with trivial determinant on a curve there is a root of
determinant bundles for the trace form of the standard representation, and every line bundle is a
power of it or the inverse of a power.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_isDeterminantRoot`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands HopfAlgebra LieAlgebra QuantumRep.SUn
open Module QuantumGroup FurtherProofs.VerlindeRow StackVerlinde.Bridge

namespace ComplementaryLemmas.SemistableModuli

/-- **The line bundles on the stack of bundles with trivial determinant** are the powers of one of
them, a root of determinant bundles for the standard representation, and their inverses. -/
theorem exists_isDeterminantRoot (n : ℕ) (X : Over (Spec (.of ℂ))) [IsSmoothProjectiveCurve X.hom] :
    ∃ L : StackModule (Bun.toBase (C := X)
        (G := (Spec (.of (SpecialLinearFunctions ℂ (n + 2)))).asOver (Spec (.of ℂ)))),
      FurtherNotions.IsDeterminantRoot X (specialLinearStandard (n + 2)).traceForm L ∧
        ∀ L' : StackModule (Bun.toBase (C := X)
          (G := (Spec (.of (SpecialLinearFunctions ℂ (n + 2)))).asOver (Spec (.of ℂ)))),
          L'.IsLineBundle → ∃ m : ℕ, Nonempty (L' ≅ L.tensorPow m) ∨
            Nonempty (L'.tensor (L.tensorPow m) ≅ L.tensorPow 0) := by
  have := SlCell.isSimple_pointDerivation n
  have := MainEquivalence.isDomain_specialLinearFunctions ℂ (n + 1)
  have : FiniteDimensional ℂ (PointDerivation ℂ (SpecialLinearFunctions ℂ (n + 2))) :=
    (SlCell.tangent (n + 2)).toLinearEquiv.finiteDimensional
  obtain ⟨x, t, ht⟩ := exists_isUniformizerAt X
  obtain ⟨V, _, _, ρ, v, hv⟩ := (SlCell.affineDatum n).exists_isIntegrable 1 ⟨0, by simp⟩
  have h₁ : (SlCell.affineDatum n).IsIntegrable ρ 0 v := by
    convert hv using 1
    funext i
    simp
  obtain ⟨g, hg⟩ := StableMappingClass.Moduli.exists_isOfType
    (CurveField.Complex.Surface (RationalFunctions X))
  have h₂ := CartanDatum.isFiniteType_typeA (n + 1)
  have h₃ := FurtherNotions.isIndecomposable_typeA n
  have hdim := (finrank_conformalBlocks_vacuum (SlCell.affineDatum n) h₂ h₃
    (fun i j => by
      rw [show (SlCell.affineDatum n).gen.A = CartanMatrix.A (n + 1) from
        (FurtherNotions.exists_slBasis n).choose_spec.choose_spec.1]
      exact ((CartanMatrix.A_isSymm (n + 1)).apply i j).symm)
    (funext fun i => (CartanDatum.typeA_comark (n + 1) i).symm) h₁ hg (pointInsertion ht)).2
  have hvac : curveVacua ht ρ ≠ ⊥ := fun h0 => Verlinde.number_ne_zero h₂ h₃ 1 g <| by
    rw [← hdim, ← (curveVacuaEquiv ht ρ).finrank_eq, h0, finrank_bot, Nat.cast_zero]
  obtain ⟨L, hL, -⟩ := FurtherProofs.VerlindeRow.exists_isDeterminantRoot (SlCell.datum n)
    SlCell.exists_lie_rootVector ht (SlCell.span_coroot n) h₁ hvac
  exact ⟨L, SlCell.affineDatum_form n ▸ hL, fun L' h =>
    hL.exists_iso_tensorPow (SlCell.span_coroot n) SlCell.exists_lie_rootVector h⟩

end ComplementaryLemmas.SemistableModuli

end
