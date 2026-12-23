import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Other.Proofs.HigherCategory.Quasicategory.Sifted

/-!
# A right fibration over a Kan complex is a Kan fibration

The opposite of a right fibration is a left fibration, so the statement follows from the one for
left fibrations.

## Main results

* `SSet.IsRightFibration_o.fibration_of_kanComplex`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The opposite of a right fibration is a left fibration. -/
theorem IsRightFibration_o.leftFibrations_op (hq : IsRightFibration_o q) :
    leftFibrations (opFunctor.map q) := by
  rintro _ _ _ ⟨i, hi⟩
  refine (opEquivalence.toAdjunction.hasLiftingProperty_iff _ q).1 ?_
  refine (HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i) q).2 ?_
  exact hq _ i.rev (by simpa [← Fin.rev_last] using Fin.rev_lt_rev.2 hi)

/-- A right fibration over a Kan complex is a Kan fibration. -/
theorem IsRightFibration_o.fibration_of_kanComplex [KanComplex B] (hq : IsRightFibration_o q) :
    Fibration q := by
  have : KanComplex B.op := InfinityCat.kanComplex_op
  have := leftFibrations.fibration_of_kanComplex hq.leftFibrations_op
  rw [modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have h := (opEquivalence.toAdjunction.hasLiftingProperty_iff _ q).2
    ((inferInstance : HasLiftingProperty
      (Λ[n + 1, i.rev] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι (opFunctor.map q)))
  have h' := (HasLiftingProperty.iff_of_arrow_iso_left (JoyalHorn.opHornArrowIso i.rev) q).1 h
  rwa [Fin.rev_rev] at h'

end SSet
