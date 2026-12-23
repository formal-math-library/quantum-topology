import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.NewLeg
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.OldLeg
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Squeeze

/-!
# The two inputs at the births, unconditionally

Squeezing the families with charts oriented by the frames gives the deformations of the families
with a chart to those before the pair, and of those with two critical points in each member to
the models of their slots and parameters: the inputs of both comparisons at births.

## Main results

* `CobordismLow.Sites.isWeakEquivalence_homOfLE_starPart_minimum`,
  `isWeakEquivalence_homOfLE_starPart_birth`: the families with a chart deform to those before.
* `CobordismLow.Sites.isWeakEquivalence_pairReading_valueDirection`,
  `isWeakEquivalence_pairReading_valueSigns`: slot and parameters.
-/

open CategoryTheory Simplicial Opposite Canon HigherCat
open CobordismLow.DimensionTwo.Generation (minimumSub birthSub)

noncomputable section

namespace CobordismLow.Sites

variable {d : Local.Index 2}

/-- **Families with a chart of sign one deform to those with only minima.** -/
theorem isWeakEquivalence_homOfLE_starPart_minimum :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : starPart 1 d ⊓ minimumSub.set d ≤ starPart 1 d)) :=
  have ⟨_, _, _, _, h, hp, hq⟩ := exists_isSqueezing (starPart 1 d).ι fun _ x ↦ x.2
  h.isWeakEquivalence_homOfLE_minimum hp hq

/-- **Families with a chart of sign minus one deform to those of the data before the maxima.** -/
theorem isWeakEquivalence_homOfLE_starPart_birth :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (inf_le_left : starPart (-1) d ⊓ birthSub.set d ≤ starPart (-1) d)) :=
  have ⟨_, _, _, _, h, hp, hq⟩ := exists_isSqueezing (starPart (-1) d).ι fun _ x ↦ x.2
  h.isWeakEquivalence_homOfLE_birth hp hq

/-- **For sign one slot and directions are a weak equivalence.** -/
theorem isWeakEquivalence_pairReading_valueDirection :
    Canon.IsWeakEquivalence (pairReading valueDirection (d := d)) :=
  have ⟨_, _, _, _, h, hp, hq⟩ := exists_isSqueezing (pairPart 1 d).ι
    fun _ x ↦ ⟨pairChart x⟩
  h.isWeakEquivalence_valueDirection hp hq

/-- **For sign minus one slot and signs are a weak equivalence.** -/
theorem isWeakEquivalence_pairReading_valueSigns :
    Canon.IsWeakEquivalence (pairReading valueSigns (d := d)) :=
  have ⟨_, _, _, _, h, hp, hq⟩ := exists_isSqueezing (pairPart (-1) d).ι
    fun _ x ↦ ⟨pairChart x⟩
  h.isWeakEquivalence_valueSigns hp hq

end CobordismLow.Sites
