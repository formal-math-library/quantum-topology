/-
A nonzero Casson–Gordon signature invariant of the trefoil.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.EmptyMatrix
import Canon.Lemmas.CassonGordon.Trefoil.CopiesPair
import Canon.Lemmas.CassonGordon.Trefoil.CoverCharacter
import Canon.Lemmas.CassonGordon.Trefoil.Signature
import Canon.Lemmas.CassonGordon.Trefoil.SurgerySign
import Canon.Lemmas.CassonGordon.Uniqueness.Main

/-!
# A nonzero signature invariant

The double cover of the trefoil has a character of order three all of whose signature invariants
are `-2/3`: three copies of its zero surgery bound a manifold with empty twisted intersection
matrix and signature two.

## Main results

* `Knot.CassonGordon.Hex.exists_isCassonGordonSignature_iff`.
-/

open Set Function Topology AlgebraicTopology SingularHomology
open scoped Manifold ContDiff LaurentPolynomial
open Manifold (FlatTorus)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- **The signature invariants of the trefoil**: all `-2/3`, for a character of order three. -/
theorem exists_isCassonGordonSignature_iff :
    ∃ (o : Manifold.Orientation (𝓡 3) Cover) (χ : integralH1 Cover →+ ZMod 3),
      IsSmoothCyclicBranchedCover 2 knot o coverProj ∧ χ ≠ 0 ∧
      ∀ ζ σ, IsCassonGordonSignature knot o coverProj χ ζ σ ↔ σ = -2 / 3 := by
  obtain ⟨o, h⟩ := cutOut.exists_isSmoothCyclicBranchedCover_proj 2
  obtain ⟨oN, hN⟩ := exists_orientation_bundle
  obtain ⟨oX, hX, hinv⟩ := exists_orientation_closed
  obtain ⟨oV, hV⟩ := exists_orientation_filling hinv
  obtain ⟨μ, e, hμ, he, hμ0, hμe⟩ := exists_surgeryModel h hN
  obtain ⟨χ, hχ0, hχ⟩ := exists_coverCharacter h hμ hμ0
  obtain ⟨cs, hm, oW, z, hP, hA, hv, -, hpres, hbd⟩ :=
    exists_boundingPair (preservesAt_fillingGerm hX hV hN) hμ (e := e) (by rw [hμe, he]) χ hχ
  obtain ⟨-, hc, hz, -⟩ := id hA
  have hsW := isSignature_fillingPiece hX hinv hV hv hpres hbd hz
  have hval : ∀ ζ, IsCassonGordonSignature knot o coverProj χ ζ (-2 / 3) := fun ζ =>
    ⟨FillingPiece, _, cs, hm, oW, 3, z, _, 0, 0, 2, hP, hA, hsW, by
      simpa using isDefect_empty ζ 3 2⟩
  refine ⟨o, χ, h, hχ0, fun ζ σ => ⟨fun hσ => ?_, fun hσ => hσ ▸ hval ζ⟩⟩
  exact IsCassonGordonSignature.unique Nat.prime_two.isPrimePow h hσ (hval ζ)

end Knot.CassonGordon.Hex

end
