/-
The self-linking number of a transverse link, read off from a closed braid.
-/
import Canon.Knot.Transverse.Proofs
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Knot.Transverse.SelfLinkingIsotopy

/-!
# The self-linking number by closed braids

Every transverse link is transversely isotopic to a closed braid about the `z`-axis, and its
self-linking number is the exponent sum of the braid less the number of strands.

* `Checks.TransverseSelfLinking.isTransverseSelfLinkingNumber_iff`: these numbers are the
  self-linking numbers of the transverse link.
-/

open scoped Manifold

namespace Checks.TransverseSelfLinking

open Knot Knot.Link

/-- **The self-linking number by closed braids.**  An integer is the self-linking number of a
transverse link exactly when it is `n₊ - n₋ - b` for a closed braid with `b` strands, `n₊` positive
and `n₋` negative crossings that is transversely isotopic to the link. -/
theorem isTransverseSelfLinkingNumber_iff {m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsTransverse) {z : ℤ} :
    L.IsTransverseSelfLinkingNumber z ↔
      ∃ (b : ℕ) (β : Braid.BraidGroup b) (X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        X.IsTransverse ∧ X.RepresentsBraid β ∧ L.TransverselyIsotopic X ∧
          z = Multiplicative.toAdd (Braid.BraidGroup.exponentSum b β) - b := by
  constructor
  · intro hz
    obtain ⟨X, hX, hbraid, hLX⟩ := exists_transverselyIsotopic_isClosedBraidAboutAxis_proved L hL
    obtain ⟨b, w, C, hC, F, hF, h0, h1, hP⟩ :=
      Braid.IsBraided.exists_isClosedBraid_joinedThrough hbraid
    have hβ : X.RepresentsBraid (Braid.BraidGroup.mk b (FreeGroup.mk w)) :=
      ⟨w, C, 1, F, rfl, hC, hF, h0, h1, hP⟩
    exact ⟨b, _, X, hX, hβ, hLX, hz.unique (hLX.isTransverseSelfLinkingNumber hL
      (isTransverseSelfLinkingNumber_exponentSum_sub_proved X _ hX hβ))⟩
  · rintro ⟨b, β, X, hX, hβ, hLX, rfl⟩
    exact hLX.isTransverseSelfLinkingNumber hL
      (isTransverseSelfLinkingNumber_exponentSum_sub_proved X β hX hβ)

end Checks.TransverseSelfLinking
