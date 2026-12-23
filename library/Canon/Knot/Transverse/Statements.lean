import Canon.Knot.Transverse
import Canon.Knot.Transverse.BraidAxis
import Canon.Braid.PositiveStabilisation
import Canon.Braid.ExponentSum

/-!
# Transverse links and closed braids: statements

Bennequin's transverse Alexander theorem, the transverse Markov theorem of Orevkov–Shevchishin and
Wrinkle, and the self-linking number of a transverse closed braid.
-/

open scoped Manifold

namespace Knot.Link

/-- Bennequin's theorem: every transverse link in the standard contact `ℝ³` is transversely
isotopic to a transverse link that is a closed braid about the `z`-axis.

Catalogue: qt-thm-w-bennequin-s-transverse-alexander-theorem
First proved or stated (we believe): Bennequin (1983), Entrelacements et équations de Pfaff. -/
theorem exists_transverselyIsotopic_isClosedBraidAboutAxis {m : ℕ} (L : Link (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) m)
    (hL : L.IsTransverse) :
    ∃ X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      X.IsTransverse ∧ X.IsClosedBraidAboutAxis ∧ L.TransverselyIsotopic X := sorry

/-- The transverse Markov theorem: let `X` and `X'` be closed braids about the `z`-axis that are
transverse links, representing the braids `β ∈ B_n` and `β' ∈ B_m`.  They are transversely
isotopic (in particular they have equally many components) if and only if `β'` is reached from
`β` by conjugations, positive stabilisations and positive destabilisations.

Catalogue: qt-thm-w-transverse-markov-theorem
First proved or stated (we believe): Orevkov, Shevchishin (2001), Markov theorem for transversal links (preprint, published 2003); Wrinkle (2002), The Markov theorem for transverse knots (independent proof, stated for knots). -/
theorem transverselyIsotopic_iff_positiveMarkovEquiv {n m k k' : ℕ} (β : Braid.BraidGroup n)
    (β' : Braid.BraidGroup m) (X : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (X' : Link (𝓡 3)
        (EuclideanSpace ℝ (Fin 3)) k')
    (hX : X.IsTransverse) (hX' : X'.IsTransverse) (hβ : X.RepresentsBraid β)
    (hβ' : X'.RepresentsBraid β') :
    (∃ h : k = k', (h ▸ X).TransverselyIsotopic X') ↔
      Braid.PositiveMarkovEquiv ⟨n, β⟩ ⟨m, β'⟩ := sorry

/-- The self-linking number of a transverse link that is a closed braid about the `z`-axis,
representing a braid `β` on `n` strands of exponent sum `w`, is `w - n`.

Catalogue: qt-thm-w-self-linking-number-of-a-transverse-closed-braid
First proved or stated (we believe): Bennequin (1983), Entrelacements et équations de Pfaff. -/
theorem isTransverseSelfLinkingNumber_exponentSum_sub {m n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (β : Braid.BraidGroup n) (hL : L.IsTransverse) (hβ : L.RepresentsBraid β) :
    L.IsTransverseSelfLinkingNumber
      (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) - n) := sorry

end Knot.Link
