import Canon.FurtherTheorems.TriplyGraded
import Canon.Soergel.HochschildHomology

/-!
# Triply graded homology agrees with the reduced homology of Khovanov and Rozansky

Statement of Khovanov's theorem that the Hochschild homology of the Rouquier complex of a braid word
is the reduced triply graded homology that Khovanov and Rozansky built from matrix factorizations.
-/

namespace FurtherTheorems.TriplyGraded

/-- **Triply graded homology agrees with the reduced homology of Khovanov and Rozansky.** For every
braid word `σ` on `m ≥ 1` strands, the triply graded homology `HHH(σ)`, the cohomology of the complex
of the Hochschild homologies of the terms of the Rouquier complex of Soergel bimodules of `σ`, and
the reduced homology `H̄(σ)` of Khovanov and Rozansky are isomorphic triply graded vector spaces up
to regrading. One automorphism `r` of the group `ℤ³` compares the gradings of the two theories, and
every word `σ` has an overall shift `s`: the part of `HHH(σ)` of every tridegree `d`, made up of the
Hochschild, the polynomial and the cohomological degree, is isomorphic to the part of `H̄(σ)` of
tridegree `r d + s`.

The change of the gradings is the one of the source, on pages 9 and 10. `H̄` is shifted by
`(-1, 1, 0)`; up to this shift, the first degree is minus the Hochschild degree, the second is the
degree by the variables minus the Hochschild degree, and the third degrees agree. The degree by the
variables is `q + 2 * i` here, since `q` leaves out the degrees of the `i` Koszul generators.

Catalogue: qt-thm-w-part-khovanov-rozansky-2 -/
theorem nonempty_tripleHomology_equiv_reducedHomology :
    ∃ r : ℤ × ℤ × ℤ ≃+ ℤ × ℤ × ℤ, ∀ {m : ℕ} (_ : 1 ≤ m) (σ : List (Fin (m - 1) × Bool)),
      ∃ s : ℤ × ℤ × ℤ, ∀ d : ℤ × ℤ × ℤ,
        Nonempty (Soergel.tripleHomology (rouquierComplex m σ) d.1 d.2.1 d.2.2 ≃ₗ[ℚ]
          reducedHomology m σ (r d + s).1 (r d + s).2.1 (r d + s).2.2) :=
  sorry

end FurtherTheorems.TriplyGraded
