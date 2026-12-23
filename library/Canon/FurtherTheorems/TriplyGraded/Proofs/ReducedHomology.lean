/-
Proof that the triply graded homology of a braid word is its reduced homology, up to regrading.
-/
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Regrading
import Canon.FurtherTheorems.TriplyGraded.Statements

/-!
# Proof that triply graded homology agrees with the reduced homology of Khovanov and Rozansky

The value at `a = 0` maps the reduced cube of factorizations of a closed braid to the Hochschild
chains of a model of its Rouquier complex.  This map induces an isomorphism of the triply graded
homologies, which changes the tridegrees by one involution and one shift for all braid words.
-/

namespace FurtherTheorems.TriplyGraded

/-- **Triply graded homology agrees with the reduced homology of Khovanov and Rozansky**, proved.

Route: as in the source, the value at `a = 0` turns the factorizations into Koszul complexes, the
Koszul pairs that do not close the braid come from a regular sequence, and the others give the
Hochschild homology of the bimodules of the resolutions
(`FurtherTheorems.TriplyGraded.exists_outerChains`). Departure: the source finds two copies of the
reduced homology at `a = 0`; here the value at `a = 0`, followed by the map of Koszul complexes that
divides out the sum of the variables, maps the reduced cube to the Hochschild chains over the
differences. Its kernel is acyclic in every tridegree
(`FurtherTheorems.TriplyGraded.exists_mem_piece_dFactorization_eq`), so that it induces the isomorphism
(`FurtherTheorems.TriplyGraded.nonempty_graded_linearEquiv_iterHomology`). The passage from the
variables to their differences, which the source only mentions, is made on a model of the Rouquier
complex (`FurtherTheorems.TriplyGraded.htpyEquiv_rouquierCartan_diffModel`). All braid words have the
same regrading (`FurtherTheorems.TriplyGraded.regrading`) and the same shift, `(-1, 1, 0)`
(`FurtherTheorems.TriplyGraded.nonempty_linearEquiv_regrading`). -/
theorem nonempty_tripleHomology_equiv_reducedHomology_proved :
    ∃ r : ℤ × ℤ × ℤ ≃+ ℤ × ℤ × ℤ, ∀ {m : ℕ} (_ : 1 ≤ m) (σ : List (Fin (m - 1) × Bool)),
      ∃ s : ℤ × ℤ × ℤ, ∀ d : ℤ × ℤ × ℤ,
        Nonempty (Soergel.tripleHomology (rouquierComplex m σ) d.1 d.2.1 d.2.2 ≃ₗ[ℚ]
          reducedHomology m σ (r d + s).1 (r d + s).2.1 (r d + s).2.2) :=
  ⟨regrading, fun hm σ => ⟨(-1, 1, 0), nonempty_linearEquiv_regrading hm σ⟩⟩

end FurtherTheorems.TriplyGraded
