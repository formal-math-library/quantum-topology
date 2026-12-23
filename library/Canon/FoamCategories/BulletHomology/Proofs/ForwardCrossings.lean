/-
Both homologies of a diagram are those of one with forward crossings.
-/
import Canon.FoamCategories.FoamComplex.Proofs
import Canon.Lemmas.FoamCategories.Comparison.ForwardCrossings

/-!
# Both homologies for forward crossings

The dual foam homology and the coloured homology of a diagram are those of a diagram all of whose
crossings run forwards.

* `FoamCat.exists_forwardCrossings_homology`: the diagram.
-/

open CategoryTheory KacMoody Diagram.Layered

namespace FoamCat

/-- **The comparison of the two homologies reduces to diagrams with forward crossings.** -/
theorem exists_forwardCrossings_homology {n : ℕ} (hn : 2 ≤ n) (k : Type) [Field k] [CharZero k]
    (D : LinkDiagram n) :
    ∃ D' : LinkDiagram n,
      (∀ p x y over q, ((p, .cross x y over, q) : LinkLayer n) ∈ D'.1 →
        x.forward = true ∧ y.forward = true) ∧
      (∀ ε i j, Nonempty (colouredKRHomology k D' ε i j ≃ₗ[k] colouredKRHomology k D ε i j)) ∧
      ∃ s₀, ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
        (hΦ : IsFoamation n Φ) (i j : ℤ),
        Nonempty (dualFoamHomology (foamComplex hΦ D) i j ≅
          dualFoamHomology (foamComplex hΦ D') i j) := by
  obtain ⟨D', hD', hfwd, hsame⟩ := ColouredKR.exists_forwardCrossings D
  have hχ : ∀ a b positive t t', CrossingStep positive t t' →
      MarkedWeb.IsMorphism n
        (ColouredKR.crossingDifferential k n a b positive t t') 1 :=
    fun a b positive t t' h =>
      ((ColouredKR.isCrossingDifferential_crossingDifferential k n a b positive).1 t t' h).1
  obtain ⟨s₀, hs₀⟩ := (foamComplex_invariance_proved n hn k).2 D D' hD'
  exact ⟨D', hfwd, (hsame k _ hχ (ColouredKR.isTotalComplex_factors D' _ hχ)).2,
    s₀, fun s hs Φ hΦ i j => nonempty_dualFoamHomology_congr (hs₀ s hs Φ hΦ).2.1.some i j⟩

end FoamCat
