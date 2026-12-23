/-
The Morita 4-category of braided tensor categories exists.
-/
import Canon.HigherCat.GammaComplete
import Canon.PrTensor.Presentation

/-!
# BrTens exists

* `BraidedDualizability.exists_brTens`: a symmetric monoidal complete 4-fold Segal space
  presented as the Morita 4-category `BrTens` of braided tensor categories exists.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor

universe u

/-- Let `k` be a field. The Morita 4-category `BrTens` of braided tensor categories over `k`
exists as a symmetric monoidal (∞,4)-category: there is a symmetric monoidal complete 4-fold
Segal space presented as `BrTens`, so that up to equivalence its objects are all braided tensor
categories, its 1-morphisms the central algebras, its 2-morphisms the centered bimodule
categories, its 3-morphisms the centered bimodule functors and its 4-morphisms the bimodule
transformations, with the Deligne–Kelly product as monoidal product, relative Deligne–Kelly
products as composites of 1- and 2-morphisms, and composition of functors and transformations.
The spaces live in the universe above that of `k`, the categories being large.

Catalogue: qt-thm-w-step-brtens-exists

Convention: BrTens is given by its cells: a presentation is essentially surjective on cells, bijective on classes of top morphisms and matches identities, composites and products, coherence being the space's own

See more: brochier-jordan-snyder-dualizability p.8 -/
theorem exists_brTens (k : Type u) [Field k] :
    ∃ A : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 4,
      IsSymmetricMonoidalComplete A ∧ Nonempty (BrTensPresentation (⊤ : SubBrTens k) A) :=
  sorry

end BraidedDualizability
