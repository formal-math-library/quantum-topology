/-
The Morita 3-category of tensor categories exists and is 1-dualizable.
-/
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.KDualizable
import Canon.PrTensor.Presentation

/-!
# Tens exists and is 1-dualizable

* `BraidedDualizability.exists_tens_and_isKDualizable_one`: a symmetric monoidal complete
  3-fold Segal space presented as `Tens` exists, and every such space is 1-dualizable.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor

universe u

/-- Let `k` be a field. The Morita 3-category `Tens` of tensor categories over `k` in the
presentable setting exists as a symmetric monoidal (∞,3)-category: there is a symmetric
monoidal complete 3-fold Segal space presented as `Tens`. In every such space every object
has a dual. The spaces live in the universe above that of `k`, the categories being large.

Catalogue: qt-thm-w-step-tens-exists-and-is-1-dualizable

Convention: Tens is given by its cells: a presentation is essentially surjective on cells, bijective on classes of top morphisms and matches identities, composites and products, coherence being the space's own; the claim is for every presented space; one is claimed to exist -/
theorem exists_tens_and_isKDualizable_one (k : Type u) [Field k] :
    (∃ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3,
        IsSymmetricMonoidalComplete T ∧ Nonempty (TensPresentation k T)) ∧
      ∀ T : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} 3, IsSymmetricMonoidalComplete T →
        Nonempty (TensPresentation k T) → IsKDualizable 1 T :=
  sorry

end BraidedDualizability
