/-
The Morita 4-category of braided fusion categories exists.
-/
import Canon.HigherCat.GammaComplete
import Canon.PrTensor.Presentation
import Mathlib.Algebra.CharZero.Defs

/-!
# BrFus exists

* `BraidedDualizability.exists_brFus`: in characteristic zero the sub-4-category `BrFus` of
  `BrTens` exists, and so does a symmetric monoidal complete 4-fold Segal space presented as it.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor

universe u

/-- Let `k` be a field of characteristic zero. There is a sub-4-category `BrFus` of the symmetric
monoidal Morita 4-category `BrTens` of braided tensor categories over `k`, which contains the
unit and the identities and is closed under the monoidal product and under composition at each
level, whose objects are the braided fusion categories, whose 1-morphisms are the multifusion
central algebras, whose 2-morphisms are the finite semisimple centered bimodule categories,
whose 3-morphisms are the centered bimodule functors that preserve compact objects and whose
4-morphisms are all bimodule transformations between these; and it exists as a symmetric
monoidal (∞,4)-category: there is a symmetric monoidal complete 4-fold Segal space presented
as `BrFus`, in the universe of `k`.

Catalogue: qt-thm-w-step-brfus-exists

Convention: BrFus is given by its cells: a presentation is essentially surjective on cells, bijective on classes of top morphisms and matches identities, composites and products, coherence being the space's own

See more: brochier-jordan-snyder-dualizability p.7 -/
theorem exists_brFus (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      ∃ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 4,
        IsSymmetricMonoidalComplete B ∧ Nonempty (BrTensPresentation S B) :=
  sorry

end BraidedDualizability
