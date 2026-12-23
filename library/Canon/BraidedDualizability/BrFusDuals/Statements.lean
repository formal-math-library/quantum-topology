/-
Every presentation of the Morita 4-category of braided fusion categories has duals.
-/
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.PrTensor.Presentation
import Mathlib.Algebra.CharZero.Defs

/-!
# Every presented BrFus has duals

* `BraidedDualizability.exists_isBrFus_and_forall_hasDuals`: in every symmetric monoidal
  complete 4-fold Segal space presented as `BrFus`, in whatever universe, every object has a dual
  and every j-morphism has both adjoints for `j = 1, 2, 3`.
-/

namespace BraidedDualizability

open CategoryTheory HigherCat PrTensor

universe v u

/-- Let `k` be a field of characteristic zero. There is a sub-4-category `BrFus` of the
symmetric monoidal Morita 4-category `BrTens` of braided tensor categories over `k`, closed
under the monoidal product and under composition at each level, whose cells are the braided
fusion categories, the multifusion central algebras, the finite semisimple centered bimodule
categories, the centered bimodule functors that preserve compact objects and the bimodule
transformations between these. In every symmetric monoidal complete 4-fold Segal space
presented as `BrFus`, its spaces in a universe `v` that need not be that of `k`, every object
has a dual and every j-morphism has a left adjoint and a right adjoint for `j = 1, 2, 3`.

Catalogue: qt-thm-w-step-every-presented-brfus-has-duals

Convention: BrFus is given by its cells: a presentation is essentially surjective on cells, bijective on classes of top morphisms and matches identities, composites and products, coherence being the space's own; the claim is for every presented space; that one exists is not part of this result -/
theorem exists_isBrFus_and_forall_hasDuals (k : Type u) [Field k] [CharZero k] :
    ∃ S : SubBrTens k, S.IsBrFus ∧
      ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4, IsSymmetricMonoidalComplete B →
        Nonempty (BrTensPresentation S B) → HasDuals B :=
  sorry

end BraidedDualizability
