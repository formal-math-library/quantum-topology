import Canon.Bordism.Higher.BordGamma
import Canon.Bordism.Higher.Completion.Proofs
import Canon.Lemmas.HigherCat.LoopGammaMonoidal

/-!
# Bordism categories and their loopings as sources of ordinary field theories

There is a bordism category for every number of directions up to the dimension, and every one is
symmetric monoidal; so are, by `HigherCat.IsSymmetricMonoidal.loopGamma`, their loopings down to
one direction.

## Main results

* `HigherBord.nonempty_bordGamma`, `HigherBord.BordGamma.isSymmetricMonoidal_obj`
-/

open CategoryTheory

namespace HigherBord

open HigherCat

/-- There is a bordism category for every number of directions up to the dimension. -/
theorem nonempty_bordGamma {n d : ℕ} (hd : d ≤ n) : Nonempty (BordGamma n d) :=
  let ⟨B, k, hk⟩ := ((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).1 d hd).2.2.2.1
  ⟨⟨B, k, hk⟩⟩

/-- The bordism categories are symmetric monoidal. -/
theorem BordGamma.isSymmetricMonoidal_obj {n d : ℕ} (hd : d ≤ n) (A : BordGamma n d) :
    IsSymmetricMonoidal A.obj :=
  (((isSymmetricMonoidal_of_isCompletion_pBordGamma_proved n).1 d hd).2.2.2.2 A.obj A.incl
    A.isCompletion).1

end HigherBord
