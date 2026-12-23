import Canon.Bordism.Higher.BordFrGamma
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.HigherCat.InftyNCat

/-!
# The category of framed bordisms among the complete n-fold Segal spaces

The framed bordisms have a replacement by Kan complexes with a completion at every value. The
completion takes its values in the category of complete `n`-fold Segal spaces, so it is a
symmetric monoidal `(∞, n)`-category of framed bordisms formed there.

## Main results

* `CobordismGeneral.Models.exists_isFramedBordismCategory`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral.Models

/-- The symmetric monoidal `(∞, n)`-category of framed bordisms exists in every universe, as a
functor from Segal's category to complete `n`-fold Segal spaces. -/
theorem exists_isFramedBordismCategory (n : ℕ) :
    ∃ (B : SegalGamma ⥤ InftyNCat.{u} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u, 0} ⟶
        B ⋙ ObjectProperty.ι _), IsFramedBordismCategory k := by
  obtain ⟨P, B, j, i, hj, hi⟩ := exists_isCompletion_pBordFrGamma_ulift.{u} n
  exact ⟨ObjectProperty.lift _ B fun m => (hi m).2.1, j ≫ i, P, j, i, rfl, hj, hi⟩

end CobordismGeneral.Models
