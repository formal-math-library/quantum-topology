import Canon.Lemmas.ComplementaryLemmas.ShvCat.Proofs.ModuleFunctor
import Canon.Lemmas.ComplementaryLemmas.ShvCat.Witnesses.TrivialGerbe
import Canon.Lemmas.FurtherNotions.Proofs.LinearPresentable.Centre

/-!
# Gerbes of 2-Fourier–Mukai type exist

The presentable infinity-categories with an action of a commutative algebra have a tensor product,
and the functor that takes an algebra to its modules exists.  So the examples of sheaves of
categories and of gerbes need no assumption.

## Main results

* `ComplementaryLemmas.isCoCartesianFamily_commutativeModules`: the tensor product over each algebra.
* `ComplementaryLemmas.exists_isOfTwoFourierMukaiType`: a gerbe of 2-Fourier–Mukai type.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open DerivedGeometry.Prestack FurtherTheory FieldTheoryResults.SurfaceTFT FurtherNotions.LinearPresentable

namespace ComplementaryLemmas

/-- The modules over commutative algebras among presentable infinity-categories form a family of
symmetric monoidal infinity-categories. -/
theorem isCoCartesianFamily_commutativeModules :
    IsCoCartesianFamily (commutativeModules.proj PrLTensor.proj.{u, u + 1}) :=
  have := isSymmetricMonoidal_prLTensor.{u}
  ⟨commutativeModules.isCoCartesianFibration_proj_of_transports hasTransports_prLTensor.{u},
    fun A => (isSymmetricMonoidal_of_isPullback_iff (commutativeModulesOver.isPullback_proj _ A)
      (isPullback_familyFibre _ A)).1 (isSymmetricMonoidal A)⟩

/-- **Over every commutative ring there is a gerbe of 2-Fourier–Mukai type,** the trivial one on
the product of two points. -/
theorem exists_isOfTwoFourierMukaiType (k : Type u) [CommRing k] :
    ∃ (Q : ModuleFunctor k) (G : GmGerbe Q (prod (point k) (point k))),
      G.IsOfTwoFourierMukaiType := by
  have := isSymmetricMonoidal_prLTensor.{u}
  obtain ⟨Q⟩ := nonempty_moduleFunctor k
  exact ⟨Q, GmGerbe.exists_isOfTwoFourierMukaiType_point Q isCoCartesianFamily_commutativeModules⟩

end ComplementaryLemmas
