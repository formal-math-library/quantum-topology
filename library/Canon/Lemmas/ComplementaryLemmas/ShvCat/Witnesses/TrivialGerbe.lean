import Canon.AlgebraicGeometry.Stack.TwoFourierMukai.Sanity

/-!
# The 2-Fourier–Mukai transform of the trivial gerbe

## Main results

* `ComplementaryLemmas.GmGerbe.exists_isOfTwoFourierMukaiType_point`: on the product of two points the
  trivial gerbe is of 2-Fourier–Mukai type.
-/

universe u

open DerivedGeometry.Prestack InfinityCat

/-- **The trivial gerbe on the product of two points is of 2-Fourier–Mukai type,** if modules over
algebras among presentable infinity-categories have a tensor product. -/
theorem ComplementaryLemmas.GmGerbe.exists_isOfTwoFourierMukaiType_point {k : Type u} [CommRing k]
    (Q : ModuleFunctor k) [IsSymmetricMonoidal PrLTensor.proj.{u, u + 1}]
    (hM : IsCoCartesianFamily (commutativeModules.proj PrLTensor.proj.{u, u + 1})) :
    ∃ G : GmGerbe Q (prod (point k) (point k)), G.IsOfTwoFourierMukaiType :=
  TwoFourierMukaiSanity.exists_isOfTwoFourierMukaiType hM
