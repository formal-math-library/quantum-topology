import Canon.AlgebraicGeometry.SheafTheory.NaiveKoszul

/-!
# Naive Koszul duality

The tensor product with the field `k` takes modules over `S^♮ = k[x]` to modules over the Koszul
dual algebra `Λ = k[y]`.

## Main definitions

* `CategoryTheory.NaiveKoszulDuality k`: this functor between the derived categories, with a right
  adjoint.
-/

universe u

open ComplementaryLemmas.KoszulLine

namespace CategoryTheory

/-- The *naive Koszul duality* between the algebras `S^♮ = k[x]`, with `x` in cohomological degree
`2`, and `Λ = k[y]`, with `y` in cohomological degree `-1`: the functor `- ⊗_{S^♮} k` from the
derived category of `S^♮`-modules to that of `Λ`-modules and a right adjoint of it, which is the
functor `Hom_Λ(k, -)` up to a unique isomorphism.

They exchange `k` with `Λ[-1]` and `S^♮` with `k`, but they are not inverse equivalences.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, equation (A.1).
Catalogue: rt-con-naive-koszul-duality-functors-between-s-mod-mod. -/
structure NaiveKoszulDuality (k : Type u) [Field k] where
  /-- The functor `Hom_Λ(k, -)`. -/
  homAug : Derived (exteriorAlgebra k) ⥤ Derived (polynomialAlgebra k)
  /-- The adjunction `- ⊗_{S^♮} k ⊣ Hom_Λ(k, -)`. -/
  adj : tensorAug k ⊣ homAug

end CategoryTheory
