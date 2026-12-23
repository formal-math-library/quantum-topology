/-
The balanced pseudomonoid of a balanced braided linear category.
-/
import Canon.Lemmas.DelignePseudomonoid.BalanceLaw
import Canon.Lemmas.DelignePseudomonoid.HexagonLaw
import Canon.Lemmas.DelignePseudomonoid.HexagonLawInverse
import Canon.Lemmas.DelignePseudomonoid.PentagonLaw
import Canon.Lemmas.DelignePseudomonoid.TriangleLaw
import Canon.TensorCat.Ribbon

/-!
# The balanced pseudomonoid of a balanced category

* `DeligneSymMonBicat.BraidedCells.balancedPseudomonoid`: the cells of a braided category with
  a twist form a balanced pseudomonoid of `LinCat^ss_k`.
* `DeligneSymMonBicat.twistCell`: an automorphism of the identity functor as a 2-cell.
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)

/-- An automorphism of the identity functor, as an invertible 2-cell on the identity of `A`. -/
def twistCell (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier) : 𝟙 A ≅ 𝟙 A :=
  Hom.isoMk (F := 𝟙 A) (G := 𝟙 A) θ

/-- The cells of a braided category with a twist form a balanced pseudomonoid. -/
def BraidedCells.balancedPseudomonoid : BalancedPseudomonoid V.toSymMonBicat where
  carrier := A
  mul := K.m
  one := K.e
  assoc := K.α
  leftUnit := K.l
  rightUnit := K.r
  pentagon := K.pentagonLaw
  triangle := K.triangleLaw
  braid := K.c
  twist := twistCell θ
  hexagon := K.hexagonLaw
  hexagon' := K.hexagonLaw'
  balance := K.balanceLaw (twistCell θ) fun x y => hθ x y
  twist_one := K.twistUnitLaw (twistCell θ) fun x y => hθ x y

end CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
