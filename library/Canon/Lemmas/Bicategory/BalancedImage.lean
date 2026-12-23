/-
The image of a balanced pseudomonoid under a symmetric monoidal homomorphism.
-/
import Canon.Lemmas.Bicategory.PseudomonoidImageBalance
import Canon.Lemmas.Bicategory.PseudomonoidImageHexagon
import Canon.Lemmas.Bicategory.PseudomonoidImageTriangle

/-!
# The image of a balanced pseudomonoid

The images of the cells of a balanced pseudomonoid under a symmetric monoidal homomorphism satisfy
its equations, so they form a balanced pseudomonoid again.

* `CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism.mapBalanced`: this balanced pseudomonoid.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace CategoryTheory.Bicategory

/-- The image of a balanced pseudomonoid under a symmetric monoidal homomorphism. -/
def SymmetricMonoidalHomomorphism.mapBalanced {M : SymMonBicat.{w₁, v₁, u₁}}
    {M' : SymMonBicat.{w₂, v₂, u₂}} (H : SymmetricMonoidalHomomorphism M M')
    (P : BalancedPseudomonoid M) : BalancedPseudomonoid M' where
  carrier := H.obj P.carrier
  mul := H.mapMul P.toPseudomonoid
  one := H.mapOne P.toPseudomonoid
  assoc := H.mapAssoc P.toPseudomonoid
  leftUnit := H.mapLeftUnit P.toPseudomonoid
  rightUnit := H.mapRightUnit P.toPseudomonoid
  pentagon := H.toMonoidalHomomorphism.pentagonLaw_image P.toPseudomonoid
  triangle := H.toMonoidalHomomorphism.triangleLaw_image P.toPseudomonoid
  braid := H.mapBraid P.braid
  twist := H.mapTwist P.twist
  hexagon := H.toBraidedMonoidalHomomorphism.hexagonLaw_image P.toPseudomonoid P.braid P.hexagon
  hexagon' := H.toBraidedMonoidalHomomorphism.hexagonLaw'_image P.toPseudomonoid P.braid P.hexagon'
  balance := H.balanceLaw_image P.braid P.twist P.balance
  twist_one := twistUnitLaw_image H.toPseudofunctor H.ι.hom P.twist_one

end CategoryTheory.Bicategory
