/-
The square root of the dimension of the category of bimodules with crossings.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.TensorCat.Modular

/-!
# The preferred square root of the dimension of `C_A`

A special orbifold datum turns a square root of the dimension of the category `C` that it lives in
into one of the dimension of its category `C_A` of bimodules with crossings.

## Main definition

* `FurtherTheory.crossingSqrtDim D r`: the square root for `C_A` that belongs to `r`.
-/

universe w v u

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The square root `D_C / (φ⁴ tr(ψ⁴))` of the dimension of the category `C_A` of a special
orbifold datum, for a chosen square root `D_C` of the dimension of `C`.

See more: cmrss-reshetikhin-turaev-tqfts p.11
Convention: the source's datum is simple and `C` modular, and then `tr(ψ⁴)` is not `0`; the formula is kept for every datum, with the value `0` where `tr(ψ⁴) = 0`. -/
def crossingSqrtDim (D : DefectTQFT.SpecialOrbifoldDatum k θ)
    (r : { r : k // r ^ 2 = TensorCat.premodularDim k θ }) : k :=
  r / (((D.phi ^ 4 : kˣ) : k) *
    TensorCat.endScalar k
      (TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)))

end FurtherTheory

end
