import Canon.Lemmas.BraidedDualizability.BopDual.Cells
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair

/-!
# The product of two objects as an algebra between them

For a product `W` of `X` and `Y.bop` the tensor category `W` is an `X`–`Y`-central algebra by
its braiding, and every `X`–`Y`-central algebra receives a monoidal functor from it.

* `BraidedDualizability.TwoCells.productAlg`: the central algebra.
* `BraidedDualizability.TwoCells.one_productAlg`: in `BrFus` it is a 1-morphism.
* `BraidedDualizability.TwoCells.nonempty_pairExtension_productAlg`: the functor from it to a
  central algebra, over the central functor of pairs.
-/

universe u

namespace BraidedDualizability.TwoCells

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {X Y W : BrTensCat k} (π : BrTensCat.Product X Y.bop W)

/-- A product of `X` and `Y.bop` as an `X`–`Y`-central algebra, by its braiding. -/
@[reducible]
noncomputable def productAlg : CentralAlg X Y where
  toTensCat := W.toTensCat
  functor := π.functor ⋙ Center.ofBraided W.carrier
  monoidal := (inferInstance : (π.functor ⋙ Center.ofBraided W.carrier).Monoidal)
  isProdBraided x x' y y' := Center.ext _ _ <| by
    have h := π.isProdBraided x x' y y'
    change (𝟙 _ ≫ Functor.LaxMonoidal.μ π.functor (x, y) (x', y')) ≫
        π.functor.map (Prod.mkHom (β_ x x').hom (β_ y y').hom) =
      (β_ (π.functor.obj (x, y)) (π.functor.obj (x', y'))).hom ≫
        (𝟙 _ ≫ Functor.LaxMonoidal.μ π.functor (x', y') (x, y))
    simpa using h
  isCocontinuousBilinear := π.isDeligneKellyProduct.isCocontinuousBilinear

/-- In `BrFus` the product of two objects is a 1-morphism between them. -/
theorem one_productAlg {S : SubBrTens k} (hS : S.IsBrFus) (hX : S.obj X) (hY : S.obj Y) :
    S.one (productAlg π) :=
  one_of_toTensCat_eq hS (S.obj_product π hX (obj_bop_of_isBrFus hS hY)) hX hY rfl

/-- The central functor of a central algebra extends to the product. -/
theorem nonempty_pairExtension_productAlg (C : CentralAlg X Y) :
    Nonempty (PairExtension π C.functor) :=
  nonempty_pairExtension π C.functor C.isProdBraided C.isCocontinuousBilinear

end BraidedDualizability.TwoCells
