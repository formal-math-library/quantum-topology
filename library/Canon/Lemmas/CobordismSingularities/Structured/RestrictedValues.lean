import Canon.Bordism.Higher.BoundaryTheory
import Canon.CobordismSingularities.Structured.Datum
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# The values of restricted functors

A symmetric monoidal functor restricted along a natural transformation has at a cell the value
at the image of the cell; the identity, restricted to the bordisms of the shorter datum, has the
included bordisms as its values.

## Main results

* `HigherCat.symmMonoidalFun.evalAt_precomp_image`
* `CobordismSingularities.StructuredSingularityDatum.evalAt_inclusion_id`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

variable {n : ℕ}

/-- Evaluation after restriction is evaluation at the image. -/
theorem symmMonoidalFun.precomp_evalAt_image
    {A A' C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (j : A' ⟶ A)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (b : ((A'.obj d.1).obj d.2) _⦋0⦌) :
    (symmMonoidalFun.precomp j C).app (op (zeroIndex n)) ≫
      coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A') (G := Functor.uncurry.obj C) d b =
      coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d
        (((j.app d.1).app d.2).app (op ⦋0⦌) b) :=
  (coherentNat.precomp_evalAt (F' := Functor.uncurry.obj A' ⊗
    (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj (zeroIndex n))) _ _ _).trans rfl

/-- The value of a restricted functor is the value at the image. -/
theorem symmMonoidalFun.evalAt_precomp_image
    {A A' C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (j : A' ⟶ A)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (b : ((A'.obj d.1).obj d.2) _⦋0⦌)
    (Z : (symmMonoidalFun A C).core _⦋0⦌) :
    (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A') (G := Functor.uncurry.obj C) d b).app (op ⦋0⦌)
        (((symmMonoidalFun.precomp j C).app (op (zeroIndex n))).app (op ⦋0⦌) Z) =
      (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d
        (((j.app d.1).app d.2).app (op ⦋0⦌) b)).app (op ⦋0⦌) Z :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (symmMonoidalFun.precomp_evalAt_image j d b) (op ⦋0⦌)) Z

/-- The value of the functor of a natural transformation is its value. -/
theorem symmMonoidalFun.evalAt_ofNatTrans_app
    {A C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (F : A ⟶ C)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (b : ((A.obj d.1).obj d.2) _⦋0⦌) :
    (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C) d b).app (op ⦋0⦌)
        (symmMonoidalFun.ofNatTrans F) =
      ((F.app d.1).app d.2).app (op ⦋0⦌) b :=
  coherentNat.evalAt_ofNatTrans _ _ _

end HigherCat

namespace CobordismSingularities

open HigherBord HigherCat

/-- A restricted identity has the included bordisms as its values. -/
theorem StructuredSingularityDatum.evalAt_inclusion_id {n k : ℕ}
    (X : StructuredSingularityDatum n (k + 1))
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (b : ((X.below.bord.obj d.1).obj d.2) _⦋0⦌) :
    (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ)
        (F := Functor.uncurry.obj X.below.bord) (G := Functor.uncurry.obj X.bord) d b).app (op ⦋0⦌)
        (((symmMonoidalFun.precomp X.inclusion X.bord).app (op (zeroIndex n))).app (op ⦋0⦌)
          (symmMonoidalFun.ofNatTrans (𝟙 X.bord))) =
      ((X.inclusion.app d.1).app d.2).app (op ⦋0⦌) b :=
  (symmMonoidalFun.evalAt_precomp_image X.inclusion d b _).trans
    (symmMonoidalFun.evalAt_ofNatTrans_app (𝟙 X.bord) d _)

end CobordismSingularities
