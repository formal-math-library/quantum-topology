/-
The slabs of the two-point drawing as two bends.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Pieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.TwoPointValue

/-!
# The slabs of the two-point drawing

A cup of `M` on the left, the first coupon, a cup of `U'` on the right, the second coupon and a cap
of `M` compose to the bend of the first morphism followed by that of the second.

## Main results

* `DefectTQFT.TwoPointDisc.slabs_eq_discComposite`: the composite.
-/

universe w v u

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple RibbonGraphB
open Autonomous Autonomous.WordCat
open TangleB TangleB.RibbonCat

noncomputable section

namespace DefectTQFT.TwoPointDisc

open DefectTQFT.FrobeniusNetwork

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The five slabs of the drawing compose to two bends. -/
theorem slabs_eq_bends (M N U U' : C) (f : M ⊗ U ⟶ N) (g : N ⊗ U' ⟶ M)
    (c : 𝟙_ C ⟶ (Mᘁ : C) ⊗ M) (c' : 𝟙_ C ⟶ U' ⊗ (U'ᘁ : C)) (e : (Mᘁ : C) ⊗ M ⟶ 𝟙_ C) :
    listWhiskerLeft signedObj [] ((appIso signedObj [] [(U, true)]).hom ≫
        (c ≫ (Mᘁ : C) ◁ (ρ_ M).inv : listObj signedObj [] ⟶
          listObj signedObj [(M, false), (M, true)]) ▷ listObj signedObj [(U, true)] ≫
          (appIso signedObj [(M, false), (M, true)] [(U, true)]).inv) ≫
      listWhiskerLeft signedObj [(M, false)] ((appIso signedObj [(M, true), (U, true)] []).hom ≫
        ((tensorListIso signedObj [(M, true), (U, true)]).inv ≫ f ≫
          (tensorListIso signedObj [(N, true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(N, true)] []).inv) ≫
      listWhiskerLeft signedObj [(M, false), (N, true)] ((appIso signedObj [] []).hom ≫
        (c' ≫ U' ◁ (ρ_ (U'ᘁ : C)).inv : listObj signedObj [] ⟶
          listObj signedObj [(U', true), (U', false)]) ▷ listObj signedObj [] ≫
          (appIso signedObj [(U', true), (U', false)] []).inv) ≫
      listWhiskerLeft signedObj [(M, false)]
        ((appIso signedObj [(N, true), (U', true)] [(U', false)]).hom ≫
        ((tensorListIso signedObj [(N, true), (U', true)]).inv ≫ g ≫
          (tensorListIso signedObj [(M, true)]).hom) ▷ listObj signedObj [(U', false)] ≫
          (appIso signedObj [(M, true)] [(U', false)]).inv) ≫
      listWhiskerLeft signedObj [] ((appIso signedObj [(M, false), (M, true)] [(U', false)]).hom ≫
        ((Mᘁ : C) ◁ (ρ_ M).hom ≫ e : listObj signedObj [(M, false), (M, true)] ⟶
          listObj signedObj []) ▷ listObj signedObj [(U', false)] ≫
          (appIso signedObj [] [(U', false)]).inv) =
    (ρ_ U).hom ≫ ((λ_ U).inv ≫ c ▷ U ≫ (α_ _ M U).hom ≫ (Mᘁ : C) ◁ f) ≫
      ((Mᘁ : C) ◁ ((ρ_ N).inv ≫ N ◁ c' ≫ (α_ N U' _).inv ≫ g ▷ (U'ᘁ : C)) ≫ (α_ _ M _).inv ≫
        e ▷ (U'ᘁ : C) ≫ (λ_ (U'ᘁ : C)).hom) ≫ (ρ_ (U'ᘁ : C)).inv := by
  dsimp [listWhiskerLeft, signedObj, valuationObj, tensorListIso, tensorListCons,
    Autonomous.appIso, List.map, Autonomous.listObj, tensorList]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
    Iso.symm_inv, Iso.refl_hom, Iso.refl_inv]
  monoidal

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- **The five slabs of the drawing** compose to the loop through two morphisms. -/
theorem slabs_eq_discComposite (M N U U' : C) (f : M ⊗ U ⟶ N) (g : N ⊗ U' ⟶ M) :
    listWhiskerLeft signedObj [] ((appIso signedObj [] [(U, true)]).hom ≫
        (valuation θ M).gen (.cup false) ▷ listObj signedObj [(U, true)] ≫
          (appIso signedObj [(M, false), (M, true)] [(U, true)]).inv) ≫
      listWhiskerLeft signedObj [(M, false)] ((appIso signedObj [(M, true), (U, true)] []).hom ≫
        ((tensorListIso signedObj [(M, true), (U, true)]).inv ≫ f ≫
          (tensorListIso signedObj [(N, true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(N, true)] []).inv) ≫
      listWhiskerLeft signedObj [(M, false), (N, true)] ((appIso signedObj [] []).hom ≫
        (valuation θ U').gen (.cup true) ▷ listObj signedObj [] ≫
          (appIso signedObj [(U', true), (U', false)] []).inv) ≫
      listWhiskerLeft signedObj [(M, false)]
        ((appIso signedObj [(N, true), (U', true)] [(U', false)]).hom ≫
        ((tensorListIso signedObj [(N, true), (U', true)]).inv ≫ g ≫
          (tensorListIso signedObj [(M, true)]).hom) ▷ listObj signedObj [(U', false)] ≫
          (appIso signedObj [(M, true)] [(U', false)]).inv) ≫
      listWhiskerLeft signedObj [] ((appIso signedObj [(M, false), (M, true)] [(U', false)]).hom ≫
        (valuation θ M).gen (.cap true) ▷ listObj signedObj [(U', false)] ≫
          (appIso signedObj [] [(U', false)]).inv) =
    (ρ_ U).hom ≫ discComposite k θ M N U U' f g ≫ (ρ_ (U'ᘁ : C)).inv := by
  rw [discComposite_apply, Category.assoc]
  exact slabs_eq_bends M N U U' f g _ _ _

end DefectTQFT.TwoPointDisc

end
