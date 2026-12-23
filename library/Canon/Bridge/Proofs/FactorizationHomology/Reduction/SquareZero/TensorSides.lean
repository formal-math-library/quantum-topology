/-
Products of included objects in a square-zero extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Braiding
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Sides

/-!
# Products of an object of each summand

The part in `M` of the product of an object `m` of `M` and an object `a` of `A` is `m ⊙ᵣ a`, so the
associator and the right unitor of the extension are those of the action there, and the inverse
double braiding is the monodromy.

* `SquareZero.actionSide`: the part in `M` of the product.
* `SquareZero.assoc_side`, `rightUnitor_side`: the structural isomorphisms there.
* `SquareZero.doubleBraiding_side`: the inverse double braiding there.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction
open ZeroObject

noncomputable section

namespace FactorizationHomology.Bridge.SquareZero

universe w

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]

omit [BraidedCategory A.carrier] in
/-- The part in `M` of the product of an object of `M` and one of `A`. -/
def actionSide (m : M.carrier) (a : A.carrier) :
    (((inrFunctor A M).obj m).snd ⊙ᵣ ((inlFunctor A M).obj a).fst ⊞
      ((inlFunctor A M).obj a).snd ⊙ᵣ ((inrFunctor A M).obj m).fst) ≅ m ⊙ᵣ a where
  hom := biprod.fst
  inv := biprod.inl
  hom_inv_id := biprod.hom_ext' _ _ (biprod.inl_fst_assoc (biprod.inl) |>.trans
    (Category.comp_id _).symm) ((isZero_zero_action (0 : A.carrier)).eq_of_src _ _)
  inv_hom_id := biprod.inl_fst

omit [BraidedCategory A.carrier] in
/-- It is natural. -/
theorem actionSide_naturality {m m' : M.carrier} (f : m ⟶ m') {a a' : A.carrier} (g : a ⟶ a') :
    biprod.map (f ⊙ᵣₘ g) ((𝟙 (0 : M.carrier)) ⊙ᵣₘ (𝟙 (0 : A.carrier))) ≫
        (actionSide m' a').hom = (actionSide m a).hom ≫ (f ⊙ᵣₘ g) :=
  biprod.map_fst _ _

/-- The product of an object of `M` with two of `A`, reflected in the middle, to the left. -/
theorem assoc_side (m : M.carrier) (a b : A.carrier) :
    (α_ ((inrFunctor A M).obj m) ((inlFunctor A M).obj a) ((inlFunctor A M).obj b)).inv.snd ≫
        ((((sides A M).adj true).unit.app ((inrFunctor A M).obj m ⊗ (inlFunctor A M).obj a) ≫
            (inrFunctor A M).map (actionSide m a).hom) ⊗ₘ
          𝟙 ((inlFunctor A M).obj b)).snd ≫ (actionSide (m ⊙ᵣ a) b).hom =
      (𝟙 ((inrFunctor A M).obj m) ⊗ₘ (((sides A M).adj false).unit.app
          ((inlFunctor A M).obj a ⊗ (inlFunctor A M).obj b) ≫
            (inlFunctor A M).map (𝟙 (a ⊗ b)))).snd ≫
        (actionSide m (a ⊗ b)).hom ≫ (αᵣ m a b).hom := by
  dsimp only [inrFunctor, inlFunctor, sides, fstAdjunction, sndAdjunction, actionSide, fstFunctor,
    sndFunctor, Functor.id_obj, Functor.comp_obj]
  refine biprod.hom_ext' _ _ ?_
    (((actionRight M.carrier (0 : A.carrier)).map_isZero ((biprod_isZero_iff _ _).2
      ⟨isZero_zero_action b, isZero_zero_action a⟩)).eq_of_src _ _)
  simp [← comp_actionHomLeft]

/-- The product with the unit, reflected in the middle. -/
theorem rightUnitor_side (m : M.carrier) :
    (𝟙 ((inrFunctor A M).obj m) ⊗ₘ (((sides A M).adj false).unit.app (𝟙_ (SquareZero A M)) ≫
        (inlFunctor A M).map (𝟙 (𝟙_ A.carrier)))).snd ≫
        (actionSide m (𝟙_ A.carrier)).hom ≫ (ρᵣ m).hom =
      (ρ_ ((inrFunctor A M).obj m)).hom.snd := by
  dsimp only [inrFunctor, inlFunctor, sides, fstAdjunction, sndAdjunction, actionSide, fstFunctor,
    sndFunctor, Functor.id_obj, Functor.comp_obj]
  refine biprod.hom_ext' _ _ ?_ ((isZero_zero_action _).eq_of_src _ _)
  simp

/-- The inverse double braiding is the monodromy. -/
theorem doubleBraiding_side [BraidedCategory (SquareZero A M)]
    (E : TensorCat.BraidedModuleCategory A.carrier M.carrier)
    (hβ : ∀ X Y : SquareZero A M, (β_ X Y).inv.snd = (braidingSnd E X.snd Y.snd X.fst Y.fst).inv)
    (m : M.carrier) (a : A.carrier) :
    ((β_ ((inlFunctor A M).obj a) ((inrFunctor A M).obj m)).inv ≫
        (β_ ((inrFunctor A M).obj m) ((inlFunctor A M).obj a)).inv).snd ≫
        (actionSide m a).hom =
      (actionSide m a).hom ≫ (E.aut m a).hom := by
  rw [comp_snd, hβ, hβ]
  dsimp only [inrFunctor, inlFunctor, sides, fstAdjunction, sndAdjunction, actionSide, fstFunctor,
    sndFunctor, Functor.id_obj, Functor.comp_obj]
  refine biprod.hom_ext' _ _ ?_ ((isZero_zero_action _).eq_of_src _ _)
  simp [braidingSnd]

end FactorizationHomology.Bridge.SquareZero

end
