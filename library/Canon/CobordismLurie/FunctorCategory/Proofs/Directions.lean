import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.CobordismLurie.UncollapsedFun
import Canon.Lemmas.Checks.FunctorSpace.Complete

/-!
# The maps out of products with representables are complete in every direction

Let `A` and `C` be functors from Segal's category `Γ` to n-uple simplicial spaces. In a single
direction the coherent transformations from the products of `A` with the representables to `C` are
those from the products of a diagram with the simplices of that direction. So they form a complete
Segal space when the values of `C` are complete n-fold Segal spaces.

## Main definitions and results

* `CobordismLurie.FunctorCategory.sliceUncollapsedFunIso`
* `CobordismLurie.FunctorCategory.isCompleteSegalSpace_direction_uncollapsedFun`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace CobordismLurie.FunctorCategory

open HigherCat HigherFusion Checks.FunctorSpace

variable {n : ℕ}

/-- The representables, constant in `Γ`, are corepresented at the pointed set `⟨0⟩`. -/
def representableIso (l : Fin n → SimplexCategory) :
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (representableFunctor.{u} n).obj l ≅
      corepresented.{u} (D := SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ((0 : ℕ), op l) ⋙
        discrete :=
  NatIso.ofComponents (fun d =>
    { hom := { app := fun _ => ↾fun f => ULift.up (SegalGamma.unitHom d.1, Quiver.Hom.op f.down)
               naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => ↾fun f => ULift.up f.down.2.unop
               naturality := fun _ _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := by
        ext _ f
        exact ULift.ext _ _ (Prod.ext (SegalGamma.hom_zero_ext _ _) rfl) })
    fun _ => by
      ext _ f
      exact ULift.ext _ _ (Prod.ext (SegalGamma.hom_zero_ext _ _) rfl)

variable (i : Fin n) (l : Fin n → SimplexCategory)

/-- A representable of a slice in the direction `i` is the product of a simplex of that direction
with a diagram that only sees the others. -/
noncomputable def splitRepresentable (x : SimplexCategoryᵒᵖ) :
    CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (representableFunctor.{u} n).obj ((sliceFunctor i l).obj x.unop) ≅
      (otherDirections (E := SegalGamma) i (0 : ℕ) l ⋙ discrete) ⊗
        (direction SegalGamma i ⋙ corepresented x ⋙ discrete) :=
  representableIso _ ≪≫
    @asIso _ _ _ _ (splitArrow.{u} (E := SegalGamma) i (0 : ℕ) l x) (isIso_splitArrow x)

/-- The splitting is natural in the simplex of the direction. -/
theorem splitRepresentable_naturality {x y : SimplexCategoryᵒᵖ} (f : x ⟶ y) :
    Functor.whiskerLeft (CategoryTheory.Prod.snd _ _)
        ((representableFunctor.{u} n).map ((sliceFunctor i l).map f.unop)) ≫
          (splitRepresentable i l x).hom =
      (splitRepresentable i l y).hom ≫ (_ ◁ Functor.whiskerLeft (direction SegalGamma i)
        (Functor.whiskerRight (corepresented.map f) discrete)) :=
  congrArg ((representableIso ((sliceFunctor i l).obj y.unop)).hom ≫ ·)
    (map_comp_splitArrow (E := SegalGamma) (e₀ := (0 : ℕ)) f)

variable (A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)

/-- In the direction `i` the coherent transformations out of the products with the representables
are those out of the products of a diagram with the simplices of this direction. -/
noncomputable def sliceUncollapsedFunIso :
    directionSpace (direction SegalGamma i) (Functor.uncurry.obj A ⊗
      (otherDirections (E := SegalGamma) i (0 : ℕ) l ⋙ discrete)) (Functor.uncurry.obj C) ≅
        (uncollapsedFun A C).slice i l :=
  NatIso.ofComponents
    (fun x => @asIso _ _ _ _ (coherentNat.precomp
      (Functor.uncurry.obj A ◁ (splitRepresentable i l x).hom ≫ (α_ _ _ _).inv) _)
        (isIso_precomp _ _))
    fun f => by
      refine (coherentNat.precomp_comp _ _ _).symm.trans
        (Eq.trans (congrArg (coherentNat.precomp · _) ?_) (coherentNat.precomp_comp _ _ _))
      rw [Category.assoc, ← associator_inv_naturality_right, ← whiskerLeft_comp_assoc,
        ← splitRepresentable_naturality, whiskerLeft_comp_assoc]
      rfl

variable {C}

/-- **The maps out of products with representables are complete in every direction** when the
values of the target are complete n-fold Segal spaces. -/
theorem isCompleteSegalSpace_direction_uncollapsedFun (hC : ∀ m, IsCompleteNFoldSegal (C.obj m)) :
    (Canon.MultiSimplicialSpace.direction (uncollapsedFun A C) i l).IsCompleteSegalSpace :=
  Bridge.canon_isCompleteSegalSpace
    ((isCompleteSegalSpace_directionSpace (fun d => (hC d.1).2.1 d.2.unop) i
      (fun m k => (isCompleteSegalSpace_slice (hC m) i k).of_iso
        (sliceInclusionUncurryIso C i m k).symm) _).of_iso (sliceUncollapsedFunIso i l A C))

end CobordismLurie.FunctorCategory
