import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Duals in closed symmetric monoidal categories

Let `W` be an object of a closed symmetric monoidal category. We regard `[-, W]` as a duality. There
are natural morphisms from an object to the dual of its dual, and they satisfy a triangle identity.

## Main definitions

* `CategoryTheory.MonoidalClosed.bidualUnit`: the morphism from an object to the dual of its dual.
* `CategoryTheory.MonoidalClosed.internalHomComparison`: lax monoidal functors and internal Homs.

## Main results

* `CategoryTheory.MonoidalClosed.bidualUnit_app_comp`: the triangle identity.
-/

open CategoryTheory MonoidalCategory Opposite Functor.LaxMonoidal

namespace CategoryTheory.MonoidalClosed

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
  (W : C)

/-- The morphism from an object to the dual of its dual. -/
def bidualUnit : 𝟭 C ⟶ (internalHom.flip.obj W).rightOp ⋙ internalHom.flip.obj W where
  app K := curry ((β_ ((ihom K).obj W) K).hom ≫ (ihom.ev K).app W)
  naturality K L f := by
    have h : (ihom L).obj W ◁ f ≫ (β_ ((ihom L).obj W) L).hom ≫ (ihom.ev L).app W =
        (pre f).app W ▷ K ≫ (β_ ((ihom K).obj W) K).hom ≫ (ihom.ev K).app W := by
      simp
    exact (curry_natural_left _ _).symm.trans ((congrArg curry h).trans (curry_pre_app _ _).symm)

/-- The triangle identity for duals. -/
theorem bidualUnit_app_comp (K : C) : (bidualUnit W).app ((internalHom.flip.obj W).obj (op K)) ≫
    (internalHom.flip.obj W).map ((bidualUnit W).app K).op = 𝟙 _ := by
  let e : (ihom K).obj W ⊗ K ⟶ W := (β_ ((ihom K).obj W) K).hom ≫ (ihom.ev K).app W
  have h : curry e ▷ (ihom K).obj W ≫ (β_ ((ihom ((ihom K).obj W)).obj W) ((ihom K).obj W)).hom ≫
      (ihom.ev ((ihom K).obj W)).app W = (ihom.ev K).app W := by
    simp [e, whiskerLeft_curry_ihom_ev_app]
  exact (curry_pre_app _ _).trans ((congrArg curry h).trans
    ((curry_eq_iff _ _).2 (uncurry_id_eq_ev _ _).symm))

end

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalClosed C] [MonoidalClosed D] (F : C ⥤ D) [F.LaxMonoidal] (W : C)

/-- A lax monoidal functor takes internal Homs to internal Homs. -/
def internalHomComparison :
    internalHom.flip.obj W ⋙ F ⟶ F.op ⋙ internalHom.flip.obj (F.obj W) where
  app K := curry (μ F K.unop ((ihom K.unop).obj W) ≫ F.map ((ihom.ev K.unop).app W))
  naturality K L f := by
    have h : F.obj L.unop ◁ F.map ((pre f.unop).app W) ≫ μ F L.unop ((ihom L.unop).obj W) ≫
        F.map ((ihom.ev L.unop).app W) = F.map f.unop ▷ F.obj ((ihom K.unop).obj W) ≫
          μ F K.unop ((ihom K.unop).obj W) ≫ F.map ((ihom.ev K.unop).app W) := by
      simp [← Functor.map_comp]
    exact (curry_natural_left _ _).symm.trans ((congrArg curry h).trans (curry_pre_app _ _).symm)

end

end CategoryTheory.MonoidalClosed
