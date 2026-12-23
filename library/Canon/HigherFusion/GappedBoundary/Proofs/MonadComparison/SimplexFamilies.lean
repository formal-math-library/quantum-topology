import Canon.Lemmas.HigherCat.Discrete
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance

/-!
# Mapping spaces out of diagrams of sets

A simplex of the space of maps out of a diagram of sets is a natural choice of a simplex of the
same dimension for every element.

## Main definitions

* `HigherFusion.simplexFamilyEquiv`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite
open HigherCat (discrete)

noncomputable section

namespace HigherFusion

variable {J : Type} [SmallCategory J] {S S' : J ⥤ Type u} {X : J ⥤ SSet.{u}}

/-- Simplices of the space of maps out of a diagram of sets are natural families of simplices. -/
def simplexFamilyEquiv (l : SimplexCategoryᵒᵖ) :
    (Canon.mapSpace (S ⋙ discrete) X).obj l ≃ (S ⟶ X ⋙ (evaluation _ _).obj l) where
  toFun φ :=
    { app := fun k => ↾fun s => (φ.app k).app l (s, Canon.mapSpace.idSimplex l)
      naturality := fun k k' a => ConcreteCategory.hom_ext _ _ fun s =>
        ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality a) l)
          ((s, Canon.mapSpace.idSimplex l) : ((S ⋙ discrete).obj k).obj l × _) }
  invFun e :=
    { app := fun k =>
        { app := fun m => ↾fun x => (X.obj k).map (SSet.stdSimplex.objEquiv x.2).op (e.app k x.1)
          naturality := fun m m' a => by
            refine ConcreteCategory.hom_ext _ _ ?_
            rintro ⟨s, θ⟩
            obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
            exact (X.obj k).map_comp_apply θ.op a (e.app k s) }
      naturality := fun k k' a => by
        refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
        refine (congrArg ((X.obj k').map (SSet.stdSimplex.objEquiv x.2).op)
          (NatTrans.naturality_apply e a x.1)).trans ?_
        exact (NatTrans.naturality_apply (X.map a) (SSet.stdSimplex.objEquiv x.2).op _).symm }
  left_inv φ := by
    refine NatTrans.ext (funext fun k => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨s, θ⟩
    obtain ⟨a, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective θ
    refine ((NatTrans.naturality_apply (φ.app k) a.op
      ((s, Canon.mapSpace.idSimplex l) : ((S ⋙ discrete).obj k).obj l × _)).symm.trans ?_)
    exact congrArg (fun t => (φ.app k).app m (s, t))
      (SSet.stdSimplex.objEquiv.injective (Category.comp_id a))
  right_inv e := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact ConcreteCategory.congr_hom ((X.obj k).map_id l) (e.app k s)

/-- Faces and degeneracies of families are taken elementwise. -/
theorem simplexFamilyEquiv_map {l m : SimplexCategoryᵒᵖ} (a : l ⟶ m)
    (φ : (Canon.mapSpace (S ⋙ discrete) X).obj l) (k : J) (s : S.obj k) :
    (simplexFamilyEquiv m ((Canon.mapSpace _ X).map a φ)).app k s =
      (X.obj k).map a ((simplexFamilyEquiv l φ).app k s) := by
  refine Eq.trans ?_ ((NatTrans.naturality_apply (φ.app k) a
    ((s, Canon.mapSpace.idSimplex l) : ((S ⋙ discrete).obj k).obj l × _)) :)
  change (φ.app k).app m _ = (φ.app k).app m _
  exact congrArg (fun t => (φ.app k).app m (s, t))
    (SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp a.unop).trans (Category.comp_id a.unop).symm))

/-- The family of a map consists of its values. -/
theorem simplexFamilyEquiv_ofHom (g : S ⋙ discrete ⟶ X) (k : J) (s : S.obj k) :
    (simplexFamilyEquiv (op ⦋0⦌) (Canon.mapSpace.ofHom g)).app k s = (g.app k).app _ s :=
  rfl

/-- Restriction along a map of diagrams of sets is composition with it. -/
theorem simplexFamilyEquiv_precomp (α : S' ⟶ S) {l : SimplexCategoryᵒᵖ}
    (φ : (Canon.mapSpace (S ⋙ discrete) X).obj l) :
    simplexFamilyEquiv l ((Canon.mapSpace.precomp (Functor.whiskerRight α discrete) X).app l φ) =
      α ≫ simplexFamilyEquiv l φ := by
  rfl

/-- A family of vertices is that of a map. -/
theorem eq_ofHom_of_forall {φ : (Canon.mapSpace (S ⋙ discrete) X) _⦋0⦌} {g : S ⋙ discrete ⟶ X}
    (h : ∀ k s, (simplexFamilyEquiv _ φ).app k s = (g.app k).app _ s) :
    φ = Canon.mapSpace.ofHom g :=
  (simplexFamilyEquiv _).injective
    (NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
      (h k s).trans (simplexFamilyEquiv_ofHom g k s).symm))

end HigherFusion
