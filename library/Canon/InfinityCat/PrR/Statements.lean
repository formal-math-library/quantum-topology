import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.ConeLeg
import Canon.InfinityCat.OppositeEdge
import Canon.InfinityCat.PrR

/-!
# Limits and colimits of presentable infinity-categories

Small means `w`-small and large infinity-categories are the quasicategories of `SSet.{w + 1}`.
`PrL` and `PrR` are antiequivalent by passing to right adjoints, both have small limits,
computed in large infinity-categories, and so colimits in `PrL` are limits of right adjoints.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Limits and colimits in `PrL`.**  There is an equivalence `Φ` from the opposite of `PrL` to
`PrR` that is the identity on objects (an object and its image are one infinity-category) and
sends each morphism of `PrL` to a right adjoint of it.  Both `PrL` and `PrR` have all
small limits and their inclusions in large infinity-categories preserve them.  Every small
diagram `p` in `PrL` has a colimit, its diagram of right adjoints has a limit in large
infinity-categories, and the two are equivalent by an equivalence under which each structure
functor of the colimit is left adjoint to the projection of the limit.

Catalogue: qt-thm-w-gl-presentable-categories-limits-and-colimits
First proved or stated (we believe): Lurie (2009), Higher Topos Theory. -/
theorem exists_prL_op_equivalence_prR :
    ∃ (Φ : PrL.{w, w + 1}.op ⟶ PrR.{w, w + 1})
      (h : ∀ x : PrL.{w, w + 1} _⦋0⦌,
        CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x))) =
          CatInfty.obj (PrL.inclusion.app _ x)),
      IsEquivalence Φ ∧
      (∀ (x y : PrL.{w, w + 1} _⦋0⦌) (f : Edge x y),
        Nonempty (Adjunction (CatInfty.functor (f.map PrL.inclusion))
          (eqToHom (h y).symm ≫ CatInfty.functor (((opEdge f).map Φ).map PrR.inclusion) ≫
            eqToHom (h x)))) ∧
      (∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrL.{w, w + 1}),
        Nonempty (DiagramLimit p)) ∧
      (∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrR.{w, w + 1}),
        Nonempty (DiagramLimit p)) ∧
      PreservesSmallLimits.{w} PrL.inclusion.{w, w + 1} ∧
      PreservesSmallLimits.{w} PrR.inclusion.{w, w + 1} ∧
      ∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrL.{w, w + 1}),
        Nonempty (DiagramColimit p) ∧
        Nonempty (DiagramLimit (opFunctor.map p ≫ Φ ≫ PrR.inclusion)) ∧
        ∀ (c : DiagramColimit p) (d : DiagramLimit (opFunctor.map p ≫ Φ ≫ PrR.inclusion)),
          ∃ E : CatInfty.obj (PrL.inclusion.app _ c.apex) ⟶ CatInfty.obj d.apex,
            IsEquivalence E.hom ∧
            ∀ k : K _⦋0⦌, Nonempty (Adjunction
              (CatInfty.functor ((c.leg k).map PrL.inclusion))
              (E ≫ CatInfty.functor (d.leg (opObjEquiv.symm k)) ≫ eqToHom (h (p.app _ k)))) :=
  sorry

end InfinityCat
