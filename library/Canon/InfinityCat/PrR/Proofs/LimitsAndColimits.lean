import Canon.Bridge.Proofs.InfinityCat.PrLimits.LimitsL
import Canon.Bridge.Proofs.InfinityCat.PrLimits.LimitsR
import Canon.InfinityCat.PrR.Proofs.Assembly
import Canon.InfinityCat.PrR.Statements

/-!
# Limits and colimits of presentable infinity-categories, proved

`PrL` and `PrR` are antiequivalent by passing to right adjoints, both have small limits, computed
in large infinity-categories, and colimits in `PrL` are limits of the diagrams of right adjoints.

## Main results

* `InfinityCat.exists_prL_op_equivalence_prR_proved`
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- **Limits and colimits in `PrL`.**

Route: Higher topos theory, Corollary 5.5.3.4, Proposition 5.5.3.13 and Theorem 5.5.3.18.
Departures: for Corollary 5.5.3.4 no fibration is straightened; a simplicial category of adjoint
pairs projects to both sides by trivial fibrations on mapping objects
(`InfinityCat.exists_prL_op_equivalence_adjoint`).  Small limits are built from products and
pullbacks (`InfinityCat.nonempty_diagramLimit_of_hasPreservedColimit_op`, Propositions 4.4.2.6 and
4.4.2.7), for `PrR` in place of the Cartesian sections of a presentable fibration (Corollary
3.3.3.2, Proposition 5.5.3.17): products are products of simplicial sets, and pullbacks are strict
pullbacks of cospans of isofibrations, presentable and keeping colimits in each component for `PrL`,
reflective subcategories of local objects for `PrR` (`InfinityCat.nonempty_diagramLimit_prL`,
`InfinityCat.nonempty_diagramLimit_prR`); the inclusions preserve both, so all small limits
(`InfinityCat.preservesSmallLimits_prL_inclusion`,
`InfinityCat.preservesSmallLimits_prR_inclusion`).  Colimits in `PrL` follow from the
antiequivalence and limits in `PrR` (`InfinityCat.exists_colimit_limit_comparison_prL`). -/
theorem exists_prL_op_equivalence_prR_proved :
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
  exists_prL_op_equivalence_prR_of_limits nonempty_diagramLimit_prL nonempty_diagramLimit_prR
    preservesSmallLimits_prL_inclusion preservesSmallLimits_prR_inclusion

end InfinityCat
