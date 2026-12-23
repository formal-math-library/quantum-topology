import Canon.Bridge.Proofs.InfinityCat.PrLDuality.OpEquivalence
import Canon.Lemmas.InfinityCat.PrLLimits.ColimitClause

/-!
# Limits and colimits in `PrL`, from limits

Passing to right adjoints is an equivalence from the opposite of `PrL` to `PrR`; under it colimits
in `PrL` are limits in `PrR`, so the statement on limits and colimits of presentable
infinity-categories follows from the small limits of `PrL` and `PrR` and their preservation by
the inclusions.

## Main results

* `InfinityCat.exists_prL_op_equivalence_prR_of_limits`.

See more: Lurie, *Higher topos theory*, Corollary 5.5.3.4 and Theorem 5.5.3.18.
-/

universe w

open CategoryTheory SSet Simplicial

namespace InfinityCat

/-- The statement on limits and colimits of presentable infinity-categories follows from small
limits in `PrL` and `PrR` that the inclusions preserve. -/
theorem exists_prL_op_equivalence_prR_of_limits
    (hlimL : ∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrL.{w, w + 1}),
      Nonempty (DiagramLimit p))
    (hlimR : ∀ (K : SSet.{w + 2}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ PrR.{w, w + 1}),
      Nonempty (DiagramLimit p))
    (hinclL : PreservesSmallLimits.{w} PrL.inclusion.{w, w + 1})
    (hinclR : PreservesSmallLimits.{w} PrR.inclusion.{w, w + 1}) :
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
              (E ≫ CatInfty.functor (d.leg (opObjEquiv.symm k)) ≫ eqToHom (h (p.app _ k)))) := by
  obtain ⟨Φ, h, hΦ, hadj⟩ := exists_prL_op_equivalence_adjoint.{w, w + 1}
  have heq : ∀ x, IsEquivalence (eqToHom (h x)).hom := fun x => by
    have := (CatInfty.obj (PrR.inclusion.app _ (Φ.app _ (opObjEquiv.symm x)))).property
    have : IsIso (eqToHom (h x)).hom := inferInstanceAs
      (IsIso ((ObjectProperty.ι _).map (eqToHom (h x))))
    exact isEquivalence_of_isIso _
  have hpair : ∀ x, Nonempty (Adjunction (eqToHom (h x)) (eqToHom (h x).symm)) := fun x =>
    ⟨Adjunction.ofIso _ _ (eqToHom_hom_comp (h x)) (eqToHom_hom_comp (h x).symm)⟩
  have hcomparison := exists_colimit_limit_comparison_prL (e := fun x => eqToHom (h x)) hΦ heq
    (fun x y f => ⟨eqToHom (h y).symm, hpair y, hadj x y f⟩) hlimR hinclR
  exact ⟨Φ, h, hΦ, hadj, hlimL, hlimR, hinclL, hinclR, hcomparison⟩

end InfinityCat
