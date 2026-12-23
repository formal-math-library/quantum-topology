import Canon.Bridge.Proofs.DerivedGeometry.CellExtensionPushout
import Canon.Lemmas.InfinityCat.Stable.ConeSquare
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareSpanEquivalence

/-!
# The normal form of a pushout square of algebras

A pushout square of semifree algebras is naturally equivalent to the strict square of a cell
extension and its cobase change.

## Main results

* `DerivedGeometry.areNaturallyEquivalent_pushSquare`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  CoherentNerve Limits

namespace DerivedGeometry

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A pushout square of semifree algebras is naturally equivalent to the square of the cobase
change of any cell extension that factors its first side up to an invertible edge. -/
theorem areNaturallyEquivalent_pushSquare {B B' T : (semifreeAlgebras k).Obj}
    (ψ : B.1 ⟶ T.1) (φ : B.1 ⟶ B'.1) (E : CellExtension B.1) (r : E.semifreeTotal.1 ⟶ T.1)
    (hr : E.incl ≫ r = ψ)
    (hinv : InfinityCat.IsInvertibleEdge (algebraEdge r))
    {s : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) ⟶ DGAlgebra k}
    (hψ : s.app _ (unitSquareEdge 0 0 1 0).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap ψ)))
    (hφ : s.app _ (unitSquareEdge 0 0 0 1).edge =
      (CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (homOfMap φ)))
    (hs : IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s)) :
    AreNaturallyEquivalent s (strictSquare (E.pushSquare φ)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hH : IsPushout (intervalZero.{u + 1}) intervalZero.{u + 1} horn₂₀.ι₀₁ horn₂₀.ι₀₂ := by
    rw [intervalZero_eq_δ.{u + 1}]
    exact horn₂₀.isPushout
  let σ := hH.isoPushout.inv ≫ squareSpanIsoHorn.inv ≫ squareSpan.ι ≫ s
  have hl : pushout.inl _ _ ≫ σ = edgeMap (C := (semifreeAlgebras k).Obj)
      (homOfMap (X := B) (Y := E.semifreeTotal) E.incl ≫ homOfMap (Y := T) r) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [← homOfMap_comp, hr]
    refine Eq.trans ?_ (hψ.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    simp only [σ, IsPushout.inl_isoPushout_inv_assoc]
    rw [SSet.yonedaEquiv_comp]
    simp only [NatTrans.comp_app_apply]
    refine congrArg (s.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  have hf : pushout.inr _ _ ≫ σ = edgeMap (C := (semifreeAlgebras k).Obj) (homOfMap φ) := by
    refine SSet.yonedaEquiv.injective ?_
    refine Eq.trans ?_ (hφ.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
    simp only [σ, IsPushout.inr_isoPushout_inv_assoc]
    rw [SSet.yonedaEquiv_comp]
    simp only [NatTrans.comp_app_apply]
    refine congrArg (s.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  obtain ⟨W, hW, h₁, hH', h₀⟩ := CoherentNerve.exists_spanTransformation
    (C := (semifreeAlgebras k).Obj) (E.homOfMap_push_comm φ) (e := T) (r := homOfMap r)
    (InfinityCat.isInvertibleEdge_of_edge_eq (f := algebraEdge r) rfl hinv) σ hl hf
  refine areNaturallyEquivalent_of_isPushoutSquare hs (E.isPushoutSquare_pushSquare φ) ?_
  refine AreNaturallyEquivalent.symm ?_
  have e := AreNaturallyEquivalent.comp_left (⟨W, rfl, rfl, hW⟩ :
    AreNaturallyEquivalent (ι₀ ≫ W) (ι₁ ≫ W)) (squareSpanIsoHorn.hom ≫ hH.isoPushout.hom)
  have e₀ : (squareSpanIsoHorn.hom ≫ hH.isoPushout.hom) ≫ ι₀ ≫ W =
      squareSpan.ι ≫ strictSquare (E.pushSquare φ) :=
    (Category.assoc _ _ _).trans ((congrArg (squareSpanIsoHorn.hom ≫ ·)
      (h₀.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ι₀_spanCollapse).trans
        (Category.assoc _ _ _))))).trans (squareSpanIsoHorn.hom_inv_id_assoc _))
  have e₁ : (squareSpanIsoHorn.hom ≫ hH.isoPushout.hom) ≫ ι₁ ≫ W = squareSpan.ι ≫ s :=
    (congrArg ((squareSpanIsoHorn.hom ≫ hH.isoPushout.hom) ≫ ·) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (squareSpanIsoHorn.hom ≫ ·) (hH.isoPushout.hom_inv_id_assoc _)).trans
        (squareSpanIsoHorn.hom_inv_id_assoc _)))
  exact e₀ ▸ e₁ ▸ e

end DerivedGeometry
