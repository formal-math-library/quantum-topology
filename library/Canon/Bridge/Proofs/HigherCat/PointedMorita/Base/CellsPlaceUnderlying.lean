import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsPlace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.RestrictComparison

/-!
# The cells of degree one of the underlying n-fold Segal space

For the underlying n-fold Segal space the cells of degree one are levelwise equivalent to the
levels at one place of the step in the first direction.

## Main results

* `HigherCat.Bridge.exists_cellsPlace_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The cells of degree one of the underlying n-fold Segal space are levelwise equivalent to the
levels at one place of the step, compatibly with the maps to the space. -/
theorem exists_cellsPlace_underlyingSegal (F : NUpleSimplicialSpace.{u} (n + 2))
    (hF : ∀ k, SSet.KanComplex (F.obj k)) :
    ∃ Ψ : ((underlyingSegal (n + 2)).obj F).cells 1 ⟶
        (onePlaceEach n).obj ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj F)),
      (∀ a b, IsWeakEquivalence ((Ψ.app a).app b)) ∧
        Ψ ≫ (onePlaceEach n).map ((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj F)) =
          cellsMap 1 ((underlyingSegalCounit (n + 2)).app F) ≫ (cellsPlace F).hom := by
  obtain ⟨e, he⟩ := exists_iso_splitFirst_map_underlyingSegalCounit n F
  refine ⟨(cellsPlace _).hom ≫ (onePlaceEach n).map (e.hom ≫
      Functor.whiskerLeft _ (underlyingSegalCounit (n + 1))), fun a b => ?_, ?_⟩
  · rw [NatTrans.comp_app, NatTrans.comp_app]
    refine IsWeakEquivalence.comp (@isWeakEquivalence_of_isIso _ _ _
      (((cellsPlace ((underlyingSegal (n + 2)).obj F)).app a).app b).isIso_hom) ?_
    refine IsWeakEquivalence.comp (@isWeakEquivalence_of_isIso _ _ _
      (((e.app a).app ((onePlace n).op.obj b))).isIso_hom) ?_
    exact isWeakEquivalence_underlyingSegalCounit_app_of_succ_eq_zero _
      (fun k => kanComplex_restrictObjects_obj_obj _
        (fun a κ => hF (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))) _ k) _ fun _ => rfl
  · rw [Category.assoc, ← Functor.map_comp, Category.assoc]
    refine Eq.trans ?_ (cellsMap_comp_cellsPlace _).symm
    exact congrArg ((cellsPlace _).hom ≫ (onePlaceEach n).map ·) he.symm

end HigherCat.Bridge
