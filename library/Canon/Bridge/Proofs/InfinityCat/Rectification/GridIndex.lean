/-
The grids of a symmetric monoidal quasicategory and the cut functor.
-/
import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.InfinityCat.FinPointedSmash
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Other.Proofs.HigherCategory.SegalSpace.IteratedDelooping
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Smash

/-!
# Grids and cells

Of the two forms of Segal's category and of the two numberings of the cells of a multi-simplex,
one gives the other up to a natural isomorphism: the index of the grids of a symmetric monoidal
quasicategory is the smash product with the cut functor.

## Main results

* `InfinityCat.gridIndexIso`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat.Bridge (toCanonGamma downFunctor)
open Canon (MultiSimplex)

namespace InfinityCat

variable (n : ℕ)

/-- The two ways from one form of Segal's category to pointed finite sets agree. -/
theorem toCanonGamma_comp_ofSegal :
    toCanonGamma ⋙ FinPtd.ofSegal.{u} = FinPtd.ofGamma.{u} :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun m k f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine funext fun i : Fin (show ℕ from m) => ?_
    show finSuccEquiv _ (f.hom.toFun i.succ) = if h : f.hom.toFun i.succ = 0 then none
      else some ((f.hom.toFun i.succ).pred h)
    generalize f.hom.toFun i.succ = x
    induction x using Fin.cases with
    | zero => rw [finSuccEquiv_zero, dif_pos rfl]
    | succ j => rw [finSuccEquiv_succ, dif_neg (Fin.succ_ne_zero j), Fin.pred_succ]

/-- A cell covers another in the one library exactly when it does in the other. -/
theorem forall_covers_iff {a b : MultiSimplex n} (θ : a ⟶ b) (d : ∀ k, Fin (a k).len)
    (c : ∀ k, Fin (b k).len) :
    (∀ k, Canon.SegalGamma.Covers (θ k) (d k) (c k)) ↔
      ∀ k, (θ k).toOrderHom (d k).castSucc ≤ (c k).castSucc ∧
        (c k).succ ≤ (θ k).toOrderHom (d k).succ :=
  forall_congr' fun k => by
    simp only [Canon.SegalGamma.Covers, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    omega

/-- The renumbering of the tuples of edges of a multi-simplex as its cells. -/
noncomputable def tupleRenumber (a : MultiSimplex n) :
    Fin (∏ i, (a i).len) ≃ Fin (DeltaN.numCells a) :=
  finPiFinEquiv.symm.trans (DeltaN.cellEquiv a)

/-- The smash product of the simplices in the two parts of the library. -/
noncomputable def ofSimplicesIso :
    Canon.SegalGamma.ofSimplices n ⋙ FinPtd.ofSegal.{u} ≅
      (DeltaN.lift.{u} n).op ⋙ DeltaN.cut.{u} n :=
  NatIso.ofComponents
    (fun a =>
      { hom := fun i : Fin (∏ k, (a.unop k).len) => some (tupleRenumber n a.unop i)
        inv := fun i : Fin (DeltaN.numCells a.unop) => some ((tupleRenumber n a.unop).symm i)
        hom_inv_id := funext fun i : Fin (∏ k, (a.unop k).len) =>
          congrArg some ((tupleRenumber n a.unop).symm_apply_apply i)
        inv_hom_id := funext fun i : Fin (DeltaN.numCells a.unop) =>
          congrArg some ((tupleRenumber n a.unop).apply_symm_apply i) })
    fun {a b} θ => funext fun i : Fin (∏ k, (a.unop k).len) => Option.ext fun j => by
      refine Option.bind_eq_some_iff.trans (Iff.trans ?_ Option.map_eq_some_iff.symm)
      have hc : (DeltaN.cellEquiv a.unop).symm (tupleRenumber n a.unop i) = finPiFinEquiv.symm i :=
        Equiv.symm_apply_apply _ _
      constructor
      · rintro ⟨x, hx, e⟩
        refine ⟨finPiFinEquiv.symm x, (DeltaN.cutCell_eq_some_iff _ _ _).2 ?_,
          Option.some.inj e⟩
        exact (forall_covers_iff n θ.unop _ _).1 (hc ▸
          (Canon.SegalGamma.ofSimplicesHom_eq_some_iff θ.unop i x).1 hx)
      · rintro ⟨d, hd, e⟩
        refine ⟨finPiFinEquiv d,
          (Canon.SegalGamma.ofSimplicesHom_eq_some_iff θ.unop i _).2 ?_, ?_⟩
        · refine (forall_covers_iff n θ.unop _ _).2 ?_
          exact (congrArg₂ (fun (x : ∀ k, Fin (b.unop k).len) (y : ∀ k, Fin (a.unop k).len) =>
            ∀ k, (θ.unop k).toOrderHom (x k).castSucc ≤ (y k).castSucc ∧
              (y k).succ ≤ (θ.unop k).toOrderHom (x k).succ)
            (Equiv.symm_apply_apply _ d) hc.symm).mpr ((DeltaN.cutCell_eq_some_iff _ _ _).1 hd)
        · exact congrArg some ((congrArg (DeltaN.cellEquiv b.unop)
            (Equiv.symm_apply_apply _ d)).trans e)

/-- The index of the grids is the smash product with the cut functor. -/
noncomputable def gridIndexIso :
    (toCanonGamma.prod (Canon.SegalGamma.ofSimplices n)) ⋙ Canon.SegalGamma.smash ⋙
        FinPtd.ofSegal.{u} ≅
      FinPtd.ofGamma.{u}.prod ((DeltaN.lift.{u} n).op ⋙ DeltaN.cut.{u} n) ⋙ FinPtd.smash :=
  Functor.isoWhiskerRight
    (NatIso.prod (eqToIso toCanonGamma_comp_ofSegal.{u}) (ofSimplicesIso.{u} n)) FinPtd.smash

end InfinityCat
