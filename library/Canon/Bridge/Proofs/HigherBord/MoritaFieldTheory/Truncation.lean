import Canon.Bridge.Proofs.HigherCat.HomotopyCategory.Monoidal
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherCat.Truncation
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.TruncationAdjunction

/-!
# Truncation of functors on Segal's category as one of diagrams

The truncation of this library and that of the other part of the library restrict to the same levels, and
the canonical maps from the extended truncations are the same degeneracies. So truncation keeps
complete values and injective fibrancy.

## Main results

* `HigherCat.Bridge.truncateIso`
* `HigherCat.Bridge.truncateIso_hom_fromTruncate`
* `HigherCat.Bridge.isCompleteNFoldSegalSpace_truncation_obj`
* `HigherCat.Bridge.isInjectivelyFibrant_toGammaSpace_truncation`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {n : ℕ}

/-- The two ways to append a zero index agree. -/
theorem snocZero_eq_appendZeroFunctor (n : ℕ) :
    Canon.MultiSimplex.snocZero n = appendZeroFunctor n 1 := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.lastCases with
  | last =>
    rw [Canon.MultiSimplex.snocZero, Functor.pi'_eval, Fin.lastCases_last,
      appendZeroFunctor_comp_eval_last]
  | cast i =>
    rw [Canon.MultiSimplex.snocZero, Functor.pi'_eval, Fin.lastCases_castSucc,
      appendZeroFunctor_comp_eval_castSucc]

/-- The two degeneracies from an appended zero index agree. -/
theorem toSnocZero_comp_eqToHom (K : Fin (n + 1) → SimplexCategory) :
    Canon.MultiSimplex.toSnocZero K ≫
        eqToHom (Functor.congr_obj (snocZero_eq_appendZeroFunctor n) ((initFunctor n).obj K)) =
      (collapseLast n).app K := by
  have proj : ∀ {f g : Fin (n + 1) → SimplexCategory} (h : f = g) (j : Fin (n + 1)),
      (eqToHom h : f ⟶ g) j = eqToHom (congrFun h j) := by
    rintro f g rfl j
    rfl
  funext j
  show Canon.MultiSimplex.toSnocZero K j ≫ _ = _
  erw [proj]
  induction j using Fin.lastCases with
  | last =>
    have : Subsingleton (K (Fin.last n) ⟶
        (appendZeroFunctor n 1).obj ((initFunctor n).obj K) (Fin.last n)) := by
      rw [appendZeroFunctor_obj_last]
      exact ⟨fun a b => SimplexCategory.isTerminalZero.hom_ext a b⟩
    exact this.elim _ _
  | cast i =>
    simp only [Canon.MultiSimplex.toSnocZero, collapseLast, Fin.lastCases_castSucc]
    exact eqToHom_trans _ _

/-- The diagram of the truncation is the truncation of the diagram. -/
noncomputable def truncateIso (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) :
    toGammaSpace (T ⋙ NUpleSimplicialSpace.truncation n 1) ≅ (toGammaSpace T).truncate :=
  NatIso.ofComponents
    (fun p => (T.obj (fromCanonGamma.obj p.1)).mapIso
      ((eqToIso (snocZero_eq_appendZeroFunctor n)).app p.2.unop).op)
    fun {p q} f => by
      change ((T.map (fromCanonGamma.map f.1)).app _ ≫ (T.obj _).map _) ≫ (T.obj _).map _ =
        (T.obj _).map _ ≫ (T.map (fromCanonGamma.map f.1)).app _ ≫ (T.obj _).map _
      rw [Category.assoc, ← Functor.map_comp, NatTrans.naturality_assoc, ← Functor.map_comp]
      refine congrArg (fun g => _ ≫ (T.obj _).map g) (Quiver.Hom.unop_inj ?_)
      exact ((eqToIso (snocZero_eq_appendZeroFunctor n)).hom.naturality f.2.unop).symm

/-- The canonical map from the extended truncation is the one of the diagram. -/
theorem truncateIso_hom_fromTruncate (T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1))
    (m : ℕ) (K : Fin (n + 1) → SimplexCategory) :
    (truncateIso T).hom.app (Canon.SegalGamma.mk m, op ((initFunctor n).obj K)) ≫
        (toGammaSpace T).fromTruncate.app (Canon.SegalGamma.mk m, op K) =
      ((NUpleSimplicialSpace.truncation.ι n).app (T.obj m)).app (op K) := by
  change (T.obj m).map _ ≫ (T.map (fromCanonGamma.map (𝟙 _))).app _ ≫ (T.obj _).map _ = _
  rw [fromCanonGamma.map_id, T.map_id]
  refine (congrArg ((T.obj m).map _ ≫ ·) (Category.id_comp _)).trans ?_
  refine ((T.obj m).map_comp _ _).symm.trans (congrArg (T.obj m).map (Quiver.Hom.unop_inj ?_))
  exact (congrArg (Canon.MultiSimplex.toSnocZero K ≫ ·)
    (eqToHom_app (snocZero_eq_appendZeroFunctor n) _)).trans (toSnocZero_comp_eqToHom K)

/-- Truncation keeps complete values. -/
theorem isCompleteNFoldSegalSpace_truncation_obj
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hT : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (T.obj m)) (m : ℕ) :
    Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace
      ((T ⋙ NUpleSimplicialSpace.truncation n 1).obj m) := by
  have hlevel : ∀ m, ((toGammaSpace T).level m).IsCompleteNFoldSegalSpace := fun m =>
    (hT m).of_levelwise (F := (toGammaSpaceLevel T m).inv)
      (fun K => Canon.IsWeakEquivalence.of_isIso ((toGammaSpaceLevel T m).inv.app K))
      fun K => (hT m).isKan K
  let e : ((toGammaSpace T).truncate.level m) ⟶
      (T ⋙ NUpleSimplicialSpace.truncation n 1).obj m :=
    Functor.whiskerLeft (Prod.sectR (Canon.SegalGamma.mk m) _) (truncateIso T).inv ≫
      (toGammaSpaceLevel (T ⋙ NUpleSimplicialSpace.truncation n 1) m).hom
  have he : IsIso e := (Functor.isoWhiskerLeft (Prod.sectR (Canon.SegalGamma.mk m) _)
    (truncateIso T).symm ≪≫
      toGammaSpaceLevel (T ⋙ NUpleSimplicialSpace.truncation n 1) m).isIso_hom
  exact (Canon.GammaSpace.isCompleteNFoldSegalSpace_truncate_level hlevel m).of_levelwise
    (F := e) (fun K => Canon.IsWeakEquivalence.of_isIso (e.app K)) fun K => (hT m).isKan _

/-- Truncation keeps injective fibrancy. -/
theorem isInjectivelyFibrant_toGammaSpace_truncation
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hT : Canon.IsInjectivelyFibrant (toGammaSpace T)) :
    Canon.IsInjectivelyFibrant (toGammaSpace (T ⋙ NUpleSimplicialSpace.truncation n 1)) :=
  isInjectivelyFibrant_of_iso (truncateIso T).symm
    (Canon.GammaSpace.isInjectivelyFibrant_truncate hT)

end HigherCat.Bridge
