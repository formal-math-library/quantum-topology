import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.CellWhisker
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowPaths
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.TensorCat.TC.Presentation

/-!
# Arrows with constant paths

In an injectively fibrant space the two ends of the arrows form a Kan fibration, so every arrow
between two objects is in the component of an arrow over a cell with constant paths, and that cell
is in the component of the cell under the arrow.

## Main results

* `HigherFusion.exists_iso_arrowAt`: an arrow is isomorphic to one with constant paths.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow TensorCat.TCPresentation
open Canon (IsInjectivelyFibrant)

noncomputable section

namespace HigherFusion

/-- **An arrow is isomorphic to one with constant paths**, over a cell in the component of the
cell under it. -/
theorem exists_iso_arrowAt {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (fX : IsInjectivelyFibrant X) {x y : X.Obj} (r : (X.homSpace x y).Obj) :
    ∃ (c : (X.curry _⦋1⦌).Obj)
      (hc : ∀ j, cellEnd X j c = objVertex X (![x, y] j) (op (zeroIndex (n + 1)))),
      Nonempty (hoCat.mk r ≅ hoCat.mk (arrowAt c hc)) ∧
        SSet.π₀.mk c = SSet.π₀.mk (objMap (homSpaceArrow X x y) r) := by
  let k : (Fin (n + 1) → SimplexCategory)ᵒᵖ := op (zeroIndex (n + 1))
  have := fibration_endsAt (X := X) k fX
  let g := endsAt (X := X) k
  have sq : IsPullback (Limits.pullback.fst g (endsPoint k x y)) (Limits.pullback.snd _ _) g
      (endsPoint k x y) := IsPullback.of_hasPullback _ _
  let φ : Limits.pullback g (endsPoint k x y) ⟶ (X.homSpace x y).obj k := hoPullback.lift sq.w
  have hφ : IsWeakEquivalence φ := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  obtain ⟨p, hp⟩ := hφ.bijective_mapπ₀.2 (SSet.π₀.mk r)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective p
  let c : (X.curry _⦋1⦌).Obj := (Limits.pullback.fst g (endsPoint k x y)).app (op ⦋0⦌) v
  have hv : SSet.yonedaEquiv.symm v ≫ Limits.pullback.fst g (endsPoint k x y) =
      SSet.yonedaEquiv.symm c :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply])
  have he : (endsAt (X := X) k).app (op ⦋0⦌) c = SSet.yonedaEquiv (endsPoint k x y) := by
    have h := congrArg (SSet.yonedaEquiv.symm v ≫ ·) sq.w
    simp only [reassoc_of% hv] at h
    rw [← Category.assoc, show SSet.yonedaEquiv.symm v ≫ Limits.pullback.snd g (endsPoint k x y) =
      𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at h
    exact (congrArg _ (Equiv.apply_symm_apply _ _).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv h))
  have hc : ∀ j, cellEnd X j c = objVertex X (![x, y] j) k := fun j => by
    fin_cases j
    exacts [congrArg Prod.fst he, congrArg Prod.snd he]
  have hφv : φ.app (op ⦋0⦌) v = arrowAt c hc := by
    refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv v).symm).trans
      ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_))
    exact (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _ hv
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  have hr : SSet.π₀.mk (arrowAt c hc) = SSet.π₀.mk r := (congrArg SSet.π₀.mk hφv.symm).trans hp
  refine ⟨c, hc, Nonempty.map Iso.symm (nonempty_hoCat_iso_of_π₀_mk_eq hr), ?_⟩
  have hf : ((homSpaceArrow X x y).app k).app (op ⦋0⦌) (φ.app (op ⦋0⦌) v) = c :=
    congrArg (fun f : _ ⟶ (X.curry _⦋1⦌).obj k => f.app (op ⦋0⦌) v) (hoPullback.lift_fst sq.w)
  exact (congrArg SSet.π₀.mk hf.symm).trans
    (congrArg (SSet.mapπ₀ ((homSpaceArrow X x y).app k)) ((congrArg SSet.π₀.mk hφv).trans hr))

end HigherFusion

end
