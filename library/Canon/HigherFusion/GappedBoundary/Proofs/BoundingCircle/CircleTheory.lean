import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.CircleCell
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.TheoryModel
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds

/-!
# The value of a theory at the bounding circle

A framed field theory in a symmetric monoidal complete target takes at the bounding circle the
composite of the right adjoint which it takes at the left arm with a left adjoint of that.

## Main results

* `HigherFusion.Arm.π₀_mk_arrowPoint_eq_iff`
* `HigherFusion.Arm.exists_adjunction_boundingCircle`
* `HigherFusion.Arm.isUnitObj_of_π₀_mk_boundingCircle`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  HigherBord
open BraidedDualizability.Reading
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.Arm

universe v

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 2)}

/-- The 1-cell of a point is natural in the space. -/
theorem arrowPoint_objMap (φ : X ⟶ Y) (q : (X.curry _⦋1⦌).Obj) :
    arrowPoint Y (objMap ((curryMap φ).app (op ⦋1⦌)) q) =
      (((cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (arrowPoint X q) := by
  have h : ∀ {k k' : (Fin (n + 2) → SimplexCategory)ᵒᵖ} (a : k ⟶ k') (x : (X.obj k) _⦋0⦌),
      (φ.app k').app (op ⦋0⦌) ((X.map a).app (op ⦋0⦌) x) =
        (Y.map a).app (op ⦋0⦌) ((φ.app k).app (op ⦋0⦌) x) := fun a x =>
    congrArg (fun t => t.app (op ⦋0⦌) x) (φ.naturality a)
  exact (congrArg _ (h _ q).symm).trans (h _ _).symm

/-- Points have their 1-cells in one component only if they lie in one component. -/
theorem π₀_mk_arrowPoint_eq_iff {q q' : (X.curry _⦋1⦌).Obj} :
    SSet.π₀.mk (arrowPoint X q) = SSet.π₀.mk (arrowPoint X q') ↔
      SSet.π₀.mk q = SSet.π₀.mk q' := by
  refine ⟨fun h => ?_, π₀_mk_arrowPoint_congr⟩
  have h₁ : SSet.π₀.mk ((X.curry _⦋1⦌).objZero q) = SSet.π₀.mk ((X.curry _⦋1⦌).objZero q') := by
    have e := congrArg (SSet.mapπ₀ ((((cellsPlace X).hom.app (op ⦋1⦌)).app (op ⦋0⦌)))) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    have id' : ∀ z, (((cellsPlace X).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((cellsLevel X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) = z := fun z =>
      congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z) (cellsPlace X).inv_hom_id
    exact (congrArg SSet.π₀.mk (id' _)).symm.trans (e.trans (congrArg SSet.π₀.mk (id' _)))
  let g : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    fun _ => SimplexCategory.const _ _ 0
  have hg : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ g = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  have e := congrArg (SSet.mapπ₀ ((X.curry _⦋1⦌).map g.op)) h₁
  have r : ∀ z : (X.curry _⦋1⦌).Obj,
      ((X.curry _⦋1⦌).map g.op).app (op ⦋0⦌) ((X.curry _⦋1⦌).objZero z) = z := fun z => by
    refine (map_app_map_app (X.curry _⦋1⦌) _ _ z).trans ?_
    rw [hom_zeroIndex_ext (_ ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg SSet.π₀.mk (r q)).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    (e.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (r q')))

open Canon.Bordism in
/-- **An arrow in the component of the value at the left arm has a left adjoint whose composite
with it is in the component of the value at the bounding circle.** -/
theorem exists_adjunction_boundingCircle {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)
    {p u : (D.obj (1 : ℕ)).Obj} (e : ((D.obj (1 : ℕ)).homSpace p u).Obj)
    (he : SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) p u) e) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) mirrorArcCell).app (op ⦋0⦌) Z)) :
    ∃ (c : ((D.obj (1 : ℕ)).homSpace u p).Obj) (w : ((D.obj (1 : ℕ)).homSpace u u).Obj),
      IsAdjointPair (hD.2 (1 : ℕ)) (hoCat.homMk c) (hoCat.homMk e) ∧
        hoCat.homMk c ≫ hoCat.homMk e = hoCat.homMk w ∧
        SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) u u) w) =
          SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) boundingCircle).app (op ⦋0⦌) Z) := by
  obtain ⟨P, u', f, hP, hPf, -, hu, huf⟩ := exists_theory_model hD Z
  let R : Canon.MultiSimplicialSpace.{0} 3 := P.level 1
  let φ : D.obj (1 : ℕ) ⟶ R := u'.app (1 : ℕ)
  let Φ : (Canon.PBordFr 3).level 1 ⟶ R :=
    { app := fun K => f.app (⟨1⟩, K)
      naturality := fun K K' a =>
        f.naturality (X := (⟨1⟩, K)) (Y := (⟨1⟩, K')) (𝟙 _, a) }
  have hR : Canon.IsInjectivelyFibrant R := Canon.GammaSpace.isInjectivelyFibrant_level hPf 1
  have hS : ∀ l, (Canon.MultiSimplicialSpace.direction (n := 3) R 0 l).IsSegalSpace := fun l =>
    (hP.isComplete 1).toIsNFoldSegalSpace.isSegal 0 l
  have hRc : IsCompleteNFoldSegal (n := 3) R := isCompleteNFoldSegal_of_canon (hP.isComplete 1)
  have hcol : IsSegalSpace ((NUpleSimplicialSpace.cells (N := 3) 1 R) ⋙
      (evaluation _ _).obj (op ⦋0⦌)) := hRc.1.1.isSegalSpace_cells_column one_pos (by omega) _
  obtain ⟨z, hz, h₂₃, h₁₃⟩ := exists_circle_adjunctionCell hR hS hcol Φ
  have kD : ∀ k, SSet.KanComplex ((D.obj (1 : ℕ)).obj k) := fun k => (hD.2 (1 : ℕ)).2.1 k.unop
  have kR : ∀ k, SSet.KanComplex (R.obj k) := fun k => hRc.2.1 k.unop
  have hφ : ∀ a b, IsWeakEquivalence (((cellsMap 1 φ).app a).app b) := fun a b => hu (1 : ℕ) _
  obtain ⟨t, ht⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk z)
  obtain ⟨zD, rfl⟩ := t.mk_surjective
  rw [SSet.mapπ₀_mk] at ht
  have hzD : AdmitsAdjoints.IsAdjunctionCell ((D.obj (1 : ℕ)).cells 1) zD :=
    AdmitsAdjoints.IsAdjunctionCell.of_map (cellsMap 1 φ) (fun _ _ => kD _) (fun _ _ => kR _) hφ
      (isAdjunctionCell_of_π₀_eq (fun _ _ => kR _) ht.symm hz)
  have edges : ∀ a b, SSet.π₀.mk ((((cellsMap 1 φ).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (edgeOf ((D.obj (1 : ℕ)).cells 1) zD a b)) =
        SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z a b) := fun a b => by
    have e := congrArg (SSet.mapπ₀ (((NUpleSimplicialSpace.cells (N := 3) 1 R).map
      (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌))) ht
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    exact (congrArg SSet.π₀.mk (edgeOf_map (cellsMap 1 φ) zD a b).symm).trans e
  -- a point of `D` over an image of a bordism
  have back : ∀ (b : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌) (a a' : Fin 5)
      (q : ((D.obj (1 : ℕ)).curry _⦋1⦌).Obj),
      SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z a a') =
        SSet.π₀.mk (arrowPoint (n := 1) R ((Φ.app (op arrowLevel)).app (op ⦋0⦌)
          ((framedRestrict 3 1 (op arrowLevel)).app (op ⦋0⦌) b))) →
      SSet.π₀.mk q =
        SSet.π₀.mk ((symmMonoidalFun.evalAt D (op arrowLevel) b).app (op ⦋0⦌) Z) →
      SSet.π₀.mk (arrowPoint (D.obj (1 : ℕ)) q) =
        SSet.π₀.mk (edgeOf ((D.obj (1 : ℕ)).cells 1) zD a a') := by
    intro b a a' q h hq
    refine (π₀_mk_arrowPoint_congr hq).trans ?_
    refine (hφ (op ⦋1⦌) (op ⦋0⦌)).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine ((congrArg SSet.π₀.mk (arrowPoint_objMap φ _)).symm.trans ?_).trans
      (h.symm.trans (edges a a').symm)
    exact π₀_mk_arrowPoint_congr (huf 1 _ b).symm
  obtain ⟨c, w, hcw, hcomp, hw⟩ := exists_isAdjointPair_of_isAdjunctionCell (hD.2 (1 : ℕ)) hzD e
    (back mirrorArcCell 2 3 _ h₂₃ he)
  exact ⟨c, w, hcw, hcomp,
    π₀_mk_arrowPoint_eq_iff.1 (hw.trans (back boundingCircle 1 3 _ h₁₃ rfl).symm)⟩

/-- The ends of the bounding circle are images of the tuple of no manifolds. -/
theorem exists_map_unitHom_eq_end (j : Fin 2) :
    ∃ e : (((PBordFrGamma 3 3).obj (0 : ℕ)).obj (op endIndex)) _⦋0⦌,
      (((PBordFrGamma 3 3).map (SegalGamma.unitHom (1 : ℕ))).app (op endIndex)).app (op ⦋0⦌) e =
        (((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) boundingCircle := by
  refine ⟨(((PBordFrGamma 3 3).map (SegalGamma.ofFun (m := 1) (m' := 0) fun _ ↦ 0)).app
    (op endIndex)).app (op ⦋0⦌)
      ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) boundingCircle), ?_⟩
  refine Subtype.ext (Prod.ext rfl ((funext fun _ => ?_).trans
    (hasEmptyEnds_boundingCircle j).symm))
  exact Set.eq_empty_iff_forall_notMem.2 fun z hz =>
    have ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    β.elim0

/-- **The value at the bounding circle starts at a unit.** -/
theorem isUnitObj_of_π₀_mk_boundingCircle {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj)
    {u v : (D.obj (1 : ℕ)).Obj} {w : ((D.obj (1 : ℕ)).homSpace u v).Obj}
    (hw : SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) u v) w) =
      SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) boundingCircle).app (op ⦋0⦌) Z)) :
    TensorCat.IsUnitObj D u := by
  obtain ⟨P, u', f, -, -, -, hu, huf⟩ := exists_theory_model hD Z
  obtain ⟨e, he⟩ := exists_map_unitHom_eq_end 0
  obtain ⟨d, hd⟩ := objZero_surjective (D.obj (0 : ℕ))
    ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin 3 → SimplexCategory)ᵒᵖ)
      (F := Functor.uncurry.obj (PBordFrGamma 3 3)) (G := Functor.uncurry.obj D)
      (((0 : ℕ), op endIndex) : SegalGamma × _) e).app (op ⦋0⦌) Z)
  let du := objMap (D.map (SegalGamma.unitHom (1 : ℕ))) d
  have hsrc : SSet.π₀.mk ((((D.obj (1 : ℕ)).map (endHom 0).op)).app (op ⦋0⦌)
      (objMap (homSpaceArrow (D.obj (1 : ℕ)) u v) w)) = SSet.π₀.mk ((D.obj (1 : ℕ)).objZero u) := by
    refine (congrArg SSet.π₀.mk ?_).trans
      ((π₀_mk_app_eq (CartesianMonoidalCategory.fst _ _)
        (hoPullback.π₀_mk_app_fst_eq _ _ w)).trans (congrArg SSet.π₀.mk ?_))
    · rfl
    · show (SSet.const ((D.obj (1 : ℕ)).objZero u) : Δ[0] ⟶ _).app (op ⦋0⦌)
          ((hoPullback.snd _ _).app (op ⦋0⦌) w) = _
      simp
  have hz : SSet.π₀.mk ((D.obj (1 : ℕ)).objZero u) =
      SSet.π₀.mk ((D.obj (1 : ℕ)).objZero du) := by
    refine hsrc.symm.trans ?_
    refine (π₀_mk_app_eq ((D.obj (1 : ℕ)).map (endHom 0).op) hw).trans
        ((hu (1 : ℕ) (op endIndex)).bijective_mapπ₀.1 ?_)
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    have h₁ := π₀_mk_app_eq (((ofGammaSpace P).obj (1 : ℕ)).map (endHom 0).op)
      (huf 1 (op arrowLevel) boundingCircle)
    have h₀ := π₀_mk_app_eq (((ofGammaSpace P).map (SegalGamma.unitHom (1 : ℕ))).app
      (op endIndex)) (huf 0 (op endIndex) e)
    have nat : ∀ {A B : Canon.MultiSimplicialSpace.{0} 3} (φ : A ⟶ B)
        {k k' : (Fin 3 → SimplexCategory)ᵒᵖ} (a : k ⟶ k') (x : (A.obj k) _⦋0⦌),
        (φ.app k').app (op ⦋0⦌) ((A.map a).app (op ⦋0⦌) x) =
          (B.map a).app (op ⦋0⦌) ((φ.app k).app (op ⦋0⦌) x) := fun φ _ _ a x =>
      congrArg (fun t => t.app (op ⦋0⦌) x) (φ.naturality a)
    refine (congrArg SSet.π₀.mk (nat (u'.app (1 : ℕ)) (endHom 0).op _)).trans (h₁.symm.trans ?_)
    refine Eq.trans ?_ (h₀.trans ?_)
    · let F : ofGammaSpace (Canon.PBordFr 3) ⟶ ofGammaSpace P :=
        Functor.whiskerLeft toCanonGamma (Functor.curry.map f)
      let G : PBordFrGamma 3 3 ⟶ ofGammaSpace P := framedComparison 3 ≫ F
      refine congrArg SSet.π₀.mk ?_
      refine (nat (G.app (1 : ℕ)) (endHom 0).op boundingCircle).symm.trans ?_
      refine (congrArg (fun x => ((G.app (1 : ℕ)).app (op endIndex)).app (op ⦋0⦌) x)
          he.symm).trans ?_
      exact congrArg (fun t => (t.app (op endIndex)).app (op ⦋0⦌) e)
        (G.naturality (SegalGamma.unitHom (1 : ℕ)))
    · refine congrArg SSet.π₀.mk ?_
      have natu : ∀ x : ((D.obj (0 : ℕ)).obj (op endIndex)) _⦋0⦌,
          ((u'.app (1 : ℕ)).app (op endIndex)).app (op ⦋0⦌)
              (((D.map (SegalGamma.unitHom (1 : ℕ))).app (op endIndex)).app (op ⦋0⦌) x) =
            (((ofGammaSpace P).map (SegalGamma.unitHom (1 : ℕ))).app (op endIndex)).app (op ⦋0⦌)
              (((u'.app (0 : ℕ)).app (op endIndex)).app (op ⦋0⦌) x) := fun x =>
        congrArg (fun t => (t.app (op endIndex)).app (op ⦋0⦌) x)
          (u'.naturality (SegalGamma.unitHom (1 : ℕ)))
      refine (natu _).symm.trans
        (congrArg (((u'.app (1 : ℕ)).app (op endIndex)).app (op ⦋0⦌)) ?_)
      refine (congrArg _ hd.symm).trans ?_
      exact nat (D.map (SegalGamma.unitHom (1 : ℕ))) _ d
  let g : zeroIndex 3 ⟶ endIndex := fun _ => SimplexCategory.const _ _ 0
  have r : ∀ y, ((D.obj (1 : ℕ)).map g.op).app (op ⦋0⦌) ((D.obj (1 : ℕ)).objZero y) = y :=
    fun y => by
    refine (map_app_map_app (D.obj (1 : ℕ)) _ _ y).trans ?_
    rw [hom_zeroIndex_ext (_ ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  have e₁ := congrArg (SSet.mapπ₀ ((D.obj (1 : ℕ)).map g.op)) hz
  have := (hD.2 (1 : ℕ)).2.1 (zeroIndex 3)
  refine ⟨hD.1, d, isEquivalentObj_of_nonempty_edge _ (nonempty_edge_of_π₀_mk_eq _ ?_)⟩
  exact ((congrArg SSet.π₀.mk (r u)).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    (e₁.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (r du)))).symm

end HigherFusion.Arm

end
