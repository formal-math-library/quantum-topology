import Canon.HigherCat.CoherentNat.Witnesses.Invariance
import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete.Witnesses.CoherentPairs
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherFusion.GappedBoundary.CoherentHoPullback

/-!
# The part of a diagram of two modules between its outer objects

A homotopy coherent map out of the walking monad with two modules whose values at the outer
objects are `x` and `y` gives a diagram of the shape of the bar resolution in the arrows from `x`
to `y`. For this one needs that a coherent map out of a point is, up to homotopy, constant.

## Main results

* `FurtherTheory.GappedBoundary.π₀_eq_constDiagram_point`: a coherent map out of the point is
  constant.
* `FurtherTheory.GappedBoundary.exists_barPart_lift`: the part between the outer objects lies in
  the arrows between their values.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherTheory.GappedBoundary

variable {n : ℕ}

/-- The point as a shape with discrete levels. -/
abbrev pointCells (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ Type :=
  (Functor.const _).obj PUnit

/-- The element of the point at the zero multi-index is universal. -/
def pointUniversal (n : ℕ) : UniversalElement (pointCells n) (op (zeroIndex n)) where
  elt := PUnit.unit
  arrow {d} _ := (toZero d.unop).op
  map_arrow _ := rfl
  arrow_map _ := Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)

/-- The constant diagram at an object has that object as value at the zero multi-index. -/
theorem evalAt_constDiagram {S X : NUpleSimplicialSpace.{0} n} (x : X.Obj)
    (w : (S.obj (op (zeroIndex n))) _⦋0⦌) :
    (coherentNat.evalAt (op (zeroIndex n)) w).app (op ⦋0⦌) (constDiagram S X x) = x := by
  refine (coherentNat.evalAt_ofNatTrans _ _ w).trans ?_
  change (SSet.stdSimplex.isTerminalObj₀.from (S.obj (op (zeroIndex n))) ≫
    SSet.const ((X.map (toZero (zeroIndex n)).op).app (op ⦋0⦌) x)).app (op ⦋0⦌) w = _
  rw [SSet.comp_const]
  refine (SSet.yonedaEquiv_const _).trans ?_
  rw [show (toZero (zeroIndex n)).op = 𝟙 _ from Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _),
    X.map_id]
  rfl

/-- A coherent map out of the point is homotopic to the constant diagram at its value. -/
theorem π₀_eq_constDiagram_point {X : NUpleSimplicialSpace.{0} n}
    (φ : CoherentMap (pointCells n ⋙ discrete) X) :
    SSet.π₀.mk φ = SSet.π₀.mk (constDiagram (pointCells n ⋙ discrete) X
      ((coherentNat.evalAt (op (zeroIndex n)) (pointUniversal n).elt).app (op ⦋0⦌) φ)) :=
  ((pointUniversal n).isWeakEquivalence_evalAt X).bijective_mapπ₀.1
    (congrArg SSet.π₀.mk (evalAt_constDiagram _ _).symm)

/-- The map of the point given by an object of the walking monad with two modules. -/
def pickObject (w : (moduleCells Set.univ).obj (op (zeroIndex 3))) :
    pointCells 3 ⋙ discrete ⟶ moduleShape :=
  Functor.whiskerRight
    ({ app := fun K => ↾fun _ => (moduleCells Set.univ).map (toZero K.unop).op w
       naturality := fun K K' f => by
        ext
        exact (congrArg (fun g => (moduleCells Set.univ).map g w)
          (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _) :
            (toZero K'.unop).op = (toZero K.unop).op ≫ f)).trans rfl } :
      pointCells 3 ⟶ moduleCells Set.univ) discrete

/-- The multi-index `(0, k₀, k₁)` of a multi-index `(k₀, k₁)`, as a functor. -/
abbrev objectIndex : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (Fin 3 → SimplexCategory)ᵒᵖ :=
  (Prod.sectR ⦋0⦌ _ ⋙ consFunctor 2).op

/-- The map of multi-indices that reads off the end `i` of an arrow. -/
def endIndex (i : Fin 2) : arrowIndexFunctor ⟶ objectIndex :=
  NatTrans.op (Functor.whiskerRight
    { app := fun k => (SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 k)
      naturality := fun _ _ _ => Prod.ext
        ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) } (consFunctor 2))

/-- Reading off an end of an arrow is the simplicial operator of that end. -/
theorem whiskerRight_endIndex (i : Fin 2) (X : NUpleSimplicialSpace.{0} 3) :
    Functor.whiskerRight (endIndex i) X = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op :=
  rfl

/-- A cell of strings with one object is determined by that object. -/
theorem cell_ext_zero {b : ℕ} {v w : MonadModulesCell 0 b} (h : v.obj = w.obj) : v = w := by
  refine MonadModulesCell.ext_of_val h ?_ ?_
  · funext r i j hij
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    rw [v.len_self, w.len_self]
  · intro r s _ i j hij x
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
    exact absurd x.isLt (by simp [v.len_self])

/-- The map of the chains of the bar index category to the point. -/
def toPointCells : chainShape BarIndex ⟶ objectIndex ⋙ pointCells 3 ⋙ discrete :=
  Functor.whiskerRight
    ({ app := fun _ => ↾fun _ => PUnit.unit
       naturality := fun _ _ _ => rfl } :
      (initFunctor 1).op ⋙ (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙ nerve BarIndex ⟶
        objectIndex ⋙ pointCells 3) discrete

/-- The end `i` of the bar part of the walking modules is the outer object `w` of that end. -/
theorem barIncl_endIndex (i : Fin 2) (w : (moduleCells Set.univ).obj (op (zeroIndex 3)))
    (hw : w.1.obj 0 = if i = 0 then 0 else 2) :
    barIncl ≫ Functor.whiskerRight (endIndex i) moduleShape =
      toPointCells ≫ Functor.whiskerLeft objectIndex (pickObject w) := by
  ext K Δ σ
  refine Subtype.ext (cell_ext_zero (funext fun j => ?_))
  refine Eq.trans ?_ hw.symm
  exact Eq.trans rfl (show (if i = 0 then (0 : Fin 3) else 2) = _ from rfl)

/-- An end of the part between the outer objects is constant at the value of that object. -/
theorem π₀_postcomp_barPart {X : NUpleSimplicialSpace.{0} 3} (G : CoherentMap moduleShape X)
    (i : Fin 2) (w : (moduleCells Set.univ).obj (op (zeroIndex 3)))
    (hw : w.1.obj 0 = if i = 0 then 0 else 2) :
    SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).app (op ⦋0⦌)
      ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G))) =
      SSet.π₀.mk (coherentNat.ofNatTrans
        (({ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
            naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
          chainShape BarIndex ⟶ NUpleSimplicialSpace.const 2 Δ[0]) ≫
            X.objPoint (cellValue G (op (zeroIndex 3)) w))) := by
  have hh := congrFun (mapπ₀_eq_of_homotopyClass_mk_eq
    (coherentNat.homotopyClass_reindex_of_natTrans (endIndex i) moduleShape X)) (SSet.π₀.mk G)
  have e₁ : SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).app (op ⦋0⦌)
      ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
        ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G))) =
      SSet.π₀.mk ((coherentNat.precomp (toPointCells ≫ Functor.whiskerLeft objectIndex (pickObject w))
        (objectIndex ⋙ X)).app (op ⦋0⦌)
          ((coherentNat.reindex objectIndex moduleShape X).app (op ⦋0⦌) G)) := by
    rw [← barIncl_endIndex i w hw]
    exact congrArg (SSet.mapπ₀ (coherentNat.precomp barIncl (objectIndex ⋙ X))) hh
  refine e₁.trans ((congrArg (SSet.mapπ₀ (coherentNat.reindex objectIndex _ X ≫
    coherentNat.precomp toPointCells (objectIndex ⋙ X)))
      (π₀_eq_constDiagram_point ((coherentNat.precomp (pickObject w) X).app (op ⦋0⦌) G))).trans
    (congrArg SSet.π₀.mk ?_))
  have hv : (coherentNat.evalAt (op (zeroIndex 3)) (pointUniversal 3).elt).app (op ⦋0⦌)
      ((coherentNat.precomp (pickObject w) X).app (op ⦋0⦌) G) =
        cellValue G (op (zeroIndex 3)) w :=
    (congrArg (fun t => t.app (op ⦋0⦌) G)
      (coherentNat.precomp_evalAt (pickObject w) (op (zeroIndex 3))
        (pointUniversal 3).elt)).trans (congrArg
      (fun v => (coherentNat.evalAt (F := moduleShape) (G := X) (op (zeroIndex 3)) v).app (op ⦋0⦌) G)
      (Subtype.ext (cell_ext_zero (funext fun j => congrArg w.1.obj
        (Subsingleton.elim (α := Fin 1) _ _)))))
  rw [hv]
  let v := cellValue G (op (zeroIndex 3)) w
  let α : pointCells 3 ⋙ discrete ⟶ X :=
    ({ app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
       naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ } :
      pointCells 3 ⋙ discrete ⟶ NUpleSimplicialSpace.const 3 Δ[0]) ≫ pointMap X v
  have e : (coherentNat.reindex objectIndex (pointCells 3 ⋙ discrete) X).app (op ⦋0⦌)
      (constDiagram (pointCells 3 ⋙ discrete) X v) =
        coherentNat.ofNatTrans (Functor.whiskerLeft objectIndex α) := rfl
  refine ((congrArg ((coherentNat.precomp toPointCells (objectIndex ⋙ X)).app (op ⦋0⦌)) e).trans
    (coherentNat.precomp_ofNatTrans toPointCells (Functor.whiskerLeft objectIndex α))).trans
      (congrArg coherentNat.ofNatTrans ?_)
  ext K : 2
  change _ ≫ _ ≫ SSet.const _ = _ ≫ SSet.const _
  rw [SSet.comp_const, SSet.comp_const]
  exact (SSet.comp_const _ _).symm

/-- A coherent map out of the walking monad with two modules whose values at the outer objects
are `x` and `y` has its part between them in the arrows from `x` to `y`. -/
theorem exists_barPart_lift {X : NUpleSimplicialSpace.{0} 3}
    (kX : ∀ K, SSet.KanComplex (X.obj K)) {x y : X.Obj} (G : CoherentMap moduleShape X)
    (hx : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 0 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk x)
    (hy : ∀ w : (moduleCells Set.univ).obj (op (zeroIndex 3)), w.1.obj 0 = 2 →
      SSet.π₀.mk (cellValue G (op (zeroIndex 3)) w) = SSet.π₀.mk y) :
    ∃ D : CoherentMap (chainShape BarIndex) (X.homSpace x y),
      SSet.π₀.mk ((coherentNat.postcomp (chainShape BarIndex)
          (TensorCat.TCPresentation.homSpaceArrow X x y)).app (op ⦋0⦌) D) =
        SSet.π₀.mk ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
          ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G)) := by
  have k₀ : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌).obj K) := fun K => kX _
  let t : chainShape BarIndex ⟶ NUpleSimplicialSpace.const 2 Δ[0] :=
    { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
      naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have cst : ∀ z z' : X.Obj, SSet.π₀.mk z = SSet.π₀.mk z' →
      SSet.π₀.mk (coherentNat.ofNatTrans (t ≫ X.objPoint z)) =
        SSet.π₀.mk (coherentNat.ofNatTrans (t ≫ X.objPoint z')) := fun z z' h => by
    let c : (Functor.const _).obj (X.obj (op (zeroIndex 3))) ⟶ X.curry _⦋0⦌ :=
      { app := fun K => X.map (toZero ((consFunctor 2).obj (⦋0⦌, K.unop))).op
        naturality := fun K K' f => by
          refine (Category.id_comp _).trans ?_
          refine Eq.trans ?_ (X.map_comp _ _)
          exact congrArg X.map (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)) }
    have e : ∀ v : X.Obj, (coherentNat.constMap (chainShape BarIndex) c).app (op ⦋0⦌) v =
        coherentNat.ofNatTrans (t ≫ X.objPoint v) := fun v =>
      (coherentNat.constMap_app_zero _ _ v).trans (congrArg coherentNat.ofNatTrans
        (NatTrans.ext (funext fun K =>
          (SSet.const_comp _ _).trans (SSet.comp_const _ _).symm)))
    rw [← e, ← e]
    exact congrArg (SSet.mapπ₀ (coherentNat.constMap (chainShape BarIndex) c)) h
  have obj : ∀ o : Fin 2, ∃ w : (moduleCells Set.univ).obj (op (zeroIndex 3)),
      w.1.obj 0 = if o = 0 then 0 else 2 := fun o =>
    ⟨⟨MonadModulesCell.restrict (a := ⦋1⦌) (b := ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ o) (𝟙 _)
      (BarIndex.toModulesCell (ComposableArrows.mk₀ (show BarIndex from (0 : ℕ)))),
      fun _ => trivial⟩, rfl⟩
  obtain ⟨v₀, h₀⟩ := obj 0
  obtain ⟨v₁, h₁⟩ := obj 1
  obtain ⟨D, hD⟩ := coherentNat.exists_lift_hoPullbackFunctor
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (X.objPoint x) (X.objPoint y))
    (fun K => kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K))
    ((coherentNat.precomp barIncl (arrowIndexFunctor ⋙ X)).app (op ⦋0⦌)
      ((coherentNat.reindex arrowIndexFunctor moduleShape X).app (op ⦋0⦌) G))
    (coherentNat.ofNatTrans t) (by
      have two : ∀ {A B Z : NUpleSimplicialSpace.{0} 2} (α : A ⟶ B) (β : B ⟶ Z)
          (c : CoherentMap (chainShape BarIndex) A),
          (coherentNat.postcomp _ β).app (op ⦋0⦌) ((coherentNat.postcomp _ α).app (op ⦋0⦌) c) =
            (coherentNat.postcomp _ (α ≫ β)).app (op ⦋0⦌) c := fun α β c =>
        (congrArg (fun f => f.app (op ⦋0⦌) c) (coherentNat.postcomp_comp _ α β)).symm
      refine π₀_eq_of_components k₀ k₀ ?_ ?_
      all_goals refine (congrArg SSet.π₀.mk (two _ _ _)).trans (Eq.trans ?_
        (congrArg SSet.π₀.mk ((two _ _ _).trans (coherentNat.postcomp_ofNatTrans _ _))).symm)
      · rw [lift_fst, lift_fst]
        exact (π₀_postcomp_barPart G 0 v₀ h₀).trans (cst _ _ (hx v₀ h₀))
      · rw [lift_snd, lift_snd]
        exact (π₀_postcomp_barPart G 1 v₁ h₁).trans (cst _ _ (hy v₁ h₁)))
  exact ⟨D, congrArg SSet.π₀.mk hD⟩

end FurtherTheory.GappedBoundary
