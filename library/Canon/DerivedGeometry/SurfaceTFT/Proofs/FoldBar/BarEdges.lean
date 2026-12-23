import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.BarActions
import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Edges of patterns of sheaves on constant tuples

A natural transformation `β : F ⟶ F'` turns an action on the maps out of `F X` into a family of
edges on the maps out of `X`.  For the transformations that forget a marked first or last entry
these are, for the sheaves on constant tuples, the edges of the right and of the left action of
sheaves on a stack on themselves.

See more: Lurie, *Higher algebra*, Notation 4.2.2.16.

## Main definitions and results

* `FieldTheoryResults.SurfaceTFT.alongEdge`: the family of edges.
* `FieldTheoryResults.SurfaceTFT.rightEdge`, `FieldTheoryResults.SurfaceTFT.leftEdge`: the edges of the two actions.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

section Along

variable {C D : Type w} [Category.{0} C] [Category.{0} D] {F F' : C ⥤ D} (β : F ⟶ F')
  {W W' Z Z' : SSet.{w}}

/-- The family of edges of an action along the edges of patterns of a transformation. -/
def alongEdge (X : C) (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    W ⊗ nerve (Under X) ⟶ (ihom (Δ[1] : SSet.{w})).obj Z :=
  MonoidalClosed.curry
    (lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ underHomotopy β X) ≫ c)

variable {β} {X Y : C}

/-- The edges followed by a map. -/
theorem alongEdge_comp_map (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) (h : Z ⟶ Z') :
    alongEdge β X c ≫ (ihom (Δ[1] : SSet.{w})).map h = alongEdge β X (c ≫ h) :=
  (MonoidalClosed.curry_natural_right _ _).symm.trans
    (congrArg MonoidalClosed.curry (Category.assoc _ _ _))

/-- The edges are natural in the values. -/
theorem whiskerRight_alongEdge (R : W' ⟶ W) (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    R ▷ nerve (Under X) ≫ alongEdge β X c = alongEdge β X (R ▷ _ ≫ c) := by
  rw [alongEdge, alongEdge, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  simp [comp_lift_assoc]

/-- The edges are natural in the object. -/
theorem whiskerLeft_alongEdge (f : X ⟶ Y) (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    W ◁ nerveMap (Under.map f) ≫ alongEdge β X c =
      alongEdge β Y (W ◁ nerveMap (Under.map (F.map f)) ≫ c) := by
  rw [alongEdge, alongEdge, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  have h := underHomotopy_map β f
  simp [comp_lift_assoc, h]

/-- The sources of the edges. -/
theorem alongEdge_arrowEnd_zero (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    alongEdge β X c ≫ arrowEnd Z 0 = W ◁ nerveMap (Under.post F) ≫ c := by
  rw [alongEdge, curry_arrowEnd, ← Category.assoc]
  refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [comp_lift]
  · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst, lift_snd_assoc,
      Category.id_comp, whiskerLeft_snd]
    exact (congrArg (· ≫ underHomotopy β X) (show lift (snd W (nerve (Under X)))
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = snd _ _ ≫ ι₀ by
        rw [ι₀, comp_lift, Category.comp_id, comp_const])).trans
      ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (ι₀_nerveHomotopy _)))

/-- The targets of the edges. -/
theorem alongEdge_arrowEnd_one (c : W ⊗ nerve (Under (F.obj X)) ⟶ Z) :
    alongEdge β X c ≫ arrowEnd Z 1 =
      W ◁ nerveMap (Under.post F' ⋙ Under.map (β.app X)) ≫ c := by
  rw [alongEdge, curry_arrowEnd, ← Category.assoc]
  refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp [comp_lift]
  · simp only [Category.assoc, lift_snd, comp_lift_assoc, lift_fst, lift_snd_assoc,
      Category.id_comp, whiskerLeft_snd]
    exact (congrArg (· ≫ underHomotopy β X) (show lift (snd W (nerve (Under X)))
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = snd _ _ ≫ ι₁ by
        rw [ι₁, comp_lift, Category.comp_id, comp_const])).trans
      ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·) (ι₁_nerveHomotopy _)))

/-- The edges lie over the edges of the transformation. -/
theorem alongEdge_map_eq {c : W ⊗ nerve (Under (F.obj X)) ⟶ Z} {h : Z ⟶ Z'} {e : nerve D ⟶ Z'}
    (hc : c ≫ h = snd _ _ ≫ nerveMap (Under.forget (F.obj X)) ≫ e) :
    alongEdge β X c ≫ (ihom (Δ[1] : SSet.{w})).map h = snd _ _ ≫ nerveMap (Under.forget X) ≫
      MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ nerveHomotopy β) ≫
        (ihom (Δ[1] : SSet.{w})).map e := by
  rw [alongEdge_comp_map, hc, alongEdge, ← MonoidalClosed.curry_natural_right,
    ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  refine congrArg MonoidalClosed.curry ?_
  have h := underHomotopy_forget β X
  simp [comp_lift_assoc, reassoc_of% h]

variable {S' : SSet.{w}} [Quasicategory W] {π : Z ⟶ S'}

/-- If invertible values go to coCartesian edges, so do the edges of patterns. -/
theorem isCoCartesianEdge_alongEdge {c : W ⊗ nerve (Under (F.obj X)) ⟶ Z}
    (hc : ∀ (x : W _⦋1⦌) (v : (nerve (Under (F.obj X))) _⦋1⦌), W.IsInvertibleEdge x →
      IsCoCartesianEdge π (c.app _ (x, v)))
    (k : (W ⊗ nerve (Under X) : SSet.{w}) _⦋0⦌) :
    IsCoCartesianEdge π (ihomEdge ((alongEdge β X c).app _ k)) := by
  rw [ihomEdge_app, alongEdge, MonoidalClosed.uncurry_curry, SSet.yonedaEquiv_comp]
  refine hc _ _ ?_
  refine (congrArg W.IsInvertibleEdge ?_).mpr
    ((InfinityCat.isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (X := W) k.1))
  exact const_app_one (A := (Δ[1] : SSet.{w})) k.1 (SSet.yonedaEquiv (𝟙 _))

end Along

/-- Forgetting the marked first entry. -/
abbrev forgetFirst : DeltaN.addMarkedFirst.{u}.op ⟶ 𝟭 (DeltaN.{u} 1)ᵒᵖ :=
  NatTrans.op DeltaN.skipMarkedFirst

/-- Forgetting the marked last entry. -/
abbrev forgetLast : DeltaN.addMarked.{u}.op ⟶ 𝟭 (DeltaN.{u} 1)ᵒᵖ :=
  NatTrans.op DeltaN.skipMarked

variable {k : Type u} [CommRing k] {S : Prestack k}

/-- The edges of the right action on sheaves on a stack of the sheaves on constant tuples. -/
abbrev rightEdge (Y : PerfectOver S) (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaSheaves Y (DeltaN.addMarkedFirst.op.obj X) ⊗ nerve (Under X) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y))) :=
  alongEdge forgetFirst X (deltaAction Y (DeltaN.addMarkedFirst.op.obj X))

/-- The edges of the left action on sheaves on a stack of the sheaves on constant tuples. -/
abbrev leftEdge (Y : PerfectOver S) (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    deltaSheaves Y (DeltaN.addMarked.op.obj X) ⊗ nerve (Under X) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj
        (associativeMonoidalTotal (qcProj ((PerfectOver.forget S).obj Y))) :=
  alongEdge forgetLast X (deltaAction Y (DeltaN.addMarked.op.obj X))

/-- The targets of the edges of a transformation to the identity are the moved action. -/
theorem alongEdge_deltaAction_arrowEnd_one (Y : PerfectOver S)
    {F : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ (DeltaN.{u + 1} 1)ᵒᵖ} (β : F ⟶ 𝟭 _)
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    alongEdge β X (deltaAction Y (F.obj X)) ≫ arrowEnd _ 1 =
      (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map (β.app X))) ▷ _ ≫
        deltaAction Y X :=
  (alongEdge_arrowEnd_one _).trans (deltaAction_map Y (β.app X)).symm

/-- The edges of the actions are natural in the object. -/
theorem alongEdge_deltaAction_natural (Y : PerfectOver S)
    {F F' : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ (DeltaN.{u + 1} 1)ᵒᵖ} (β : F ⟶ F')
    {X X' : (DeltaN.{u + 1} 1)ᵒᵖ} (f : X ⟶ X') :
    (sheaves S).map ((constantAt Y).map ((DeltaN.cut 1).map (F.map f))) ▷ _ ≫
        alongEdge β X' (deltaAction Y (F.obj X')) =
      deltaSheaves Y (F.obj X) ◁ nerveMap (Under.map f) ≫
        alongEdge β X (deltaAction Y (F.obj X)) :=
  (whiskerRight_alongEdge _ _).trans
    ((congrArg (alongEdge β X') (deltaAction_map Y (F.map f))).trans
      (whiskerLeft_alongEdge f _).symm)

/-- The edges of the actions commute with pullback. -/
theorem alongEdge_deltaAction_pullback {Y' Y : PerfectOver S} (g : Y' ⟶ Y)
    {F F' : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ (DeltaN.{u + 1} 1)ᵒᵖ} (β : F ⟶ F')
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    (sheaves S).map (constantPullback g ((DeltaN.cut 1).obj (F.obj X))) ▷ _ ≫
        alongEdge β X (deltaAction Y' (F.obj X)) =
      alongEdge β X (deltaAction Y (F.obj X)) ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (qcMonoidalPullback ((PerfectOver.forget S).map g)) :=
  (whiskerRight_alongEdge _ _).trans
    ((congrArg (alongEdge β X) (deltaAction_pullback g (F.obj X))).trans
      (alongEdge_comp_map _ _).symm)

/-- The edges of the actions are coCartesian. -/
theorem isCoCartesianEdge_alongEdge_deltaAction (Y : PerfectOver S)
    {F F' : (DeltaN.{u + 1} 1)ᵒᵖ ⥤ (DeltaN.{u + 1} 1)ᵒᵖ} (β : F ⟶ F')
    (X : (DeltaN.{u + 1} 1)ᵒᵖ) (k : (deltaSheaves Y (F.obj X) ⊗ nerve (Under X) : SSet) _⦋0⦌) :
    IsCoCartesianEdge (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y)))
      (ihomEdge ((alongEdge β X (deltaAction Y (F.obj X))).app _ k)) := by
  have := quasicategory_sheaves (S := S) ((constantAt Y).obj ((DeltaN.cut 1).obj (F.obj X)))
  exact isCoCartesianEdge_alongEdge (isCoCartesianEdge_deltaAction Y (F.obj X)) k

/-- The edges of the right action form families with a marked first entry. -/
theorem range_rightEdge_le (Y : PerfectOver S) (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    Subcomplex.range (rightEdge Y X) ≤
      rightSelfTensored (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) := by
  refine rightSelfTensored.range_le _ ?_ (isCoCartesianEdge_alongEdge_deltaAction Y _ X)
  have h₁ := alongEdge_map_eq (e := 𝟙 _) (β := forgetFirst) (X := X)
    ((deltaAction_proj Y _).trans (congrArg (snd _ _ ≫ ·) (Category.comp_id _).symm))
  refine h₁.trans (Eq.symm ?_)
  refine (congrArg (· ≫ NDelta.markedFirstArrow)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (alongEdge_deltaAction_arrowEnd_one Y _ X))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (deltaAction_proj Y X)).trans (whiskerRight_snd_assoc _ _ _))))).trans ?_
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The edges of the left action form families with a marked last entry. -/
theorem range_leftEdge_le (Y : PerfectOver S) (X : (DeltaN.{u + 1} 1)ᵒᵖ) :
    Subcomplex.range (leftEdge Y X) ≤
      selfTensored (associativeMonoidal (qcProj ((PerfectOver.forget S).obj Y))) := by
  refine selfTensored.range_le _ ?_ (isCoCartesianEdge_alongEdge_deltaAction Y _ X)
  have h₁ := alongEdge_map_eq (e := 𝟙 _) (β := forgetLast) (X := X)
    ((deltaAction_proj Y _).trans (congrArg (snd _ _ ≫ ·) (Category.comp_id _).symm))
  refine h₁.trans (Eq.symm ?_)
  refine (congrArg (· ≫ NDelta.markedArrow) (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (alongEdge_deltaAction_arrowEnd_one Y _ X))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (deltaAction_proj Y X)).trans (whiskerRight_snd_assoc _ _ _))))).trans ?_
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end FieldTheoryResults.SurfaceTFT

end
