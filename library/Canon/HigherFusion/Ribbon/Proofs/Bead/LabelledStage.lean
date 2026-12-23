import Canon.TangleGeneral.Labels.Proofs.LabelMap
import Canon.TangleGeneral.Continuous.Proofs.Comparison
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.LabelFamily
import Canon.TangleGeneral.Slices.Proofs.LabelledZero.StageOneLocal

/-!
# One point suffices among continuous families of labelled points

In dimension zero the empty tangles with the families of labelled points at the origin include
locally in the labelled tangles, as one coloured point does in coloured configurations, and so
also in the continuous families of labelled members.  Empty families and families of single
points are kept when the points of labels are moved.

## Main definitions

* `HigherFusion.Bead.emptyMembers π`: the empty continuous families.
* `HigherFusion.Bead.pointMembers π`: the continuous families of one point at the origin.

## Main results

* `HigherFusion.Bead.isLocal_labelledStageOne`: empty tangles and single points suffice.
* `HigherFusion.Bead.isLocal_memberStageOne`: so they do among continuous families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.DimensionZero
open TangleGeneral.Labels (LabelledSimplex Labelled PathSpace pathMap pathStart emptyLabelled
  pointFamilyBase pointFamilyMap labelModel mapPointModel)
open TangleGeneral.Local (IsLocal isLocal_of_levelwise)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion.Bead

/-- **Empty tangles and the families of single points suffice among labelled tangles of dimension
zero.** -/
theorem isLocal_labelledStageOne {P : Type} [TopologicalSpace P] {k : ℕ}
    (a : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 0))))) :
    IsLocal (pushout.desc (emptyLabelled a) (pointFamilyMap a (.id P) (apply_eq_basePoint a))
      (TangleGeneral.Labels.cellBoundary_pointFamilyMap a (.id P)
        (apply_eq_basePoint a)).symm) := by
  let Q := ContinuousMap.yonedaPresheaf extSimplexTop P
  have := TangleGeneral.Local.mono_whiskerRight
    (representableBoundaryι.{0} (cellIndex (k + 0) k)) Q
  have := TangleGeneral.Local.mono_whiskerRight
    (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))) (colourSpace P)
  let p := Functor.whiskerLeft (representableBoundary.{0} (cellIndex (k + 0) k))
    ((tensoringRight SSet.{0}).map (extSing.toSing P))
  let r := Functor.whiskerLeft (representable.{0} (cellIndex (k + 0) k))
    ((tensoringRight SSet.{0}).map (extSing.toSing P))
  have wb : Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
      (tensorRight Q) ≫ r = p ≫ Functor.whiskerRight
        (representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))) (tensorRight (colourSpace P)) := by
    ext m : 2
    exact (whisker_exchange ((representableBoundaryι.{0} (cellIndex (k + 0) (k + 0))).app m)
      (extSing.toSing P)).symm
  have wa : pointFamilyBase Q ≫ toPointDiagram _ = p ≫ toPointDiagram _ :=
    toPointDiagram_unique _ _ _
  let s := pushout.map (pointFamilyBase Q) (Functor.whiskerRight
    (representableBoundaryι.{0} (cellIndex (k + 0) k)) (tensorRight Q)) _ _
    (toPointDiagram _) r p wa wb
  have hs : IsLocal s :=
    IsLocal.pushout_map (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _)
      (p := p) (q := toPointDiagram _) (r := r) wa wb (pushout.inl_desc _ _ _)
      (pushout.inr_desc _ _ _)
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        ((CobordismLow.isWeakEquivalence_toSing P).tensor_left _))
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        (IntN.isWeakEquivalence_toUnit (k + 0) K))
      (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
        ((CobordismLow.isWeakEquivalence_toSing P).tensor_left _))
  refine IsLocal.of_comp_right (β := toColoured a)
    (isLocal_of_levelwise fun K ↦ (Bridge.isWeakEquivalence_iff _).2
      (isWeakEquivalence_toColoured_app a K)) ?_
  convert hs.comp (isLocal_stageOne P (k + 0)) using 1
  apply pushout.hom_ext
  · rw [← Category.assoc, pushout.inl_desc, emptyLabelled_toColoured, ← Category.assoc,
      pushout.inl_desc, Category.assoc, pushout.inl_desc]
  · rw [← Category.assoc, pushout.inr_desc, pointFamilyMap_toColoured, ← Category.assoc,
      pushout.inr_desc, Category.assoc, pushout.inr_desc]
    rfl

variable {X : Type} [TopologicalSpace X] {k : ℕ} (π : C(X, Plane k 0))

/-- The empty continuous families. -/
def emptyMembers : IntN (k + 0) ⟶ (labelModel π).diagram :=
  emptyLabelled (pathStart π) ≫ toLabelDiagram π

/-- The continuous families of one point at the origin, with all labels. -/
def pointMembers :
    representable.{0} (cellIndex (k + 0) k) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop (PathSpace π)) ⟶
      (labelModel π).diagram :=
  pointFamilyMap (pathStart π) (.id _) (apply_eq_basePoint _) ≫ toLabelDiagram π

/-- The points are empty on the boundary of the cell. -/
theorem boundary_pointMembers :
    pointFamilyBase _ ≫ emptyMembers π =
      Functor.whiskerRight (representableBoundaryι.{0} (cellIndex (k + 0) k))
        (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop (PathSpace π))) ≫
          pointMembers π := by
  rw [emptyMembers, pointMembers, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (TangleGeneral.Labels.cellBoundary_pointFamilyMap (pathStart π)
    (.id _) (apply_eq_basePoint _)).symm

/-- A square of simplicial sets over a product, at a simplex of the product. -/
theorem app_eq_of_fst_comp {A A' I B Q : SSet.{0}} {ι : A ⟶ A'} {d : A' ⟶ I} {e : I ⟶ B}
    {m : A' ⊗ Q ⟶ B} (h : (CartesianMonoidalCategory.fst A Q ≫ ι ≫ d) ≫ e = ι ▷ Q ≫ m)
    {L : SimplexCategoryᵒᵖ} (a : A.obj L) (q : Q.obj L) :
    e.app L (d.app L (ι.app L a)) = m.app L ((ι.app L a, q) : _ × _) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h L) ((a, q) : _ × _)

/-- A family of one point at a simplex of the boundary of the cell is empty. -/
theorem boundary_pointMembers_app {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (f : ((representableBoundary.{0} (cellIndex (k + 0) k)).obj K).obj L)
    (u : (ContinuousMap.yonedaPresheaf extSimplexTop (PathSpace π)).obj L) :
    ((emptyMembers π).app K).app L (((representable.desc (Tang.pointIntervals k 0)).app K).app L
        (((representableBoundaryι.{0} (cellIndex (k + 0) k)).app K).app L f)) =
      ((pointMembers π).app K).app L
        ((((representableBoundaryι.{0} (cellIndex (k + 0) k)).app K).app L f, u) : _ × _) := by
  have h := NatTrans.congr_app (boundary_pointMembers π) K
  rw [NatTrans.comp_app, NatTrans.comp_app, pointFamilyBase, NatTrans.comp_app,
    NatTrans.comp_app] at h
  exact app_eq_of_fst_comp h f u

/-- **Empty families and families of single points suffice among continuous families.** -/
theorem isLocal_memberStageOne :
    IsLocal (pushout.desc (emptyMembers π) (pointMembers π) (boundary_pointMembers π)) := by
  have h := (isLocal_labelledStageOne (pathStart π)).comp (β := toLabelDiagram π)
    (isLocal_of_levelwise fun K ↦
      (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toLabelDiagram π K))
  refine (congrArg IsLocal ?_).mp h
  apply pushout.hom_ext
  · simp only [pushout.inl_desc, pushout.inl_desc_assoc]
    rfl
  · simp only [pushout.inr_desc, pushout.inr_desc_assoc]
    rfl

variable {n : ℕ} {Y : Type} [TopologicalSpace Y]

section

variable {π : C(X, Plane k n)} {π' : C(Y, Plane k n)}

/-- **Continuous families and moving the points of labels commute.** -/
theorem toLabelDiagram_mapPointModel (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y) :
    toLabelDiagram π' ≫ mapPointModel f hf =
      Labelled.map (r := 0) (a := pathStart π') (a' := pathStart π) (pathMap f hf) (fun _ ↦ rfl) ≫
        toLabelDiagram π := by
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun σ ↦ ?_
  refine Subtype.ext (funext fun s ↦ TangMember.ext rfl (funext fun e ↦ ?_))
  let σ' : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (K.unop i).len) L.unop.len :=
    ((Labelled.map (r := 0) (a := pathStart π') (a' := pathStart π) (pathMap f hf)
      fun _ ↦ rfl).app K).app L σ
  change ((simplexMembers σ (stdToExt s)).label e).map (pathMap f hf) =
    (simplexMembers σ' (stdToExt s)).label e
  by_cases he : e ∈ (simplexMembers σ (stdToExt s)).base.union
  · rw [label_simplexMembers_of_mem σ he, label_simplexMembers_of_mem σ' he]
    rfl
  · rw [label_simplexMembers_of_notMem σ he, label_simplexMembers_of_notMem σ' he]
    rfl

end

variable {π} {π' : C(Y, Plane k 0)} (f : C(Y, X)) (hf : ∀ y, π (f y) = π' y)

/-- Moving the points of labels keeps the empty families. -/
theorem emptyMembers_mapPointModel : emptyMembers π' ≫ mapPointModel f hf = emptyMembers π := by
  rw [emptyMembers, Category.assoc, toLabelDiagram_mapPointModel, ← Category.assoc]
  exact congrArg (· ≫ toLabelDiagram π)
    (TangleGeneral.Labels.emptyLabelled_map (a := pathStart π') (a' := pathStart π) (pathMap f hf)
      fun _ ↦ rfl)

/-- Moving the points of labels moves the labels of the families of one point. -/
theorem pointMembers_mapPointModel {K : (Fin (k + 0) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (g : K.unop ⟶ cellIndex (k + 0) k)
    (u : C(ExtSimplex L.unop.len, PathSpace π')) :
    ((mapPointModel f hf).app K).app L (((pointMembers π').app K).app L (ULift.up g, u)) =
      ((pointMembers π).app K).app L (ULift.up g, (pathMap f hf).comp u) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (toLabelDiagram_mapPointModel (π := π) f hf) K) L)
      (((pointFamilyMap (pathStart π') (.id _) (apply_eq_basePoint _)).app K).app L
        (ULift.up g, u))).trans ?_
  exact congrArg (((toLabelDiagram π).app K).app L)
    (LabelledSimplex.ext_label rfl fun _ _ _ ↦ rfl)

end HigherFusion.Bead
