/-
The counit followed by the right adjoint, as the class of an edge of arrows in the target.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AdjunctionPoints
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.StrictEdges
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.TipNaturality

/-!
# The counit edge

The image of the counit followed by the right adjoint is a strict edge of the space of arrows
between the named ends; its class is split epimorphic.

## Main definitions

* `HigherFusion.SplitColimits.counitEdge`, `HigherFusion.SplitColimits.counitHom`

## Main results

* `HigherFusion.SplitColimits.counitHom_eq`: it is the image of the counit of the walking
  adjunction.
* `HigherFusion.SplitColimits.exists_section_counitHom`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell stepCell counitRight right rightWord rightCounit)

/-- The class of a strict edge between strict edges is carried to the class of the image. -/
theorem homMk_objMap_point {n : ℕ} {Y Z : NUpleSimplicialSpace.{0} (n + 1)} (f : Y ⟶ Z)
    {x y : Y.Obj} {x' y' : Z.Obj} (hx : objMap f x = x') (hy : objMap f y = y')
    (e : (Y.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource Y.zeroSlice e = Y.objZero x)
    (ht : edgeTarget Y.zeroSlice e = Y.objZero y)
    (hs' : edgeSource Z.zeroSlice (((zeroSliceMap f).app (op ⦋1⦌)).app (op ⦋0⦌) e) = Z.objZero x')
    (ht' : edgeTarget Z.zeroSlice (((zeroSliceMap f).app (op ⦋1⦌)).app (op ⦋0⦌) e) =
      Z.objZero y') :
    hoCat.homMk (objMap (homSpaceMapOfEq f hx hy) (mapSpace.point Y.zeroSlice e hs ht)) =
      hoCat.homOfEdge (((zeroSliceMap f).app (op ⦋1⦌)).app (op ⦋0⦌) e) hs' ht' := by
  subst hx hy
  rw [homSpaceMapOfEq_rfl]
  exact (hoCat.map_map_homMk f _).symm.trans (map_homOfEdge f e hs ht)

variable {n : ℕ} {S : NUpleSimplicialSpace.{0} (n + 1)} {x y : S.Obj}

/-- The cell under an arrow with constant paths. -/
theorem homCell_arrowAt {K : (Fin n → SimplexCategory)ᵒᵖ} (v : ((S.curry _⦋1⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd S j v = objVertex S (![x, y] j) K) : homCell (arrowAt v h) = v :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (Equiv.apply_symm_apply _ _))

/-- The image of an arrow with constant paths has constant paths. -/
theorem homSpaceMap_app_arrowAt {Y : NUpleSimplicialSpace.{0} (n + 1)} (f : S ⟶ Y)
    {K : (Fin n → SimplexCategory)ᵒᵖ} (v : ((S.curry _⦋1⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd S j v = objVertex S (![x, y] j) K)
    (h' : ∀ j, cellEnd Y j (imageCell f v) = objVertex Y (![objMap f x, objMap f y] j) K) :
    ((homSpaceMap f x y).app K).app (op ⦋0⦌) (arrowAt v h) = arrowAt (imageCell f v) h' :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

/-- The cell under the point of an edge. -/
theorem homCell_point (e : (S.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource S.zeroSlice e = S.objZero x) (ht : edgeTarget S.zeroSlice e = S.objZero y) :
    homCell (S := S) (x := x) (y := y) (K := op (zeroIndex n))
      (mapSpace.point S.zeroSlice e hs ht) = e := by
  unfold mapSpace.point homCell homProj
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_const e)
  exact hoPullback.lift_fst _

section Walking

/-- The ends of the step of the counit followed by the right adjoint. -/
theorem cellEnd_counitStep (j : Fin 2) :
    cellEnd adjunctionShape (K := op (edgeIndex ⦋1⦌)) j
        (stepCell counitRight 0 2 (by decide)) =
      objVertex adjunctionShape (![two, one] j) (op (edgeIndex ⦋1⦌)) := by
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  fin_cases j <;>
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

end Walking

variable {X : NUpleSimplicialSpace.{0} 3} (a : adjunctionShape ⟶ X) {u z : X.Obj}
  (hu : objMap a one = u) (hz : objMap a two = z)

/-- The counit followed by the right adjoint, as an edge. -/
def counitEdge : ((X.homSpace z u).zeroSlice _⦋1⦌) _⦋0⦌ :=
  arrowAt (imageCell a (K := op (edgeIndex ⦋1⦌)) (stepCell counitRight 0 2 (by decide))) fun j =>
    (cellEnd_imageCell a j (cellEnd_counitStep j)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases j <;> assumption))

/-- The ends of the counit edge. -/
theorem counitEdge_ends :
    edgeSource (X.homSpace z u).zeroSlice (counitEdge a hu hz) =
        (X.homSpace z u).objZero (wordArrow a hu hz) ∧
      edgeTarget (X.homSpace z u).zeroSlice (counitEdge a hu hz) =
        (X.homSpace z u).objZero (rightArrow a hu hz) := by
  constructor
  · refine ((map_arrowAt _ _ _).trans ?_).trans (map_arrowAt _ _ _).symm
    refine arrowAt_congr ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (((curryMap a).app (op ⦋1⦌)).naturality _) (op ⦋0⦌)) _).symm.trans ((congrArg (imageCell a)
        ?_).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
          (((curryMap a).app (op ⦋1⦌)).naturality _) (op ⦋0⦌)) _))) _ _
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  · refine ((map_arrowAt _ _ _).trans ?_).trans (map_arrowAt _ _ _).symm
    refine arrowAt_congr ((ConcreteCategory.congr_hom (NatTrans.congr_app
      (((curryMap a).app (op ⦋1⦌)).naturality _) (op ⦋0⦌)) _).symm.trans ((congrArg (imageCell a)
        ?_).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
          (((curryMap a).app (op ⦋1⦌)).naturality _) (op ⦋0⦌)) _))) _ _
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)

/-- The counit followed by the right adjoint, between named arrows. -/
def counitHom : hoCat.mk (wordArrow a hu hz) ⟶ hoCat.mk (rightArrow a hu hz) :=
  hoCat.homOfEdge (counitEdge a hu hz) (counitEdge_ends a hu hz).1 (counitEdge_ends a hu hz).2

/-- The image of an arrow between named ends. -/
theorem objMap_segArrow (i j : Fin 5) (h : i ≤ j) {p q : adjunctionShape.Obj}
    (hp : ![one, two, one, two, one] i = p) (hq : ![one, two, one, two, one] j = q)
    (A : (adjunctionShape.homSpace p q).Obj)
    (hA : homCell (K := op (zeroIndex 2)) A = segCell i j h) :
    objMap (homSpaceMap a p q) A = segArrow a i j h (by rw [hp]) (by rw [hq]) := by
  have e : A = arrowAt (segCell i j h) (fun e => (cellEnd_segCell i j h e).trans
      (congrArg (fun o => objVertex adjunctionShape o _) (by fin_cases e <;> assumption))) :=
    homCell_injective AdjunctionCells.hasConstantPaths (hA.trans (homCell_arrowAt _ _).symm)
  rw [e, ← homSpaceMapOfEq_rfl a p q]
  exact homSpaceMapOfEq_arrowAt a rfl rfl _ _ _

/-- The arrows of the walking adjunction are carried to the named arrows. -/
theorem objMap_homSpaceMap_words :
    objMap (homSpaceMap a two one) rightWord = wordArrow a rfl rfl ∧
      objMap (homSpaceMap a two one) right = rightArrow a rfl rfl :=
  ⟨objMap_segArrow a 1 4 _ rfl rfl _ AdjunctionCells.homCell_rightWord,
    objMap_segArrow a 1 2 _ rfl rfl _ AdjunctionCells.homCell_right⟩

/-- The counit of the walking adjunction followed by `g`, as the point of an edge. -/
theorem rightCounit_eq_point :
    ∃ hs ht, mapSpace.point (adjunctionShape.homSpace two one).zeroSlice
      (x := (adjunctionShape.homSpace two one).objZero rightWord)
      (y := (adjunctionShape.homSpace two one).objZero right)
      (arrowAt (stepCell counitRight 0 2 (by decide)) cellEnd_counitStep) hs ht = rightCounit := by
  have hK := hasConstantPaths_homSpace _ AdjunctionCells.hasConstantPaths two one
  have hv : ∀ (A : (adjunctionShape.homSpace two one).Obj) (K : (Fin 2 → SimplexCategory)ᵒᵖ)
      (f : op (zeroIndex 2) ⟶ K),
      homCell (K := K) (((adjunctionShape.homSpace two one).map f).app (op ⦋0⦌) A) =
        ((adjunctionShape.curry _⦋1⦌).map f).app (op ⦋0⦌) (homCell A) :=
    fun A K f => homCell_map f A
  refine ⟨?_, ?_, ?_⟩
  · refine homCell_injective AdjunctionCells.hasConstantPaths ((homCell_map _ _).trans
      (Eq.trans ?_ (hv rightWord _ _).symm))
    refine (congrArg _ (homCell_arrowAt _ _)).trans
      (Eq.trans ?_ (congrArg _ AdjunctionCells.homCell_rightWord.symm))
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  · refine homCell_injective AdjunctionCells.hasConstantPaths ((homCell_map _ _).trans
      (Eq.trans ?_ (hv right _ _).symm))
    refine (congrArg _ (homCell_arrowAt _ _)).trans
      (Eq.trans ?_ (congrArg _ AdjunctionCells.homCell_right.symm))
    exact FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  · refine homCell_injective hK (homCell_injective AdjunctionCells.hasConstantPaths ?_)
    exact ((congrArg homCell (homCell_point _ _ _)).trans (homCell_arrowAt _ _)).trans
      AdjunctionCells.twoCell_rightCounit.symm

/-- **The counit edge is the image of the counit followed by the right adjoint.** -/
theorem counitHom_eq :
    counitHom a rfl rfl = hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap a two one)
      (objMap_homSpaceMap_words a).1 (objMap_homSpaceMap_words a).2) rightCounit) := by
  have e := rightCounit_eq_point
  obtain ⟨hs, ht, e⟩ := e
  rw [← e]
  refine Eq.symm ((homMk_objMap_point _ _ _ _ hs ht ?_ ?_).trans
    (hoCat.homOfEdge_congr _ ?_ _ _ _ _))
  · exact ((edgeSource_map (zeroSliceMap (homSpaceMap a two one)) _).trans ((congrArg _ hs).trans
      (zeroSliceMap_objZero _ _))).trans (congrArg _ (objMap_homSpaceMap_words a).1)
  · exact ((edgeTarget_map (zeroSliceMap (homSpaceMap a two one)) _).trans ((congrArg _ ht).trans
      (zeroSliceMap_objZero _ _))).trans (congrArg _ (objMap_homSpaceMap_words a).2)
  · exact homSpaceMap_app_arrowAt a _ _ _

/-- The counit followed by the right adjoint has a section. -/
theorem exists_section_counitHom :
    ∃ s : hoCat.mk (rightArrow a hu hz) ⟶ hoCat.mk (wordArrow a hu hz),
      s ≫ counitHom a hu hz = 𝟙 _ := by
  subst hu hz
  have key : ∀ {q q' r r' : _} (hq : objMap (homSpaceMap a two one) q = q')
      (hr : objMap (homSpaceMap a two one) r = r')
      (f : ((adjunctionShape.homSpace two one).homSpace q r).Obj)
      (g : ((adjunctionShape.homSpace two one).homSpace r q).Obj)
      (_ : hoCat.homMk g ≫ hoCat.homMk f = 𝟙 _),
      ∃ s, s ≫ hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMap a two one) hq hr) f) = 𝟙 _ := by
    intro q q' r r' hq hr f g h
    subst hq hr
    refine ⟨hoCat.homMk (objMap (homSpaceMap (homSpaceMap a two one) r q) g), ?_⟩
    rw [homSpaceMapOfEq_rfl, ← hoCat.map_map_homMk, ← hoCat.map_map_homMk]
    exact ((hoCat.map _).map_comp _ _).symm.trans
      ((congrArg _ h).trans ((hoCat.map _).map_id _))
  rw [counitHom_eq]
  exact key _ _ rightCounit AdjunctionCells.rightUnit
    AdjunctionCells.rightUnit_comp_rightCounit

end HigherFusion.SplitColimits
