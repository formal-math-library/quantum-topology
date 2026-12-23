/-
The values of a boundary theory at surfaces times the half-interval, when its value at the point
has only the identity as endomorphism.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.GraphSheet
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArcValues
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.EmptySource
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerSurface
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ThreeCellLifts
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.SpanLift

/-!
# Values at surfaces

If the value at the point of a boundary theory is a 1-morphism out of a unit of the fully
dualizable part with only the identity as endomorphism, its values at closed surfaces times the
half-interval are zero.

## Main results

* `HigherFusion.FusEmbedding.not_isNonzeroThreeMorphism_surface`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open HigherCat.Bridge (π₀_mk_app_eq)
open FusionFieldTheory.ZeroUniverse (isCompleteNFoldSegal_curry_obj)

noncomputable section

namespace HigherFusion

/-- A vertex of a cell of two composable arrows which is, up to paths, degenerate on an object is
that object, up to paths. -/
theorem π₀_mk_twoVertex_of_objZero {Z : NUpleSimplicialSpace.{0} 1} (t : (Z.curry _⦋2⦌).Obj)
    (w : Z.Obj) (j : Fin 3)
    (h : SSet.π₀.mk (((Z.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app
        (op (zeroIndex 0))).app (op ⦋0⦌) t) = SSet.π₀.mk (Z.objZero w)) :
    SSet.π₀.mk ((Z.map (twoVertex j).op).app (op ⦋0⦌) t) = SSet.π₀.mk (X := Z.core) w := by
  let g : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋0⦌, zeroIndex 0) :=
    fun i => Fin.cases (𝟙 _) (fun l => l.elim0) i
  let v : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
    (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ j, 𝟙 (zeroIndex 0)) :
      ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶ (⦋2⦌, zeroIndex 0))
  have hj : g ≫ v = twoVertex j := funext fun i => by
    fin_cases i
    exact Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋2⦌ j)
  refine ((congrArg SSet.π₀.mk (map_map_eq Z g v hj t)).symm.trans
    (π₀_mk_app_eq (Z.map g.op) h)).trans (congrArg SSet.π₀.mk ?_)
  refine (map_map_eq Z g _ (hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _)) w).trans ?_
  rw [op_id, Z.map_id]
  rfl

section Under

variable {X : NUpleSimplicialSpace.{0} 3} {x y : X.Obj} {f g : (oneHom X x y).Obj}
  {θ θ' : (twoHom X f g).Obj} (v : ((twoHom X f g).homSpace θ θ').Obj)

/-- The cell under a 3-morphism equivalent to a cell lies in its component. -/
theorem π₀_mk_cellUnder_of_isEquivalentObj (hX : IsCompleteNFoldSegal X)
    {c : (X.obj (op (threeLevel ⦋1⦌))) _⦋0⦌}
    (hv : IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌)
      (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap (doubleArrowMap X f g) θ θ') v)) c) :
    SSet.π₀.mk (cellUnder f g (k := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        (objMap (homSpaceArrow (n := 0) (twoHom X f g) θ θ') v)) = SSet.π₀.mk c :=
  (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) v)
    (homSpaceMap_app_comp_fst (doubleArrowMap X f g) θ θ' (op (zeroIndex 0)))).symm).trans
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_curry_obj
      (isCompleteNFoldSegal_curry_obj (isCompleteNFoldSegal_curry_obj hX ⦋1⦌) ⦋1⦌) ⦋1⦌) _ _).1 hv)

/-- The source of a 3-morphism lies in the component of the source of its cell. -/
theorem π₀_mk_doubleArrowMap_source {c : (X.obj (op (threeLevel ⦋1⦌))) _⦋0⦌}
    (h : SSet.π₀.mk (cellUnder f g (k := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
        (objMap (homSpaceArrow (n := 0) (twoHom X f g) θ θ') v)) = SSet.π₀.mk c) :
    SSet.π₀.mk (objMap (doubleArrowMap X f g) θ) =
      SSet.π₀.mk ((X.map (DualizablePart.topFace 0).op).app (op ⦋0⦌) c) :=
  (π₀_mk_app_eq ((doubleArrowMap X f g).app (op (zeroIndex 1)))
    (π₀_mk_map_arrowVertex (twoHom X f g) ![θ, θ'] v 0)).symm.trans
      ((congrArg SSet.π₀.mk (cellUnder_map f g (arrowVertex 0) _)).trans
        (π₀_mk_app_eq (X.map (DualizablePart.topFace 0).op) h))

end Under

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)
  {a b : (E.part.obj (1 : ℕ)).Obj} (ha : IsUnitObj E.part a)
  {Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj}
  {f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj} (hf : E.IsPartBoundaryValue Zb f)
include ha hf

/-- **The values at closed surfaces times the half-interval are zero**, when the value at the
point has only the identity as endomorphism. -/
theorem not_isNonzeroThreeMorphism_surface
    [Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace a b).idHom f)))]
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (hq : IsClosedCell 2 q)
    (hp : IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ¬ IsNonzeroThreeMorphism (C.obj (1 : ℕ))
      ((symmMonoidalFun.evalAt C (op (loopIndex 3 (zeroIndex 0))) p).app (op ⦋0⦌) Zb) := by
  rintro ⟨x, y, f₁, g₁, θ, θ', v, hv, s, hs⟩
  have hX : IsCompleteNFoldSegal (C.obj (1 : ℕ)) := E.isPart.1.2 (1 : ℕ)
  have hZ : IsCompleteNFoldSegal (twoHom (C.obj (1 : ℕ)) f₁ g₁) :=
    isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX x y) f₁ g₁
  have hv' := π₀_mk_cellUnder_of_isEquivalentObj v hX
    (c := bordValue Zb (K := op (threeLevel ⦋1⦌)) p) hv
  -- the source is the unit
  obtain ⟨e, he⟩ := exists_unitPush_source hp
  have hsrc : SSet.π₀.mk (objMap (doubleArrowMap (C.obj (1 : ℕ)) f₁ g₁) θ) = SSet.π₀.mk
      (((C.obj (1 : ℕ)).map (toZero (loopIndex 2 (zeroIndex 1))).op).app (op ⦋0⦌)
        (objMap (E.partι.app (1 : ℕ)) a)) :=
     (π₀_mk_doubleArrowMap_source v hv').trans
      ((π₀_mk_bordValue_map Zb (DualizablePart.topFace 0).op p).symm.trans
        (E.π₀_mk_bordValue_empty ha Zb he))
  obtain ⟨a', b', ha', hb', f₀, g₀, hf', hg', θ₁, hθ₁, -⟩ := E.exists_twoHom_lift θ
    (((E.part.obj (1 : ℕ)).map (toZero (loopIndex 2 (zeroIndex 1))).op).app (op ⦋0⦌) a)
    (hsrc.trans (congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) a)
      ((E.partι.app (1 : ℕ)).naturality (toZero (loopIndex 2 (zeroIndex 1))).op)).symm))
  -- the middle is zero in the part
  obtain ⟨xx, hf₀, hh, bf, hb, hli, J, hc, hlong, hmid, harc⟩ :=
    exists_middle_isArcComposite_of_surface hq hp
  obtain ⟨u, hu⟩ := exists_app_eq_evalAt_graphCell E Zb hc
  obtain ⟨a₀, b₀, k, l, δ₀, hδ₀, hzero⟩ :=
    E.exists_isZeroCell_bordValue ha Zb hf harc u (congrArg SSet.π₀.mk hu).symm
  let c : ((C.obj (1 : ℕ)).obj (op (threeLevel ⦋2⦌))) _⦋0⦌ :=
    bordValue Zb (K := op (threeLevel ⦋2⦌)) xx
  have hc₁ : SSet.π₀.mk (cellUnder f₁ g₁ (k := (consFunctor 0).obj (⦋1⦌, zeroIndex 0))
      (objMap (homSpaceArrow (n := 0) (twoHom (C.obj (1 : ℕ)) f₁ g₁) θ θ') v)) =
      SSet.π₀.mk (((C.obj (1 : ℕ)).map (threeHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) c) :=
    (hv'.trans (π₀_mk_bordValue_congr Zb hlong).symm).trans
      (π₀_mk_bordValue_map Zb (threeHom (SimplexCategory.δ 1)).op xx)
  have hcm : SSet.π₀.mk (((C.obj (1 : ℕ)).map (threeVertex 1).op).app (op ⦋0⦌) c) =
      SSet.π₀.mk (objMap ((curryMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌))).app (op ⦋1⦌))
        (objMap (doubleArrowMap (E.part.obj (1 : ℕ)) k l) δ₀)) :=
    ((π₀_mk_bordValue_map Zb (threeVertex 1).op xx).symm.trans ((π₀_mk_bordValue_congr Zb
      (π₀_mk_twoVertex_of_objZero xx _ 1 hmid)).trans (congrArg SSet.π₀.mk hu).symm)).trans
      (π₀_mk_app_eq ((E.partι.app (1 : ℕ)).app (op (loopIndex 2 (zeroIndex 1)))) hδ₀).symm
  refine hs (BraidedDualizability.TensModel.isCompositeArrow_of_homMk_comp_eq hZ.1
    (fun h => (FusionFieldTheory.homMk_eq_iff hZ).1 h) ?_)
  exact E.comp_eq_self_of_zero_middle hf' hg' θ₁ hθ₁ v c hc₁ hzero hcm (hoCat.homMk s)

end FusEmbedding

end HigherFusion

end
