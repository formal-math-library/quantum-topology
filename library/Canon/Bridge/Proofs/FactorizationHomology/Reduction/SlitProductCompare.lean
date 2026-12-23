/-
The value of a union in two layers of the slit as the product of the two values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SlitProductElements

/-!
# A union in layers in the slit as a product

Two unions of discs in a plane, moved to two layers of the slit, have a union in the plane. Its
value is the product of the two values along the isotopy of the layers to the product and, after
the exchange, the product in the other order along the isotopy of the crossed layers.

* `FactorizationHomology.Bridge.DiscSum.layered`: the union in the plane; its equations.
* `layerCompare`: the comparison, with the equation `layerCompare_braid_move`.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface DiskFunctor DiskFunctor.Elements

variable {U V : {D : Surface.{w + 1} false // D.IsDiskUnion false}} (D : DiscSum U V)
  (a : U.1 ⟶ Surface.plane false) (b : V.1 ⟶ Surface.plane false)

/-- Exchanging twice. -/
theorem crossHom_crossHom (A B : MarkedPointSurface.{w + 1}) :
    crossHom A B ≫ crossHom B A = 𝟙 _ :=
  pair_hom_ext
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_zero B A)).trans
      (crossHom_inertTo_one A B))).trans (Category.id_comp _).symm)
    (((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_one B A)).trans
      (crossHom_inertTo_zero A B))).trans (Category.id_comp _).symm)

namespace DiscSum

include D in
theorem exists_layered : ∃ f : D.union.1 ⟶ Surface.plane false,
    D.inl ≫ f = a ≫ slitLayer IncreasingMap.squeeze ∧
      D.inr ≫ f = b ≫ slitLayer innerRadial :=
  D.isUnion.2.2.2.2 _ _ _ (Surface.Hom.injective (a ≫ slitLayer IncreasingMap.squeeze))
    (Surface.Hom.injective (b ≫ slitLayer innerRadial))
    (Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      Set.disjoint_left.1 (disjoint_slitLayer squeeze_lt_innerRadial).symm
        ⟨(Surface.forget false).map a x,
          (forget_map_comp_apply a (slitLayer IncreasingMap.squeeze) x).symm.trans hx⟩
        ⟨(Surface.forget false).map b y,
          (forget_map_comp_apply b (slitLayer innerRadial) y).symm.trans hy⟩)

/-- The union in two layers of the slit, in the plane. -/
def layered : D.union.1 ⟶ Surface.plane false :=
  (D.exists_layered a b).choose

theorem layered_slit {u : U.1 ⟶ puncturedPlane} {v : V.1 ⟶ puncturedPlane}
    (hu : a ≫ slitHom 0 = u) (hv : b ≫ slitHom 0 = v) :
    D.layered a b ≫ slitHom 0 = D.glue u v := by
  obtain ⟨hl, hr⟩ := (D.exists_layered a b).choose_spec
  refine (D.isUnion.2.2.2.1 puncturedPlane).injective (Prod.ext ?_ ?_)
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ slitHom 0) hl).trans
      ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (slitLayer_slit _)).trans
        (Category.assoc _ _ _).symm)))).trans ?_
    exact (congrArg (· ≫ _) hu).trans (D.inl_glue u v).symm
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ slitHom 0) hr).trans
      ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (slitLayer_slit _)).trans
        (Category.assoc _ _ _).symm)))).trans ?_
    exact (congrArg (· ≫ _) hv).trans (D.inr_glue u v).symm

theorem join_layered :
    D.join ≫ unmarkedOne.map (D.layered a b) = planesPairMap a b ≫ layerPlanes :=
  FamClass.wide_ext (Subtype.ext (funext fun i => by
    fin_cases i
    · exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1))
        (((unmarkedFunctor.map_comp _ _).symm.trans (congrArg unmarkedFunctor.map
          (D.exists_layered a b).choose_spec.1)).trans (unmarkedFunctor.map_comp _ _)))
    · exact congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1))
        (((unmarkedFunctor.map_comp _ _).symm.trans (congrArg unmarkedFunctor.map
          (D.exists_layered a b).choose_spec.2)).trans (unmarkedFunctor.map_comp _ _)))))

theorem planesPairMap_cross :
    planesPairMap a b ≫ crossHom MarkedPointSurface.plane MarkedPointSurface.plane =
      crossHom (unmarked U.1) (unmarked V.1) ≫ planesPairMap b a := by
  refine pair_hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_zero _ _)).trans
      (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).2)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).1).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (crossHom_inertTo_zero _ _))))).symm
  · refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (crossHom_inertTo_one _ _)).trans
      (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).1)).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)).2).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (crossHom_inertTo_one _ _))))).symm

theorem crossHom_join_layered :
    (crossHom (unmarked V.1) (unmarked U.1) ≫ D.join) ≫ unmarkedOne.map (D.layered a b) =
      planesPairMap b a ≫ innerFirstPlanes := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((D.join_layered a b).trans (congrArg (_ ≫ ·) layerPlanes_eq_cross))).trans ?_)
  refine ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ innerFirstPlanes)
    (planesPairMap_cross a b)).trans (Category.assoc _ _ _)))).trans
      (Category.assoc _ _ _).symm).trans ?_
  exact (congrArg (· ≫ (planesPairMap b a ≫ innerFirstPlanes))
    (crossHom_crossHom (unmarked V.1) (unmarked U.1))).trans (Category.id_comp _)

end DiscSum

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (x : (surfaceReading 𝔾).obj U) (y : (surfaceReading 𝔾).obj V)

/-- The pair, its union carried to the plane. -/
def pairUnion : (pairPairing h hG (unmarked U.1) (unmarked V.1)).pt x y ⟶
    ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
      (((surfaceReading 𝔾).map D.union planeDisks).obj ⟨D.layered a b⟩).obj
        ((unionPiece h hG D).value x y)⟩ :=
  (pairPairing h hG (unmarked U.1) (unmarked V.1)).toAlong
      (V := ⟨markedOne (unmarked D.union.1), trivial⟩) x y D.join ≫
    carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked D.union.1), trivial⟩)
      (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map (D.layered a b))
      ((unionPiece h hG D).value x y)

instance isIso_pairUnion : IsIso (Hom.fibre (pairUnion D a b h hG x y)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_toAlong _ _) (IsIso.id _)

theorem pairPlanes_base : planesPairMap a b ≫
      inertTo (markedPair MarkedPointSurface.plane MarkedPointSurface.plane) (0 : Fin 2) =
        inertTo (markedPair (unmarked U.1) (unmarked V.1)) (0 : Fin 2) ≫ unmarkedOne.map a ∧
    planesPairMap a b ≫
      inertTo (markedPair MarkedPointSurface.plane MarkedPointSurface.plane) (1 : Fin 2) =
        inertTo (markedPair (unmarked U.1) (unmarked V.1)) (1 : Fin 2) ≫ unmarkedOne.map b :=
  comp_inertTo_pairMap _ _ (hits_unmarked _) (hits_unmarked _)

/-- The pair carried to two planes. -/
def pairPlanes : (pairPairing h hG (unmarked U.1) (unmarked V.1)).pt x y ⟶
    (pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).pt
      ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)
      ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y) :=
  (pairPairing h hG MarkedPointSurface.plane MarkedPointSurface.plane).toPair _ _
    ((pairPairing h hG (unmarked U.1) (unmarked V.1)).proj₁ x y ≫
      carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked U.1), trivial⟩)
        (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map a) x)
    ((pairPairing h hG (unmarked U.1) (unmarked V.1)).proj₂ x y ≫
      carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked V.1), trivial⟩)
        (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map b) y)
    (planesPairMap a b) (pairPlanes_base a b).1 (pairPlanes_base a b).2

/-- The pair, multiplied in the plane. -/
def pairProduct : (pairPairing h hG (unmarked U.1) (unmarked V.1)).pt x y ⟶
    ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
      (((planeOperations h hG planesBraidPath).mul).obj
        ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)).obj
        ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)⟩ :=
  pairPlanes a b h hG x y ≫ (planeOperations h hG planesBraidPath).toMul _ _

instance isIso_pairPlanes : IsIso (Hom.fibre (pairPlanes a b h hG x y)) := by
  have : IsIso (Hom.fibre ((pairPairing h hG (unmarked U.1) (unmarked V.1)).proj₁ x y ≫
      carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked U.1), trivial⟩)
        (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map a) x)) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₁ _ _ _) (IsIso.id _)
  have : IsIso (Hom.fibre ((pairPairing h hG (unmarked U.1) (unmarked V.1)).proj₂ x y ≫
      carry (F := markedReading 𝔾) (X := ⟨markedOne (unmarked V.1), trivial⟩)
        (Y := ⟨markedOne MarkedPointSurface.plane, trivial⟩) (unmarkedOne.map b) y)) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (Pairing.isIso_proj₂ _ _ _) (IsIso.id _)
  exact @Pairing.isIso_toPair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_› ‹_›

instance isIso_pairProduct : IsIso (Hom.fibre (pairProduct a b h hG x y)) :=
  @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ (isIso_pairPlanes a b h hG x y)
    (DiskFunctor.DiscOperations.isIso_toMul _ _ _)

/-- The layers joined to the product, on the pair. -/
def pairLayerPath : Path (pairUnion D a b h hG x y).base (pairProduct a b h hG x y).base :=
  pathPrecomp coveringClass.continuous_comp (planesPairMap a b) layerPlanesPath
    (D.join_layered a b).symm rfl

/-- **The union in layers is the product.** -/
def layerCompare :
    (((surfaceReading 𝔾).map D.union planeDisks).obj ⟨D.layered a b⟩).obj
        ((unionPiece h hG D).value x y) ≅
      (((planeOperations h hG planesBraidPath).mul).obj
        ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)).obj
        ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y) :=
  (pathCompare (pairUnion D a b h hG x y) (pairProduct a b h hG x y)
    (pairLayerPath D a b h hG x y) :)

/-- The pair, multiplied in the other order. -/
def pairSwapped : (pairPairing h hG (unmarked U.1) (unmarked V.1)).pt x y ⟶
    ⟨⟨markedOne MarkedPointSurface.plane, trivial⟩,
      (((planeOperations h hG planesBraidPath).mul).obj
        ((((surfaceReading 𝔾).map V planeDisks).obj ⟨b⟩).obj y)).obj
        ((((surfaceReading 𝔾).map U planeDisks).obj ⟨a⟩).obj x)⟩ :=
  pairPlanes a b h hG x y ≫ (planeOperations h hG planesBraidPath).swapMor _ _ ≫
    (planeOperations h hG planesBraidPath).toMul _ _

theorem pairCrossed_source : planesPairMap a b ≫
      crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ innerFirstPlanes =
    Hom.base (pairUnion D a b h hG x y) :=
  (congrArg (_ ≫ ·) layerPlanes_eq_cross.symm).trans (D.join_layered a b).symm

/-- The layers joined to the product in the other order, on the pair. -/
def pairCrossedPath : Path (pairUnion D a b h hG x y).base (pairSwapped a b h hG x y).base :=
  pathPrecomp coveringClass.continuous_comp (planesPairMap a b)
    (pathPrecomp coveringClass.continuous_comp
      (crossHom MarkedPointSurface.plane MarkedPointSurface.plane) innerFirstPath rfl rfl)
    (pairCrossed_source D a b h hG x y) rfl

theorem pairCrossedPath_apply (t : I) :
    pairCrossedPath D a b h hG x y t =
      crossHom (unmarked U.1) (unmarked V.1) ≫ planesPairMap b a ≫ innerFirstPath t := by
  refine (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
    ((congrArg (_ ≫ ·) (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ innerFirstPath t)
    (DiscSum.planesPairMap_cross a b)).trans (Category.assoc _ _ _))

/-- The exchange on the pair. -/
def pairBraidPath : Path (pairProduct a b h hG x y).base (pairSwapped a b h hG x y).base :=
  pathPrecomp coveringClass.continuous_comp (planesPairMap a b) planesBraidPath rfl rfl

theorem pairBraid_move :
    move (pairProduct a b h hG x y) (pairBraidPath a b h hG x y) ≫
        lift ((planeOperations h hG planesBraidPath).braid _ _).hom =
      pairSwapped a b h hG x y :=
  move_lift_precomp (pairPlanes a b h hG x y) (pairBraidPath a b h hG x y)
    (move_comp_lift_pathCompare (n := (planeOperations h hG planesBraidPath).toMul _ _)
      (n' := (planeOperations h hG planesBraidPath).swapMor _ _ ≫
        (planeOperations h hG planesBraidPath).toMul _ _) planesBraidPath)
    fun t => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t

theorem pairLayerPath_trans_braid :
    ((pairLayerPath D a b h hG x y).trans (pairBraidPath a b h hG x y)).Homotopic
      (pairCrossedPath D a b h hG x y) := by
  have e : (layerPlanesPath.{w}.trans planesBraidPath).Homotopic
      (pathPrecomp coveringClass.continuous_comp (crossHom _ _) innerFirstPath
        layerPlanes_eq_cross.symm rfl) :=
    (Path.Homotopic.trans_assoc _ _ _).trans
      ((((Path.Homotopic.refl _).hcomp ⟨(Path.Homotopy.reflSymmTrans planesBraidPath).symm⟩)).trans
        ⟨Path.Homotopy.transRefl _⟩)
  refine homotopic_of_image (f := (planesPairMap a b ≫ ·))
    ((coveringClass.continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)) e
    (trans_apply_image (f := (planesPairMap a b ≫ ·))
      (fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _)
      fun _ => pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ _) fun t => ?_
  refine (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
    (congrArg (_ ≫ ·) ?_)
  exact (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).trans
    (pathPrecomp_apply coveringClass.continuous_comp _ _ _ _ t).symm

/-- **After the exchange the union is the product in the other order.** -/
theorem layerCompare_braid_move :
    move (pairUnion D a b h hG x y) (pairCrossedPath D a b h hG x y) ≫
        lift ((layerCompare D a b h hG x y).hom ≫
          ((planeOperations h hG planesBraidPath).braid _ _).hom) =
      pairSwapped a b h hG x y :=
  (congrArg (· ≫ _) (move_congr _ (pairLayerPath_trans_braid D a b h hG x y)).symm).trans
    (move_lift_trans (pairLayerPath D a b h hG x y) (pairBraidPath a b h hG x y)
      (move_comp_lift_pathCompare _) (pairBraid_move a b h hG x y))

end FactorizationHomology.Bridge

end
