/-
The two ways from two discs in layers in the slit to their product attached, as isotopies.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.JoinBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBeside
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLayerGlue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedRoundAttachments

/-!
# Two discs in layers in the slit

Two planes moved to two radial layers in the slit and glued to a marked surface can be attached
one after the other, along the turn of the gluing and the isotopy of the slit, or as one union,
exchanged or joined straight to their product. Both ways are isotopies of the same two morphisms.

* `FactorizationHomology.Bridge.slitLayer`: the move of the plane to a layer in the slit;
  `slitLayer_slit`.
* `layerPlanes`, `innerFirstPlanes`: two planes in layers, in either order.
* `SlitRoutes`: the data; `SlitRoutes.turnRoute`, `SlitRoutes.productRoute`: the two ways.
* `outRoutes`, `inRoutes`: at the puncture and at the marked point.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-- The map `x ↦ -s (-x)` of an increasing map. -/
def negConj (s : IncreasingMap) : IncreasingMap :=
  ⟨fun x => -s (-x), (s.contDiff.comp contDiff_neg).neg, fun x => by
    have h : HasDerivAt (fun x : ℝ => -s (-x)) (-(deriv s (-x) * -1)) x :=
      ((s.hasDerivAt (-x)).comp x (hasDerivAt_neg x)).neg
    rw [h.deriv]
    linarith [s.deriv_pos (-x)]⟩

theorem negConj_apply (s : IncreasingMap) (x : ℝ) : negConj s x = -s (-x) :=
  rfl

theorem negConj_negConj (s : IncreasingMap) : negConj (negConj s) = s :=
  IncreasingMap.ext fun x => by simp [negConj_apply]

theorem negConj_lt {a b : IncreasingMap} (h : ∀ x y, a y < b x) (x y : ℝ) :
    negConj b y < negConj a x := by
  rw [negConj_apply, negConj_apply]
  exact neg_lt_neg (h _ _)

/-- The plane moved to a layer in the slit. -/
def slitLayer (s : IncreasingMap) : Surface.plane.{w} false ⟶ Surface.plane false :=
  planeProd (negConj s) IncreasingMap.id

/-- A layer in the slit is the slit moved radially. -/
theorem slitLayer_slit (s : IncreasingMap) :
    slitLayer.{w} s ≫ slitHom 0 = slitHom 0 ≫ radialPunctured s :=
  punctured_hom_ext fun x => by
    simp only [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured,
      slitHom, sectorHom, SectorData.puncturedCoord_hom]
    have hc : planeCoords.symm (ModelDisk.toPlane (Hom.toContinuousMap (slitLayer.{w} s) x)) =
        planeComplexMap (slitLayer.{w} s) (planeCoords.symm (ModelDisk.toPlane x)) :=
      (planeComplexMap_apply_coord _ x).symm
    rw [hc, slitLayer, planeComplexMap_planeProd, SectorData.map, SectorData.map, radialScale]
    generalize planeCoords.symm (ModelDisk.toPlane x) = z
    rw [Complex.norm_exp, Real.log_exp, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp [SectorData.polar, sectorData, negConj_apply]
    ring

theorem disjoint_slitLayer {a b : IncreasingMap} (h : ∀ x y, a y < b x) :
    Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (slitLayer.{w} b))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (slitLayer.{w} a)))) :=
  disjoint_unmarked_planeProd fun x y => (negConj_lt h y x).ne

/-- Two planes in two layers of the slit, the outer one first. -/
def layerPlanes : markedPair MarkedPointSurface.plane.{w} MarkedPointSurface.plane ⟶
    markedOne MarkedPointSurface.plane :=
  pairTo (unmarkedFunctor.map (slitLayer IncreasingMap.squeeze))
    (unmarkedFunctor.map (slitLayer innerRadial)) (disjoint_slitLayer squeeze_lt_innerRadial).symm
    fun _ hq => absurd hq (Finset.notMem_empty _)

/-- Two planes in two layers of the slit, the inner one first. -/
def innerFirstPlanes : markedPair MarkedPointSurface.plane.{w} MarkedPointSurface.plane ⟶
    markedOne MarkedPointSurface.plane :=
  pairTo (unmarkedFunctor.map (slitLayer innerRadial))
    (unmarkedFunctor.map (slitLayer IncreasingMap.squeeze))
    (disjoint_slitLayer squeeze_lt_innerRadial) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem layerPlanes_eq_cross : layerPlanes.{w + 1} =
    crossHom MarkedPointSurface.plane MarkedPointSurface.plane ≫ innerFirstPlanes :=
  (crossHom_comp_pairTo _ _ _ _ _ _).symm

/-- The inner layer first is joined straight to the product. -/
def innerFirstPath : Path innerFirstPlanes.{w} planesMulHom where
  toFun t := pairTo
    (unmarkedFunctor.map (planeProd (IncreasingMap.mix t (negConj innerRadial) negExp)
      IncreasingMap.id))
    (unmarkedFunctor.map (planeProd
      (IncreasingMap.mix t (negConj IncreasingMap.squeeze) IncreasingMap.exp) IncreasingMap.id))
    (disjoint_unmarked_planeProd fun x y =>
      (mix_lt_mix (negConj_lt squeeze_lt_innerRadial)
        (fun x y => (negExp_neg y).trans (IncreasingMap.exp_pos x)) t y x).ne)
    fun _ hq => absurd hq (Finset.notMem_empty _)
  continuous_toFun := continuous_pairTo _ _
    ((continuous_unmarkedFunctor_map _ _).comp
      (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd))
    ((continuous_unmarkedFunctor_map _ _).comp
      (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd)) _ _
  source' := pairTo_congr (by rw [mix_zero, slitLayer]) (by rw [mix_zero, slitLayer]) _ _ _ _
  target' := pairTo_congr (by rw [mix_one]) (by rw [mix_one]) _ _ _ _

/-- The outer layer first is joined to the product by the exchange backwards. -/
def layerPlanesPath : Path layerPlanes.{w + 1} planesMulHom :=
  ((pathPrecomp coveringClass.continuous_comp (crossHom _ _) innerFirstPath.{w + 1}
    layerPlanes_eq_cross.symm rfl)).trans planesBraidPath.symm

/-- Two discs in layers in the slit at a marked surface: the gluing, the attachment, the isotopies
of the slit, of the layers to the product, of the turn and of associativity. -/
structure SlitRoutes (X : MarkedPointSurface.{w + 1}) where
  /-- The plane without its origin glued. -/
  glue : markedPair X (unmarked puncturedPlane) ⟶ markedOne X
  /-- A plane attached. -/
  attach : markedPair X MarkedPointSurface.plane ⟶ markedOne X
  /-- The isotopy of the slit. -/
  slit : Path (besideArrow X (slitHom.{w + 1} 0) ≫ glue) attach
  /-- The two planes in layers, the one attached first first. -/
  layer : markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
    markedOne MarkedPointSurface.plane
  /-- The layers joined to the product. -/
  product : Path layer planesMulHom
  /-- The layers glued are glued in turn. -/
  turn : Path (joinAfter X layer ≫ besideArrow X (slitHom.{w + 1} 0) ≫ glue)
    (joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ glue) ≫
      besideArrow X (slitHom.{w + 1} 0) ≫ glue)
  /-- Two planes attached in turn are their product attached. -/
  assoc : Path (joinBefore MarkedPointSurface.plane attach ≫ attach)
    (joinAfter X planesMulHom ≫ attach)

namespace SlitRoutes

variable {X : MarkedPointSurface.{w + 1}} (L : SlitRoutes X)

/-- The second plane attached. -/
def laterPath :
    Path (joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ L.glue) ≫
        besideArrow X (slitHom.{w + 1} 0) ≫ L.glue)
      (joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ L.glue) ≫
        L.attach) :=
  pathPrecomp coveringClass.continuous_comp _ L.slit rfl rfl

/-- The first plane attached, beside the second. -/
def firstPath :
    Path (joinBefore MarkedPointSurface.plane (besideArrow X (slitHom.{w + 1} 0) ≫ L.glue) ≫
        L.attach)
      (joinBefore MarkedPointSurface.plane L.attach ≫ L.attach) :=
  pathPostcomp coveringClass.continuous_comp
    (L.slit.map (continuous_joinBefore MarkedPointSurface.plane)) L.attach rfl rfl

/-- The layers attached. -/
def layerPath : Path (joinAfter X L.layer ≫ besideArrow X (slitHom.{w + 1} 0) ≫ L.glue)
    (joinAfter X L.layer ≫ L.attach) :=
  pathPrecomp coveringClass.continuous_comp _ L.slit rfl rfl

/-- The layers made the product, attached. -/
def mulPath : Path (joinAfter X L.layer ≫ L.attach) (joinAfter X planesMulHom ≫ L.attach) :=
  pathPostcomp coveringClass.continuous_comp (L.product.map (continuous_joinAfter X)) L.attach
    rfl rfl

/-- Glued in turn, then attached one after the other. -/
def turnRoute : Path (joinAfter X L.layer ≫ besideArrow X (slitHom.{w + 1} 0) ≫ L.glue)
    (joinBefore MarkedPointSurface.plane L.attach ≫ L.attach) :=
  (L.turn.trans L.laterPath).trans L.firstPath

/-- Attached as one, then as the product. -/
def productRoute : Path (joinAfter X L.layer ≫ besideArrow X (slitHom.{w + 1} 0) ≫ L.glue)
    (joinBefore MarkedPointSurface.plane L.attach ≫ L.attach) :=
  (L.layerPath.trans L.mulPath).trans L.assoc.symm

end SlitRoutes

/-! ### At the puncture and at the marked point -/

/-- Two planes in the slit, beside a surface. -/
abbrev slitTriple (X : MarkedPointSurface.{w + 1}) :
    markedTriple X MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
      markedTriple X (unmarked puncturedPlane) (unmarked puncturedPlane) :=
  tripleMap (𝟙 X) (unmarkedFunctor.map (slitHom 0)) (unmarkedFunctor.map (slitHom 0)) (hits_id X)
    (hits_unmarked _) (hits_unmarked _)

theorem joinBefore_pairTo {A B C D : MarkedPointSurface.{w + 1}} (f : A ⟶ D) (g : B ⟶ D)
    (hd hc) :
    joinBefore C (pairTo f g hd hc) = joinFirst f g (𝟙 C) hd hc (hits_id C) :=
  markedHom_ext fun i => by fin_cases i <;> rfl

theorem joinAfter_pairTo {A B C D : MarkedPointSurface.{w + 1}} (f : B ⟶ D) (g : C ⟶ D)
    (hd hc) :
    joinAfter A (pairTo f g hd hc) = joinLast (𝟙 A) f g hd (hits_id A) hc :=
  markedHom_ext fun i => by fin_cases i <;> rfl

theorem slitTriple_joinFirst (X : MarkedPointSurface.{w + 1}) (f : X ⟶ X)
    (g : unmarked puncturedPlane.{w + 1} ⟶ X) (hd hc) :
    slitTriple X ≫ joinFirst f g (𝟙 _) hd hc (hits_id _) =
      joinBefore MarkedPointSurface.plane
          (besideArrow X (slitHom.{w + 1} 0) ≫ pairTo f g hd hc) ≫
        besideArrow X (slitHom.{w + 1} 0) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact pairInr_congr (congrArg Subtype.val (Category.comp_id (𝟙 X ≫ f)).symm)
  · exact pairInr_congr (congrArg Subtype.val (Category.comp_id _).symm)
  · exact pairInr_congr (congrArg Subtype.val
      ((Category.comp_id _).trans (Category.id_comp _).symm))

theorem slitTriple_joinLast (X : MarkedPointSurface.{w + 1}) {a b : IncreasingMap} (hd hd') :
    slitTriple X ≫ joinLast (𝟙 X) (unmarkedFunctor.map (radialPunctured a))
        (unmarkedFunctor.map (radialPunctured b)) hd (hits_id X)
        (fun _ hq => absurd hq (Finset.notMem_empty _)) =
      joinAfter X (pairTo (unmarkedFunctor.map (slitLayer a)) (unmarkedFunctor.map (slitLayer b))
          hd' fun _ hq => absurd hq (Finset.notMem_empty _)) ≫
        besideArrow X (slitHom.{w + 1} 0) := by
  refine markedHom_ext fun i => ?_
  fin_cases i
  · exact pairInr_congr rfl
  · exact pairInr_congr (slitLayer_slit a).symm
  · exact pairInr_congr (slitLayer_slit b).symm

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The two ways at the puncture: the outer plane is attached first. -/
def outRoutes : SlitRoutes (unmarked S') where
  glue := glueOut hr
  attach := insHom hr
  slit := outSlitPath hr
  layer := layerPlanes
  product := layerPlanesPath
  turn := pathPrecomp coveringClass.continuous_comp (slitTriple (unmarked S'))
    (assocOutPath hr).symm
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueOut hr)
      (slitTriple_joinLast _ _ _)).trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueOut hr)
      (slitTriple_joinFirst _ _ _ _ _)).trans (Category.assoc _ _ _)))
  assoc := (insAssocPath hr).cast (congrArg (· ≫ insHom hr) (joinBefore_pairTo _ _ _ _))
    (congrArg (· ≫ insHom hr) (joinAfter_pairTo _ _ _ _))

/-- The two ways at the marked point: the inner plane is attached first. -/
def inRoutes : SlitRoutes markedPlane.{w + 1} where
  glue := glueIn
  attach := dotHom
  slit := inSlitPath
  layer := innerFirstPlanes
  product := innerFirstPath
  turn := pathPrecomp coveringClass.continuous_comp (slitTriple markedPlane) assocInPath.symm
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueIn)
      (slitTriple_joinLast _ _ _)).trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glueIn)
      (slitTriple_joinFirst _ _ _ _ _)).trans (Category.assoc _ _ _)))
  assoc := dotAssocPath.cast (congrArg (· ≫ dotHom) (joinBefore_pairTo _ _ _ _))
    (congrArg (· ≫ dotHom) (joinAfter_pairTo _ _ _ _))

end FactorizationHomology.Bridge

end
