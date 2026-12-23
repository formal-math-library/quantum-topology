/-
The values of families of shifted cells at curves over one label, read by their classes.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.CircleIntervals
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointClass

/-!
# Values at curves over one label

Let a family of shifted cells be joined to the strict values of a family of theories of curves in
the undercategory, read through extended restrictions and a shift up to a path. When the class of
a theory at a curve over one label is the one realised from a 1-morphism out of the unit in the
functor of the model, the value of the family at this curve and this parameter lies in the
component of the edge of that 1-morphism.

## Main results

* `FusionFieldTheory.CircleValue.π₀_familyAt_eq_toModel`: values in the components of squares.
* `FusionFieldTheory.CircleValue.π₀_edge_eq_familyAt`: **the edge of the class.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherBord
  CobordismLow
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge
open CobordismLow.Local (Index model vertexIndex)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension (toModel)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels shiftPlace decalage decalageMap ofPoint
  pointLevel pointIndex joinIndex joinRestrict restrict sideCell lineMap isBelow_point realiseUnder
  unitPoint)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

/-- Isomorphic objects of the homotopy category of a complete Segal space lie in one component. -/
theorem π₀_mk_eq_of_hoCat_iso {X : NUpleSimplicialSpace.{0} 1} (hX : IsCompleteNFoldSegal X)
    {x y : X.Obj} (i : (hoCat.mk x : hoCat X) ≅ hoCat.mk y) :
    SSet.π₀.mk x = SSet.π₀.mk y :=
  Codiagonal.π₀_mk_objZero_injective (π₀_eq_of_isIso_arrow
    (isCompleteSegalSpace_zeroSlice hX)
    (HoPoint.arrow ((Dualizable.zeroFunctor hX).map i.hom)) ((HoPoint.isIso_iff _).1 inferInstance))

namespace CircleValue

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {K : SSet.{0}}

/-- The unit of a replacement at an object over one label. -/
theorem objMap_modelUnit (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (x : (D.obj (1 : ℕ)).Obj) :
    NUpleSimplicialSpace.objMap ((DimensionOne.modelUnit D).app (1 : ℕ)) x =
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj D)).app (objectIndex 1)).app
        (op ⦋0⦌) x :=
  congrArg (fun t ↦ t.app (op ⦋0⦌) x) (modelUnit_app (1 : ℕ) (op (zeroIndex 1)))

variable {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
    (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
  (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
    Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
  {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsShiftedUpToPath g)
  {W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C}
  {H : (joinCurves ⋙ tensorRight K) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    onLevels shiftLevels ⋙ model C}
  (φ : K ⟶ coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C))))
  (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d =
    (Functor.whiskerLeft joinIndex (strictHom (familyTheory φ)) ≫ e ≫ g).app d)
  (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = W.app d)

include he hg hH₀ hH₁ in
/-- **Values in the components of squares.** When the strict value of the theory at a parameter
carries a curve into the component of a square at the point, the value of the family there lies in
the component of the edge of the square. -/
theorem π₀_familyAt_eq_toModel (hC : IsSymmetricMonoidalComplete C) (s : K _⦋0⦌)
    (q : (curves.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌)
    {y : ((Functor.uncurry.obj (decalage C)).obj pointLevel) _⦋0⦌}
    (hy : SSet.π₀.mk (((strictHom (φ.app (op ⦋0⦌) s)).app _).app (op ⦋0⦌) q) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit _).app (objectIndex 1)).app (op ⦋0⦌)
        ((ofPoint (decalage C)).app (op ⦋0⦌) y))) :
    SSet.π₀.mk ((familyAt W 1 (pointAt q)).app (op ⦋0⦌) s) =
      SSet.π₀.mk ((((toModel C).app (1 : ℕ)).app
          (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
        ((hoPullback.fst ((Codiagonal.decalageLeg C).app pointLevel)
          ((Codiagonal.unitLeg C).app pointLevel) ≫
            (C.obj (1 : ℕ)).map shiftPlace.inv.op).app (op ⦋0⦌) y)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hT.kan x
  let qc := (curves.map pointCurveMap).app (op ⦋0⦌) q
  let M := (model C).map (vertexIndex 1 shiftPlace.inv)
  -- along the homotopy, to the strict value
  have h₁ : SSet.π₀.mk ((W.app pointLevel).app (op ⦋0⦌) (qc, s)) =
      SSet.π₀.mk ((g.app pointLevel).app (op ⦋0⦌) ((e.app pointLevel).app (op ⦋0⦌)
        (((strictHom (φ.app (op ⦋0⦌) s)).app _).app (op ⦋0⦌) qc))) := by
    refine ((Canon.IsHomotopic.of_homotopy (H.app pointLevel) (hH₀ _) (hH₁ _)).π₀_mk_eq
      (qc, s)).symm.trans (congrArg SSet.π₀.mk ?_)
    have hp : ((qc, s) : (curves.obj _) _⦋0⦌ × K _⦋0⦌) =
        ((familyPoint s curves).app (joinIndex.obj pointLevel)).app (op ⦋0⦌) qc :=
      Prod.ext rfl (const_app_vertex (K := curves.obj _) s qc).symm
    refine (congrArg ((((Functor.whiskerLeft joinIndex (strictHom (familyTheory φ)) ≫ e ≫
      g).app pointLevel)).app (op ⦋0⦌)) hp).trans ?_
    exact congrArg (fun t ↦ (g.app pointLevel).app (op ⦋0⦌) ((e.app pointLevel).app (op ⦋0⦌)
      ((t : (curves.obj _) ⟶ _).app (op ⦋0⦌) qc))) (congrArg (fun t ↦ NatTrans.app t _)
        (strictHom_familyTheory_point s φ))
  -- natural in the curve, and read at the square
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj (decalage C)))
  have h₂ : SSet.π₀.mk ((g.app pointLevel).app (op ⦋0⦌) ((e.app pointLevel).app (op ⦋0⦌)
        (((strictHom (φ.app (op ⦋0⦌) s)).app _).app (op ⦋0⦌) qc))) =
      SSet.π₀.mk (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))).app
        pointLevel ≫ g.app pointLevel).app (op ⦋0⦌) y) := by
    have hn := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((strictHom (φ.app (op ⦋0⦌) s)).naturality pointCurveMap) (op ⦋0⦌)) q
    refine (congrArg (fun t ↦ SSet.π₀.mk ((g.app pointLevel).app (op ⦋0⦌)
      ((e.app pointLevel).app (op ⦋0⦌) t))) hn).trans ?_
    refine (Bridge.π₀_mk_app_eq ((Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C)))).map pointCurveMap ≫ e.app pointLevel ≫
        g.app pointLevel) hy).trans (congrArg SSet.π₀.mk ?_)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) y)
      ((congrArg (fun t ↦ ofPoint (decalage C) ≫ t) ((Category.assoc _ _ _).symm.trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.app pointLevel)
          ((Category.assoc _ _ _).trans (unit_map_pointCurveMap he)))))).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ g.app pointLevel) (ofPoint_readPoint (decalage C)))))
  -- the shift up to a path
  let Z := onLevels shiftLevels ⋙ model C
  have hR : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj Z) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hM.kanComplex_obj _
  have : SSet.KanComplex (Z.obj pointLevel) := hM.kanComplex_obj _
  have h₃ : SSet.π₀.mk (((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))).app
        pointLevel ≫ g.app pointLevel).app (op ⦋0⦌) y) =
      SSet.π₀.mk (((decalageShift C ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))).app pointLevel).app (op ⦋0⦌)
          y) := by
    refine ((Bridge.isWeakEquivalence_iff _).2 ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Z pointLevel))).bijective_mapπ₀.1
        ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (Canon.mapSpace.isHomotopic_app_of_π₀_eq hR hg pointLevel).π₀_mk_eq y
  rw [familyAt_pointAt]
  have hl : (lift (SSet.const qc) (𝟙 K)).app (op ⦋0⦌) s = (qc, s) :=
    Prod.ext (const_app_vertex (K := K) qc s) rfl
  refine ((congrArg (fun t ↦ SSet.π₀.mk (M.app (op ⦋0⦌) ((W.app pointLevel).app (op ⦋0⦌) t)))
    hl).trans (Bridge.π₀_mk_app_eq M (h₁.trans (h₂.trans h₃)))).trans (congrArg SSet.π₀.mk ?_)
  have hu := ConcreteCategory.congr_hom (NatTrans.congr_app
    ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality
      (vertexIndex 1 shiftPlace.inv)) (op ⦋0⦌))
    ((hoPullback.fst ((Codiagonal.decalageLeg C).app pointLevel)
      ((Codiagonal.unitLeg C).app pointLevel)).app (op ⦋0⦌) y)
  refine hu.symm.trans ?_
  rw [← uncurry_map_toModel_app]
  refine congrArg (fun t ↦ (((Functor.uncurry.map (toModel C)).app _).app (op ⦋0⦌))
    ((t : (Functor.uncurry.obj C).obj _ ⟶ _).app (op ⦋0⦌) _)) ?_
  exact Local.uncurry_map_vertexIndex (C := C) 1 _

include he hg hH₀ hH₁ in
/-- **The edge of the class.** When the class of the theory at a curve is realised from a
1-morphism out of the unit, the value of the family there lies in the component of the edge of
that 1-morphism. -/
theorem π₀_edge_eq_familyAt (hC : IsSymmetricMonoidalComplete C) (s : K _⦋0⦌)
    (q : (curves.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌)
    (pp : (((modelCells C).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) :
    letI hM : IsSymmetricMonoidalComplete (modelCells C) :=
      Local.isSymmetricMonoidalComplete_curry_model hC
    ∀ (Y : BicatCoslice (Codiagonal.unitLabel pp hM oneLabel))
      (_ : valueClass (strictHom (φ.app (op ⦋0⦌) s) ≫ underModel C) q ≅
        (hoCat.map ((DimensionOne.modelUnit
          (Codiagonal.obj (decalage (modelCells C)))).app (1 : ℕ))).obj
          ((realiseUnder pp hM oneLabel).obj Y)),
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C) 1)) Y.hom.edge) =
        SSet.π₀.mk ((familyAt W 1 (pointAt q)).app (op ⦋0⦌) s) := by
  intro Y i
  have hM : IsSymmetricMonoidalComplete (modelCells C) :=
    Local.isSymmetricMonoidalComplete_curry_model hC
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hU := Codiagonal.isSymmetricMonoidalComplete_under hC
  have hU' := Codiagonal.isSymmetricMonoidalComplete_under hM
  obtain ⟨y', hy', hyf'⟩ := exists_realisedPoint hM pp Y
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj (decalage C)))
  let u' := Canon.InjectiveReplacement.unit
    (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C))))
  -- the strict value, in the component of a square
  have hw : HigherCat.IsWeakEquivalence (ofPoint (decalage C) ≫ u.app (objectIndex 1)) :=
    (Codiagonal.isWeakEquivalence_ofPoint _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))
  have hw' : HigherCat.IsWeakEquivalence
      (ofPoint (decalage (modelCells C)) ≫ u'.app (objectIndex 1)) :=
    (Codiagonal.isWeakEquivalence_ofPoint _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))
  have : ∀ x, SSet.KanComplex ((Functor.uncurry.obj (decalage C)).obj x) :=
    (Codiagonal.isTarget_decalage hT).kan
  have : ∀ x, SSet.KanComplex ((Functor.uncurry.obj (decalage (modelCells C))).obj x) :=
    (Codiagonal.isTarget_decalage (Local.isTarget_of_isSymmetricMonoidalComplete hM)).kan
  have : ∀ x, SSet.KanComplex ((Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C)))).obj x) :=
    fun x ↦ (Canon.InjectiveReplacement.isInjectivelyFibrant
      fun d ↦ (Local.isTarget_of_isSymmetricMonoidalComplete hU).kan d).kanComplex_obj x
  have : ∀ x, SSet.KanComplex ((Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage (modelCells C))))).obj x) :=
    fun x ↦ (Canon.InjectiveReplacement.isInjectivelyFibrant
      fun d ↦ (Local.isTarget_of_isSymmetricMonoidalComplete hU').kan d).kanComplex_obj x
  obtain ⟨z, hz⟩ := ((Bridge.isWeakEquivalence_iff _).2 hw).bijective_mapπ₀.2
    (SSet.π₀.mk (((strictHom (φ.app (op ⦋0⦌) s)).app _).app (op ⦋0⦌) q))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective z
  rw [SSet.mapπ₀_mk] at hz
  have hnat : ofPoint (decalage C) ≫ u.app (objectIndex 1) ≫ (underModel C).app (objectIndex 1) =
      underPoint C ≫ ofPoint (decalage (modelCells C)) ≫ u'.app (objectIndex 1) := by
    have h : u.app (objectIndex 1) ≫ (underModel C).app (objectIndex 1) =
        ((Codiagonal.map (decalageMap (toModel C))).app (1 : ℕ)).app (op (zeroIndex 1)) ≫
          u'.app (objectIndex 1) :=
      congrArg (fun t ↦ NatTrans.app t (objectIndex 1)) (Canon.InjectiveReplacement.unit_map
        (Functor.uncurry.map (Codiagonal.map (decalageMap (toModel C)))))
    exact (congrArg (ofPoint (decalage C) ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u'.app (objectIndex 1))
        (Codiagonal.ofPoint_map (decalageMap (toModel C)))).symm.trans (Category.assoc _ _ _)))
  have hyy : SSet.π₀.mk ((underPoint C).app (op ⦋0⦌) y) = SSet.π₀.mk y' := by
    refine ((Bridge.isWeakEquivalence_iff _).2 hw').bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine (congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌) y)) hnat).symm.trans ?_
    refine (Bridge.π₀_mk_app_eq ((underModel C).app (objectIndex 1)) hz).trans ?_
    refine (π₀_mk_eq_of_hoCat_iso
      ((DimensionOne.isSymmetricMonoidalComplete_model hU').2 oneLabel) i).trans ?_
    exact (congrArg SSet.π₀.mk (objMap_modelUnit _ _)).trans
      (Bridge.π₀_mk_app_eq (u'.app (objectIndex 1)) hy').symm
  refine hyf'.symm.trans ?_
  refine Eq.trans ?_ (π₀_familyAt_eq_toModel he hg φ hH₀ hH₁ hC s q hz.symm).symm
  exact (Bridge.π₀_mk_app_eq _ hyy.symm).trans (π₀_underPoint_fst y)

end CircleValue

end FusionFieldTheory
