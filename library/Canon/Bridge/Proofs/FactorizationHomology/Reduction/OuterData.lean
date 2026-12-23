/-
The data of three planes and of no plane after one, attached along a collar.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.AttachTriangle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterMorphisms

/-!
# Planes attached along a collar in turn

At a surface without marks to which planes attach along a collar, three planes and one plane
followed by none have the data of the pentagon and of the triangle.

* `FactorizationHomology.Bridge.outerThrice`, `outerLastNone`: the data.
-/

universe w

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor IncreasingMap

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  (β : Path planesMulHom.{w + 1} (crossHom plane plane ≫ planesMulHom))
  {S : Surface.{w + 1} false} (c : Surface.plane.{w + 1} false ⟶ S)
  (hp : Surface.IsProperAtEnd c)
  {f : unmarked S ⟶ unmarked S} {g : plane ⟶ unmarked S}
  {hd : Disjoint (range (MarkedPointSurface.forget.map f))
    (range (MarkedPointSurface.forget.map g))}
  {hc : ∀ q ∈ (unmarked S).marks, q ∈ range (MarkedPointSurface.forget.map f) ∨
    q ∈ range (MarkedPointSurface.forget.map g)}
  (hf : f = pushedSurface c hp IncreasingMap.squeeze fixesNonpos_squeeze)
  (hg : g = layerPlane c beyond)

/-- The layers of associativity beside a further plane, as an isotopy. -/
def collarBesidePath :
    Path (attachFirstQuad f g hd hc ≫ markedAttachBesideHom (unmarked S) f g hd hc)
      (mulFirstQuad (unmarked S) ≫ markedAttachBesideHom (unmarked S) f g hd hc) where
  toFun t := collarAssocQuad c hp (unitInterval.symm t)
  continuous_toFun := (continuous_collarAssocQuad c hp).comp unitInterval.continuous_symm
  source' := by
    rw [unitInterval.symm_zero]
    refine (quadHom_comp (Y := markedTriple (unmarked S) plane plane)
      (Z := markedPair (unmarked S) plane) ![0, 0, 1, 2]
      (markedAttachBesideHom (unmarked S) f g hd hc) ![0, 0, 0, 1] ⟨_, rfl, ?_⟩ ⟨_, rfl, ?_⟩
      ⟨_, rfl, ?_⟩ ⟨_, rfl, Category.id_comp _⟩).symm
    · subst hf
      exact (pushedSurface_comp c hp _ _ _ _).trans
        (pushedSurface_congr c hp (mix_one _ _).symm _ _)
    · subst hf hg
      exact (layerPlane_pushedSurface c hp _ _ _).trans
        (congrArg (layerPlane c) (mix_one _ _).symm)
    · subst hg
      exact (Category.id_comp _).trans (congrArg (layerPlane c) (mix_one _ _).symm)
  target' := by
    rw [unitInterval.symm_one]
    refine (quadHom_comp (Y := markedTriple (unmarked S) plane plane)
      (Z := markedPair (unmarked S) plane) ![0, 1, 1, 2]
      (markedAttachBesideHom (unmarked S) f g hd hc) ![0, 0, 0, 1] ⟨_, rfl, ?_⟩ ⟨_, rfl, ?_⟩
      ⟨_, rfl, ?_⟩ ⟨_, rfl, Category.id_comp _⟩).symm
    · subst hf
      exact (Category.id_comp _).trans (pushedSurface_congr c hp (mix_zero _ _).symm _ _)
    · subst hg
      exact (planeStrip_layerPlane c negExp beyond).trans
        (congrArg (layerPlane c) (mix_zero _ _).symm)
    · subst hg
      exact (planeStrip_layerPlane c IncreasingMap.exp beyond).trans
        (congrArg (layerPlane c) (mix_zero _ _).symm)

/-- The associativity of planes beside the surface, as an isotopy. -/
def planesBesidePath (X : MarkedPointSurface.{w + 1}) :
    Path (mulFirstQuad X ≫ besideMulHom X) (mulLastQuad X ≫ besideMulHom X) where
  toFun := planesAssocQuad X
  continuous_toFun := continuous_planesAssocQuad X
  source' := by
    refine (quadHom_comp (Y := markedTriple X plane plane) (Z := markedPair X plane) ![0, 1, 1, 2]
      (besideMulHom X) ![0, 1, 1, 1] ⟨_, rfl, Category.id_comp _⟩ ⟨_, rfl, ?_⟩ ⟨_, rfl, ?_⟩
      ⟨_, rfl, ?_⟩).symm
    · exact (planeStrip_comp negExp negExp).trans (congrArg planeStrip (mix_zero _ _).symm)
    · exact (planeStrip_comp IncreasingMap.exp negExp).trans
        (congrArg planeStrip (mix_zero _ _).symm)
    · exact (Category.id_comp _).trans (congrArg planeStrip (mix_zero _ _).symm)
  target' := by
    refine (quadHom_comp (Y := markedTriple X plane plane) (Z := markedPair X plane) ![0, 1, 2, 2]
      (besideMulHom X) ![0, 1, 1, 1] ⟨_, rfl, Category.id_comp _⟩ ⟨_, rfl, ?_⟩ ⟨_, rfl, ?_⟩
      ⟨_, rfl, ?_⟩).symm
    · exact (Category.id_comp _).trans (congrArg planeStrip (mix_one _ _).symm)
    · exact (planeStrip_comp negExp IncreasingMap.exp).trans
        (congrArg planeStrip (mix_one _ _).symm)
    · exact (planeStrip_comp IncreasingMap.exp IncreasingMap.exp).trans
        (congrArg planeStrip (mix_one _ _).symm)

theorem keepFirstThree_tripleLayers (s : I) :
    collarAssocQuad c hp s ≫ inertTo (markedPair (unmarked S) plane) (0 : Fin 2) =
      keepFirstThree (unmarked S) plane plane plane ≫ tripleLayers c hp (collarAssoc s) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    exacts [(comp_member_self _).trans
        (inrComponent_congr (X := markedQuad (unmarked S) plane plane plane)
          (Y := markedOne (unmarked S)) (0 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm),
      (comp_member_self _).trans
        (inrComponent_congr (X := markedQuad (unmarked S) plane plane plane)
          (Y := markedOne (unmarked S)) (1 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm),
      (comp_member_self _).trans
        (inrComponent_congr (X := markedQuad (unmarked S) plane plane plane)
          (Y := markedOne (unmarked S)) (2 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm),
      comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _]

theorem collarAssocQuad_inertTo_one (s : I) :
    collarAssocQuad c hp s ≫ inertTo (markedPair (unmarked S) plane) (1 : Fin 2) =
      inertTo (markedQuad (unmarked S) plane plane plane) (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _, comp_member_self _]

theorem planesAssocQuad_inertTo_zero (X : MarkedPointSurface.{w + 1}) (t : I) :
    planesAssocQuad X t ≫ inertTo (markedPair X plane) (0 : Fin 2) =
      keepFirstThree X plane plane plane ≫ keepFirstTwo X plane plane ≫
        inertTo (markedPair X plane) (0 : Fin 2) :=
  have key : planesAssocQuad X t ≫ inertTo (markedPair X plane) (0 : Fin 2) =
      inertTo (markedQuad X plane plane plane) (0 : Fin 4) := markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_self _, comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _,
      comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _,
      comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _]
  key.trans ((congrArg (keepFirstThree X plane plane plane ≫ ·)
    (keepFirstTwo_inertTo_zero X plane plane)).trans
      (keepFirstThree_inertTo X plane plane plane).1).symm

theorem planesAssocQuad_inertTo_one (X : MarkedPointSurface.{w + 1}) (t : I) :
    planesAssocQuad X t ≫ inertTo (markedPair X plane) (1 : Fin 2) =
      dropFirstMember X plane plane plane ≫ planesAssocAt t :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      (comp_member_self _).trans (inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedOne plane) (1 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm),
      (comp_member_self _).trans (inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedOne plane) (2 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm),
      (comp_member_self _).trans (inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedOne plane) (3 : Fin 4) (0 : Fin 1) (Category.id_comp _).symm)]

theorem attachFirstQuad_keepFirstTwo :
    attachFirstQuad f g hd hc ≫ keepFirstTwo (unmarked S) plane plane =
      keepFirstThree (unmarked S) plane plane plane ≫
        markedAttachBesideHom (unmarked S) f g hd hc :=
  markedHom_ext fun i => by
    fin_cases i
    exacts [inrComponent_congr (X := markedQuad (unmarked S) plane plane plane)
        (Y := markedPair (unmarked S) plane) (0 : Fin 4) (0 : Fin 2)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      inrComponent_congr (X := markedQuad (unmarked S) plane plane plane)
        (Y := markedPair (unmarked S) plane) (1 : Fin 4) (0 : Fin 2)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      rfl, rfl]

theorem mulFirstQuad_keepFirstTwo (X : MarkedPointSurface.{w + 1}) :
    mulFirstQuad X ≫ keepFirstTwo X plane plane =
      keepFirstThree X plane plane plane ≫ besideMulHom X :=
  markedHom_ext fun i => by
    fin_cases i
    exacts [rfl,
      inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedPair X plane) (1 : Fin 4) (1 : Fin 2)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedPair X plane) (2 : Fin 4) (1 : Fin 2)
        ((Category.comp_id _).trans (Category.id_comp _).symm),
      rfl]

theorem mulLastQuad_keepFirstTwo (X : MarkedPointSurface.{w + 1}) :
    mulLastQuad X ≫ keepFirstTwo X plane plane =
      keepFirstThree X plane plane plane ≫ keepFirstTwo X plane plane :=
  markedHom_ext fun i => by
    fin_cases i
    exacts [rfl, rfl, rfl, rfl]

theorem attachFirstQuad_inertTo :
    attachFirstQuad f g hd hc ≫ inertTo (markedTriple (unmarked S) plane plane) (2 : Fin 3) =
      inertTo (markedQuad (unmarked S) plane plane plane) (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _]

theorem mulFirstQuad_inertTo (X : MarkedPointSurface.{w + 1}) :
    mulFirstQuad X ≫ inertTo (markedTriple X plane plane) (2 : Fin 3) =
      inertTo (markedQuad X plane plane plane) (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _]

theorem mulLastQuad_inertTo (X : MarkedPointSurface.{w + 1}) :
    mulLastQuad X ≫ inertTo (markedTriple X plane plane) (2 : Fin 3) =
      dropFirstMember X plane plane plane ≫ keepLastTwo plane plane plane ≫ planesMulHom :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
      (comp_member_self _).trans (inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedOne plane) (2 : Fin 4) (0 : Fin 1)
        ((Category.id_comp _).trans (Category.id_comp _)).symm),
      (comp_member_self _).trans (inrComponent_congr (X := markedQuad X plane plane plane)
        (Y := markedOne plane) (3 : Fin 4) (0 : Fin 1)
        ((Category.id_comp _).trans (Category.id_comp _)).symm)]

variable
  (α : Path (markedAttachBesideHom (unmarked S) f g hd hc ≫ pairTo f g hd hc)
    (besideMulHom (unmarked S) ≫ pairTo f g hd hc))
  (υ : Path (addEmpty (unmarked S) (Surface.plane false) ≫ pairTo f g hd hc)
    (𝟙 (markedOne (unmarked S))))
  (l : Path (pairTo f g hd hc) (pairTo f g hd hc))
  (hα : ∀ t, α t = tripleLayers c hp (collarAssoc (unitInterval.symm t)))

/-- Three planes attached in turn along the collar. -/
def outerThrice :
    (markedSite h hG β (unmarked S) f g hd hc α υ l).ThriceData where
  three := ⟨markedTriple plane plane plane, trivial⟩
  pairThree := triplePairing h hG plane plane plane
  mulFirst := mulFirstPlanes
  lastTwo := keepLastTwo plane plane plane
  mulLast := mulLastPlanes
  mulFirst_fst := joinFirst_inertTo_zero leftHalf rightHalf disjoint_halves _ (hits_id _)
    disjoint_halves fun _ hq => absurd hq (Finset.notMem_empty _)
  mulFirst_snd := joinFirst_inertTo_one leftHalf rightHalf disjoint_halves _ (hits_id _)
  lastTwo_fst := (keepLastTwo_inertTo_zero plane plane plane).trans
    (keepFirstTwo_inertTo_one plane plane plane).symm
  lastTwo_snd := keepLastTwo_inertTo_one plane plane plane
  mulLast_fst := (joinLast_inertTo_zero leftHalf rightHalf disjoint_halves (hits_id plane) _).trans
    (keepFirstTwo_inertTo_zero plane plane plane).symm
  mulLast_snd := joinLast_inertTo_one leftHalf rightHalf disjoint_halves (hits_id plane) _
    disjoint_halves fun _ hq => absurd hq (Finset.notMem_empty _)
  assocDiscPath := planesAssoc
  withThree := ⟨markedQuad (unmarked S) plane plane plane, trivial⟩
  thrice := outerQuadPairing (unmarked S) plane plane plane h hG
  threeDiscs := dropFirstMember (unmarked S) plane plane plane
  firstThree := attachFirstQuad f g hd hc
  productFirst := mulFirstQuad (unmarked S)
  productLast := mulLastQuad (unmarked S)
  threeDiscs_fst := dropFirstMember_keepFirstTwo _ _ _ _
  threeDiscs_snd := dropFirstMember_inertTo _ _ _ _
  firstThree_fst := attachFirstQuad_keepFirstTwo
  firstThree_snd := attachFirstQuad_inertTo
  productFirst_fst := mulFirstQuad_keepFirstTwo _
  productFirst_snd := mulFirstQuad_inertTo _
  productLast_fst := mulLastQuad_keepFirstTwo _
  productLast_snd := mulLastQuad_inertTo _
  besidePath := collarBesidePath c hp hf hg
  besidePath_fst t := (keepFirstThree_tripleLayers c hp _).trans
    (congrArg (keepFirstThree _ _ _ _ ≫ ·) (hα t).symm)
  besidePath_snd _ := collarAssocQuad_inertTo_one c hp _
  multipliedPath := planesBesidePath (unmarked S)
  multipliedPath_fst t := planesAssocQuad_inertTo_zero _ t
  multipliedPath_snd t := planesAssocQuad_inertTo_one _ t

theorem addLastPlane_keepFirstTwo (X : MarkedPointSurface.{w + 1}) :
    addLastPlane X ≫ keepFirstTwo X plane plane = 𝟙 (markedPair X plane) :=
  markedHom_ext fun i => by
    fin_cases i
    exacts [inrComponent_congr (X := markedPair X plane) (Y := markedPair X plane) (0 : Fin 2)
        (0 : Fin 2) (Category.id_comp (𝟙 X)),
      inrComponent_congr (X := markedPair X plane) (Y := markedPair X plane) (1 : Fin 2)
        (1 : Fin 2) (Category.id_comp (𝟙 plane))]

theorem addLastPlane_inertTo (X : MarkedPointSurface.{w + 1}) :
    addLastPlane X ≫ inertTo (markedTriple X plane plane) (2 : Fin 3) =
      inertTo (markedPair X plane) (1 : Fin 2) ≫ addEmpty plane (Surface.plane false) ≫
        inertTo (markedPair plane plane) (1 : Fin 2) :=
  have key : addLastPlane X ≫ inertTo (markedTriple X plane plane) (2 : Fin 3) =
      inertTo (markedPair X plane) (1 : Fin 2) ≫
        (dropMembers (markedOne plane) ≫ emptyTo (Surface.plane false)) := markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    change _ = Fam.compComponent ((inertTo (markedPair X plane) (1 : Fin 2)).1.1 i) _
    rw [inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _]
  key.trans (congrArg (inertTo (markedPair X plane) (1 : Fin 2) ≫ ·)
    (addEmpty_inertTo_one plane (Surface.plane false))).symm

/-- The unit isotopy of planes beside the surface. -/
def planesUnitBesidePath (X : MarkedPointSurface.{w + 1}) :
    Path (addLastPlane X ≫ besideMulHom X) (𝟙 (markedPair X plane)) where
  toFun := planesUnitPair X
  continuous_toFun := continuous_pairMap (fun _ => 𝟙 X)
    (fun t => planeStrip (mix (unitInterval.symm t) IncreasingMap.id negExp)) continuous_const
    (continuous_planeStrip (fun t => mix (unitInterval.symm t) IncreasingMap.id negExp)
      (show Continuous ((fun q : I × ℝ => mix q.1 IncreasingMap.id negExp q.2) ∘
          fun q : I × ℝ => (unitInterval.symm q.1, q.2)) from
        (continuous_mix IncreasingMap.id negExp).comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))) _ _
  source' := markedHom_ext fun i => by
    fin_cases i
    exacts [inrComponent_congr (X := markedPair X plane) (Y := markedPair X plane) (0 : Fin 2)
        (0 : Fin 2) (Category.id_comp (𝟙 X)).symm,
      inrComponent_congr (X := markedPair X plane) (Y := markedPair X plane) (1 : Fin 2)
        (1 : Fin 2) (((congrArg (fun s => planeStrip (mix s IncreasingMap.id negExp))
          unitInterval.symm_zero).trans (congrArg planeStrip (mix_one _ _))).trans
            (Category.id_comp _).symm)]
  target' := markedHom_ext fun i => by
    fin_cases i
    exacts [rfl,
      inrComponent_congr (X := markedPair X plane) (Y := markedPair X plane) (1 : Fin 2)
        (1 : Fin 2) (((congrArg (fun s => planeStrip (mix s IncreasingMap.id negExp))
          unitInterval.symm_one).trans (congrArg planeStrip (mix_zero _ _))).trans
            ((congrArg unmarkedFunctor.map Surface.planeProd_id).trans
              (unmarkedFunctor.map_id _)))]

theorem planesUnitPair_inertTo_zero (X : MarkedPointSurface.{w + 1}) (t : I) :
    planesUnitPair X t ≫ inertTo (markedPair X plane) (0 : Fin 2) =
      inertTo (markedPair X plane) (0 : Fin 2) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_self _, comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _]

theorem planesUnitPair_inertTo_one (X : MarkedPointSurface.{w + 1}) (t : I) :
    planesUnitPair X t ≫ inertTo (markedPair X plane) (1 : Fin 2) =
      inertTo (markedPair X plane) (1 : Fin 2) ≫ planesUnit t :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    change _ = Fam.compComponent ((inertTo (markedPair X plane) (1 : Fin 2)).1.1 i) _
    rw [inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      (comp_member_self _).trans (inrComponent_congr (X := markedPair X plane)
        (Y := markedOne plane) (1 : Fin 2) (0 : Fin 1) (Category.id_comp _).symm)]

/-- A plane and then no plane attached along the collar. -/
def outerLastNone : (markedSite h hG β (unmarked S) f g hd hc α υ l).LastNoneData where
  forget := dropMembers (markedOne plane)
  addOne := addEmpty plane (Surface.plane false)
  addOne_fst := addEmpty_inertTo_zero plane (Surface.plane false)
  addOne_snd := addEmpty_inertTo_one plane (Surface.plane false)
  unitDiscPath := planesUnit
  addLast := addLastPlane (unmarked S)
  addLast_fst := addLastPlane_keepFirstTwo _
  addLast_snd := addLastPlane_inertTo _
  multipliedUnit := planesUnitBesidePath (unmarked S)
  multipliedUnit_fst t := planesUnitPair_inertTo_zero (unmarked S) t
  multipliedUnit_snd t := planesUnitPair_inertTo_one (unmarked S) t

end FactorizationHomology.Bridge

end
