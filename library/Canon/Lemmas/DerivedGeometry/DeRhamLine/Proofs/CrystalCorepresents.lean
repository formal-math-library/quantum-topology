import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.TowerClasses
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.TowerCrystal
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.TowerModelSections
import Canon.Lemmas.DerivedGeometry.DeRhamLine.Proofs.TowerValues
import Canon.Lemmas.DerivedGeometry.DeRhamLine.TowerOutArrows
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.Proofs.PrecompositeSections

/-!
# The crystal of the free connection corepresents restriction to the rank one section

Composition with the map from the rank one section to the crystal of the free connection identifies
the maps out of this crystal with the maps out of the rank one section over the points under the
tautological point: the pointwise criterion holds at every point of finite type, by its tower of
thickenings.

## Main results

* `DerivedGeometry.DeRhamLine.isWeakEquivalence_pairsPush_crystal`: the criterion at a point;
* `DerivedGeometry.DeRhamLine.exists_bijective_rankOneToCrystal`: the bijection on classes.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open Limits (pullback)
open InfinityCat.sectionArrows (objPoint)
open InfinityCat.Monadicity (objVertex)
open SSet.ArrowRetraction

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The values of the crystal of the free connection. -/
abbrev crystalValues : nerve (finitePoints k).FullSubcategory ⟶ moduleFamily k :=
  sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
    (crystalSection (weylGenerator k))

variable {k}

/-- The base changes of the rank one module lie over the points of finite type in one position. -/
theorem rankOneValues_proj :
    rankOneValues k ≫ moduleFamilyProj k = nerveMap (Under.forget (finiteTaut k)) ≫
      sectionsAt.base (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
  rw [← value_rankOneSection, sectionsAt.value_comp, base_underMap]

/-- The value of the crystal at a point is its module there. -/
theorem crystalValues_app (w : (finitePoints k).FullSubcategory) :
    (crystalValues k).app (op ⦋0⦌) (nerveEquiv.symm w) =
      (moduleNerveMap ((pointsModel k).obj w.obj)).app _ (CoherentNerve.vertexOf
        (C := (semifreeModules _).Obj) (crystalModule (weylGenerator k) w.obj 0)) := by
  let F : AsSmall.{u + 1} (finitePoints k).FullSubcategory ⥤ (moduleTuples k).Obj :=
    (AsSmall.down ⋙ (finitePoints k).ι ⋙ crystalFunctor (weylGenerator k)) ⋙ tupleConstantForms k
  have h : crystalValues k = nerveToAsSmall (finitePoints k).FullSubcategory ≫
      CoherentNerve.nerveToCoherent F := by
    rw [crystalValues, value_crystalSection]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  refine (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm w)) h).trans
    ((NatTrans.comp_app_apply (nerveToAsSmall (finitePoints k).FullSubcategory) _ _ _).trans
      ((congrArg ((CoherentNerve.nerveToCoherent F).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl : _ = objVertex (AsSmall.up.obj w))).trans
          ((CoherentNerve.nerveToCoherent_objVertex F _).trans ?_)))
  refine (congrArg (fun X : SemifreeTuples k =>
    CoherentNerve.vertexOf ((tupleConstantForms k).obj X))
      (crystalFunctor_obj (W := weylGenerator k) w.obj)).trans ?_
  exact (CoherentNerve.mapOfEnriched_vertexOf
    (semifreeModulesIncl ((pointsModel k).obj w.obj)) _).symm

/-- A map out of a vertex, at the point, is the value at the vertex. -/
theorem const_comp_app_point {X Y : SSet.{u + 1}} (v : X _⦋0⦌) (f : X ⟶ Y) :
    ((SSet.const v : Δ[0] ⟶ X) ≫ f).app (op ⦋0⦌) ModuleArrows.point₀ = f.app (op ⦋0⦌) v :=
  (NatTrans.comp_app_apply _ f _ _).trans (congrArg (f.app (op ⦋0⦌)) (by simp))

omit [CharZero k] in
/-- The stages of the tower, under the tautological point. -/
theorem point_towerArrowsMap (y : (finitePoints k).FullSubcategory) (n : ℕ) :
    TowerSections.point n ≫ towerArrowsMap y ≫
        nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k))) =
      SSet.const (nerveEquiv.symm ((towerArrows y).obj (AsSmall.up.obj (op n))).right) :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

omit [CharZero k] in
/-- The ends of an arrow at a point lie over one point of the base. -/
theorem proj_eq_of_arrow {A B : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (m : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B) :
    A ≫ moduleFamilyProj k = B ≫ moduleFamilyProj k := by
  have h := congrArg (ι₁ ≫ ·) (sectionArrows.cylinder_comp_proj m)
  have hm : m ≫ sectionArrows.proj (moduleFamilyProj k) A B = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [reassoc_of% hm, ι₁_fst_assoc] at h
  exact h.symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ moduleFamilyProj k)
    ((sectionArrows.ι₁_cylinder m).trans (by rw [reassoc_of% hm]))))

/-- At a stage the exponential map, then the generators, and the rank one section, then its map to
the crystal, give one class. -/
theorem compClass_towerArrows (y : (finitePoints k).FullSubcategory) (n : ℕ)
    [SSet.InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})]
    {C B' : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (hB' : B' = (TowerSections.point n ≫ towerArrowsMap y ≫
      nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k)))) ≫ rankOneValues k)
    (hC : C = (TowerSections.point n ≫ towerArrowsMap y ≫
      nerveMap (StructuredArrow.proj y (Under.forget (finiteTaut k)))) ≫
        nerveMap (Under.forget (finiteTaut k)) ≫ crystalValues k)
    (hab : (objPoint (towerStage.{u} n) ≫ StrictModels.strictSection (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj)) ≫ moduleFamilyProj k =
      (objPoint (towerStage.{u} n) ≫ StrictModels.strictSection (towerStructureMap y)
        (generatorModule y)) ≫ moduleFamilyProj k)
    (hab' : (objPoint (towerStage.{u} n) ≫ StrictModels.strictSection (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj)) ≫ moduleFamilyProj k =
      B' ≫ moduleFamilyProj k)
    {b : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k)
      (objPoint (towerStage.{u} n) ≫ StrictModels.strictSection (towerStructureMap y)
        (generatorModule y)) C}
    (hb : sectionArrows.cylinder b = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (crystalHom (weylGenerator k) ((towerPoints y).obj (towerStage n))
        ((towerStructureMap y).app (towerStage n)) (generatorCycle y (towerStage n))
        (generatorCycle_mem y (towerStage n)) (fun _ => d_fibreAt_weylGenerator k _ _))))
    {a' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k)
      (objPoint (towerStage.{u} n) ≫ StrictModels.strictSection (towerStructureMap y)
        (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj)) B'}
    (ha' : sectionArrows.cylinder a' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (unitCompare y n))))
    {b' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B' C}
    (hb' : sectionArrows.cylinder b' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (crystalHom (weylGenerator k)
        ((underPoints k).obj ((towerToUnder y).obj (AsSmall.up.obj (op n))))
        ((underStructureMap k).app ((towerToUnder y).obj (AsSmall.up.obj (op n))))
        (fun _ : PUnit.{u + 1} => rankOneCycle k ((towerToUnder y).obj (AsSmall.up.obj (op n))))
        (fun _ => rankOneCycle_mem k _) (fun _ => d_fibreAt_weylGenerator k _ _)))) :
    sectionArrows.compClass hab (HigherCat.HomotopyClass.mk (StrictModels.mapArrow
          (φ := towerStructureMap y)
          (i := towerStage.{u} n) (generatorModule y) (expHom y n)))
        (HigherCat.HomotopyClass.mk b) =
      sectionArrows.compClass hab' (HigherCat.HomotopyClass.mk a')
        (HigherCat.HomotopyClass.mk b') := by
  subst hB' hC
  have hbc := proj_eq_of_arrow b
  have hbc' := proj_eq_of_arrow b'
  refine compClass_expHom_crystal y n (generatorCycle y (towerStage n))
    (generatorCycle_mem y (towerStage n))
    (fun _ => d_fibreAt_weylGenerator k _ _)
    (fun _ => rankOneCycle_mem k ((towerToUnder y).obj (AsSmall.up.obj (op n))))
    (fun _ => d_fibreAt_weylGenerator k _ _) (fun l => pushLin_toThickening_weylGen y n l)
    ((const_comp_app_point _ _).trans
      (StrictModels.strictSection_app_objVertex (towerStructureMap y) _ (towerStage n)))
    ((const_comp_app_point _ _).trans
      (StrictModels.strictSection_app_objVertex (towerStructureMap y) _ (towerStage n)))
    ?_ ?_ hab hbc hab' hbc'
    (StrictModels.cylinder_mapArrow (φ := towerStructureMap y) (i := towerStage.{u} n) _ _)
    hb ha' hb'
  · refine (congrArg (fun f => (f ≫ rankOneValues k).app (op ⦋0⦌) ModuleArrows.point₀)
      (point_towerArrowsMap y n)).trans ((const_comp_app_point _ _).trans
        ((NatTrans.comp_app_apply _ _ _ _).trans ?_))
    exact (congrArg _ (ComposableArrows.ext₀ rfl : _ = objVertex
        ((towerToUnder y).obj (AsSmall.up.obj (op n))))).trans
      (StrictModels.strictSection_app_objVertex (underStructureMap k) _ _)
  · refine (congrArg (fun f => (f ≫ nerveMap (Under.forget (finiteTaut k)) ≫ crystalValues k).app
      (op ⦋0⦌) ModuleArrows.point₀) (point_towerArrowsMap y n)).trans
        ((const_comp_app_point _ _).trans ((NatTrans.comp_app_apply _ _ _ _).trans ?_))
    exact (congrArg _ (ComposableArrows.ext₀ rfl :
        _ = nerveEquiv.symm ((towerDiagram y).obj (towerStage n)))).trans (crystalValues_app _)

/-- **The pointwise criterion at a point, by its tower of thickenings.** -/
theorem isWeakEquivalence_pairsPush_crystal (y : (finitePoints k).FullSubcategory)
    (b : (lineSections k) _⦋0⦌)
    (εs : nerve (UnderTaut k) ⟶ sectionArrows (moduleFamilyProj k) (rankOneValues k)
      (nerveMap (Under.forget (finiteTaut k)) ≫ crystalValues k))
    (hεs : εs ≫ sectionArrows.proj _ _ _ = 𝟙 _)
    (hεw : ∀ w : UnderTaut k,
      (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ _) ▷ Δ[1] ≫ sectionArrows.cylinder εs =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (crystalHom (weylGenerator k)
          ((underPoints k).obj (AsSmall.up.obj w))
          ((underStructureMap k).app (AsSmall.up.obj w))
          (fun _ : PUnit.{u + 1} => rankOneCycle k (AsSmall.up.obj w))
          (fun _ => rankOneCycle_mem k _) (fun _ => d_fibreAt_weylGenerator k _ _))))
    (c : pullback (sectionArrows.proj (moduleFamilyProj k) (crystalValues k)
        (sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) b)) (nerveMap (Under.forget (finiteTaut k))) ⟶
      sectionArrows (moduleFamilyProj k) (rankOneValues k)
        (nerveMap (Under.forget (finiteTaut k)) ≫
          sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) b))
    (hc : c ≫ sectionArrows.proj _ _ _ = Limits.pullback.snd _ _)
    (hcε : sectionArrows.IsComposite (Limits.pullback.snd _ _ ≫ εs)
      (sectionArrows.restrictPairs (crystalValues k)
        (sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) b) (nerveMap (Under.forget (finiteTaut k)))) c) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (outArrows (SSet.const (nerveEquiv.symm y) :
      Δ[0] ⟶ nerve (finitePoints k).FullSubcategory))) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have := innerFibration_moduleFamilyProj k
  let z := nerveMap (Under.forget (finiteTaut k))
  let bv := sectionsAt.value (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1})
    (NFin.pt.{u + 1} 1) b
  have hbase : sectionsAt.base (finitePointsMap k ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      lift (finitePointsMap k) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [sectionsAt.base, lift_whiskerRight, Category.id_comp]
  have hb : bv ≫ moduleFamilyProj k =
      lift (finitePointsMap k) (SSet.const (NFin.pt.{u + 1} 1)) :=
    (sectionsAt.value_comp b).trans hbase
  have ha : crystalValues k ≫ moduleFamilyProj k = bv ≫ moduleFamilyProj k :=
    (sectionsAt.value_comp _).trans (sectionsAt.value_comp b).symm
  have hoa : rankOneValues k ≫ moduleFamilyProj k =
      z ≫ crystalValues k ≫ moduleFamilyProj k := by
    rw [rankOneValues_proj, sectionsAt.value_comp]
  have hp : SSet.leftFibrations (sectionArrows.proj (moduleFamilyProj k) (rankOneValues k)
      (z ≫ bv)) :=
    sectionArrows.leftFibrations_proj_of_source
      (hoa.trans ((congrArg (z ≫ ·) ha).trans (Category.assoc _ _ _).symm))
      fun e => (value_rankOneSection k) ▸ sectionsAt.isCoCartesianEdge_value (rankOneSection k) e
  refine (mapOver.isWeakEquivalence_precomp_iso
    (structuredArrowPairsIso.{u, u + 1} y (Under.forget (finiteTaut k)))
    (structuredArrowToPairs_snd.{u, u + 1} y (Under.forget (finiteTaut k))) _).of_comp_right ?_
  -- the module at the point and the equivalence on the tower
  have hy : (lift (finitePointsMap k) (SSet.const (NFin.pt.{u + 1} 1) :
      nerve (finitePoints k).FullSubcategory ⟶ _)).app (op ⦋0⦌) (nerveEquiv.symm y) =
      (algebraVertex ((pointsModel k).obj y.obj), NFin.pt.{u + 1} 1) :=
    Prod.ext (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl))
      ((congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm y)) (lift_snd (finitePointsMap k)
        (SSet.const (NFin.pt.{u + 1} 1) : nerve (finitePoints k).FullSubcategory ⟶ _))).trans
        (by simp))
  obtain ⟨M, hM⟩ := exists_eq_tupleVertex_oneTuple ((pointsModel k).obj y.obj)
    (bv.app (op ⦋0⦌) (nerveEquiv.symm y))
    ((NatTrans.comp_app_apply bv (moduleFamilyProj k) (op ⦋0⦌) _).symm.trans
      ((congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm y)) hb).trans hy))
  obtain ⟨η, hη, -, hη'⟩ := exists_invertible_towerSection y M bv hb
    (sectionsAt.isCoCartesianEdge_value b) hM
  obtain ⟨ζ, hζ, hζc, hζ₀⟩ := exists_generatorsToCrystal y
  obtain ⟨eO, heO, heO', heOc⟩ := exists_towerUnitArrows y
  obtain ⟨μ, hμ, hμ', hμw⟩ := StrictModels.exists_comparison_atPoint (towerStructureMap y)
    (generatorModule y) M
  obtain ⟨μ₁, hμ₁, hμ₁', hμ₁w⟩ := StrictModels.exists_comparison_atPoint (towerStructureMap y)
    (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M
  have := StrictModels.kanComplex_valueDiagram (towerStructureMap y) (generatorModule y) M
  have := StrictModels.kanComplex_valueDiagram (towerStructureMap y)
    (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj) M
  have := kanComplex_pointValues y M
  have hs : ∀ N N' : SemifreeModule ((pointsModel k).obj y.obj).1.obj,
      StrictModels.strictSection (towerStructureMap y) N ≫ moduleFamilyProj k =
        StrictModels.strictSection (towerStructureMap y) N' ≫ moduleFamilyProj k :=
    StrictModels.strictSection_proj_eq (towerStructureMap y)
  refine isWeakEquivalence_pairsPush_structuredArrow_models.{u, u + 1}
    (C := (finitePoints k).FullSubcategory) (U := UnderTaut k) (J := TowerIndex.{u})
    ha (by rw [hoa]) hp εs hεs c hc hcε y (towerArrowsMap y)
    (isWeakEquivalence_precomp_towerArrowsMap y _ hp) WithInitial.incl WithInitial.star
    (fun n => WithInitial.starInitial.to _) (towerOutArrows y) (towerMap y)
    (towerOutArrows_hom y) (nerveMap_incl_towerOutArrows y)
    (isWeakEquivalence_precomp_towerOutArrows y
      (sectionArrows.leftFibrations_proj_of_source ha (sectionsAt.isCoCartesianEdge_value _)))
    (f := StrictModels.strictSection (towerStructureMap y) (generatorModule y))
    (s₁ := StrictModels.strictSection (towerStructureMap y)
      (SemifreeModule.unit ((pointsModel k).obj y.obj).1.obj))
    (sM := StrictModels.strictSection (towerStructureMap y) M)
    ((strictSection_tower_proj y _).trans
      (congrArg (towerMap y ≫ ·) ((sectionsAt.value_comp _).trans hbase).symm))
    (hs _ _) (hs _ _) (StrictModels.isCoCartesianEdge_strictSection _ _)
    (StrictModels.isCoCartesianEdge_strictSection _ _) ζ hζ hζ₀ η hη hη' eO heO heO'
    μ hμ (hμw _) μ₁ hμ₁ (fun n => hμ₁w _)
    (fun n => StrictModels.mapArrow (φ := towerStructureMap y) (i := towerStage.{u} n)
      (generatorModule y) (expHom y n))
    (fun n => StrictModels.precompValues (φ := towerStructureMap y) (i := towerStage.{u} n)
      (generatorModule y) M (expHom y n))
    (fun n => StrictModels.compClass_mapArrow _ _ _ hμ hμ' hμ₁ hμ₁' _) ?_
    (A := fun _ => pointValues y M) (fun i => towerTheta y M i) ?_
    (isWeakEquivalence_pi_expHom_towerTheta y M
      (fun n => StrictModels.precompValues (φ := towerStructureMap y) (i := towerStage.{u} n)
        (generatorModule y) M (expHom y n)) fun _ _ _ => rfl)
  · intro n
    exact compClass_towerArrows y n rfl rfl _ _
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans
        ((sectionArrows.cylinder_comp _ _).symm.trans (hζc (towerStage n))))
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans (heOc n))
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans
        ((congrArg (fun w => w ▷ Δ[1] ≫ sectionArrows.cylinder εs) (point_towerArrowsMap y n)).trans
          (hεw _)))
  · exact fun m => isWeakEquivalence_pi_towerTheta y M (m + 1)

/-- The cylinder of arrows moved along a map, with the interval first. -/
theorem whiskerRight_braiding_arrow {E S L M Y : SSet.{u + 1}} {q : E ⟶ S} {a b : Y ⟶ E}
    (x : L ⟶ M) (N : M ⟶ Y) (m : Y ⟶ sectionArrows q a b) :
    x ▷ Δ[1] ≫ (β_ M Δ[1]).hom ≫ (Δ[1] : SSet.{u + 1}) ◁ N ≫ sectionArrows.arrow m =
      sectionArrows.cylinder ((x ≫ N) ≫ m) := by
  rw [sectionArrows.cylinder_comp, sectionArrows.cylinder,
    ← BraidedCategory.braiding_naturality_left_assoc,
    MonoidalCategory.comp_whiskerRight_assoc]

omit [CharZero k] in
/-- The point of the small index at a point under the tautological point. -/
theorem const_comp_nerveToAsSmall (w : UnderTaut k) :
    (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ _) ≫ nerveToAsSmall (UnderTaut k) =
      objPoint (AsSmall.up.obj w) :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

variable (k) in
/-- **The crystal of the free connection corepresents restriction, evaluated on the rank one
section**: composition with a map from the rank one section is bijective on classes of maps out of
the crystal. -/
theorem exists_bijective_rankOneToCrystal :
    ∃ ε : Edge (rankOneSection k) ((restrictUnder k).app _ (crystalSection (weylGenerator k))),
      ∀ b : (lineSections k) _⦋0⦌,
        Function.Bijective (fun f : Truncated.HomotopyCategory.mk
            (V := (truncation 2).obj (lineSections k)) (crystalSection (weylGenerator k)) ⟶
              Truncated.HomotopyCategory.mk b =>
          Truncated.HomotopyCategory.homMk ε.toTruncated ≫
            (Truncated.mapHomotopyCategory ((truncation 2).map (restrictUnder k))).map f) := by
  have hq := innerFibration_moduleFamilyProj k
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k)
      (finitePointsMap k ▷ NFin.{u + 1})) := innerFibration_familiesProj hq
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k)
      (underMap k ▷ NFin.{u + 1})) := innerFibration_familiesProj hq
  obtain ⟨ε, η, hη, hη', hεc⟩ := exists_rankOneToCrystal k
  refine ⟨ε, fun b => ?_⟩
  obtain ⟨εs, c, hc, hεs, hεs', hcε, hbij⟩ :=
    sectionsAt.exists_precomposite_sections (b := b) (whiskerLeft_restrictUnder k) ε
  refine hbij fun v => ?_
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective v
  rw [hεc] at hεs'
  revert εs c
  rw [value_rankOneSection]
  intro εs c hc hεs hεs' hcε _
  refine isWeakEquivalence_pairsPush_crystal y b εs hεs (fun w => ?_) c hc hcε
  rw [hεs']
  exact ((whiskerRight_braiding_arrow _ _ η).trans (congrArg
    (fun x => sectionArrows.cylinder (x ≫ η))
    (const_comp_nerveToAsSmall w))).trans
    (SemifreeTuples.cylinder_objPoint_transformationSection _ hη' (AsSmall.up.obj w))

end DerivedGeometry.DeRhamLine
