import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeOrigin
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.CofreeFamily
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.OriginComparison
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.PointValue
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Underlying
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.VectorSpaces.Derived
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# The value at the origin, as base change of modules

The value at the origin of the section of a complex is the module of its resolved extension to
the field.  Base change of modules along the map from the resolution of the field to the field is
an equivalence of homotopy categories, and carries that module to the model of the complex, and
the map of a map of complexes to the map of the models.

## Main definitions and results

* `DerivedGeometry.TrivialTorsors.isEquivalence_baseChange_resolvedToGround`;
* `DerivedGeometry.ComoduleTuple.originModule`, `originModelMap`;
* `DerivedGeometry.ComoduleTuple.exists_originModule_map`, `exists_counit_originModule`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry.ComoduleComplex
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry

/-- A map of one-module tuples over the identities is that of a map of modules. -/
theorem SemifreeOperators.exists_toTuples_chainMapHom_eq {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of 1, fun _ => P⟩
      ⟨R, FinPtd.of 1, fun _ => Q⟩)
    (hA : F.hom.algHom = 𝟙 R.1) (hI : F.hom.indexHom = 𝟙 _) :
    ∃ g : P.toDGModule ⟶ Q.toDGModule,
      (SemifreeOperators.toTuples R).map (chainMapHom (DGModule.homCycleOfHom g)) = F := by
  obtain ⟨⟨α, ι, maps⟩⟩ := F
  obtain rfl : α = 𝟙 R.1 := hA
  obtain rfl : ι = 𝟙 (FinPtd.of.{u} 1) := hI
  obtain ⟨g, hg⟩ := MultilinearMap.exists_hom_eq (maps (0 : Fin 1)) (ModuleTuple.fibre_id _)
  refine ⟨g, InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun (j : Fin 1) x => ?_)⟩
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  exact (hg x).symm

/-- The values of the map of one-module tuples of a map of modules. -/
theorem chainMapHom_homCycleOfHom_maps {k : Type u} [CommRing k]
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {P Q : SemifreeModule R.1.obj}
    (g : P.toDGModule ⟶ Q.toDGModule) (j : Fin 1) (x : Fin 1 → P.toDGModule.Homog) :
    ((chainMapHom (DGModule.homCycleOfHom g)).1.maps j).toFun x = g.toLinearMap (x j).val :=
  rfl

namespace TrivialTorsors

variable (k : Type u) [Field k] [CharZero k]

/-- Base change of modules along the map from the resolution of the field to the field is an
equivalence of homotopy categories. -/
theorem isEquivalence_baseChange_resolvedToGround :
    (mapHomotopyCategory ((truncation 2).map (moduleCategoryBaseChange (R := resolvedGround k)
      (S := groundSemifree k) (resolvedToGround k)))).IsEquivalence := by
  let Y := Prestack.point k
  let φ : SSet.Edge (algebraVertex (resolvedGround k)) (algebraVertex (groundSemifree k)) :=
    algebraEdge (R := resolvedGround k) (S := groundSemifree k) (resolvedToGround k)
  let e : SSet.Edge (resolvedGroundPoint k) (Prestack.groundPoint k) :=
    SSet.Edge.mk ⟨((φ.map (toAnimated k)).edge, φ.edge), rfl⟩
      (Subtype.ext (Prod.ext (φ.map (toAnimated k)).src_eq φ.src_eq))
      (Subtype.ext (Prod.ext (φ.map (toAnimated k)).tgt_eq φ.tgt_eq))
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hy : (Prestack.dgPoints.algebra Y).app _ (resolvedGroundPoint k) =
      algebraVertex (resolvedGround k) := rfl
  have hy' : (Prestack.dgPoints.algebra Y).app _ (Prestack.groundPoint k) =
      algebraVertex (groundSemifree k) := rfl
  have hP := Prestack.isEquivalence_pointValue hq hy
    ((Prestack.isStronglyInitial_dgPoint_iff Y Prestack.trivialFibrations_point _).1
      isStronglyInitial_resolvedGround)
  have hP' := Prestack.isEquivalence_pointValue hq hy'
    ((Prestack.isStronglyInitial_dgPoint_iff Y Prestack.trivialFibrations_point _).1
      (isStronglyInitial_groundSemifree k))
  have := hP.1
  have := quasicategory_moduleCategory (groundSemifree k)
  obtain ⟨θ⟩ := (Prestack.areNaturallyEquivalent_pointValue (R := resolvedGround k)
    (S := groundSemifree k) (resolvedToGround k) hy hy' e rfl).nonempty_iso_hoFunctor
  have := isEquivalence_hoFunctor_map hP
  have := isEquivalence_hoFunctor_map hP'
  have h : ((hoFunctor.map (Prestack.pointValue hy)).toFunctor ⋙
      (hoFunctor.map (moduleCategoryBaseChange (R := resolvedGround k) (S := groundSemifree k)
        (resolvedToGround k))).toFunctor).IsEquivalence :=
    Functor.isEquivalence_of_iso (θ ≪≫ eqToIso (congrArg Cat.Hom.toFunctor
      (hoFunctor.map_comp _ _)))
  exact @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
    (hoFunctor.map (Prestack.pointValue hy)).toFunctor
    (hoFunctor.map (moduleCategoryBaseChange (R := resolvedGround k) (S := groundSemifree k)
      (resolvedToGround k))).toFunctor _ h

end TrivialTorsors

namespace ComoduleTuple

open TrivialTorsors

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The module of the resolved extension to the field of a complex of comodules. -/
abbrev originModule (M : ComoduleComplex k H) : SemifreeModule (resolvedGround k).1.obj :=
  ((originTuples k H).obj (single M)).obj (0 : Fin 1)

/-- The resolution at the one position, over the map from the resolution to the field. -/
abbrev originModulePart (M : ComoduleComplex k H) :
    (originModule M).toDGModule ⟶ M.model.toDGModule.restrictScalars (resolvedToGround k).hom :=
  originPart (single M) (0 : Fin 1)

/-- The base change to the field of the resolved extension, onto the model. -/
def originModelMap (M : ComoduleComplex k H) :
    ((originModule M).baseChange (resolvedToGround k).hom).toDGModule ⟶ M.model.toDGModule :=
  DGModule.baseChangeLift (resolvedToGround k).hom (originModulePart M)

/-- The map onto the model is a quasi-isomorphism. -/
theorem quasiIsomorphisms_originModelMap (M : ComoduleComplex k H) :
    DGModule.quasiIsomorphisms (groundAlgebra k).obj (originModelMap M) :=
  DGModule.quasiIsomorphisms_baseChangeLift_of_kernel _
    (fun n b hb => exists_resolutionProj_eq (CommAlgCat.of k k) n b hb)
    (fun m a ha h₀ hda => exists_resolutionProj_primitive (CommAlgCat.of k k) m a ha h₀ hda)
    (quasiIsomorphisms_originPart (single M) (0 : Fin 1))

omit [CharZero k] in
/-- The values of the map of models. -/
theorem models_map_maps {X Y : ComoduleTuple k H} (μ : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, (((models k H).obj X).toModuleTuple.obj a).Homog) :
    ∃ v : ∀ a, (X.obj a).toDGModule.Homog,
      (∀ a, (X.obj a).toModel (v a).val = (x a).val) ∧
      (((models k H).map μ).1.maps j).toFun x = (Y.obj j).toModel ((μ.1.maps j).toFun v) := by
  let v : ∀ a, (X.obj a).toDGModule.Homog := fun a =>
    ⟨(x a).degree, (X.obj a).toModel.symm (x a).val, (X.obj a).toModel_symm_mem (x a).mem⟩
  have hv : modelTuple v = x :=
    funext fun a => DGModule.Homog.ext rfl ((X.obj a).toModel.apply_symm_apply (x a).val)
  refine ⟨v, fun a => (X.obj a).toModel.apply_symm_apply (x a).val, ?_⟩
  exact (congrArg (fun z => (((models k H).map μ).1.maps j).toFun z) hv).symm.trans
    ((ofModels_comp_maps X (μ.1 ≫ toModels Y) j v).trans (comp_toModels_maps Y μ.1 j v))

omit [CharZero k] in
/-- The value of the map of models at the position. -/
theorem models_map_maps_pos {X Y : Point k H} (φ : X ⟶ Y)
    (x : ∀ a, (((models k H).obj X.1).toModuleTuple.obj a).Homog) :
    (((models k H).map φ.1).1.maps (pos Y)).toFun x =
      ((modelModule k H).map φ).hom.toLinearMap (x (pos X)).val := by
  obtain ⟨v, hv, h⟩ := models_map_maps φ.1 (pos Y) x
  refine h.trans ((congrArg (complexOf Y).toModel
    (toFun_eq_component (φ.1.1.maps (pos Y)) (fibre_pos φ) v)).trans ?_)
  exact (modelModule_map_apply φ _ ⟨_, (v (pos X)).mem⟩).symm.trans
    (congrArg ((modelModule k H).map φ).hom.toLinearMap (hv (pos X)))

omit [CharZero k] in
/-- The map of models of a map of complexes, as a map of tuples. -/
theorem models_map_eq_chainMapHom {M N : ComoduleComplex k H} (φ : point M ⟶ point N) :
    (models k H).map φ.1 = chainMapHom (R := groundSemifree k)
      (DGModule.homCycleOfHom ((modelModule k H).map φ).hom) := by
  refine Subtype.ext (ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _) ?_ fun j x => ?_)
  · change 𝟙 _ ≫ φ.1.1.indexHom ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.comp_id]
    exact funext fun c => (indexHom_pos φ c).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) _ c))
  · obtain rfl : j = pos (point N) := Subsingleton.elim (α := Fin 1) _ _
    refine (models_map_maps_pos φ x).trans ?_
    exact (chainMapHom_homCycleOfHom_maps (R := groundSemifree k) ((modelModule k H).map φ).hom
      (0 : Fin 1) x).symm

/-- The sections of complexes, evaluated at the origin, in the family of modules. -/
theorem toSectionsUnderlying_value_ι (k : Type u) [Field k] [CharZero k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] :
    (toSectionsUnderlying k H ≫ sectionsValueUnderlying k H) ≫
        (underlying (modProj (algebraVertex (resolvedGround k)))).ι ≫
          (Mod (algebraVertex (resolvedGround k))).ι =
      nerveMap (Functor.Fiber.fiberInclusion ⋙ originTuples k H : Point k H ⥤ SemifreeTuples k) ≫
        SemifreeTuples.toFamily k := by
  have h := ι₀_originHomotopy k H
  rw [originHomotopy, ι₀_nerveHomotopy_assoc] at h
  rw [toSectionsUnderlying, sectionsValueUnderlying]
  simp only [Category.assoc, Straightening.fibreMap_ι_assoc]
  rw [← Category.assoc (toSections k H), ← h, ← Category.assoc, ← Category.assoc]
  rfl

/-- A commutative square of tuples with the natural maps onto the models gives a commutative
square after base change. -/
theorem baseChangeHom_comp_originModelMap {M N : ComoduleComplex k H}
    (g : (originModule M).toDGModule ⟶ (originModule N).toDGModule)
    (m : M.model.toDGModule ⟶ N.model.toDGModule)
    (F : (originTuples k H).obj (single M) ⟶ (originTuples k H).obj (single N))
    (G : (modelTuples k H).obj (single M) ⟶ (modelTuples k H).obj (single N))
    (hF : (SemifreeOperators.toTuples (resolvedGround k)).map
      (chainMapHom (DGModule.homCycleOfHom g)) = F)
    (hG : (SemifreeOperators.toTuples (groundSemifree k)).map
      (chainMapHom (R := groundSemifree k) (DGModule.homCycleOfHom m)) = G)
    (h : F ≫ (originMap k H).app (single N) = (originMap k H).app (single M) ≫ G) :
    SemifreeModule.baseChangeHom (resolvedToGround k).hom g ≫ originModelMap N =
      originModelMap M ≫ m := by
  refine DGModule.baseChangeLift_naturality _ g m _ _ ((originModule M).hom_ext fun i => ?_)
  subst hF hG
  let x : ∀ b, (((originTuples k H).obj (single M)).obj b).toDGModule.Homog :=
    fun _ => (originModule M).gen i
  let y : ∀ b, (((originTuples k H).obj (single N)).obj b).toDGModule.Homog := fun _ =>
    ⟨(x (0 : Fin 1)).degree, g.toLinearMap (x (0 : Fin 1)).val, g.map_mem (x (0 : Fin 1)).mem⟩
  let z : ∀ b, (((modelTuples k H).obj (single M)).obj b).toDGModule.Homog := fun _ =>
    ⟨(x (0 : Fin 1)).degree, (originModulePart M).toLinearMap (x (0 : Fin 1)).val,
      (originModulePart M).map_mem (x (0 : Fin 1)).mem⟩
  have h₁ := congrArg (fun T : (originTuples k H).obj (single M) ⟶
    (modelTuples k H).obj (single N) => (T.hom.maps (0 : Fin 1)).toFun x) h
  refine ((ModuleTuple.comp_maps_of_id (X := ((originTuples k H).obj (single M)).toModuleTuple)
    (A := (resolvedGround k).1) (N := fun _ => (originModule N).toDGModule)
    (f := (chainMapHom (DGModule.homCycleOfHom g)).1) rfl ((originMap k H).app (single N)).hom
    (0 : Fin 1) x y (fun a => by obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a; rfl)
    fun a => by obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a; rfl).trans
      (originMap_maps (single N) (0 : Fin 1) y)).symm.trans (h₁.trans ?_)
  exact ModuleTuple.comp_maps_of_id (X := ((originTuples k H).obj (single M)).toModuleTuple)
    (A := groundAlgebra k) (N := fun _ => M.model.toDGModule)
    (f := ((originMap k H).app (single M)).hom)
    (((Category.assoc _ _ _).trans (Category.id_comp _)).trans (Category.id_comp _))
    (chainMapHom (R := groundSemifree k) (DGModule.homCycleOfHom m)).1 (0 : Fin 1) x z
    (fun a => by obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a; rfl) fun a => by
      obtain rfl : a = (0 : Fin 1) := Fin.fin_one_eq_zero a
      exact (originMap_maps (single M) (0 : Fin 1) x).symm

/-- The value at the origin of the section of a map of complexes is the class of a map of the
modules that base change carries to the map of the models. -/
theorem exists_originModule_map {M N : ComoduleComplex k H} (φ : point M ⟶ point N) :
    ∃ g : (originModule M).toDGModule ⟶ (originModule N).toDGModule,
      ((nerve.edgeMk φ).map (toSectionsUnderlying k H ≫ sectionsValueUnderlying k H)).edge =
        (chainMapEdge (DGModule.homCycleOfHom g)).edge ∧
      SemifreeModule.baseChangeHom (resolvedToGround k).hom g ≫ originModelMap N =
        originModelMap M ≫ ((modelModule k H).map φ).hom := by
  have hA : ((originTuples k H).map φ.1).hom.algHom = 𝟙 _ :=
    congrArg (fun f : (resolutions k H).obj (TrivialTorsors.origin k H) ⟶
      (resolutions k H).obj (TrivialTorsors.origin k H) => f.hom)
        ((resolutions k H).map_id (TrivialTorsors.origin k H))
  have hI : ((originTuples k H).map φ.1).hom.indexHom = 𝟙 _ :=
    funext fun c => (indexHom_pos φ c).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ c))
  obtain ⟨g, hg⟩ := SemifreeOperators.exists_toTuples_chainMapHom_eq (R := resolvedGround k)
    (P := originModule M) (Q := originModule N) ((originTuples k H).map φ.1) hA hI
  refine ⟨g, Subtype.ext (Subtype.ext ?_), baseChangeHom_comp_originModelMap g _ _
    ((modelTuples k H).map φ.1) hg (congrArg ((SemifreeOperators.toTuples (groundSemifree k)).map)
      (models_map_eq_chainMapHom φ).symm) ((originMap k H).naturality φ.1)⟩
  refine (congrArg (fun ψ : nerve (Point k H) ⟶ moduleFamily k => ψ.app (op ⦋1⦌)
    (ComposableArrows.mk₁ φ)) (toSectionsUnderlying_value_ι k H)).trans ?_
  refine Eq.trans ?_ (SemifreeTuples.edge_eq_constantForms _)
  refine congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  exact hg.symm.trans ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {M W : ComoduleComplex k H}
  (hW : ∀ w, W.toComod.coact w = TensorProduct.tmul k w (1 : H))
  (ε : M.toComod.carrier →ₗ[k] W.toComod.carrier)
  (hε : ∀ {n : ℤ} {x : M.toComod.carrier}, x ∈ M.deg n → ε x ∈ W.deg n)
  (hd : ∀ x, ε (M.diff x) = W.diff (ε x))

/-- The component at the origin of the transformation of `ε` is a map of modules that base change
carries to the map of the models. -/
theorem exists_counit_originModule :
    ∃ g : (originModule M).toDGModule ⟶ (originModule W).toDGModule,
      (chainMapEdge (DGModule.homCycleOfHom g)).edge.1.1 =
        SemifreeTuples.edge ((ModuleTuple.toSemifreeTuples k).map
          ((cofreeTransformation hW ε hε hd).app Translation.origin)) ∧
      SemifreeModule.baseChangeHom (resolvedToGround k).hom g ≫ originModelMap W =
        originModelMap M ≫ modelHom (counitHom ε hε hd) := by
  let F : (originTuples k H).obj (single M) ⟶ (originTuples k H).obj (single W) :=
    (ModuleTuple.toSemifreeTuples k).map
      ((cofreeTransformation hW ε hε hd).app Translation.origin)
  have hA : F.hom.algHom = 𝟙 _ := (semifreeResolutionFunctor k).map_id _
  have hI : F.hom.indexHom = 𝟙 _ := rfl
  obtain ⟨g, hg⟩ := SemifreeOperators.exists_toTuples_chainMapHom_eq (R := resolvedGround k)
    (P := originModule M) (Q := originModule W) F hA hI
  have h : CommSq F ((originMap k H).app (single M)) ((originMap k H).app (single W))
      (InducedCategory.homMk (counitModels ε hε hd)) :=
    CommSq.mk (cofreeTransformation_origin_comp_originMap hW ε hε hd)
  have hc : (chainMapHom (R := groundSemifree k)
      (DGModule.homCycleOfHom (modelHom (counitHom ε hε hd)))).1 = counitModels ε hε hd :=
    ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl
  exact ⟨g, (SemifreeTuples.edge_eq_constantForms _).symm.trans (congrArg SemifreeTuples.edge hg),
    baseChangeHom_comp_originModelMap g _ F _ hg (congrArg InducedCategory.homMk hc) h.w⟩

end ComoduleTuple

end DerivedGeometry
