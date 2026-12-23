import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreePairs
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.Thickening

/-!
# The edge of a semilinear map of semifree modules

A map of semifree modules over one algebra that is a quasi-isomorphism gives an invertible edge
of the family of modules.  So a semilinear map whose extension to the base change is a
quasi-isomorphism gives a coCartesian edge over semifree algebras.

## Main results

* `DerivedGeometry.SemifreePair.isIso_homMk_chainMapEdge_ofHom`,
  `DerivedGeometry.SemifreePair.isInvertibleEdge_edge_ofHom`;
* `DerivedGeometry.SemifreePair.isCoCartesianEdge_edge`, and
  `DerivedGeometry.SemifreePair.isCoCartesianEdge_edge_proj` over pointed finite sets too;
* `DerivedGeometry.SemifreePair.innerFibration_toAlgebra`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen
  MonoidalCategory CartesianMonoidalCategory InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreePair

variable {k : Type u} [CommRing k]

variable (k) in
/-- Pairs, as simplices of the family of modules. -/
noncomputable def toFamily : nerve (SemifreePair k) ⟶ moduleFamily k :=
  nerveMap (toTuples k ⋙ tupleConstantForms k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj

variable {X Y Z : SemifreePair k}

/-- The edge of a map of pairs. -/
noncomputable abbrev edge (f : X ⟶ Y) : (moduleFamily k) _⦋1⦌ :=
  (toFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {M N : SemifreeModule R.1.obj}

/-- A map of modules over one algebra, as a map of pairs. -/
noncomputable def ofHom (g : M.toDGModule ⟶ N.toDGModule) :
    (⟨R, M⟩ : SemifreePair k) ⟶ ⟨R, N⟩ :=
  DGModuleOver.homMk (X := (⟨R.1.obj, M.toDGModule⟩ : DGModuleOver.{u} k))
    (Y := (⟨R.1.obj, N.toDGModule⟩ : DGModuleOver.{u} k)) (𝟙 R.1.obj)
    g.toLinearMap.toAddMonoidHom (fun a x => g.toLinearMap.map_smul a x)
    (fun h => g.map_mem h) g.map_d

/-- A map over one algebra with forms is that of a map of pairs. -/
theorem map_ofHom (g : M.toDGModule ⟶ N.toDGModule) :
    (toTuples k ⋙ tupleConstantForms k).map (ofHom g) =
      (CoherentNerve.underlying (semifreeModulesIncl R)).map
        (moduleHom (M := (M : (semifreeModules R).Obj)) (N := N) g) := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  refine Eq.trans ?_ (moduleHom_app (n := n) g).symm
  let c := chainMapHom (R := R) (DGModule.homCycleOfHom g)
  refine SemifreeTuple.hom_ext_constants
    ((tupleExtension_algHom _ n).trans ((formsMap_id R n).trans (levelExtension_algHom c n).symm))
    ((tupleExtension_indexHom _ n).trans (levelExtension_indexHom c n).symm) ?_
  exact (constants_tupleExtension _ n).trans (Eq.trans (congrArg (· ≫ _)
    (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)) (constants_levelExtension c n).symm)

/-- The edge of a map over one algebra is that of the modules over the algebra. -/
theorem edge_ofHom (g : M.toDGModule ⟶ N.toDGModule) :
    edge (ofHom g) = (moduleCategoryIncl R).app (op ⦋1⦌)
      (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).edge := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Subtype.ext (NatTrans.ext (funext fun n => (congrArg (fun w => w.1.app n)
    (map_ofHom g)).trans (moduleHom_app g)))

/-- Homotopic maps have one class. -/
theorem homClass_eq_of_homotopy {g g' : M.toDGModule ⟶ N.toDGModule}
    {h : M.toDGModule.carrier →+ N.toDGModule.carrier}
    (hh : h ∈ DGModule.gradedHom M.toDGModule N.toDGModule 1)
    (hd : ∀ x, g.toLinearMap x - g'.toLinearMap x =
      N.toDGModule.d (h x) + h (M.toDGModule.d x)) :
    DGModule.homClass (DGModule.homCycleOfHom g) =
      DGModule.homClass (DGModule.homCycleOfHom g') := by
  refine sub_eq_zero.1 ((QuotientAddGroup.mk_sub _ _ _).symm.trans
    ((DGModule.homClass_eq_zero_iff _).2 ⟨h, by rw [zero_add]; exact hh, ?_⟩))
  refine AddMonoidHom.ext fun x => ?_
  rw [DGModule.homD_apply]
  show _ = g.toLinearMap x - g'.toLinearMap x
  rw [hd, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
    sub_neg_eq_add]

variable [Algebra ℚ k]

/-- The class of a quasi-isomorphism of semifree modules is invertible in the homotopy category
of modules. -/
theorem isIso_homMk_chainMapEdge_ofHom {g : M.toDGModule ⟶ N.toDGModule}
    (hg : DGModule.quasiIsomorphisms R.1.obj g) :
    IsIso (SSet.Truncated.HomotopyCategory.homMk
      (chainMapEdge (R := R) (DGModule.homCycleOfHom g)).toTruncated) := by
  obtain ⟨g', ⟨h, hh, e⟩, h', hh', e'⟩ := DGModule.exists_homotopy_inverse hg
  refine ⟨SSet.Truncated.HomotopyCategory.homMk
    (chainMapEdge (R := R) (DGModule.homCycleOfHom g')).toTruncated, ?_, ?_⟩
  · refine (homMk_chainMapEdge_comp _ _).trans (Eq.trans ?_ homMk_chainMapEdge_id)
    refine homMk_chainMapEdge_eq_iff.2 (Eq.trans (congrArg DGModule.homClass (Subtype.ext ?_))
      (homClass_eq_of_homotopy (g := g ≫ g') (g' := 𝟙 M.toDGModule) hh e))
    exact AddMonoidHom.ext fun _ => rfl
  · refine (homMk_chainMapEdge_comp _ _).trans (Eq.trans ?_ homMk_chainMapEdge_id)
    refine homMk_chainMapEdge_eq_iff.2 (Eq.trans (congrArg DGModule.homClass (Subtype.ext ?_))
      (homClass_eq_of_homotopy (g := g' ≫ g) (g' := 𝟙 N.toDGModule) hh' e'))
    exact AddMonoidHom.ext fun _ => rfl

/-- A quasi-isomorphism over one algebra gives an invertible edge. -/
theorem isInvertibleEdge_edge_ofHom {g : M.toDGModule ⟶ N.toDGModule}
    (hg : DGModule.quasiIsomorphisms R.1.obj g) :
    (moduleFamily k).IsInvertibleEdge (edge (ofHom g)) := by
  have := quasicategory_moduleCategory R
  rw [edge_ofHom]
  exact InfinityCat.LocalizationExistence.isInvertibleEdge_app _
    ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 (isIso_homMk_chainMapEdge_ofHom hg))

/-- The map to the base change, as a map of pairs. -/
noncomputable def toBaseChange {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (M : SemifreeModule R.1.obj) : (⟨R, M⟩ : SemifreePair k) ⟶ ⟨S, M.baseChange φ.hom⟩ :=
  ⟨φ.hom, DGModule.toBaseChangeHom φ.hom M⟩

omit [Algebra ℚ k] in
/-- The map to the base change with forms is that of the map of pairs. -/
theorem map_toBaseChange {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (M : SemifreeModule R.1.obj) :
    (toTuples k ⋙ tupleConstantForms k).map (toBaseChange φ M) =
      baseChangeHom φ 1 (fun _ => M) := by
  refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
  show tupleExtension (tupleHom (toBaseChange φ M)) n = baseChangeLevel φ 1 (fun _ => M) n
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ n)
    (tupleExtension_indexHom _ n) ?_
  refine (constants_tupleExtension _ n).trans (ModuleTuple.Hom.ext ?_ ?_ fun a x => ?_)
  · exact (constIncl_formsMap φ n).symm
  · rfl
  · refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
      (X := (⟨R, FinPtd.of 1, fun _ => M⟩ : SemifreeTuple k))
      (baseChangeLevel φ 1 (fun _ => M) n) a x).symm
    show ((crossing _ _ _).negOnePow : ℤ) • (M.baseChange φ.hom).toBaseChange
      ((constIncl S.1).app n).hom (M.toBaseChange φ.hom (x a).val) =
        M.baseChangeSquare φ.hom ((constIncl R.1).app n).hom ((constIncl S.1).app n).hom
          (formsMap φ n).hom (M.toBaseChange ((constIncl R.1).app n).hom (x a).val)
    rw [show crossing (tupleHom (toBaseChange φ M)).indexHom _ _ = 0 from
        Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
    refine Finsupp.ext fun i => ?_
    exact (congrArg (fun χ : R.1 ⟶ (tensorForms S.1).obj n =>
      χ.hom.toAlgHom ((show M.basis →₀ _ from (x a).val) i)) (constIncl_formsMap φ n)).symm

omit [Algebra ℚ k] in
/-- The edge to the base change is the base change edge. -/
theorem edge_toBaseChange {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (M : SemifreeModule R.1.obj) :
    edge (toBaseChange φ M) = baseChangeEdge φ 1 (fun _ => M) := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact map_toBaseChange φ M

/-- The family of modules is an inner fibration over semifree algebras. -/
theorem innerFibration_toAlgebra : InnerFibration (moduleFamilyToAlgebra k) := by
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  exact ⟨innerFibrations.comp_mem _ _ (innerFibration_moduleFamilyProj k).mem
    (innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}).mem⟩

/-- A semilinear map whose extension to the base change is a quasi-isomorphism gives a coCartesian
edge over semifree algebras. -/
theorem isCoCartesianEdge_edge (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))) :
    IsCoCartesianEdge (moduleFamilyToAlgebra k) (edge f) := by
  obtain ⟨R, M⟩ := X
  obtain ⟨S, N⟩ := Y
  let φ : R.1 ⟶ S.1 := algMap f
  let b := toBaseChange φ M
  let q := ofHom (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
  have hbq : b ≫ q = f := DGModuleOver.hom_ext (Category.comp_id _) fun x =>
    congrArg (fun e => e.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
      (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
  let t : (moduleFamily k) _⦋2⦌ := (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ b q)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t =
      (toFamily k).app (op ⦋1⦌) ((nerve (SemifreePair k)).δ j (ComposableArrows.mk₂ b q)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge f := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq b q).trans (congrArg ComposableArrows.mk₁ hbq))
  have h₂ : (moduleFamily k).δ 2 t = edge b := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq b q)
  have h₀ : (moduleFamily k).δ 0 t = edge q := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq b q)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle innerFibration_toAlgebra t ?_ ?_
  · rw [h₂, edge_toBaseChange]
    exact isCoCartesianEdge_baseChangeEdge φ 1 fun _ => M
  · rw [h₀]
    exact isCoCartesianEdge_of_isInvertibleEdge innerFibration_toAlgebra
      (SSet.Edge.mk' (edge q)) (isInvertibleEdge_edge_ofHom hf)

/-- A semilinear map whose extension to the base change is a quasi-isomorphism gives a coCartesian
edge over semifree algebras times pointed finite sets. -/
theorem isCoCartesianEdge_edge_proj (f : X ⟶ Y)
    (hf : DGModule.quasiIsomorphisms Y.alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge f) := by
  obtain ⟨R, M⟩ := X
  obtain ⟨S, N⟩ := Y
  let φ : R.1 ⟶ S.1 := algMap f
  let b := toBaseChange φ M
  let q := ofHom (DGModule.baseChangeLift (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
  have hbq : b ≫ q = f := DGModuleOver.hom_ext (Category.comp_id _) fun x =>
    congrArg (fun e => e.toLinearMap x) (DGModule.toBaseChangeHom_baseChangeLift
      (DGModuleOver.Hom.algHom f) (DGModuleOver.Hom.map f))
  let t : (moduleFamily k) _⦋2⦌ := (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ b q)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t =
      (toFamily k).app (op ⦋1⦌) ((nerve (SemifreePair k)).δ j (ComposableArrows.mk₂ b q)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge f := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq b q).trans (congrArg ComposableArrows.mk₁ hbq))
  have h₂ : (moduleFamily k).δ 2 t = edge b := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq b q)
  have h₀ : (moduleFamily k).δ 0 t = edge q := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq b q)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle (innerFibration_moduleFamilyProj k) t ?_ ?_
  · rw [h₂, edge_toBaseChange]
    exact isCoCartesianEdge_baseChangeEdge_proj φ 1 fun _ => M
  · rw [h₀]
    exact isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
      (SSet.Edge.mk' (edge q)) (isInvertibleEdge_edge_ofHom hf)

end DerivedGeometry.SemifreePair
