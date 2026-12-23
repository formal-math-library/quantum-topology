import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyFibration
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.DerivedBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationOperatorNerve
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationPowers
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# The edge of a map of semifree tuples

A quasi-isomorphism of tuples of semifree modules over one algebra gives an invertible edge of the
family of modules.  So a map of tuples over a map of semifree algebras that keeps the positions
gives a coCartesian edge as soon as it extends to quasi-isomorphisms out of the base changes.

## Main definitions and results

* `DerivedGeometry.SemifreeTuples.toFamily k`, `DerivedGeometry.SemifreeTuples.edge`;
* `DerivedGeometry.SemifreeTuples.isInvertibleEdge_edge`;
* `DerivedGeometry.SemifreeTuples.isCoCartesianEdge_edge`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry.SemifreeTuples

variable {k : Type u}

section Family

variable [CommRing k]

variable (k) in
/-- Semifree tuples, as simplices of the family of modules. -/
def toFamily : nerve (SemifreeTuples k) ⟶ moduleFamily k :=
  nerveMap (tupleConstantForms k) ≫ CoherentNerve.ofNerve (moduleTuples k).Obj

/-- The edge of a map of semifree tuples. -/
abbrev edge {X Y : SemifreeTuples k} (f : X ⟶ Y) : (moduleFamily k) _⦋1⦌ :=
  (toFamily k).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℕ}

/-- The map to the tuple of base changes. -/
def toBaseChange (φ : R.1 ⟶ S.1) (M : Fin n → SemifreeModule R.1.obj) :
    @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ (baseChangeTuple φ n M) :=
  InducedCategory.homMk
    { algHom := φ
      indexHom := 𝟙 _
      maps := fun a => MultilinearMap.ofSemilinear φ.hom (fun b => (M b).toDGModule) a
        (ModuleTuple.fibre_id a) ((M a).baseChange φ.hom).toDGModule ((M a).toBaseChange φ.hom)
        (fun h => (M a).toBaseChange_mem _ h) (fun r u => (M a).toBaseChange_smul _ r u)
        (fun u => (M a).toBaseChange_d _ u) }

/-- The edge to the tuple of base changes is the base change edge. -/
theorem edge_toBaseChange (φ : R.1 ⟶ S.1) (M : Fin n → SemifreeModule R.1.obj) :
    edge (toBaseChange φ M) = baseChangeEdge φ n M := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  show tupleExtension (toBaseChange φ M).hom d = baseChangeLevel φ n M d
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ d)
    (tupleExtension_indexHom _ d) ?_
  refine (constants_tupleExtension _ d).trans (ModuleTuple.Hom.ext ?_ rfl fun a x => ?_)
  · exact (constIncl_formsMap φ d).symm
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
    (X := (⟨R, FinPtd.of n, M⟩ : SemifreeTuple k)) (baseChangeLevel φ n M d) a x).symm
  show ((crossing _ _ _).negOnePow : ℤ) • ((M a).baseChange φ.hom).toBaseChange
      ((constIncl S.1).app d).hom ((M a).toBaseChange φ.hom (x a).val) =
    (M a).baseChangeSquare φ.hom ((constIncl R.1).app d).hom ((constIncl S.1).app d).hom
      (formsMap φ d).hom ((M a).toBaseChange ((constIncl R.1).app d).hom (x a).val)
  rw [show crossing (toBaseChange φ M).hom.indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finsupp.ext fun i => ?_
  exact (congrArg (fun χ : R.1 ⟶ (tensorForms S.1).obj d =>
    χ.hom.toAlgHom ((show (M a).basis →₀ _ from (x a).val) i)) (constIncl_formsMap φ d)).symm

/-- A map over the identity gives the edge of the constant forms. -/
theorem edge_eq_constantForms {X Y : SemifreeOperators R.1} (F : X ⟶ Y) :
    edge (InducedCategory.homMk F.1 :
        @Quiver.Hom (SemifreeTuples k) _ X.toTuple Y.toTuple) =
      (Mod (algebraVertex R)).ι.app (op ⦋1⦌)
        ((constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) := by
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  show tupleExtension F.1 d = levelExtension F d
  exact SemifreeTuple.hom_ext_constants
    ((tupleExtension_algHom _ d).trans ((congrArg (formsMap · d) F.2).trans
      ((formsMap_id R d).trans (levelExtension_algHom F d).symm)))
    ((tupleExtension_indexHom _ d).trans (levelExtension_indexHom F d).symm)
    ((constants_tupleExtension _ d).trans (constants_levelExtension F d).symm)

end Family

variable [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **A quasi-isomorphism of tuples over one algebra gives an invertible edge.** -/
theorem isInvertibleEdge_edge {X Y : SemifreeOperators R.1} (F : X ⟶ Y)
    (hF : ModuleTuple.IsQuasiIso F.1) :
    (moduleFamily k).IsInvertibleEdge (edge (InducedCategory.homMk F.1 :
      @Quiver.Hom (SemifreeTuples k) _ X.toTuple Y.toTuple)) := by
  rw [edge_eq_constantForms, ← nerveMap_operatorFunctor_toMod R]
  refine InfinityCat.LocalizationExistence.isInvertibleEdge_app (Mod (algebraVertex R)).ι
    (InfinityCat.LocalizationExistence.isInvertibleEdge_app (toMod R)
      (e := (CoherentNerve.ofNerve (operatorSpaces R).Obj).app (op ⦋1⦌)
        ((nerveMap (operatorFunctor R)).app (op ⦋1⦌) (ComposableArrows.mk₁ F))) ?_)
  obtain ⟨e, he, ⟨I⟩⟩ := exists_invStruct_of_isQuasiIso F hF
  refine ⟨I.ofEq (he.trans ?_)⟩
  exact congrArg ((CoherentNerve.ofNerve (operatorSpaces R).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : ℕ}
  (M : Fin n → SemifreeModule R.1.obj) (N : Fin n → SemifreeModule S.1.obj)

/-- **A map that keeps the positions gives a coCartesian edge** if it extends to
quasi-isomorphisms out of the base changes. -/
theorem isCoCartesianEdge_edge
    (F : @Quiver.Hom (SemifreeTuples k) _ ⟨R, FinPtd.of n, M⟩ ⟨S, FinPtd.of n, N⟩)
    (hI : F.hom.indexHom = 𝟙 _)
    (g : ∀ a, ((M a).baseChange F.hom.algHom.hom).toDGModule ⟶ (N a).toDGModule)
    (hg : ∀ a, DGModule.quasiIsomorphisms S.1.obj (g a))
    (hFg : ∀ (a : Fin n) (x : ∀ b, (M b).toDGModule.Homog), (F.hom.maps a).toFun x =
      (g a).toLinearMap ((M a).toBaseChange F.hom.algHom.hom (x a).val)) :
    IsCoCartesianEdge (moduleFamilyProj k) (edge F) := by
  let φ : R.1 ⟶ S.1 := F.hom.algHom
  let B : SemifreeOperators S.1 := ⟨FinPtd.of n, fun a => (M a).baseChange φ.hom⟩
  let C : SemifreeOperators S.1 := ⟨FinPtd.of n, N⟩
  let G : B ⟶ C := ⟨ModuleTuple.unaryHom (X := B.toModuleTuple) (Y := C.toModuleTuple) (𝟙 S.1)
    (𝟙 _) id (fun j => ModuleTuple.fibre_id j) fun j => ModuleTuple.toRestrictId (g j), rfl⟩
  have hG : ModuleTuple.IsQuasiIso G.1 :=
    isQuasiIso_unaryHom_id (A := S.1) (n := FinPtd.of n) g hg
  let q : @Quiver.Hom (SemifreeTuples k) _ (baseChangeTuple φ n M) ⟨S, FinPtd.of n, N⟩ :=
    InducedCategory.homMk G.1
  have hbq : toBaseChange φ M ≫ q = F := by
    refine InducedCategory.hom_ext (ModuleTuple.Hom.ext (Category.comp_id _) ?_ fun a x => ?_)
    · exact (Category.comp_id _).trans hI.symm
    refine Eq.trans ?_ (hFg a x).symm
    exact ModuleTuple.comp_unaryHom_maps (X := B.toModuleTuple) (Y := C.toModuleTuple) (𝟙 S.1)
      (𝟙 _) id (fun j => ModuleTuple.fibre_id j) (fun j => ModuleTuple.toRestrictId (g j))
      (toBaseChange φ M).hom a x
  let t : (moduleFamily k) _⦋2⦌ :=
    (toFamily k).app (op ⦋2⦌) (ComposableArrows.mk₂ (toBaseChange φ M) q)
  have hface : ∀ j : Fin 3, (moduleFamily k).δ j t = (toFamily k).app (op ⦋1⦌)
      ((nerve (SemifreeTuples k)).δ j (ComposableArrows.mk₂ (toBaseChange φ M) q)) :=
    fun j => (SSet.δ_naturality_apply (toFamily k) j _).symm
  have h₁ : (moduleFamily k).δ 1 t = edge F := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌))
      ((nerve.δ₁_mk₂_eq _ q).trans (congrArg ComposableArrows.mk₁ hbq))
  have h₂ : (moduleFamily k).δ 2 t = edge (toBaseChange φ M) := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ q)
  have h₀ : (moduleFamily k).δ 0 t = edge q := by
    rw [hface]
    exact congrArg ((toFamily k).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ q)
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hp : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  rw [← h₁]
  refine IsCoCartesianEdge.long_of_triangle hp t ?_ ?_
  · rw [h₂, edge_toBaseChange]
    exact isCoCartesianEdge_baseChangeEdge_proj φ n M
  · rw [h₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp (SSet.Edge.mk' (edge q))
      (isInvertibleEdge_edge G hG)

end DerivedGeometry.SemifreeTuples
