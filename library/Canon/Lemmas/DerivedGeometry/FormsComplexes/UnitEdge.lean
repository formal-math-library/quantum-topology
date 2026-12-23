import Canon.Lemmas.DerivedGeometry.FormsComplexes.Tuples
import Canon.Lemmas.DerivedGeometry.FormsComplexes.Unit
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FreeComplex
import Canon.Lemmas.DerivedGeometry.SimplicialModules.QuasiIsoCoCartesian

/-!
# The forms with values in algebras are coCartesian

Along a map of semifree algebras, the simplicial modules of forms with values in the algebras form
a coCartesian edge of the family of modules over simplicial algebras.

## Main results

* `DerivedGeometry.SemifreePair.isCoCartesianEdge_toSimplicial_unitPairMap`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat SimplicialDifferential

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SimplicialModuleTuple

variable {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- A map of free tuples on one point acts on the coefficient. -/
theorem levelHom_freeTuples_map_freeElement (hφ : (base k).IsHomLift
      (show singleBase A ⟶ singleBase B from (φ, 𝟙 (FinPtd.of.{u + 1} 1)))
      ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map φ)) (n : SimplexCategoryᵒᵖ) (r : A.obj n) :
    levelHom ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map φ)
        (fibre_onlyPosition (X := freeObj PUnit.{u + 1} A) (Y := freeObj PUnit.{u + 1} B) _ φ hφ) n
          (freeElement A n r).1 = (freeElement B n (φ.app n r)).1 := by
  refine (MultilinearMap.extend_ofSemilinear (φ := (degreeZeroHom (φ.app n)).hom)
    (M := fun _ : Fin 1 => (freeModule (A.obj n) PUnit.{u + 1}).toDGModule)
    (N := (freeModule (B.obj n) PUnit.{u + 1}).toDGModule)
    (ModuleTuple.fibre_id.{u} (0 : Fin 1)) (a := (0 : Fin 1)) _
    (coefficientMap (φ.app n) PUnit.{u + 1})
    (fun hx i => (degreeZeroHom (φ.app n)).hom.map_mem (hx i))
    (fun r x => Finsupp.ext fun i => map_mul (φ.app n).hom r
      (DFunLike.coe (F := PUnit →₀ A.obj n) x i))
    (fun x => (congrArg (coefficientMap (φ.app n) PUnit.{u + 1}) (freeModule_d _ x)).trans
      ((map_zero _).trans (freeModule_d _ _).symm)) _).trans ?_
  exact Finsupp.mapRange_single (hf := map_zero _)

end SimplicialModuleTuple

open SimplicialModuleTuple

/-- A map of complexes over a map of algebras gives a coCartesian edge when the complexes are free
of rank one up to total quasi-isomorphism, compatibly with the map. -/
theorem ComplexOver.isCoCartesianEdge_toTuples_map {X Y : ComplexOver k} (F : X ⟶ Y)
    {u : (fibreComplex X.alg).obj (freeObj PUnit.{u + 1} X.alg) ⟶ X.complex}
    (hu : totalQuasiIsos (algebraRing X.alg) u)
    {v : (fibreComplex Y.alg).obj (freeObj PUnit.{u + 1} Y.alg) ⟶ Y.complex}
    (hv : totalQuasiIsos (algebraRing Y.alg) v)
    (e : flatHom (X := freeObj PUnit.{u + 1} X.alg) (Y := freeObj PUnit.{u + 1} Y.alg)
        (Hom.algHom F) ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map (Hom.algHom F))
          (IsHomLift.map (base k)
            ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map (Hom.algHom F))) ≫
      (restrictComplex (Hom.algHom F)).map v = u ≫ Hom.map F) :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((toTuples k).map F))) := by
  let ψ := Hom.algHom F
  let X' := freeObj PUnit.{u + 1} X.alg
  let Y' := freeObj PUnit.{u + 1} Y.alg
  let h : X'.1 ⟶ Y'.1 := (freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map ψ
  have hφ : (base k).IsHomLift (show singleBase X.alg ⟶ singleBase Y.alg
    from (ψ, 𝟙 (FinPtd.of.{u + 1} 1))) h := IsHomLift.map (base k) h
  let g := ((fibreResolution _).map (flatHom ψ h hφ)).1 ≫
    resolvedScalars ψ ((fibreComplex _).obj Y')
  have hcounit (Z : SimplicialObject (CommAlgCat.{u} k)) :
      verticalQuasiIso k (tupleCounit (freeObj PUnit.{u + 1} Z)).1 :=
    (verticalQuasiIso_iff_fibreComplex _).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
  have h₁ : g ≫ (tupleCounit Y').1 = (tupleCounit X').1 ≫ h :=
    (Category.assoc _ _ _).trans (fibreResolution_map_flatHom_comp_restrictCounit ψ h hφ)
  have h₂ : g ≫ ((fibreResolution _).map v).1 =
      ((fibreResolution _).map u).1 ≫ (toTuples k).map F := by
    refine (Category.assoc _ _ _).trans
      ((congrArg (((fibreResolution _).map (flatHom ψ h hφ)).1 ≫ ·)
        (resolvedScalars_naturality ψ v).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ resolvedScalars ψ Y.complex) ?_
    exact congrArg Subtype.val (((fibreResolution _).map_comp _ _).symm.trans
      ((congrArg (fibreResolution _).map e).trans ((fibreResolution _).map_comp _ _)))
  exact (isCoCartesianEdge_unit_app_iff_of_square (verticalQuasiIso_fibreResolution_map hu)
    (verticalQuasiIso_fibreResolution_map hv) h₂).1
      ((isCoCartesianEdge_unit_app_iff_of_square (hcounit _) (hcounit _) h₁).2
        (isCoCartesianEdge_unit_app h (isStronglyCocartesian_freeTuples _ ψ)))

namespace SemifreePair

variable (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The complex of the free tuple on one point maps to the forms with values in the algebra. -/
def freeForms : (fibreComplex (cycleAlgebra R.1)).obj (freeObj PUnit.{u + 1} (cycleAlgebra R.1)) ⟶
    formsComplex R :=
  inv (unitToFree (cycleAlgebra R.1)) ≫ unitForms R

/-- On multiples of the generator this is the inclusion of the cycles. -/
theorem freeForms_freeElement (n : SimplexCategoryᵒᵖ) (r : (cycleAlgebra R.1).obj n) :
    ((freeForms R).f 0).app n (freeElement (cycleAlgebra R.1) n r) = (cyclesIncl R).app n r := by
  let A := cycleAlgebra R.1
  let s := HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
    (PresheafOfModules.unit (algebraRing A ⋙ forget₂ CommRingCat RingCat))
  have h₁ : (unitToFree A).f 0 = s.hom ≫ unitDegreeZero A :=
    HomologicalComplex.mkHomFromSingle_f _ _
  have h₂ : (unitForms R).f 0 = s.hom ≫ cyclesIncl R := HomologicalComplex.mkHomFromSingle_f _ _
  have h : s.hom ≫ unitDegreeZero A ≫ (freeForms R).f 0 = s.hom ≫ cyclesIncl R :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (freeForms R).f 0) h₁.symm).trans
      ((congrArg (fun g : (HomologicalComplex.single _ _ 0).obj _ ⟶ formsComplex R => g.f 0)
        (IsIso.hom_inv_id_assoc (unitToFree A) (unitForms R))).trans h₂))
  exact congrArg (fun g : PresheafOfModules.unit _ ⟶ (formsComplex R).X 0 => g.app n r)
    ((cancel_epi s.hom).1 h)

variable {R} {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (f : R.1 ⟶ S.1)

/-- The generator is a constant. -/
theorem apply_toLevel_single (n : SimplexCategoryᵒᵖ) :
    DGModuleOver.Hom.apply ((unitPair R).toLevel n)
      (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ R.1.obj.carrier) = toUnit R n 1 :=
  (Finsupp.mapRange_single (hf := map_zero _)).trans
    (congrArg (Finsupp.single PUnit.unit) (map_one ((constIncl R.1).app n).hom.toAlgHom))

/-- The forms with values in a map of algebras. -/
theorem apply_levelHom_toUnit (n : SimplexCategoryᵒᵖ) (a : ((tensorForms R.1).obj n).obj.carrier) :
    DGModuleOver.Hom.apply (levelHom (unitPairMap f) n) (toUnit R n a) =
      toUnit S n ((formsMap f n).hom.toAlgHom a) := by
  have h₁ : DGModuleOver.Hom.apply (levelHom (unitPairMap f) n) (toUnit R n 1) = toUnit S n 1 := by
    rw [← apply_toLevel_single, ← apply_toLevel_single]
    refine (congrArg (fun g : (ModulePair.ofSemifree k).obj (unitPair R) ⟶ (unitPair S).level n =>
      DGModuleOver.Hom.apply g (Finsupp.single PUnit.unit 1 : PUnit.{u + 1} →₀ R.1.obj.carrier))
        (toLevel_levelHom (unitPairMap f) n)).trans ?_
    exact congrArg (DGModuleOver.Hom.apply ((unitPair S).toLevel n))
      ((Finsupp.mapRange_single (hf := map_zero _)).trans
        (congrArg (Finsupp.single PUnit.unit) (map_one f.hom.toAlgHom)))
  have h₂ : toUnit R n a = (show ((unitPair R).level n).alg.obj.carrier from a) •
      (show ((unitPair R).level n).module.carrier from toUnit R n 1) :=
    ((Finsupp.smul_single' a PUnit.unit 1).trans (congrArg _ (mul_one a))).symm
  refine (congrArg (DGModuleOver.Hom.apply (levelHom (unitPairMap f) n)) h₂).trans
    ((DGModuleOver.Hom.apply_smul (levelHom (unitPairMap f) n) a (toUnit R n 1)).trans ?_)
  exact (congrArg (fun y : ((unitPair S).level n).module.carrier =>
    (show ((unitPair S).level n).alg.obj.carrier from (formsMap f n).hom.toAlgHom a) • y) h₁).trans
      ((Finsupp.smul_single' _ PUnit.unit 1).trans (congrArg _ (mul_one _)))

/-- The forms with values in a map of algebras, as a map of complexes over simplicial algebras. -/
abbrev unitComplexMap : (toComplexes k).obj (unitPair R) ⟶ (toComplexes k).obj (unitPair S) :=
  (toComplexes k).map (unitPairMap f)

/-- The free tuples map to the forms, naturally in the algebra. -/
theorem flatHom_freeForms (hφ) :
    flatHom (X := freeObj PUnit.{u + 1} (cycleAlgebra R.1))
        (Y := freeObj PUnit.{u + 1} (cycleAlgebra S.1)) (ComplexOver.Hom.algHom (unitComplexMap f))
        ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map
          (ComplexOver.Hom.algHom (unitComplexMap f))) hφ ≫
      (restrictComplex (ComplexOver.Hom.algHom (unitComplexMap f))).map (freeForms S) =
        freeForms R ≫ ComplexOver.Hom.map (unitComplexMap f) := by
  refine HomologicalComplex.hom_ext _ _ fun m => ?_
  by_cases hm : m = 0
  · subst hm
    refine PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨r, rfl⟩ : ∃ r, freeElement (cycleAlgebra R.1) n r = x :=
      ⟨(show PUnit.{u + 1} →₀ (cycleAlgebra R.1).obj n from x.1) PUnit.unit,
        Subtype.ext (Finsupp.unique_single _).symm⟩
    let ψ := ComplexOver.Hom.algHom (unitComplexMap f)
    have h₁ : ((flatHom (X := freeObj PUnit.{u + 1} (cycleAlgebra R.1))
        (Y := freeObj PUnit.{u + 1} (cycleAlgebra S.1)) ψ
          ((freeTuples fun _ : Fin 1 => PUnit.{u + 1}).map ψ) hφ).f 0).app n
            (freeElement (cycleAlgebra R.1) n r) =
        freeElement (cycleAlgebra S.1) n (ψ.app n r) :=
      degreeValue_injective (freeObj PUnit.{u + 1} (cycleAlgebra S.1)) 0 n
        ((degreeValue_flatHom ψ _ hφ 0 n _).trans
          (levelHom_freeTuples_map_freeElement ψ hφ n r))
    refine (congrArg (((freeForms S).f 0).app n) h₁).trans ((freeForms_freeElement S n _).trans ?_)
    refine Eq.trans ?_ (congrArg (((ComplexOver.Hom.map (unitComplexMap f)).f 0).app n)
      (freeForms_freeElement R n r)).symm
    refine ModulePair.degreeValue_injective (unitPair S).forms 0 n
      ((degreeValue_cyclesIncl S n _).trans ?_)
    refine Eq.trans ?_ (congrArg (DGModuleOver.Hom.apply (levelHom (unitPairMap f) n))
      (degreeValue_cyclesIncl R n r)).symm
    exact (apply_levelHom_toUnit f n r.1).symm
  · exact (isZero_degreeTerm_freeObj _ hm).eq_of_src _ _

variable [Algebra ℚ k]

variable (R) in
theorem totalQuasiIsos_freeForms :
    totalQuasiIsos (algebraRing (cycleAlgebra R.1)) (freeForms R) :=
  (totalQuasiIsos _).comp_mem _ _ (quasiIso_le_totalQuasiIsos _ (MorphismProperty.of_isIso _ _))
    (totalQuasiIsos_unitForms R)

/-- **The forms with values in algebras are coCartesian**, along every map of semifree algebras. -/
theorem isCoCartesianEdge_toSimplicial_unitPairMap :
    IsCoCartesianEdge (simplicialModuleFamilyProj k)
      ((relativeLocalization.unit (proj k) (quasiIsoEdges k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((toSimplicial k).map (unitPairMap f)))) :=
  ComplexOver.isCoCartesianEdge_toTuples_map (unitComplexMap f) (totalQuasiIsos_freeForms R)
    (totalQuasiIsos_freeForms S) (flatHom_freeForms f _)

end SemifreePair

end DerivedGeometry
