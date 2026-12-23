import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts

/-!
# The algebra as a module over itself, as a section of the module family

Every semifree algebra is a module over itself, and every simplex of maps of algebras gives one of
maps of these modules, applying the map to the coefficient of the generator.  This is a simplicial
functor, so it gives a section of the family of modules over the semifree algebras.  It sends
every edge to a coCartesian edge: it is the structure sheaf of the affines.

## Main definitions and results

* `DerivedGeometry.unitFunctor k`: the simplicial functor.
* `DerivedGeometry.unitSection k`: the section `DGAlgebra k ⟶ moduleFamily k`.
* `DerivedGeometry.isCoCartesianEdge_unitSection`: its edges are coCartesian.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DerivedGeometry.Koszul
  MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}

/-- The base change of the unit module along a map of algebras under it, on elements. -/
noncomputable def sectionUnitMap {A A' B B' : DGAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (χ : B ⟶ B') :
    ((SemifreeModule.unit A).baseChange f).toDGModule.carrier →+
      ((SemifreeModule.unit A').baseChange g).toDGModule.carrier :=
  ((SemifreeModule.unit A).baseChange f).toBaseChange χ

theorem unitMap_mem {A A' B B' : DGAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (χ : B ⟶ B') {n : ℤ}
    {v : ((SemifreeModule.unit A).baseChange f).toDGModule.carrier}
    (hv : v ∈ ((SemifreeModule.unit A).baseChange f).toDGModule.deg n) :
    sectionUnitMap f g χ v ∈ ((SemifreeModule.unit A').baseChange g).toDGModule.deg n :=
  fun i => χ.map_mem (hv i)

theorem unitMap_smul {A A' B B' : DGAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (χ : B ⟶ B')
    (r : B.carrier) (v : ((SemifreeModule.unit A).baseChange f).toDGModule.carrier) :
    sectionUnitMap f g χ (r • v) = χ.toAlgHom r • sectionUnitMap f g χ v :=
  ((SemifreeModule.unit A).baseChange f).toBaseChange_smul χ r v

theorem unitMap_gen {A A' B B' : DGAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (χ : B ⟶ B')
    (i : PUnit.{u + 1}) :
    sectionUnitMap f g χ (Finsupp.single i 1) =
      (show ((SemifreeModule.unit A').baseChange g).toDGModule.carrier from Finsupp.single i 1) := by
  refine Eq.trans (Finsupp.mapRange_single (hf := map_zero χ.toAlgHom)) ?_
  exact congrArg (Finsupp.single i) (map_one χ.toAlgHom)

theorem unitMap_d {A A' B B' : DGAlgCat.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (χ : B ⟶ B')
    (v : ((SemifreeModule.unit A).baseChange f).toDGModule.carrier) :
    sectionUnitMap f g χ (((SemifreeModule.unit A).baseChange f).toDGModule.d v) =
      ((SemifreeModule.unit A').baseChange g).toDGModule.d (sectionUnitMap f g χ v) := by
  refine (SemifreeModule.toBaseChange_d _ χ v).trans ?_
  refine congrArg (fun δ => SemifreeModule.extendD B' δ _) (funext fun i => Finsupp.ext fun j => ?_)
  change χ.toAlgHom (f.toAlgHom 0) = g.toAlgHom 0
  rw [map_zero, map_zero, map_zero]

/-- A map of algebras at one level of forms, as a map of the unit tuples at that level. -/
noncomputable def unitLevelHom {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    (unitTuple R).level n ⟶ (unitTuple S).level n' where
  algHom := σ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear σ.hom ((unitTuple R).level n).obj a
    (ModuleTuple.fibre_id a) (((unitTuple S).level n').obj a)
    (sectionUnitMap ((constIncl R.1).app n).hom ((constIncl S.1).app n').hom σ.hom)
    (fun h => unitMap_mem _ _ _ h)
    (fun r v => unitMap_smul _ _ _ r v)
    (fun v => unitMap_d _ _ _ v)

/-- The value of the map of unit tuples on a tuple of elements. -/
theorem unitLevelHom_toFun {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') (j : Fin ((unitTuple S).level n').index.card)
    (x : ∀ a, (((unitTuple R).level n).obj a).Homog) :
    ((unitLevelHom σ).maps j).toFun x =
      sectionUnitMap ((constIncl R.1).app n).hom ((constIncl S.1).app n').hom σ.hom (x j).val :=
  rfl

/-- The simplices of maps of unit tuples given by those of algebras. -/
noncomputable def unitPart (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    sHom (tensorForms R.1) (tensorForms S.1) ⟶ sHom (unitTuple R).forms (unitTuple S).forms where
  app d := ↾fun G =>
    { app := fun n θ => unitLevelHom (G.app n θ)
      naturality := fun {n n'} f θ => by
        refine ModuleTuple.Hom.ext (G.naturality f θ) rfl fun a x => ?_
        show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
          (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
        refine congrArg₂ (fun (s : ℤ) w => s • w) rfl (Finsupp.ext fun i => ?_)
        exact congrArg (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' =>
          g.hom.toAlgHom ((show PUnit.{u + 1} →₀ _ from (x a).val) i)) (G.naturality f θ) }
  naturality _ _ _ := rfl

variable (k)

/-- The simplicial functor sending an algebra to itself as a module over itself. -/
noncomputable def unitFunctor :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (moduleTuples k).Obj where
  obj R := unitTuple R
  map R S := SSet.Subcomplex.lift ((mapsUnderForms _ _).ι ≫ unitPart R S) (by
    rintro d _ ⟨⟨G, hG⟩, rfl⟩
    exact hG)
  map_id R := by
    ext d ⟨⟩
    refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))
    exact ModuleTuple.Hom.ext rfl rfl fun a x => Finsupp.ext fun i => rfl
  map_comp R S T := by
    ext d p
    refine Subtype.ext (Functor.HomObj.ext (funext fun n => funext fun θ => ?_))
    refine ModuleTuple.Hom.ext rfl (Category.comp_id (𝟙 _)).symm fun a x => ?_
    refine Eq.symm ?_
    change (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ = _
    rw [Koszul.crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
    · exact Finsupp.ext fun i => rfl
    · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
      obtain rfl : b = i := Option.some_injective _ hi
      obtain rfl : c = i' := Option.some_injective _ hi'
      exact lt_asymm hbc h

/-- The section of the family of modules that sends an algebra to itself as a module. -/
noncomputable def unitSection : DGAlgebra k ⟶ moduleFamily k where
  app _ := ↾fun T => EnrichedFunctor.comp SSet T (unitFunctor k)
  naturality _ _ _ := rfl

variable {k}

/-- The value of the section at an algebra is its unit tuple. -/
theorem tupleOf_unitSection (v : (DGAlgebra k) _⦋0⦌) :
    tupleOf ((unitSection k).app _ v) = unitTuple ((show EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩) :=
  rfl

variable (k)

/-- The section lies over the identity of the semifree algebras. -/
theorem unitSection_algebra : unitSection k ≫ moduleFamilyToAlgebra k = 𝟙 _ := by
  ext d T
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext d x
  rfl

/-- The section lands in the tuples of length one. -/
theorem unitSection_toNFin :
    unitSection k ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  ext d T
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  rfl

/-- The simplicial functor on a map of algebras, at one level. -/
theorem underlying_unitFunctor_app {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S)
    (n : SimplexCategoryᵒᵖ) :
    ((CoherentNerve.underlying (unitFunctor k)).map φ).1.app n = unitLevelHom (φ.1.app n) := by
  rw [CoherentNerve.underlying_map]
  rfl

/-- The map of unit tuples of a map of algebras is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_unitFunctor {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) ((CoherentNerve.underlying (unitFunctor k)).map φ) := by
  refine isStrictlyCoCartesianPair_of_genTuple _ (fun n j =>
    { toFun := fun _ _ => PUnit.unit, invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }) fun n j i => ?_
  generalize hg : ((CoherentNerve.underlying (unitFunctor k)).map φ).1.app n = g
  rw [underlying_unitFunctor_app] at hg
  subst hg
  refine DGModule.Homog.ext ?_ ?_
  · show ∑ a ∈ fibre (unitLevelHom (φ.1.app n)).indexHom j, _ = (0 : ℤ)
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold genTuple
    split <;> rfl
  · have hj : j ∈ fibre (unitLevelHom (φ.1.app n)).indexHom j := mem_fibre.2 rfl
    refine (unitLevelHom_toFun (φ.1.app n) j _).trans ?_
    erw [genTuple_of_mem _ hj]
    exact unitMap_gen _ _ _ i

variable {k}

/-- The section sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_unitSection [Algebra ℚ k] (e : (DGAlgebra k) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((unitSection k).app _ e) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e
  have h := CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_unitFunctor k ((CoherentNerve.underlying T).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))
  have hmap : ∀ {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet T (unitFunctor k))).map p =
        (CoherentNerve.underlying (unitFunctor k)).map ((CoherentNerve.underlying T).map p) := by
    intro X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (homEquiv' _ _).symm (((unitFunctor k).map _ _).app _ z))
      (Equiv.apply_symm_apply _ _)).symm
  have key : (unitSection k).app _ e = (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((CoherentNerve.underlying (unitFunctor k)).map
        ((CoherentNerve.underlying T).map
          (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))) := by
    rw [← hmap]
    exact CoherentNerve.eq_ofOrderFunctor_mk₁ (EnrichedFunctor.comp SSet T (unitFunctor k))
  exact key ▸ h

end DerivedGeometry
