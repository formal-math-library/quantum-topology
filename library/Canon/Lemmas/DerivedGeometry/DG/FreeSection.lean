import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange

/-!
# Free modules as a section of the family of modules

For a set of generators of given degrees the free modules on them form a section of the family of
modules over semifree algebras, which sends every map of algebras to a coCartesian edge: the base
change of a free module is free on the same generators. Composed with the algebra of dg points
this gives the free quasi-coherent sheaves, the zero sheaf, the structure sheaf and its shifts
among them.

## Main results

* `DerivedGeometry.freeSection deg`: the section, with `DerivedGeometry.freeSection_toAlgebra`,
  `DerivedGeometry.freeSection_toNFin` and `DerivedGeometry.isCoCartesianEdge_freeSection`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {ι : Type u} (deg : ι → ℤ)

/-- The tuple of one free module on the generators. -/
noncomputable def freeSectionTuple (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreeTuple k :=
  ⟨R, FinPtd.of 1, fun _ => SemifreeModule.free R.1.obj deg⟩

/-- A base change of a free module has zero differential. -/
lemma baseChange_free_differential {A B : DGAlgCat.{u} k} (φ : A ⟶ B) :
    ((SemifreeModule.free A deg).baseChange φ).differential = fun _ => 0 :=
  funext fun _ => Finsupp.mapRange_zero (hf := map_zero φ.toAlgHom)

variable {deg} in
/-- A map of algebras on one level of forms, applied to the coefficients. -/
noncomputable def freeLevel {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {n : SimplexCategoryᵒᵖ} (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n) :
    (freeSectionTuple deg R).level n ⟶ (freeSectionTuple deg S).level n where
  algHom := χ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear χ.hom _ a (ModuleTuple.fibre_id a) _
    (show (ι →₀ ((tensorForms R.1).obj n).obj.carrier) →+
        (ι →₀ ((tensorForms S.1).obj n).obj.carrier) from
      Finsupp.mapRange.addMonoidHom χ.hom.toAlgHom.toRingHom.toAddMonoidHom)
    (fun hx i => χ.hom.map_mem (hx i))
    (fun r (x : ι →₀ ((tensorForms R.1).obj n).obj.carrier) =>
      Finsupp.ext fun i => map_mul χ.hom.toAlgHom r (x i))
    (fun (x : ι →₀ ((tensorForms R.1).obj n).obj.carrier) => by
      have h := SemifreeModule.extendD_mapRange χ.hom
        ((SemifreeModule.free R.1.obj deg).baseChange
          ((constIncl R.1).app n).hom).differential x
      refine h.symm.trans (congrArg (fun δ => SemifreeModule.extendD _ δ _) ?_)
      refine (funext fun i => ?_).trans
        (baseChange_free_differential deg ((constIncl S.1).app n).hom).symm
      exact (congrArg (Finsupp.mapRange χ.hom.toAlgHom (map_zero _))
        (congrFun (baseChange_free_differential deg _) i)).trans
          (Finsupp.mapRange_zero (hf := map_zero χ.hom.toAlgHom)))

lemma freeLevel_id {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (n : SimplexCategoryᵒᵖ) :
    freeLevel (deg := deg) (𝟙 ((tensorForms R.1).obj n)) = 𝟙 _ :=
  ModuleTuple.Hom.ext rfl rfl fun _ _ => Finsupp.ext fun _ => rfl

lemma freeLevel_comp {R S T : {R : CommDGAlgCat.{u} k // IsSemifree R}} {n : SimplexCategoryᵒᵖ}
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms S.1).obj n ⟶ (tensorForms T.1).obj n) :
    freeLevel (deg := deg) (χ ≫ χ') = freeLevel χ ≫ freeLevel χ' := by
  refine ModuleTuple.Hom.ext rfl (Category.comp_id _).symm fun a x => ?_
  change _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  · exact Finsupp.ext fun _ => rfl
  · rintro b - c - ⟨hbc, i, i', hi, hi', h⟩
    obtain rfl : b = i := Option.some_injective _ hi
    obtain rfl : c = i' := Option.some_injective _ hi'
    exact lt_asymm hbc h

lemma levelMap_freeLevel {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {n n' : SimplexCategoryᵒᵖ} (f : n ⟶ n')
    (χ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n)
    (χ' : (tensorForms R.1).obj n' ⟶ (tensorForms S.1).obj n')
    (h : (tensorForms R.1).map f ≫ χ' = χ ≫ (tensorForms S.1).map f) :
    (freeSectionTuple deg R).levelMap f ≫ freeLevel χ' = freeLevel χ ≫ (freeSectionTuple deg S).levelMap f := by
  refine ModuleTuple.Hom.ext h rfl fun a x => ?_
  show (Int.negOnePow (crossing _ _ _) : ℤ) • _ = (Int.negOnePow (crossing _ _ _) : ℤ) • _
  refine congrArg₂ (fun (s : ℤ) w => s • w) rfl ?_
  exact Finsupp.ext fun i => congrArg
    (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' =>
      g.hom.toAlgHom ((show ι →₀ _ from (x a).val) i)) h

/-- The simplicial functor that sends an algebra to its free module. -/
noncomputable def freeFunctor :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (moduleTuples k).Obj where
  obj R := freeSectionTuple deg R
  map R S :=
    { app := fun d => ↾fun F =>
        ⟨{ app := fun n θ => freeLevel (deg := deg) (F.1.app n θ)
           naturality := fun f θ => levelMap_freeLevel deg f _ _ (F.1.naturality f θ) }, F.2⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine tupleSimplex_ext rfl ?_
    exact freeLevel_id deg _
  map_comp R S T := by
    refine NatTrans.ext (funext fun d => ?_)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine tupleSimplex_ext rfl ?_
    exact freeLevel_comp deg _ _

/-- The free modules, as a map from semifree algebras to the family of modules. -/
noncomputable def freeSection : DGAlgebra k ⟶ moduleFamily k where
  app _ := ↾fun S => EnrichedFunctor.comp SSet S (freeFunctor deg)
  naturality _ _ _ := rfl

/-- The free module lies over its algebra. -/
theorem freeSection_toAlgebra :
    freeSection deg ≫ moduleFamilyToAlgebra k = 𝟙 (DGAlgebra k) :=
  rfl

/-- The free module is a single module. -/
theorem freeSection_toNFin :
    freeSection (k := k) deg ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  ext d S
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

variable [Algebra ℚ k]

/-- The free modules send every map of algebras to a coCartesian edge. -/
theorem isCoCartesianEdge_freeSection (e : (DGAlgebra k) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((freeSection deg).app _ e) := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := (freeSection deg).app _ e
  let X : {R : CommDGAlgCat.{u} k // IsSemifree R} := (show EnrichedFunctor SSet.{u}
    (SimplicialThickening (ULift.{u} (Fin 2))) (semifreeAlgebras k).Obj from e).obj ⟨⟨0⟩⟩
  let f := (CoherentNerve.underlying S).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  refine Eq.mpr (congrArg (InfinityCat.IsCoCartesianEdge (moduleFamilyProj k))
    (CoherentNerve.eq_ofOrderFunctor_mk₁ S)) ?_
  refine CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map f
    (isStrictlyCoCartesianPair_of_genTuple f
      (fun d j => gensSingleEquiv ((freeSectionTuple deg X).levelModule d) j (ModuleTuple.fibre_id j))
      fun d j i => DGModule.Homog.ext ?_ ?_)
  · refine (Finset.sum_congr (ModuleTuple.fibre_id j) fun _ _ => rfl).trans
      ((Finset.sum_singleton _ j).trans ?_)
    exact congrArg DGModule.Homog.degree
      (genTuple_gensSingleEquiv ((freeSectionTuple deg X).levelModule d) j (ModuleTuple.fibre_id j) i)
  · have hg := genTuple_gensSingleEquiv ((freeSectionTuple deg X).levelModule d) j (ModuleTuple.fibre_id j) i
    refine (congrArg (fun z => Finsupp.mapRange.addMonoidHom
      ((f.1.app d).algHom).hom.toAlgHom.toRingHom.toAddMonoidHom (DGModule.Homog.val z)) hg).trans ?_
    change Finsupp.mapRange.addMonoidHom _ (Finsupp.single i 1) = Finsupp.single i 1
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    exact congrArg _ (map_one (f.1.app d).algHom.hom.toAlgHom)

end DerivedGeometry
