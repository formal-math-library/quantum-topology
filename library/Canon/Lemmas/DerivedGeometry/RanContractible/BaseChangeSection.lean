import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientCycles

/-!
# The base changes of a complex over the ground ring, as a section of the module family

A semifree complex `V` over the ground ring has a base change to every semifree algebra, and every
simplex of maps of algebras gives one of maps of the base changes, applying the map to the
coefficients of the generators.  This is a simplicial functor, so it gives a section of the family
of modules over the semifree algebras, and the section sends every edge to a coCartesian edge.

## Main definitions and results

* `DerivedGeometry.RanContractible.baseChangeFunctor V`: the simplicial functor.
* `DerivedGeometry.RanContractible.baseChangeSection V`: the section.
* `DerivedGeometry.RanContractible.isCoCartesianEdge_baseChangeSection`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory DerivedGeometry.Koszul
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k] (V : SemifreeModule (groundAlgebra k).obj)
  {R S : {A : CommDGAlgCat.{u} k // IsSemifree A}}

/-- The base change of `V` to a semifree algebra, as a tuple with one module. -/
abbrev coefficientTuple (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) : SemifreeTuple k :=
  ⟨R, InfinityCat.FinPtd.of 1, fun _ => coefficients V R.1⟩

/-- The combinations at one level, pushed along a map of the algebras of the levels. -/
def levelPush {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    ((coefficients V R.1).baseChange ((constIncl R.1).app n).hom).toDGModule.carrier →+
      ((coefficients V S.1).baseChange ((constIncl S.1).app n').hom).toDGModule.carrier :=
  ((coefficients V R.1).baseChange ((constIncl R.1).app n).hom).toBaseChange σ.hom

/-- The pushing commutes with the differentials. -/
theorem levelPush_d {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
    (v : ((coefficients V R.1).baseChange ((constIncl R.1).app n).hom).toDGModule.carrier) :
    levelPush V σ (((coefficients V R.1).baseChange ((constIncl R.1).app n).hom).toDGModule.d v) =
      ((coefficients V S.1).baseChange ((constIncl S.1).app n').hom).toDGModule.d
        (levelPush V σ v) := by
  refine (SemifreeModule.toBaseChange_d _ σ.hom v).trans ?_
  refine congrArg (fun δ => SemifreeModule.extendD _ δ _) (funext fun i => Finsupp.ext fun j => ?_)
  exact congrArg (fun f : groundAlgebra k ⟶ (tensorForms S.1).obj n' =>
      f.hom.toAlgHom (V.differential i j))
    (groundAlgebra_hom_ext ((fromGround R.1 ≫ (constIncl R.1).app n) ≫ σ)
      (fromGround S.1 ≫ (constIncl S.1).app n'))

/-- The pushing sends generators to generators. -/
theorem levelPush_gen {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') (i : V.basis) :
    levelPush V σ (Finsupp.single i 1) =
      (show ((coefficients V S.1).baseChange ((constIncl S.1).app n').hom).toDGModule.carrier from
        Finsupp.single i 1) := by
  refine Eq.trans (Finsupp.mapRange_single (hf := map_zero σ.hom.toAlgHom)) ?_
  exact congrArg (Finsupp.single i) (map_one σ.hom.toAlgHom)

/-- A map of algebras at one level, as a map of the tuples of base changes. -/
def coefficientLevelHom {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n') :
    (coefficientTuple V R).level n ⟶ (coefficientTuple V S).level n' where
  algHom := σ
  indexHom := 𝟙 _
  maps a := MultilinearMap.ofSemilinear σ.hom ((coefficientTuple V R).level n).obj a
    (ModuleTuple.fibre_id a) (((coefficientTuple V S).level n').obj a) (levelPush V σ)
    (fun h i => σ.hom.map_mem (h i))
    (fun r v => SemifreeModule.toBaseChange_smul _ σ.hom r v)
    (fun v => levelPush_d V σ v)

/-- The value of the map of tuples on a tuple of elements. -/
theorem coefficientLevelHom_toFun {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
    (j : Fin ((coefficientTuple V S).level n').index.card)
    (x : ∀ a, (((coefficientTuple V R).level n).obj a).Homog) :
    ((coefficientLevelHom V σ).maps j).toFun x = levelPush V σ (x j).val :=
  rfl

/-- The simplices of maps of base changes given by those of algebras. -/
def coefficientPart (R S : {A : CommDGAlgCat.{u} k // IsSemifree A}) :
    sHom (tensorForms R.1) (tensorForms S.1) ⟶
      sHom (coefficientTuple V R).forms (coefficientTuple V S).forms where
  app d := ↾fun G =>
    { app := fun n θ => coefficientLevelHom V (G.app n θ)
      naturality := fun {n n'} f θ => by
        refine ModuleTuple.Hom.ext (G.naturality f θ) rfl fun a x => ?_
        show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _ =
          (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • _
        refine congrArg₂ (fun (s : ℤ) w => s • w) rfl (Finsupp.ext fun i => ?_)
        exact congrArg (fun g : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n' =>
          g.hom.toAlgHom ((show V.basis →₀ _ from (x a).val) i)) (G.naturality f θ) }
  naturality _ _ _ := rfl

/-- The simplicial functor sending an algebra to the base change of `V`. -/
def baseChangeFunctor :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (moduleTuples k).Obj where
  obj R := coefficientTuple V R
  map R S := SSet.Subcomplex.lift ((mapsUnderForms _ _).ι ≫ coefficientPart V R S) (by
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

/-- The section of the family of modules that sends an algebra to the base change of `V`. -/
def baseChangeSection : DGAlgebra k ⟶ moduleFamily k where
  app _ := ↾fun T => EnrichedFunctor.comp SSet T (baseChangeFunctor V)
  naturality _ _ _ := rfl

/-- The section lies over the identity of the semifree algebras. -/
theorem baseChangeSection_algebra : baseChangeSection V ≫ moduleFamilyToAlgebra k = 𝟙 _ := by
  ext d T
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => (Category.comp_id _).trans ?_)
  ext d x
  rfl

/-- The section lands in the tuples of length one. -/
theorem baseChangeSection_toNFin :
    baseChangeSection V ≫ moduleFamilyToNFin k = SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  ext d T
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
  rfl

/-- The simplicial functor on a map of algebras, at one level. -/
theorem underlying_baseChangeFunctor_app {R S : (semifreeAlgebras k).Obj} (φ : R ⟶ S)
    (n : SimplexCategoryᵒᵖ) :
    ((CoherentNerve.underlying (baseChangeFunctor V)).map φ).1.app n =
      coefficientLevelHom V (φ.1.app n) := by
  rw [CoherentNerve.underlying_map]
  rfl

/-- The map of tuples of a map of algebras sends the generators to the generators. -/
theorem exists_gensEquiv {n n' : SimplexCategoryᵒᵖ}
    (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
    {g : (coefficientTuple V R).level n ⟶ (coefficientTuple V S).level n'}
    (hg : g = coefficientLevelHom V σ) (j : Fin 1) :
    ∃ b : V.basis ≃ Gens ((coefficientTuple V R).levelModule n) (fibre g.indexHom j),
      ∀ i, (g.maps j).value (genTuple (b i)) =
        ((coefficientTuple V S).levelModule n' j).gen i := by
  subst hg
  have hj : j ∈ fibre (coefficientLevelHom V σ).indexHom j := mem_fibre.2 rfl
  refine ⟨{ toFun := fun i _ => i
            invFun := fun g => g ⟨j, hj⟩
            left_inv := fun _ => rfl
            right_inv := fun g => funext fun a => congrArg g (Subtype.ext
              ((Fin.fin_one_eq_zero j).trans
                (Fin.fin_one_eq_zero (show Fin 1 from a.1)).symm)) }, fun i => ?_⟩
  refine DGModule.Homog.ext ?_ ?_
  · show ∑ a ∈ fibre (coefficientLevelHom V σ).indexHom j, _ = V.degree i
    refine (Finset.sum_congr (ModuleTuple.fibre_id (n := InfinityCat.FinPtd.of.{u} 1) j)
      fun _ _ => rfl).trans ((Finset.sum_singleton _ j).trans ?_)
    erw [genTuple_of_mem _ hj]
    rfl
  · refine (coefficientLevelHom_toFun V σ j _).trans ?_
    erw [genTuple_of_mem _ hj]
    exact levelPush_gen V _ i

/-- The map of base changes of a map of algebras is strictly coCartesian. -/
theorem isStrictlyCoCartesianPair_baseChangeFunctor {R S : (semifreeAlgebras k).Obj}
    (φ : R ⟶ S) :
    CoherentNerve.IsStrictlyCoCartesianPair.{u, u + 1} (moduleTuplesToAlgebras k)
      (moduleTuplesToFinPtd k) ((CoherentNerve.underlying (baseChangeFunctor V)).map φ) := by
  choose b hb using fun n j => exists_gensEquiv V (φ.1.app n)
    (underlying_baseChangeFunctor_app V φ n) j
  exact isStrictlyCoCartesianPair_of_genTuple _ b hb

/-- The section sends every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_baseChangeSection [Algebra ℚ k] (e : (DGAlgebra k) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) ((baseChangeSection V).app _ e) := by
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := e
  let p := CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
  have h := CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
    (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
    (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map _
    (isStrictlyCoCartesianPair_baseChangeFunctor V ((CoherentNerve.underlying T).map p))
  have hmap : (CoherentNerve.underlying (EnrichedFunctor.comp SSet T (baseChangeFunctor V))).map p =
      (CoherentNerve.underlying (baseChangeFunctor V)).map ((CoherentNerve.underlying T).map p) := by
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (homEquiv' _ _).symm (((baseChangeFunctor V).map _ _).app _ z))
      (Equiv.apply_symm_apply _ _)).symm
  have key : (baseChangeSection V).app _ e =
      (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((CoherentNerve.underlying (baseChangeFunctor V)).map
          ((CoherentNerve.underlying T).map p))) := by
    rw [← hmap]
    exact CoherentNerve.eq_ofOrderFunctor_mk₁ (EnrichedFunctor.comp SSet T (baseChangeFunctor V))
  exact key ▸ h

end DerivedGeometry.RanContractible
