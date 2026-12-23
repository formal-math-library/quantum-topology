import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellAcyclic
import Canon.Lemmas.DerivedGeometry.ClosedSupport.DualLevels
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulDuality
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeTransport
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModules
import Canon.Lemmas.InfinityCat.CoherentUniversalMorphisms
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows to base change along Koszul algebras

For a Koszul algebra `R → R[e]` the self-duality of the cells gives every module over `R[e]` a
universal arrow to base change.  Its base change along `R → R'` is again a universal arrow, to
base change along `R' → R'[e]`.

## Main results

* `DerivedGeometry.SemifreeModule.dualLevel_comp`: duality commutes with composition.
* `DerivedGeometry.exists_isUniversalHom_of_isDualOver`: the universal morphism of a dual pair.
* `DerivedGeometry.exists_isUniversalArrow_koszul`: the universal arrows, stable under base change,
  from a module torsion at the functions.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat CommDGAlgCat

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelAlg levelAlgMap pullbackMap)
open SemifreeModule (toLevel dualLevel dualValues IsDualOver levelValues)
open IsOddCell (levelCellMap)

variable {k : Type u} [CommRing k]

section Levels

variable {R A R' A' : CommDGAlgCat.{u} k} {x : SemifreeModule A.obj} {D : SemifreeModule R.obj}
  {a : x.basis → D.basis →₀ A.obj.carrier} {ψ : R ⟶ R'} {χ : A ⟶ A'} {i : R' ⟶ A'}
  (hd : ∀ T : CommDGAlgCat.{u} k, IsDualOver x D a (ψ ≫ tensorLeft R' T).hom
    (tensorMap i (𝟙 T)).hom (χ ≫ tensorLeft A' T).hom)
  {N P : SemifreeModule R'.obj} {d : SimplexCategoryᵒᵖ}

/-- Duality commutes with composition after the argument. -/
theorem SemifreeModule.dualLevel_comp (g : LevelHom (D.baseChange ψ.hom) N d)
    (h : LevelHom N P d) :
    dualLevel a hd (g ≫ h : LevelHom (D.baseChange ψ.hom) P d) =
      (dualLevel a hd g ≫ baseChangeLevelHom i h :
        LevelHom (x.baseChange χ.hom) (P.baseChange i.hom) d) := by
  refine (levelMod (x.baseChange χ.hom) d).hom_ext fun j => ?_
  refine (SemifreeModule.dualLevel_gen a hd _ j).trans ?_
  refine Eq.trans ?_ (congrArg (baseChangeLevelHom i h).toLinearMap
    (SemifreeModule.dualLevel_gen a hd g j)).symm
  refine Eq.trans ?_
    ((levelMod (N.baseChange i.hom) d).apply_eq_extend (baseChangeLevelHom i h) _).symm
  refine Eq.trans ?_ (Finsupp.apply_linearCombination _ (Finsupp.linearCombination _ _) _ _).symm
  refine congrArg (fun w => Finsupp.linearCombination _ w _) (funext fun s => ?_)
  exact ((baseChangeLevelHom_mapRange i h (levelValues g s)).symm.trans
    ((levelMod (N.baseChange i.hom) d).apply_eq_extend (baseChangeLevelHom i h) _))

include hd in
/-- The values of duality at the identity are those of the matrix. -/
theorem SemifreeModule.dualLevel_id_gen (j : x.basis) :
    (dualLevel a hd (N := D.baseChange ψ.hom)
        (𝟙 _ : LevelHom (D.baseChange ψ.hom) (D.baseChange ψ.hom) d)).toLinearMap
        ((levelMod (x.baseChange χ.hom) d).gen j).val =
      (a j).mapRange (toLevel χ d).toAlgHom (map_zero _) := by
  refine (SemifreeModule.dualLevel_gen a hd _ j).trans ?_
  have h : (fun s : D.basis => (Finsupp.single s (1 : (levelAlg R' d).carrier)).mapRange
      (levelCellMap i d).toAlgHom (map_zero _)) =
      fun s => Finsupp.single s (1 : (levelAlg A' d).carrier) := funext fun s => by
    rw [Finsupp.mapRange_single, map_one]
  refine (congrArg (fun w => Finsupp.linearCombination (levelAlg A' d).carrier w
    ((a j).mapRange (toLevel χ d).toAlgHom (map_zero _))) h).trans ?_
  refine (Finsupp.linearCombination_apply _ _).trans ?_
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single _

end Levels

variable {R R' A A' : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A semifree module, as an object of the simplicial category of modules. -/
abbrev moduleObj (M : SemifreeModule R.1.obj) : (semifreeModules R).Obj := M

/-- **A dual pair over a square gives a universal morphism to base change**, with the values of
the matrix. -/
theorem exists_isUniversalHom_of_isDualOver {x : SemifreeModule A.1.obj}
    {D : SemifreeModule R.1.obj} (a : x.basis → D.basis →₀ A.1.obj.carrier) (ψ : R.1 ⟶ R'.1)
    (χ : A.1 ⟶ A'.1) (i : R'.1 ⟶ A'.1)
    (hd : ∀ T : CommDGAlgCat.{u} k, IsDualOver x D a (ψ ≫ tensorLeft R'.1 T).hom
      (tensorMap i (𝟙 T)).hom (χ ≫ tensorLeft A'.1 T).hom) :
    ∃ η : moduleObj (R := A') (x.baseChange χ.hom) ⟶
        (moduleBaseChange i).obj (moduleObj (R := R') (D.baseChange ψ.hom)),
      (∀ (d : SimplexCategoryᵒᵖ) (j : x.basis),
        (toMapSimplex (CoherentNerve.constSimplex η d)).toLinearMap
            ((levelMod (x.baseChange χ.hom) d).gen j).val =
          (a j).mapRange (toLevel χ d).toAlgHom (map_zero _)) ∧
      CoherentNerve.IsUniversalHom (moduleBaseChange i) η := by
  let M : (semifreeModules R').Obj := D.baseChange ψ.hom
  obtain ⟨F, hF⟩ := toMapSimplex_surjective
    (M := moduleObj (R := A') (x.baseChange χ.hom))
    (N := (moduleBaseChange i).obj M) (d := op ⦋0⦌)
    (dualLevel a hd (N := D.baseChange ψ.hom)
      (𝟙 _ : LevelHom (D.baseChange ψ.hom) (D.baseChange ψ.hom) (op ⦋0⦌)))
  have hid : ∀ {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e),
      pullbackMap θ (𝟙 _ : LevelHom (D.baseChange ψ.hom) (D.baseChange ψ.hom) d) = 𝟙 _ := by
    intro d e θ
    refine ((congrArg (pullbackMap θ) (toMapSimplex_sId (M := M) (d := d))).symm.trans
      ((toMapSimplex_map θ _).symm.trans (congrArg toMapSimplex ?_))).trans
        (toMapSimplex_sId (M := M) (d := e))
    rw [← CoherentNerve.constSimplex_id, CoherentNerve.map_constSimplex,
      CoherentNerve.constSimplex_id]
  have hη : ∀ d : SimplexCategoryᵒᵖ,
      toMapSimplex (CoherentNerve.constSimplex ((homEquiv' _ _).symm F) d) =
        dualLevel a hd (N := D.baseChange ψ.hom)
          (𝟙 _ : LevelHom (D.baseChange ψ.hom) (D.baseChange ψ.hom) d) := fun d => by
    refine (toMapSimplex_map _ _).trans ?_
    rw [Equiv.apply_symm_apply, hF]
    exact (SemifreeModule.dualLevel_pullbackMap a hd _ _).symm.trans
      (congrArg (dualLevel a hd) (hid _))
  refine ⟨(homEquiv' _ _).symm F, fun d j => ?_, fun Z d => ?_⟩
  · rw [hη]
    exact SemifreeModule.dualLevel_id_gen hd j
  · have key : ∀ g : (sHom M Z).obj d,
        toMapSimplex (CoherentNerve.sComp (CoherentNerve.constSimplex ((homEquiv' _ _).symm F) d)
          (((moduleBaseChange i).map M Z).app d g)) = dualLevel a hd (toMapSimplex g) := fun g => by
      refine (toMapSimplex_sComp _ _).trans ?_
      rw [hη, toMapSimplex_moduleBaseChange]
      refine (SemifreeModule.dualLevel_comp hd _ _).symm.trans ?_
      exact congrArg (dualLevel a hd) (Category.id_comp _)
    refine ⟨fun g g' hg => toMapSimplex_injective ((SemifreeModule.dualLevel_bijective a hd).1
      ((key g).symm.trans ((congrArg toMapSimplex hg).trans (key g')))), fun z => ?_⟩
    obtain ⟨l, hl⟩ := (SemifreeModule.dualLevel_bijective a hd).2 (toMapSimplex z)
    obtain ⟨g, rfl⟩ := toMapSimplex_surjective l
    exact ⟨g, toMapSimplex_injective ((key g).trans hl)⟩

/-- Morphisms of modules with equal ends and the same values on generators give one edge. -/
theorem ofNerve_mk₁_eq_of_gen {M M' N N' : SemifreeModule A.1.obj} (hM : M = M') (hN : N = N')
    (η : moduleObj M ⟶ moduleObj N)
    (η' : moduleObj M' ⟶ moduleObj N')
    (h : HEq
      (fun j => (toMapSimplex (homEquiv' _ _ η)).toLinearMap ((levelMod M (op ⦋0⦌)).gen j).val)
      (fun j => (toMapSimplex (homEquiv' _ _ η')).toLinearMap ((levelMod M' (op ⦋0⦌)).gen j).val)) :
    (CoherentNerve.ofNerve (semifreeModules A).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ η) =
      (CoherentNerve.ofNerve (semifreeModules A).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ η') := by
  subst hM hN
  have e : η = η' := (homEquiv' _ _).injective (toMapSimplex_injective
    ((levelMod M _).hom_ext fun j => congrFun (eq_of_heq h) j))
  rw [e]

/-- The values of the base change of a morphism. -/
theorem toLinearMap_underlying_map (φ : R.1 ⟶ A.1) {M N : SemifreeModule R.1.obj}
    (η : moduleObj M ⟶ moduleObj N) (v : M.basis → N.basis →₀ (levelAlg R.1 (op ⦋0⦌)).carrier)
    (hv : ∀ j, (toMapSimplex (homEquiv' _ _ η)).toLinearMap ((levelMod M (op ⦋0⦌)).gen j).val = v j)
    (j : M.basis) :
    (toMapSimplex (homEquiv' _ _ ((CoherentNerve.underlying (moduleBaseChange φ)).map η))
      ).toLinearMap ((levelMod (M.baseChange φ.hom) (op ⦋0⦌)).gen j).val =
      (v j).mapRange (levelCellMap φ (op ⦋0⦌)).toAlgHom (map_zero _) := by
  have h : toMapSimplex (homEquiv' _ _ ((CoherentNerve.underlying (moduleBaseChange φ)).map η)) =
      baseChangeLevelHom φ (toMapSimplex (homEquiv' _ _ η)) :=
    (congrArg toMapSimplex ((congrArg (homEquiv' _ _) (CoherentNerve.underlying_map _ _)).trans
      (Equiv.apply_symm_apply _ _))).trans (toMapSimplex_moduleBaseChange φ _)
  refine (congrArg (fun z : LevelHom (M.baseChange φ.hom) (N.baseChange φ.hom) (op ⦋0⦌) =>
    z.toLinearMap ((levelMod (M.baseChange φ.hom) (op ⦋0⦌)).gen j).val) h).trans ?_
  exact (baseChangeLevelHom_gen φ _ j).trans (congrArg (Finsupp.mapRange _ (map_zero _)) (hv j))

variable (R) in
/-- A module, as a vertex of the fibre of the family. -/
def moduleFibreVertex (M : SemifreeModule R.1.obj) :
    (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) _⦋0⦌ :=
  (semifreeFibreIso R).hom.app _
    (CoherentNerve.vertexOf (moduleObj M))

/-- Every vertex of the fibre is that of a module. -/
theorem exists_eq_moduleFibreVertex
    (v : (fibre (moduleFamilyProj k) (modulePoint R) : SSet.{u + 1}) _⦋0⦌) :
    ∃ M, v = moduleFibreVertex R M := by
  obtain ⟨M, hM⟩ := CoherentNerve.exists_eq_vertexOf ((semifreeFibreIso R).inv.app _ v)
  have h := ConcreteCategory.congr_hom ((semifreeFibreIso R).inv_hom_id_app (op ⦋0⦌)) v
  exact ⟨M, h.symm.trans (congrArg ((semifreeFibreIso R).hom.app (op ⦋0⦌)) hM)⟩

/-- Base change of fibres is base change of modules. -/
theorem fibreBaseChange_moduleFibreVertex (φ : R.1 ⟶ A.1) (M : SemifreeModule R.1.obj) :
    (fibreBaseChange φ).app _ (moduleFibreVertex R M) = moduleFibreVertex A (M.baseChange φ.hom) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (semifreeFibreIso_hom_comp_fibreBaseChange φ) (op ⦋0⦌)) _).trans ?_
  exact congrArg ((semifreeFibreIso A).hom.app _) (CoherentNerve.eq_vertexOf_obj _)

/-- A morphism of modules, as an edge of the fibre of the family. -/
def moduleFibreEdge {M N : (semifreeModules A).Obj} (η : M ⟶ N) :
    (fibre (moduleFamilyProj k) (modulePoint A) : SSet.{u + 1}) _⦋1⦌ :=
  (semifreeFibreIso A).hom.app _
    ((CoherentNerve.ofNerve (semifreeModules A).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ η))

/-- Base change of the edge of a morphism. -/
theorem fibreBaseChange_moduleFibreEdge (φ : R.1 ⟶ A.1) {M N : (semifreeModules R).Obj} (η : M ⟶ N) :
    (fibreBaseChange φ).app _ (moduleFibreEdge η) =
      moduleFibreEdge ((CoherentNerve.underlying (moduleBaseChange φ)).map η) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (semifreeFibreIso_hom_comp_fibreBaseChange φ) (op ⦋1⦌)) _).trans ?_
  refine congrArg ((semifreeFibreIso A).hom.app _) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CoherentNerve.ofNerve_comp_mapOfEnriched (G := moduleBaseChange φ)) (op ⦋1⦌)) _).trans ?_
  exact congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A universal morphism gives a universal arrow between fibres of the family, when every module
has one. -/
theorem exists_isUniversalArrow_fibre [Algebra ℚ k] (i : R.1 ⟶ A.1)
    (hall : ∀ Y : (semifreeModules A).Obj, ∃ (X : (semifreeModules R).Obj)
      (η : Y ⟶ (moduleBaseChange i).obj X), CoherentNerve.IsUniversalHom (moduleBaseChange i) η)
    {Y : SemifreeModule A.1.obj} {X : SemifreeModule R.1.obj}
    (η : moduleObj Y ⟶ (moduleBaseChange i).obj (moduleObj X))
    (hη : CoherentNerve.IsUniversalHom (moduleBaseChange i) η) :
    ∃ e : Edge (moduleFibreVertex A Y) ((fibreBaseChange i).app _ (moduleFibreVertex R X)),
      e.edge = moduleFibreEdge η ∧ IsUniversalArrow (fibreBaseChange i) e := by
  obtain ⟨e, he, hu⟩ := CoherentNerve.exists_isUniversalArrow_of_isUniversalHom
    (moduleBaseChange i) hall η hη
  have hF := semifreeFibreIso_hom_comp_fibreBaseChange i
  have hq : ∀ B : {R : CommDGAlgCat.{u} k // IsSemifree R},
      Quasicategory (fibre (moduleFamilyProj k) (modulePoint B) : SSet.{u + 1}) := fun B => by
    have := (isCoCartesianFibration_moduleFamilyProj k).1
    exact quasicategory_fibre _ _
  have := hq R
  have := hq A
  have hn : ∀ B : {R : CommDGAlgCat.{u} k // IsSemifree R},
      Quasicategory (SimplicialNerve (semifreeModules B).Obj) := fun B =>
    CoherentNerve.quasicategory_simplicialNerve
  have := hn R
  have := hn A
  let e' : Edge ((semifreeFibreIso A).hom.app _ (CoherentNerve.vertexOf
      (moduleObj Y))) ((fibreBaseChange i).app _ (moduleFibreVertex R X)) :=
    Edge.mk ((semifreeFibreIso A).hom.app _ e.edge) (e.map (semifreeFibreIso A).hom).src_eq
      ((e.map (semifreeFibreIso A).hom).tgt_eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) _).symm)
  exact ⟨e', congrArg ((semifreeFibreIso A).hom.app _) he,
    IsUniversalArrow.of_isos (semifreeFibreIso R) (semifreeFibreIso A) hF hu e' rfl⟩

section Koszul

variable [Algebra ℚ k] {r : ℕ}

/-- The extension of an identity to Koszul algebras is an identity. -/
theorem koszulMap_id {B : CommDGAlgCat.{u} k} :
    ∀ {r : ℕ} (f : Fin r → zeroCycles B) (h : ∀ a, zeroCyclesMap (𝟙 B) (f a) = f a),
      koszulMap (𝟙 B) h = 𝟙 (koszulAlgebra f) := by
  intro r
  induction r with
  | zero => exact fun _ _ => rfl
  | succ r ih =>
    intro f h
    refine CellExtension.hom_ext ?_ fun _ => ?_
    · refine (incl_oneCellMap _ _ _ _ _
        (map_last_cycle (𝟙 B) (koszulIncl_koszulMap (𝟙 B) fun a => h a.castSucc)
          (h (Fin.last r)))).trans (Eq.trans ?_ (Category.comp_id _).symm)
      exact (congrArg (· ≫ (koszulLastCell f).incl) (ih (Fin.init f) fun a => h a.castSucc)).trans
        (Category.id_comp _)
    · exact oneCellMap_gen _ _ _ _ _
        (map_last_cycle (𝟙 B) (koszulIncl_koszulMap (𝟙 B) fun a => h a.castSucc) (h (Fin.last r)))

/-- The Koszul algebra, as a semifree algebra. -/
abbrev koszulSemifree (f : Fin r → zeroCycles R.1) : {R : CommDGAlgCat.{u} k // IsSemifree R} :=
  ⟨koszulAlgebra f, isSemifree_koszulAlgebra R.2 f⟩

/-- Every module over a Koszul algebra has a universal morphism to base change. -/
theorem exists_isUniversalHom_koszul (f : Fin r → zeroCycles R.1)
    (Y : (semifreeModules (koszulSemifree f)).Obj) :
    ∃ (X : (semifreeModules R).Obj) (η : Y ⟶ (moduleBaseChange (R := R) (S := koszulSemifree f)
      (koszulIncl f)).obj X), CoherentNerve.IsUniversalHom _ η := by
  have key : ∀ {Y' : (semifreeModules (koszulSemifree f)).Obj}, Y' = Y →
      ∀ {X} (η : Y' ⟶ (moduleBaseChange (R := R) (S := koszulSemifree f) (koszulIncl f)).obj X),
        CoherentNerve.IsUniversalHom _ η → ∃ (X : (semifreeModules R).Obj)
          (η : Y ⟶ (moduleBaseChange (R := R) (S := koszulSemifree f) (koszulIncl f)).obj X),
          CoherentNerve.IsUniversalHom _ η := by
    rintro _ rfl _ η hη
    exact ⟨_, η, hη⟩
  obtain ⟨D, a, -, hd⟩ := exists_koszulDual f Y
  have hid : ∀ a, zeroCyclesMap (𝟙 R.1) (f a) = f a := fun a => Subtype.ext rfl
  have hd' := hd R.1 (𝟙 R.1) f hid
  rw [koszulMap_id] at hd'
  obtain ⟨η, -, hη⟩ := exists_isUniversalHom_of_isDualOver (R := R) (R' := R)
    (A := koszulSemifree f) (A' := koszulSemifree f) a (𝟙 R.1) (𝟙 _) (koszulIncl f) hd'
  exact key (SemifreeModule.baseChange_id _) η hη

/-- **Universal arrows to base change along Koszul algebras, stable under base change**: every
module `x` over `R[e]` has a universal arrow, given by a chain map, to the base change of a module
that is torsion at the cycles, and its base change along every `R → R'` is a universal arrow to
base change along `R' → R'[e]`. -/
theorem exists_isUniversalArrow_koszul (f : Fin r → zeroCycles R.1)
    (x : SemifreeModule (koszulAlgebra f).obj) :
    ∃ (D : SemifreeModule R.1.obj) (g : x.toDGModule ⟶ (D.baseChange (koszulIncl f).hom).toDGModule)
      (e : Edge (moduleFibreVertex (koszulSemifree f) x)
        ((fibreBaseChange (S := koszulSemifree f) (koszulIncl f)).app _ (moduleFibreVertex R D))),
      (∀ b, D.toDGModule.IsTorsionAt (f b).1) ∧
      e.edge = moduleFibreEdge (moduleHom (R := koszulSemifree f) (M := moduleObj x)
        (N := moduleObj (D.baseChange (koszulIncl f).hom)) g) ∧
      IsUniversalArrow _ e ∧
      ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R}) (ψ : R.1 ⟶ R'.1)
        (f' : Fin r → zeroCycles R'.1) (h : ∀ a, zeroCyclesMap ψ (f a) = f' a),
        ∃ e' : Edge ((fibreBaseChange (R := koszulSemifree f) (S := koszulSemifree f')
              (koszulMap ψ h)).app _ (moduleFibreVertex (koszulSemifree f) x))
            ((fibreBaseChange (S := koszulSemifree f') (koszulIncl f')).app _
              ((fibreBaseChange ψ).app _ (moduleFibreVertex R D))),
          e'.edge = (fibreBaseChange (R := koszulSemifree f) (S := koszulSemifree f')
              (koszulMap ψ h)).app _ e.edge ∧
            IsUniversalArrow _ e' := by
  obtain ⟨D, a, htor, -, hd⟩ := exists_koszulDual_isTorsionAt f x
  have hid : ∀ a, zeroCyclesMap (𝟙 R.1) (f a) = f a := fun a => Subtype.ext rfl
  have hd₁ := hd R.1 (𝟙 R.1) f hid
  rw [koszulMap_id] at hd₁
  obtain ⟨η, hηv, hη⟩ := exists_isUniversalHom_of_isDualOver (R := R) (R' := R)
    (A := koszulSemifree f) (A' := koszulSemifree f) a (𝟙 R.1) (𝟙 _) (koszulIncl f) hd₁
  obtain ⟨e₁, he₁, hu₁⟩ := exists_isUniversalArrow_fibre (R := R) (A := koszulSemifree f)
    (koszulIncl f) (exists_isUniversalHom_koszul f) η hη
  have hx : x.baseChange (𝟙 (koszulAlgebra f) : _ ⟶ _).hom = x := SemifreeModule.baseChange_id x
  obtain ⟨g, hg⟩ : ∃ g, e₁.edge = moduleFibreEdge (moduleHom (R := koszulSemifree f)
      (M := moduleObj x)
      (N := moduleObj ((D.baseChange (𝟙 R.1 : R.1 ⟶ R.1).hom).baseChange (koszulIncl f).hom))
      g) := by
    have key : ∀ {Y : SemifreeModule (koszulAlgebra f).obj}, Y = x → ∀ {Z}
        (θ : moduleObj (R := koszulSemifree f) Y ⟶ moduleObj Z),
        ∃ g, moduleFibreEdge θ = moduleFibreEdge (moduleHom (R := koszulSemifree f)
          (M := moduleObj x) (N := moduleObj Z) g) := by
      rintro _ rfl Z θ
      obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 θ
      exact ⟨g, rfl⟩
    obtain ⟨g, hg⟩ := key hx η
    exact ⟨g, he₁.trans hg⟩
  refine ⟨D.baseChange (𝟙 R.1 : R.1 ⟶ R.1).hom, g,
    Edge.mk e₁.edge (e₁.src_eq.trans (congrArg (moduleFibreVertex (koszulSemifree f)) hx))
      e₁.tgt_eq,
    fun b => ?_, hg, ?_, fun R' ψ f' h => ?_⟩
  · rw [show D.baseChange (𝟙 R.1 : R.1 ⟶ R.1).hom = D from SemifreeModule.baseChange_id D]
    exact htor b
  · exact hu₁.of_endpoints_eq (congrArg (moduleFibreVertex (koszulSemifree f)) hx) rfl _ rfl
  · obtain ⟨η', hηv', hη'⟩ := exists_isUniversalHom_of_isDualOver (R := R) (R' := R')
      (A := koszulSemifree f) (A' := koszulSemifree f') a ψ (koszulMap ψ h) (koszulIncl f')
      (hd R'.1 ψ f' h)
    obtain ⟨e₂, he₂, hu₂⟩ := exists_isUniversalArrow_fibre (R := R') (A := koszulSemifree f')
      (koszulIncl f') (exists_isUniversalHom_koszul f') η' hη'
    have hsrc : moduleFibreVertex (koszulSemifree f') (x.baseChange (koszulMap ψ h).hom) =
        (fibreBaseChange (R := koszulSemifree f) (S := koszulSemifree f') (koszulMap ψ h)).app _
          (moduleFibreVertex (koszulSemifree f) x) :=
      (fibreBaseChange_moduleFibreVertex (R := koszulSemifree f) (A := koszulSemifree f') _ x).symm
    have hD : moduleFibreVertex R' (D.baseChange ψ.hom) =
        (fibreBaseChange ψ).app _ (moduleFibreVertex R (D.baseChange (𝟙 R.1 : R.1 ⟶ R.1).hom)) := by
      rw [fibreBaseChange_moduleFibreVertex, SemifreeModule.baseChange_baseChange]
      exact congrArg (fun F => moduleFibreVertex R' (D.baseChange F)) (Category.id_comp ψ.hom).symm
    have hedge : e₂.edge = (fibreBaseChange (R := koszulSemifree f) (S := koszulSemifree f')
        (koszulMap ψ h)).app _ e₁.edge := by
      rw [he₂, he₁, fibreBaseChange_moduleFibreEdge]
      refine congrArg ((semifreeFibreIso (koszulSemifree f')).hom.app _)
        (ofNerve_mk₁_eq_of_gen ?_ ?_ _ _
          (@heq_of_eq (x.basis → D.basis →₀ (levelAlg (koszulAlgebra f') (op ⦋0⦌)).carrier) _ _
            (funext fun j => ?_)))
      · exact (SemifreeModule.baseChange_baseChange x _ _).trans
          (congrArg x.baseChange (Category.id_comp _)) |>.symm
      · show (D.baseChange ψ.hom).baseChange (koszulIncl f').hom =
          ((D.baseChange _).baseChange (koszulIncl f).hom).baseChange (koszulMap ψ h).hom
        rw [SemifreeModule.baseChange_baseChange, SemifreeModule.baseChange_baseChange,
          SemifreeModule.baseChange_baseChange]
        exact congrArg D.baseChange (Eq.trans (congrArg (fun F : R.1 ⟶ koszulAlgebra f' => F.hom)
          (koszulIncl_koszulMap ψ h)).symm (Category.id_comp _).symm)
      · refine ((congrArg (fun z => (toMapSimplex z).toLinearMap _)
          (CoherentNerve.constSimplex_zero η').symm).trans (hηv' (op ⦋0⦌) j)).trans ?_
        refine Eq.symm ?_
        refine (toLinearMap_underlying_map (R := koszulSemifree f) (A := koszulSemifree f')
          (koszulMap ψ h) η _ (fun j => (congrArg (fun z => (toMapSimplex z).toLinearMap _)
            (CoherentNerve.constSimplex_zero η).symm).trans (hηv (op ⦋0⦌) j)) j).trans ?_
        refine Finsupp.ext fun s => ?_
        exact congrArg (fun g : (koszulAlgebra f).obj ⟶ levelAlg (koszulAlgebra f') _ =>
          g.toAlgHom (a j s)) (IsOddCell.constIncl_levelCellMap (φ := koszulMap ψ h) (op ⦋0⦌))
    exact ⟨Edge.mk e₂.edge (e₂.src_eq.trans hsrc) (e₂.tgt_eq.trans (congrArg _ hD)), hedge,
      hu₂.of_endpoints_eq hsrc hD _ rfl⟩

end Koszul

end DerivedGeometry
