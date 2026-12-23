import Canon.Lemmas.CategoryTheory.LocalizesAt
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleCategoryBaseChange
import Canon.Lemmas.DerivedGeometry.DGModule.UnitShiftScalars
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.LocalHomology

/-!
# Base change to a localisation localises the maps out of the shifts of the algebra

Let `φ : R → S` be a flat map of semifree algebras that inverts the class of a cycle `a` of degree
zero and is the localisation at it on homology in degree zero.  Then base change makes the action
of `a` on each shift of the algebra invertible and, on maps out of the shift, which are homology
classes, is the localisation at `a`.

## Main results

* `DerivedGeometry.localizesAt_moduleCategoryBaseChange`.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M S N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N}

/-- An element of the base change to a localisation at `a` comes from the module after a power of
`a`. -/
theorem exists_pow_smul_eq (hg : g.IsSemilinearBaseChange) {a : R}
    (ha : letI := φ.toAlgebra; IsLocalization.Away a S) (y : N) :
    ∃ (N : ℕ) (x : M), φ a ^ N • y = g x := by
  let := φ.toAlgebra
  let := Module.compHom N φ
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g' : M →ₗ[R] N :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  have : IsLocalizedModule (Submonoid.powers a) g' :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers a) S g').2 hg
  obtain ⟨⟨x, _, n, rfl⟩, hn⟩ := IsLocalizedModule.surj (Submonoid.powers a) g' y
  exact ⟨n, x, (congrArg (· • y) (map_pow φ a n).symm).trans hn⟩

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

open SemifreeModule (unitShiftScalar)

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (n : ℤ)

omit [Algebra ℚ k] in
/-- Powers of the action are the actions of the powers. -/
theorem moduleClass_unitShiftScalar_pow (a : CommDGAlgCat.zeroCycles R.1) (N : ℕ) :
    @HPow.hPow (End (LeftClass.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))) ℕ
        (End (LeftClass.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))) _
        (moduleClass (unitShiftScalar n a)) N =
      moduleClass (unitShiftScalar n (a ^ N)) := by
  induction N with
  | zero =>
    rw [pow_zero, pow_zero, SemifreeModule.unitShiftScalar_one]
    exact homMk_chainMapEdge_id.symm
  | succ N ih =>
    rw [pow_succ', pow_succ', End.mul_def, ih, moduleClass_comp,
      SemifreeModule.unitShiftScalar_comp, mul_comm]

omit [Algebra ℚ k] in
/-- The value at the generator of the base change of the action. -/
theorem baseChangeHom_unitShiftScalar_gen (a : CommDGAlgCat.zeroCycles R.1)
    (i : (((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).basis) :
    (SemifreeModule.baseChangeHom φ.hom (unitShiftScalar n a)).toLinearMap
        ((((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).gen i).val =
      φ.hom.toAlgHom a.1 •
        ((((SemifreeModule.unit R.1.obj).shift n).baseChange φ.hom).gen i).val :=
  (SemifreeModule.baseChangeHom_gen φ.hom _ i).trans
    ((congrArg _ (SemifreeModule.unitShiftScalar_gen n a i)).trans
      ((SemifreeModule.toBaseChange_smul _ _ _ _).trans
        (congrArg (φ.hom.toAlgHom a.1 • ·) (SemifreeModule.toBaseChange_gen φ.hom i))))

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [Preadditive (SSet.hoFunctor.obj (moduleCategory S))]

/-- **Base change to a localisation localises the maps out of the shifts of the algebra.** -/
theorem localizesAt_moduleCategoryBaseChange (hφ : CommDGAlgCat.IsFlatMap φ)
    (a : CommDGAlgCat.zeroCycles R.1)
    (hS : letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) S.1.zeroHomology) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.LocalizesAt
      (X := SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
      (moduleClass (unitShiftScalar n a)) := by
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory R)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory R)))
  let : HasZeroMorphisms ((SSet.truncation 2).obj (moduleCategory S)).HomotopyCategory :=
    inferInstanceAs (HasZeroMorphisms (SSet.hoFunctor.obj (moduleCategory S)))
  let U := (SemifreeModule.unit R.1.obj).shift n
  let i₀ : (U.baseChange φ.hom).basis := PUnit.unit
  let i : U.basis := PUnit.unit
  have hg := fun (M : SemifreeModule R.1.obj) =>
    SemifreeModule.isSemilinearBaseChange_baseChangeHomology hφ M n
  have hmap := fun {M N : SemifreeModule R.1.obj} (g : M.toDGModule ⟶ N.toDGModule) =>
    mapHomotopyCategory_baseChange_moduleClass φ g
  -- conjugation by identifications of objects
  have hiso : ∀ {X Y X' Y' : ((SSet.truncation 2).obj (moduleCategory S)).HomotopyCategory}
      (hX : X = X') (hY : Y = Y') (g : X' ⟶ Y'), IsIso g →
        IsIso (eqToHom hX ≫ g ≫ eqToHom hY.symm) := by
    rintro X Y _ _ rfl rfl g hg
    simpa using hg
  have hcomp : ∀ {X Y Z X' Y' Z' : ((SSet.truncation 2).obj (moduleCategory S)).HomotopyCategory}
      (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (g : X' ⟶ Y') (y : Y ⟶ Z),
      (eqToHom hX ≫ g ≫ eqToHom hY.symm) ≫ y =
        eqToHom hX ≫ (g ≫ eqToHom hY.symm ≫ y ≫ eqToHom hZ) ≫ eqToHom hZ.symm := by
    rintro X Y Z _ _ _ rfl rfl rfl g y
    simp
  have hzero : ∀ {X Y X' Y' : ((SSet.truncation 2).obj (moduleCategory S)).HomotopyCategory}
      (hX : X = X') (hY : Y = Y') (g : X' ⟶ Y'),
      eqToHom hX ≫ g ≫ eqToHom hY.symm = 0 → g = 0 := by
    rintro X Y _ _ rfl rfl g hg
    simpa using hg
  refine ⟨?_, fun {Y} y => ?_, fun {Y} f hf => ?_⟩
  · have hu : IsUnit (CommDGAlgCat.zeroHomologyMap φ (CommDGAlgCat.toZeroHomology R.1 a)) := by
      let := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      exact IsLocalization.Away.algebraMap_isUnit (CommDGAlgCat.toZeroHomology R.1 a)
    let b : CommDGAlgCat.zeroCycles S.1 :=
      ⟨φ.hom.toAlgHom a.1, φ.hom.map_mem a.2.1,
        (φ.hom.map_d a.1).symm.trans ((congrArg _ a.2.2).trans (map_zero _))⟩
    have hb : IsIso (moduleClass (R := S) (unitShiftScalar n b)) :=
      isIso_moduleClass_unitShiftScalar hu
    have e : moduleClass (R := S) (SemifreeModule.baseChangeHom φ.hom (unitShiftScalar n a)) =
        moduleClass (SemifreeModule.ofUnitShiftBaseChange n φ) ≫
          moduleClass (unitShiftScalar n b) ≫
            moduleClass (SemifreeModule.toUnitShiftBaseChange n φ) := by
      rw [moduleClass_comp, moduleClass_comp]
      refine congrArg moduleClass (SemifreeModule.hom_ext _ fun i => Eq.symm ?_)
      refine (DGModule.comp_apply _ _ _).trans ((congrArg _
        (SemifreeModule.ofUnitShiftBaseChange_gen n φ i)).trans ?_)
      refine (SemifreeModule.unitShiftScalar_comp_apply n b _ i).trans ?_
      refine (congrArg (b.1 • ·) (SemifreeModule.toUnitShiftBaseChange_gen n φ i)).trans ?_
      exact (baseChangeHom_unitShiftScalar_gen φ n a i).symm
    have h₁ : IsIso (moduleClass (R := S) (SemifreeModule.ofUnitShiftBaseChange n φ)) :=
      ⟨moduleClass (SemifreeModule.toUnitShiftBaseChange n φ),
        by rw [moduleClass_comp, SemifreeModule.ofUnitShiftBaseChange_comp_to]
           exact homMk_chainMapEdge_id,
        by rw [moduleClass_comp, SemifreeModule.toUnitShiftBaseChange_comp_of]
           exact homMk_chainMapEdge_id⟩
    have h₂ : IsIso (moduleClass (R := S) (SemifreeModule.toUnitShiftBaseChange n φ)) :=
      ⟨moduleClass (SemifreeModule.ofUnitShiftBaseChange n φ),
        by rw [moduleClass_comp, SemifreeModule.toUnitShiftBaseChange_comp_of]
           exact homMk_chainMapEdge_id,
        by rw [moduleClass_comp, SemifreeModule.ofUnitShiftBaseChange_comp_to]
           exact homMk_chainMapEdge_id⟩
    refine Eq.mpr (congrArg IsIso (hmap (unitShiftScalar n a))) ?_
    rw [e]
    exact hiso (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
      (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U)) _ (@IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (@IsIso.comp_isIso _ _ _ _ _ _ _ hb h₂))
  · obtain ⟨M, rfl⟩ := exists_hoObj_moduleObject_eq Y
    obtain ⟨y₀, hy⟩ := exists_moduleClass_eq (R := S) (P := U.baseChange φ.hom)
      (Q := M.baseChange φ.hom)
      (eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U)).symm ≫ y ≫
        eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)))
    have hz := DGModule.map_mem_cycles y₀
      (show ((U.baseChange φ.hom).gen i₀).val ∈ (U.baseChange φ.hom).toDGModule.cycles n from
        ⟨by have h := (U.baseChange φ.hom).gen_mem i₀
            rwa [show (U.baseChange φ.hom).degree i₀ = n from SemifreeModule.degree_unitShift i] at h,
          SemifreeModule.d_gen_unitShiftBaseChange n φ i₀⟩)
    obtain ⟨N, x, hx⟩ := (hg M).exists_pow_smul_eq hS (QuotientAddGroup.mk ⟨_, hz⟩)
    obtain ⟨⟨x, hxc⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift (A := R.1.obj) hxc
    refine ⟨N, moduleClass f, ?_⟩
    have key : moduleClass (R := S) (SemifreeModule.baseChangeHom φ.hom (unitShiftScalar n (a ^ N)) ≫ y₀) =
        moduleClass (SemifreeModule.baseChangeHom φ.hom f) := by
      refine (moduleClass_eq_iff_unitShiftBaseChange φ _ _ i₀).2 ?_
      refine Eq.mpr (congrArg₂ (fun v w => v - w ∈ _)
        ((DGModule.comp_apply _ y₀ _).trans ((congrArg y₀.toLinearMap
          (baseChangeHom_unitShiftScalar_gen φ n (a ^ N) i₀)).trans (map_smul y₀.toLinearMap _ _)))
        ((SemifreeModule.baseChangeHom_gen φ.hom f i₀).trans
          (congrArg (M.toBaseChange φ.hom) (hf i)))) ?_
      rw [← map_pow, ← map_pow] at hx
      have hx' : (QuotientAddGroup.mk (DGModule.cyclesMul (M.baseChange φ.hom).toDGModule
          ⟨_, hz⟩ (zero_add n) ⟨φ.hom.toAlgHom (a ^ N).1,
            (CommDGAlgCat.zeroCyclesMap φ (a ^ N)).2⟩) : (M.baseChange φ.hom).toDGModule.homology n) =
          QuotientAddGroup.mk (DGModule.cyclesMapAlong φ
            (DGModule.toBaseChangeHom φ.hom M) n ⟨x, hxc⟩) := hx
      exact AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hx')
    refine (congrArg (fun w => (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map w ≫ y)
      (moduleClass_unitShiftScalar_pow n a N)).trans ?_
    refine (congrArg (· ≫ y) (hmap (unitShiftScalar n (a ^ N)))).trans
      (Eq.trans ?_ (hmap f).symm)
    rw [← key, ← moduleClass_comp, hy]
    exact hcomp (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
      (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
      (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)) _ _
  · obtain ⟨M, rfl⟩ := exists_hoObj_moduleObject_eq Y
    obtain ⟨f, rfl⟩ := exists_moduleClass_eq f
    have h0 : moduleClass (R := S) (SemifreeModule.baseChangeHom φ.hom f) = moduleClass 0 :=
      (hzero (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
        (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)) _ ((hmap f).symm.trans hf)).trans moduleClass_zero.symm
    have hb := (moduleClass_eq_iff_unitShiftBaseChange φ _ _ i₀).1 h0
    rw [DGModule.zero_apply, sub_zero] at hb
    replace hb := Eq.mp (congrArg (· ∈ _) (SemifreeModule.baseChangeHom_gen φ.hom f i₀)) hb
    let c : M.toDGModule.cycles n :=
      ⟨f.toLinearMap (U.gen i).val,
        DGModule.map_mem_cycles f (SemifreeModule.gen_mem_cycles_unitShift i)⟩
    obtain ⟨N, hN⟩ := (hg M).exists_pow_smul_eq_zero hS (m := QuotientAddGroup.mk c)
      ((QuotientAddGroup.eq_zero_iff _).2 hb)
    refine ⟨N, ?_⟩
    refine (congrArg (· ≫ moduleClass f) (moduleClass_unitShiftScalar_pow n a N)).trans
      ((moduleClass_comp _ _).trans ((moduleClass_eq_zero_iff _).2 ?_))
    refine Eq.mpr (congrArg (· ∈ _) (SemifreeModule.unitShiftScalar_comp_apply n (a ^ N) f i)) ?_
    rw [← map_pow] at hN
    have hN' : (QuotientAddGroup.mk (DGModule.cyclesMul M.toDGModule c (zero_add n)
        ⟨(a ^ N).1, (a ^ N).2⟩) : M.toDGModule.homology n) = 0 := hN
    exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hN')

end DerivedGeometry
