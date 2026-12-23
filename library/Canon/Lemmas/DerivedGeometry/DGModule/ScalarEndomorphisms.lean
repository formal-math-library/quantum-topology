import Canon.Lemmas.CategoryTheory.Triangulated.PolynomialTransport
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangePolynomialAt

/-!
# Scalar endomorphisms of the shifts of the algebra

The multiplication by a cycle on a shift of the algebra is the action of its class, natural in the
module.  So objects isomorphic to a shift of the algebra have a well defined endomorphism for each
class of degree zero, which base change takes to that of the image class; base change to a
polynomial algebra is polynomial at it and base change to a localisation localises at it.

## Main results

* `DerivedGeometry.moduleClass_unitShiftScalar`;
* `DerivedGeometry.map_scalarEnd`;
* `DerivedGeometry.polynomialAt_scalarEnd`, `DerivedGeometry.localizesAt_scalarEnd`;
* `DerivedGeometry.unitShiftZeroIso`.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace DerivedGeometry

open SemifreeModule (unitShiftScalar)

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

omit [Algebra ℚ k] in
/-- The algebra is its shift by zero. -/
def unitShiftZeroIso :
    (SSet.hoObj (moduleObject R (SemifreeModule.unit R.1.obj)) :
        SSet.hoFunctor.obj (moduleCategory R)) ≅
      SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :=
  let U := SemifreeModule.unit R.1.obj
  let f : U.toDGModule ⟶ (U.shift 0).toDGModule :=
    U.lift (fun i => ((U.shift 0).gen i).val)
      (fun i => by
        have h := (U.shift 0).gen_mem i
        rwa [show (U.shift 0).degree i = U.degree i from add_zero _] at h)
      fun i => (SemifreeModule.gen_mem_cycles_unitShift (A := R.1.obj) (n := 0) i).2.trans
        (map_zero _).symm
  let g : (U.shift 0).toDGModule ⟶ U.toDGModule :=
    (U.shift 0).lift (fun i => (U.gen i).val)
      (fun i => by
        rw [show (U.shift 0).degree i = U.degree i from add_zero _]
        exact U.gen_mem i)
      fun i => (U.d_gen i).trans (by
        rw [SemifreeModule.d_gen_unitShift (A := R.1.obj) (n := 0) i, map_zero]
        rfl)
  have hfg : f ≫ g = 𝟙 _ := SemifreeModule.hom_ext _ fun i =>
    (DGModule.comp_apply _ _ _).trans
      ((congrArg g.toLinearMap (SemifreeModule.lift_gen _ _ _ _ i)).trans
        (SemifreeModule.lift_gen (U.shift 0) _ _ _ i))
  have hgf : g ≫ f = 𝟙 _ := SemifreeModule.hom_ext _ fun i =>
    (DGModule.comp_apply _ _ _).trans
      ((congrArg f.toLinearMap (SemifreeModule.lift_gen _ _ _ _ i)).trans
        (SemifreeModule.lift_gen U _ _ _ i))
  { hom := moduleClass f
    inv := moduleClass g
    hom_inv_id := (moduleClass_comp _ _).trans
      ((congrArg moduleClass hfg).trans homMk_chainMapEdge_id)
    inv_hom_id := (moduleClass_comp _ _).trans
      ((congrArg moduleClass hgf).trans homMk_chainMapEdge_id) }

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]
  [Preadditive (SSet.hoFunctor.obj (moduleCategory S))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory S))]

/-- **Multiplication by a cycle is the action of its class.** -/
theorem moduleClass_unitShiftScalar (n : ℤ) (a : CommDGAlgCat.zeroCycles R.1) :
    moduleClass (R := R) (unitShiftScalar n a) = scalarEnd (CommDGAlgCat.toZeroHomology R.1 a)
      (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) := by
  let := moduleCategoryLinear R
  let U := (SemifreeModule.unit R.1.obj).shift n
  let i : U.basis := PUnit.unit
  apply (hoUnitHomologyEquiv n U).injective
  have h₁ : scalarEnd (CommDGAlgCat.toZeroHomology R.1 a)
      (SSet.hoObj (moduleObject R U) : SSet.hoFunctor.obj (moduleCategory R)) =
      CommDGAlgCat.toZeroHomology R.1 a •
        (𝟙 (SSet.hoObj (moduleObject R U)) : (SSet.hoObj (moduleObject R U) :
          SSet.hoFunctor.obj (moduleCategory R)) ⟶ _) :=
    (Category.comp_id _).symm
  have h₂ : (𝟙 (SSet.hoObj (moduleObject R U)) : (SSet.hoObj (moduleObject R U) :
      SSet.hoFunctor.obj (moduleCategory R)) ⟶ _) = moduleClass (R := R) (𝟙 U.toDGModule) :=
    homMk_chainMapEdge_id.symm
  refine (hoUnitHomologyEquiv_moduleClass n _).trans (Eq.symm ?_)
  refine (congrArg (hoUnitHomologyEquiv n U) h₁).trans ((map_smul _ _ _).trans ?_)
  refine (congrArg (fun x => CommDGAlgCat.toZeroHomology R.1 a • x)
    ((congrArg (hoUnitHomologyEquiv n U) h₂).trans (hoUnitHomologyEquiv_moduleClass n _))).trans ?_
  refine congrArg QuotientAddGroup.mk (Subtype.ext (Eq.symm ?_))
  exact SemifreeModule.unitShiftScalar_gen n a i

omit [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]
  [Preadditive (SSet.hoFunctor.obj (moduleCategory S))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory S))] in
/-- The action of a class on isomorphic objects agrees. -/
theorem scalarEnd_eq_conj (r : CommDGAlgCat.zeroHomology R.1)
    {X Y : SSet.hoFunctor.obj (moduleCategory R)} (e : X ≅ Y) :
    scalarEnd r X = e.hom ≫ scalarEnd r Y ≫ e.inv := by
  rw [← Category.assoc, scalarEnd_naturality, Category.assoc, e.hom_inv_id, Category.comp_id]

variable (φ : R.1 ⟶ S.1) (n : ℤ)

omit [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))] in
/-- The action on the base change of a shift is that of the class. -/
theorem baseChangeUnitShiftScalar_eq (a : CommDGAlgCat.zeroCycles S.1) :
    baseChangeUnitShiftScalar φ n a = scalarEnd (CommDGAlgCat.toZeroHomology S.1 a)
      ((SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
        (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))) := by
  refine ((moduleBaseChangeUnitShiftIso φ n).conj_apply _).trans (Eq.trans ?_
    (scalarEnd_eq_conj (CommDGAlgCat.toZeroHomology S.1 a)
      (moduleBaseChangeUnitShiftIso φ n).symm).symm)
  exact congrArg (fun x => (moduleBaseChangeUnitShiftIso φ n).inv ≫ x ≫
    (moduleBaseChangeUnitShiftIso φ n).hom) (moduleClass_unitShiftScalar n a)

variable {X : SSet.hoFunctor.obj (moduleCategory R)}

/-- **Base change takes the action of a class to that of its image**, on objects isomorphic to a
shift of the algebra. -/
theorem map_scalarEnd
    (e : X ≅ SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
    (a : CommDGAlgCat.zeroCycles R.1) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
        (scalarEnd (CommDGAlgCat.toZeroHomology R.1 a) X) =
      scalarEnd (CommDGAlgCat.toZeroHomology S.1 (CommDGAlgCat.zeroCyclesMap φ a))
        ((SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj X) := by
  let G := (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let U := (SemifreeModule.unit R.1.obj).shift n
  let b := CommDGAlgCat.zeroCyclesMap φ a
  -- on the shift itself
  have hU : G.map (moduleClass (unitShiftScalar n a)) = baseChangeUnitShiftScalar φ n b := by
    have e' : moduleClass (R := S) (SemifreeModule.baseChangeHom φ.hom (unitShiftScalar n a)) =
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
    refine (mapHomotopyCategory_baseChange_moduleClass φ (unitShiftScalar n a)).trans ?_
    refine Eq.trans ?_ ((moduleBaseChangeUnitShiftIso φ n).conj_apply _).symm
    have key : ∀ {A B C D : SSet.hoFunctor.obj (moduleCategory S)} (h : A = B) (h' : A = B)
        (o : B ⟶ C) (m : C ⟶ D) (t : D ⟶ B),
        eqToHom h ≫ (o ≫ m ≫ t) ≫ eqToHom h'.symm =
          (eqToHom h ≫ o) ≫ m ≫ t ≫ eqToHom h'.symm := by
      intro A B C D h h' o m t
      simp only [Category.assoc]
    rw [e']
    exact key (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
      (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U)) _ _ _
  refine (congrArg G.map ((scalarEnd_eq_conj _ e).trans (congrArg (fun x => e.hom ≫ x ≫ e.inv)
    (moduleClass_unitShiftScalar n a).symm))).trans ?_
  refine Eq.trans ?_ (scalarEnd_eq_conj (CommDGAlgCat.toZeroHomology S.1 b) (G.mapIso e)).symm
  refine (G.map_comp _ _).trans (congrArg (G.map e.hom ≫ ·) ?_)
  refine (G.map_comp _ _).trans (congrArg (· ≫ G.map e.inv) ?_)
  exact hU.trans (baseChangeUnitShiftScalar_eq φ n b)

/-- **Base change to a polynomial algebra is polynomial at the action of the variable.** -/
theorem polynomialAt_scalarEnd
    [(SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.Additive]
    (hφ : CommDGAlgCat.IsFlatMap φ) (a : CommDGAlgCat.zeroCycles S.1)
    (hS : Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (CommDGAlgCat.toZeroHomology S.1 a)))
    (e : X ≅ SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.PolynomialAt
      (U := X) (scalarEnd (CommDGAlgCat.toZeroHomology S.1 a) _) :=
  .of_iso e ((scalarEnd_naturality _ _).trans rfl)
    (baseChangeUnitShiftScalar_eq φ n a ▸ polynomialAt_moduleCategoryBaseChange φ n hφ a hS)

omit [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory S))] in
/-- **Base change to a localisation localises at the action of the class.** -/
theorem localizesAt_scalarEnd
    (hφ : CommDGAlgCat.IsFlatMap φ) (a : CommDGAlgCat.zeroCycles R.1)
    (hS : letI := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
      IsLocalization.Away (CommDGAlgCat.toZeroHomology R.1 a) S.1.zeroHomology)
    (e : X ≅ SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.LocalizesAt
      (X := X) (scalarEnd (CommDGAlgCat.toZeroHomology R.1 a) X) :=
  .of_iso e (scalarEnd_naturality _ _)
    (moduleClass_unitShiftScalar n a ▸ localizesAt_moduleCategoryBaseChange φ n hφ a hS)

end DerivedGeometry

end
