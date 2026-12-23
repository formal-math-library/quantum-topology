import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLine
import Canon.Lemmas.DerivedGeometry.DGModule.BaseChangeLocalizesAt
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyLinear
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.EtaleLift.ModelComparison
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.CategoryTheory.Conj

/-!
# Base change to a polynomial algebra is polynomial on the maps out of the shifts of the algebra

Let `φ : R → S` be a flat map of semifree algebras and `a` a cycle of degree zero of `S` such that
`H₀(S)` is free over `H₀(R)` on the powers of the class of `a`.  Then the maps out of the base
change of a shift of `R` into the base change of a module `M` are the polynomials in the action of
`a` over the maps from the shift to `M`: on homology, `Hₙ(S ⊗ M) = H₀(R)[a] ⊗ Hₙ(M)`.  Adjoining a
variable of degree zero gives such a map over every semifree algebra.

## Main definitions and results

* `DerivedGeometry.baseChangeUnitShiftScalar φ n a`: the action on the base change of the shift.
* `DerivedGeometry.polynomialAt_moduleCategoryBaseChange`: polynomial maps.
* `DerivedGeometry.exists_polynomial_model`: the models.
-/

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry.DGModule

noncomputable section

namespace LinearMap.IsSemilinearBaseChange

variable {R M S N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [CommRing S]
  [AddCommGroup N] [Module S N] {φ : R →+* S} {g : M →ₛₗ[φ] N}

/-- The base change to a ring free on the powers of `a` consists of the polynomials in `a`. -/
theorem bijective_powers (hg : g.IsSemilinearBaseChange) {a : S}
    (ha : Function.Bijective (Polynomial.eval₂ φ a)) :
    Function.Bijective
      (Finsupp.liftAddHom fun i : ℕ => (smulAddHom S N (a ^ i)).comp g.toAddMonoidHom) := by
  classical
  let := φ.toAlgebra
  let b : Module.Basis ℕ R S := (Polynomial.basisMonomials R).map
    (AlgEquiv.ofBijective (Polynomial.aeval a) ha).toLinearEquiv
  have hb : ∀ i, b i = a ^ i := fun i =>
    (congrArg (Polynomial.aeval a)
      (congrFun (Polynomial.coe_basisMonomials (R := R)) i)).trans
        (by simp [Polynomial.aeval_monomial])
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
  have h : ⇑(Finsupp.liftAddHom fun i : ℕ => (smulAddHom S N (a ^ i)).comp g.toAddMonoidHom) =
      g.tensorLift ∘ e.symm := funext fun p => by
    induction p using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add, hp, hq]
      simp
    | single i m =>
      rw [Finsupp.liftAddHom_apply_single, Function.comp_apply]
      refine (Eq.trans ?_ (congrArg g.tensorLift
        (TensorProduct.equivFinsuppOfBasisLeft_symm_apply b (Finsupp.single i m)).symm))
      refine Eq.trans ?_ (congrArg g.tensorLift
        (Finsupp.sum_single_index (h := fun j (n : M) => b j ⊗ₜ[R] n)
          (TensorProduct.tmul_zero _ _))).symm
      rw [LinearMap.tensorLift_tmul, hb]
      rfl
  rw [h]
  exact ((LinearMap.isSemilinearBaseChange_iff g).1 hg).comp e.symm.bijective

end LinearMap.IsSemilinearBaseChange

namespace DerivedGeometry

open SemifreeModule (unitShiftScalar)

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) (n : ℤ)

omit [Algebra ℚ k] in
/-- The identification of the shift over the target with the base change of the shift. -/
def moduleBaseChangeUnitShiftIso :
    (SSet.hoObj (moduleObject S ((SemifreeModule.unit S.1.obj).shift n)) :
        SSet.hoFunctor.obj (moduleCategory S)) ≅
      (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
        (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))) :=
  { hom := moduleClass (R := S) (SemifreeModule.toUnitShiftBaseChange n φ)
    inv := moduleClass (R := S) (SemifreeModule.ofUnitShiftBaseChange n φ)
    hom_inv_id := (moduleClass_comp _ _).trans
      ((congrArg moduleClass (SemifreeModule.toUnitShiftBaseChange_comp_of n φ)).trans
        homMk_chainMapEdge_id)
    inv_hom_id := (moduleClass_comp _ _).trans
      ((congrArg moduleClass (SemifreeModule.ofUnitShiftBaseChange_comp_to n φ)).trans
        homMk_chainMapEdge_id) } ≪≫
    eqToIso (congrArg SSet.hoObj
      (moduleCategoryBaseChange_moduleObject φ ((SemifreeModule.unit R.1.obj).shift n))).symm

omit [Algebra ℚ k] in
/-- The action of a cycle of the target on the base change of the shift of the algebra. -/
def baseChangeUnitShiftScalar (a : CommDGAlgCat.zeroCycles S.1) :
    End ((SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
      (SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))) :=
  (moduleBaseChangeUnitShiftIso φ n).conj (moduleClass (unitShiftScalar n a))

variable [Preadditive (SSet.hoFunctor.obj (moduleCategory R))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory R))]
  [Preadditive (SSet.hoFunctor.obj (moduleCategory S))]
  [HasBinaryBiproducts (SSet.hoFunctor.obj (moduleCategory S))]

omit φ in
/-- The homology class of the class of a map out of a shift is that of its value at the
generator. -/
theorem hoUnitHomologyEquiv_moduleClass {M : SemifreeModule R.1.obj}
    (f : ((SemifreeModule.unit R.1.obj).shift n).toDGModule ⟶ M.toDGModule) :
    hoUnitHomologyEquiv n M (moduleClass f) = QuotientAddGroup.mk
      (⟨f.toLinearMap (((SemifreeModule.unit R.1.obj).shift n).gen PUnit.unit).val,
        DGModule.map_mem_cycles f (SemifreeModule.gen_mem_cycles_unitShift PUnit.unit)⟩ :
          M.toDGModule.cycles n) :=
  congrArg (unitEvaluation R n M)
    (hoHomEquiv.symm_apply_apply (homClass (homCycleOfHom f)))

/-- **Base change to a polynomial algebra is polynomial on the maps out of the shifts.** -/
theorem polynomialAt_moduleCategoryBaseChange
    [(SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.Additive]
    (hφ : CommDGAlgCat.IsFlatMap φ) (a : CommDGAlgCat.zeroCycles S.1)
    (hS : Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (CommDGAlgCat.toZeroHomology S.1 a))) :
    (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.PolynomialAt
      (U := SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n)))
      (baseChangeUnitShiftScalar φ n a) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨M, rfl⟩ := exists_hoObj_eq W
  let := moduleCategoryLinear R
  let := moduleCategoryLinear S
  let G := (SSet.hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let U := (SemifreeModule.unit R.1.obj).shift n
  let ε := moduleBaseChangeUnitShiftIso φ n
  let β : G.obj (SSet.hoObj (moduleObject R M)) ≅
      (SSet.hoObj (moduleObject S (M.baseChange φ.hom)) : SSet.hoFunctor.obj (moduleCategory S)) :=
    eqToIso (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M))
  let E : (G.obj (SSet.hoObj (moduleObject R U)) ⟶ G.obj (SSet.hoObj (moduleObject R M))) →+
      (M.baseChange φ.hom).toDGModule.homology n :=
    AddMonoidHom.mk' (fun y => hoUnitHomologyEquiv n _ (ε.hom ≫ y ≫ β.hom)) fun y z => by
      rw [← map_add, Preadditive.add_comp, Preadditive.comp_add]
  have hE : Function.Bijective E :=
    (hoUnitHomologyEquiv n _).bijective.comp (ε.homCongr β.symm).symm.bijective
  have hend : ∀ {X Y X' Y' : SSet.hoFunctor.obj (moduleCategory S)} (hX : X = X') (hY : Y = Y')
      (g : X' ⟶ Y'), (eqToHom hX ≫ g ≫ eqToHom hY.symm) ≫ eqToHom hY = eqToHom hX ≫ g := by
    rintro X Y _ _ rfl rfl g
    simp
  have hmid : ∀ {A X X' B : SSet.hoFunctor.obj (moduleCategory S)} (hX : X = X') (p : A ⟶ X')
      (q : X' ⟶ B), (p ≫ eqToHom hX.symm) ≫ eqToHom hX ≫ q = p ≫ q := by
    rintro A X _ B rfl p q
    simp
  have hsingle : ∀ (i : ℕ) (f : SSet.hoObj (moduleObject R U) ⟶ SSet.hoObj (moduleObject R M)),
      E (G.polynomialHom (baseChangeUnitShiftScalar φ n a) _ (Finsupp.single i f)) =
        CommDGAlgCat.toZeroHomology S.1 a ^ i •
          SemifreeModule.baseChangeHomology φ M n (hoUnitHomologyEquiv n M f) := by
    intro i f
    obtain ⟨f, rfl⟩ := exists_moduleClass_eq f
    refine (congrArg E (Functor.polynomialHom_single G _ i _)).trans (Eq.trans ?_ (congrArg
      (fun x => CommDGAlgCat.toZeroHomology S.1 a ^ i • SemifreeModule.baseChangeHomology φ M n x)
        (hoUnitHomologyEquiv_moduleClass n f)).symm)
    have hpow : (baseChangeUnitShiftScalar φ n a ^ i : End _) =
        ε.inv ≫ moduleClass (unitShiftScalar n (a ^ i)) ≫ ε.hom :=
      ((map_pow ε.conj _ i).symm.trans
        (congrArg ε.conj (moduleClass_unitShiftScalar_pow n a i))).trans (ε.conj_apply _)
    have hmap : G.map (moduleClass f) ≫ β.hom =
        eqToHom (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U)) ≫
          moduleClass (SemifreeModule.baseChangeHom φ.hom f) := by
      exact (congrArg (· ≫ β.hom) (mapHomotopyCategory_baseChange_moduleClass φ f)).trans
        (hend (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
          (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ M)) _)
    have key : ε.hom ≫ ((baseChangeUnitShiftScalar φ n a ^ i : End _) ≫ G.map (moduleClass f)) ≫
        β.hom = moduleClass (unitShiftScalar n (a ^ i) ≫ SemifreeModule.toUnitShiftBaseChange n φ ≫
          SemifreeModule.baseChangeHom φ.hom f) := by
      rw [hpow]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hmap, ← moduleClass_comp, ← moduleClass_comp]
      exact (Category.assoc _ _ _).trans (congrArg (moduleClass (unitShiftScalar n (a ^ i)) ≫ ·)
        (hmid (congrArg SSet.hoObj (moduleCategoryBaseChange_moduleObject φ U))
          (moduleClass (SemifreeModule.toUnitShiftBaseChange n φ))
          (moduleClass (SemifreeModule.baseChangeHom φ.hom f))))
    refine (congrArg (hoUnitHomologyEquiv n _) key).trans ?_
    refine (hoUnitHomologyEquiv_moduleClass n _).trans ?_
    rw [← map_pow]
    refine congrArg QuotientAddGroup.mk (Subtype.ext ?_)
    refine (SemifreeModule.unitShiftScalar_comp_apply n (a ^ i) _ PUnit.unit).trans ?_
    refine congrArg ((a ^ i).1 • ·) ((DGModule.comp_apply _ _ _).trans ?_)
    exact (congrArg (SemifreeModule.baseChangeHom φ.hom f).toLinearMap
      (SemifreeModule.toUnitShiftBaseChange_gen n φ PUnit.unit)).trans
        (SemifreeModule.baseChangeHom_gen φ.hom f PUnit.unit)
  let P := Finsupp.liftAddHom fun i : ℕ =>
    (smulAddHom S.1.zeroHomology ((M.baseChange φ.hom).toDGModule.homology n)
      (CommDGAlgCat.toZeroHomology S.1 a ^ i)).comp
        (SemifreeModule.baseChangeHomology φ M n).toAddMonoidHom
  let h := Finsupp.mapRange.addEquiv (ι := ℕ) (hoUnitHomologyEquiv n M).toAddEquiv
  have hfac : ⇑E ∘ ⇑(G.polynomialHom (baseChangeUnitShiftScalar φ n a) _) = ⇑P ∘ ⇑h :=
    funext fun p => by
      induction p using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq =>
        simp only [Function.comp_apply, map_add] at hp hq ⊢
        rw [hp, hq]
      | single i f =>
        refine (hsingle i f).trans (Eq.symm ?_)
        exact (congrArg P (Finsupp.mapRange_single
          (hf := (hoUnitHomologyEquiv n M).toAddEquiv.map_zero))).trans
          (Finsupp.liftAddHom_apply_single _ _ _)
  exact (hE.of_comp_iff' _).1 (hfac ▸
    ((SemifreeModule.isSemilinearBaseChange_baseChangeHomology hφ M n).bijective_powers hS).comp
      h.bijective)

/-- **Models**: adjoining a variable of degree zero. -/
theorem exists_polynomial_model (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1)
      (a : CommDGAlgCat.zeroCycles S.1), CommDGAlgCat.IsFlatMap φ ∧
        Function.Bijective (Polynomial.eval₂ (CommDGAlgCat.zeroHomologyMap φ).toRingHom
          (CommDGAlgCat.toZeroHomology S.1 a)) := by
  let S := CommDGAlgCat.adjoinVariables R.1 (Fin 1)
  let φ := CommDGAlgCat.toAdjoinVariables R.1 (Fin 1)
  let a := CommDGAlgCat.adjoinedVariable R.1 (Fin 1) default
  refine ⟨⟨S, CommDGAlgCat.isSemifree_adjoinVariables R.2 1⟩, φ, a,
    CommDGAlgCat.isFlatMap_toAdjoinVariables R.1 (Fin 1), ?_⟩
  let cR := CommDGAlgCat.zeroClassEquiv R.1
  let cS := CommDGAlgCat.zeroClassEquiv S
  let π := CommDGAlgCat.polynomialPresentation (𝟙 S)
  let u := MvPolynomial.uniqueAlgEquiv R.1.homologyZero (Fin 1)
  let ψ : Polynomial R.1.zeroHomology →+* S.zeroHomology :=
    (cS.symm.toRingHom.comp (π.comp u.symm.toRingEquiv.toRingHom)).comp
      (Polynomial.mapEquiv cR).toRingHom
  have hψ : Polynomial.eval₂RingHom (CommDGAlgCat.zeroHomologyMap φ).toRingHom
      (CommDGAlgCat.toZeroHomology S a) = ψ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [ψ, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Polynomial.mapEquiv_apply,
        Polynomial.map_C]
      rw [show (u.symm.toRingEquiv : Polynomial R.1.homologyZero → _) (Polynomial.C _) =
        MvPolynomial.C _ from u.symm.commutes _]
      refine Eq.symm (cS.symm_apply_eq.2 ?_)
      refine (MvPolynomial.eval₂Hom_C _ _ _).trans ?_
      exact (CommDGAlgCat.zeroClassEquiv_zeroHomologyMap φ _).symm
    · simp only [ψ, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Polynomial.mapEquiv_apply,
        Polynomial.map_X]
      refine Eq.symm (cS.symm_apply_eq.2 ?_)
      rw [show (u.symm.toRingEquiv : Polynomial R.1.homologyZero → _) Polynomial.X =
        MvPolynomial.X default from u.symm_apply_eq.2 (by simp [u])]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [← Polynomial.coe_eval₂RingHom, hψ]
  exact ((cS.symm.bijective.comp ((CommDGAlgCat.variablesPresentation_bijective R.1 (Fin 1)).comp
    u.symm.bijective))).comp (Polynomial.mapEquiv cR).bijective

end DerivedGeometry

end
