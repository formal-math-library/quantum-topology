import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomExact
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

/-!
# Duality and shifts

The cochains out of `K[c]` are those out of `K` in the degree shifted by `-c`, with the signs of
the shifted complex. So duality turns the shift by `c` into the shift by `-c`, naturally.

## Main definitions

* `ClassicalLanglands.SheafHomComplex.functorShiftIso`: on complexes.
* `ClassicalLanglands.dualityShiftIso`: `D(M[c]) ≅ D(M)[-c]`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

namespace SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)
  (K : CochainComplex (SheafOfModules.{u} R) ℤ) (c n : ℤ)

/-- Cochains out of the shifted complex. -/
def cochainShiftEquiv (U : Opens T) :
    letI := cochainModule hcomm I K (n + -c) U
    letI := cochainModule hcomm I (K⟦c⟧) n U
    Sections I K (n + -c) φ U ≃ₗ[S.obj.obj (op U)] Sections I (K⟦c⟧) n φ U :=
  letI := cochainModule hcomm I K (n + -c) U
  letI := cochainModule hcomm I (K⟦c⟧) n U
  { CochainComplex.HomComplex.Cochain.leftShiftAddEquiv K (target φ I U) (n + -c) c n (by omega) with
    map_smul' := fun P z => CochainComplex.HomComplex.Cochain.leftShift_comp_zero_cochain z c n (by omega)
      (CochainComplex.HomComplex.Cochain.ofHom (targetAction hcomm I U P)) }

/-- The sheaf of cochains out of the shifted complex. -/
def cochainShiftIso : cochainSheaf hcomm I K (n + -c) ≅ cochainSheaf hcomm I (K⟦c⟧) n :=
  (SheafOfModules.fullyFaithfulForget S).preimageIso (PresheafOfModules.isoMk
    (fun U => (cochainShiftEquiv hcomm I K c n U.unop).toModuleIso)
    fun U V i => ModuleCat.hom_ext (LinearMap.ext fun z : Sections I K (n + -c) φ U.unop =>
      CochainComplex.HomComplex.Cochain.leftShift_comp_zero_cochain z c n (by omega)
        (CochainComplex.HomComplex.Cochain.ofHom (targetRestrict φ I i.unop.le))))

/-- The complex of cochains out of the shifted complex. -/
def complexShiftIso : (complex hcomm I K)⟦-c⟧ ≅ complex hcomm I (K⟦c⟧) :=
  HomologicalComplex.Hom.isoOfComponents (cochainShiftIso hcomm I K c) fun n m _ =>
    SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun z : Sections I K (n + -c) φ U.unop => by
        change CochainComplex.HomComplex.δ n m (z.leftShift c n (by omega)) =
          ((cochainShiftIso hcomm I K c m).hom.val.app U
            ((((-c).negOnePow • differential hcomm I K (n + -c) (m + -c)).val.app U) z) :
              Sections I (K⟦c⟧) m φ U.unop)
        rw [CochainComplex.HomComplex.Cochain.δ_leftShift z c n m (by omega) (m + -c) (by omega)]
        rcases Int.units_eq_one_or c.negOnePow with h | h
        · rw [Int.negOnePow_neg, h, one_smul, one_smul]
          rfl
        · rw [Int.negOnePow_neg, h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
          exact (CochainComplex.HomComplex.Cochain.leftShift_neg
            (CochainComplex.HomComplex.δ (n + -c) (m + -c) z) c m (by omega)).symm))

/-- **The complex of homomorphisms turns shifts round.** -/
def functorShiftIso :
    (shiftFunctor (CochainComplex (SheafOfModules.{u} R) ℤ) c).op ⋙ functor hcomm I ≅
      functor hcomm I ⋙ shiftFunctor _ (-c) :=
  (NatIso.ofComponents (fun K => complexShiftIso hcomm I K.unop c) fun {L K} f => by
    refine HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
        fun z : Sections I L.unop (n + -c) φ U.unop =>
          CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_))
    change (((CochainComplex.HomComplex.Cochain.ofHom f.unop).comp z (zero_add _)).leftShift c n
        (by omega)).v p q hpq =
      ((CochainComplex.HomComplex.Cochain.ofHom
        ((shiftFunctor (CochainComplex _ ℤ) c).map f.unop)).comp (z.leftShift c n (by omega))
        (zero_add n)).v p q hpq
    rw [CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.ofHom_v,
      CochainComplex.HomComplex.Cochain.leftShift_v _ c n _ p q hpq (p + c) (by omega),
      CochainComplex.HomComplex.Cochain.leftShift_v _ c n _ p q hpq (p + c) (by omega),
      CochainComplex.HomComplex.Cochain.zero_cochain_comp_v,
      CochainComplex.HomComplex.Cochain.ofHom_v, Linear.comp_units_smul]
    simp only [CochainComplex.shiftFunctor_map_f', CochainComplex.shiftFunctorObjXIso,
      HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
    erw [Category.id_comp]).symm

end SheafHomComplex

open AlgebraicGeometry DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Duality turns shifts round**: `D(M[c]) ≅ D(M)[-c]`. -/
def dualityShiftIso (c : ℤ) :
    (shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) c).op ⋙
        duality X ≅ duality X ⋙ shiftFunctor _ (-c) :=
  let W := (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
    (ComplexShape.up ℤ)).op
  let e : DerivedCategory.Q.op ⋙ (shiftFunctor
        (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) c).op ⋙ duality X ≅
      DerivedCategory.Q.op ⋙ duality X ⋙ shiftFunctor _ (-c) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (DerivedCategory.Q.commShiftIso c)) (duality X) ≪≫
      Functor.associator (shiftFunctor (CochainComplex _ ℤ) c).op DerivedCategory.Q.op (duality X) ≪≫
      Functor.isoWhiskerLeft _ (dualityQIso X) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (SheafHomComplex.functorShiftIso
        (fun U => firstFactor_mul_secondFactor X U.unop) (dualityResolution X) c)
        DerivedCategory.Q ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (DerivedCategory.Q.commShiftIso (-c)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (dualityQIso X).symm _ ≪≫ Functor.associator _ _ _
  letI : Localization.Lifting DerivedCategory.Q.op W
      (DerivedCategory.Q.op ⋙ (shiftFunctor
        (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) c).op ⋙ duality X)
      ((shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) c).op ⋙
        duality X) := ⟨Iso.refl _⟩
  letI : Localization.Lifting DerivedCategory.Q.op W
      (DerivedCategory.Q.op ⋙ duality X ⋙ shiftFunctor _ (-c))
      (duality X ⋙ shiftFunctor _ (-c)) := ⟨Iso.refl _⟩
  Localization.liftNatIso DerivedCategory.Q.op W _ _ _ _ e

end ClassicalLanglands
