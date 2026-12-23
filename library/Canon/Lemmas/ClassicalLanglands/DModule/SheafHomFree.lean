import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.SectionsGenerator
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Homomorphisms out of the free module on an open

The complex of sheaves of homomorphisms out of the free module on an open `U` is the direct image
of the target complex from `U`, with the second action; right multiplication of the generator by a
section of the ring becomes the first action of that section.

## Main definitions

* `ClassicalLanglands.SheafHomComplex.freeOnIso`

## Main results

* `ClassicalLanglands.SheafHomComplex.complexMap_generatorMul_freeOnIso`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement
  SheafOfModules

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ) (U : Opens T)

/-- The free module on an open in degree zero. -/
abbrev freeComplex : CochainComplex (SheafOfModules.{u} R) ℤ :=
  (CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj (freeOn R U)

/-- Sections over two intersections in either order. -/
def infCommSections (N : SheafOfModules.{u} E) (V : Opens T) :
    N.val.obj (op (V ⊓ U)) ≃+ N.val.obj (op (U ⊓ V)) where
  toFun := restrictSection N (le_inf inf_le_right inf_le_left)
  invFun := restrictSection N (le_inf inf_le_right inf_le_left)
  left_inv t := (restrictSection_restrictSection N _ _ t).trans (restrictSection_self N t)
  right_inv t := (restrictSection_restrictSection N _ _ t).trans (restrictSection_self N t)
  map_add' := map_add _

/-- The cochains out of the free module on `U` are the sections of the target on `U`. -/
def freeCochainEquiv (n : ℤ) (V : Opens T) :
    Sections I (freeComplex (R := R) U) n φ V ≃+ (I.X n).val.obj (op (U ⊓ V)) :=
  ((HomComplex.Cochain.fromSingleEquiv (zero_add n)).trans
    (freeOnEquiv U ((openDirectImage V).obj
      ((SheafOfModules.restrictScalars φ).obj (I.X n))))).trans
    (infCommSections U (I.X n) V)

theorem freeCochainEquiv_fromSingleMk (n : ℤ) (V : Opens T)
    (g : freeOn R U ⟶ (openDirectImage V).obj ((SheafOfModules.restrictScalars φ).obj (I.X n))) :
    freeCochainEquiv I U n V (HomComplex.Cochain.fromSingleMk (K := target φ I V) g (zero_add n)) =
      restrictSection (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V ≤ V ⊓ U)
        (show (I.X n).val.obj (op (V ⊓ U)) from g.val.app (op U) (freeOnSection R U)) := by
  rw [app_freeOnSection]
  exact congrArg (fun g' => infCommSections U (I.X n) V (freeOnEquiv U _ g'))
    (HomComplex.Cochain.fromSingleEquiv_fromSingleMk (K := target φ I V) g (zero_add n))

theorem freeCochainEquiv_smul (n : ℤ) (V : Opens T) (P : S.obj.obj (op V))
    (z : Sections I (freeComplex (R := R) U) n φ V) :
    freeCochainEquiv I U n V
        (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I V P)) (add_zero n)) =
      (ψ.hom.app (op (U ⊓ V)) (S.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op P) •
        freeCochainEquiv I U n V z : (I.X n).val.obj (op (U ⊓ V))) := by
  obtain ⟨g, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (freeCochainEquiv I U n V) (HomComplex.Cochain.fromSingleMk_postcomp g
    (zero_add n) (targetAction hcomm I V P)).symm).trans
      (freeCochainEquiv_fromSingleMk I U n V _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : (I.X n).val.obj (op (U ⊓ V)) =>
    ψ.hom.app (op (U ⊓ V)) (S.obj.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op P) • t)
    (freeCochainEquiv_fromSingleMk I U n V g)).symm
  refine (map_smul_action (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V ≤ V ⊓ U) _
    (show (I.X n).val.obj (op (V ⊓ U)) from g.val.app (op U) (freeOnSection R U))).trans ?_
  exact congrArg (fun s : S.obj.obj (op (U ⊓ V)) => ψ.hom.app (op (U ⊓ V)) s •
      restrictSection (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V ≤ V ⊓ U)
        (show (I.X n).val.obj (op (V ⊓ U)) from g.val.app (op U) (freeOnSection R U)))
    (map_map_operators _ _ P)

theorem freeCochainEquiv_restrict (n : ℤ) {V V' : Opens T} (h : V' ≤ V)
    (z : Sections I (freeComplex (R := R) U) n φ V) :
    freeCochainEquiv I U n V' (restrictCochain I (freeComplex U) n h z) =
      restrictSection (I.X n) (inf_le_inf_left U h) (freeCochainEquiv I U n V z) := by
  obtain ⟨g, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (freeCochainEquiv I U n V') (HomComplex.Cochain.fromSingleMk_postcomp g
    (zero_add n) (targetRestrict φ I h)).symm).trans
      (freeCochainEquiv_fromSingleMk I U n V' _)).trans ?_
  refine Eq.trans ?_ (congrArg (restrictSection (I.X n) (inf_le_inf_left U h))
    (freeCochainEquiv_fromSingleMk I U n V g)).symm
  let a : (I.X n).val.obj (op (V ⊓ U)) := g.val.app (op U) (freeOnSection R U)
  change restrictSection (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V' ≤ V' ⊓ U)
      (restrictSection (I.X n) (inf_le_inf_right U h) a) =
    restrictSection (I.X n) (inf_le_inf_left U h)
      (restrictSection (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V ≤ V ⊓ U) a)
  rw [restrictSection_restrictSection, restrictSection_restrictSection]

theorem freeCochainEquiv_δ (n : ℤ) (V : Opens T)
    (z : Sections I (freeComplex (R := R) U) n φ V) :
    freeCochainEquiv I U (n + 1) V (HomComplex.δ n (n + 1) z) =
      (I.d n (n + 1)).val.app (op (U ⊓ V)) (freeCochainEquiv I U n V z) := by
  obtain ⟨g, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (freeCochainEquiv I U (n + 1) V) (HomComplex.Cochain.δ_fromSingleMk g
    (zero_add n) (n + 1) (n + 1) (zero_add (n + 1)))).trans
      (freeCochainEquiv_fromSingleMk I U (n + 1) V _)).trans ?_
  refine Eq.trans ?_ (congrArg ((I.d n (n + 1)).val.app (op (U ⊓ V)))
    (freeCochainEquiv_fromSingleMk I U n V g)).symm
  exact restrictSection_app (I.d n (n + 1)) _
    (show (I.X n).val.obj (op (V ⊓ U)) from g.val.app (op U) (freeOnSection R U))

/-- On each open the comparison is linear for the second action. -/
def freeLinearEquiv (n : ℤ) (V : (Opens T)ᵒᵖ) :
    (cochainObj hcomm I (freeComplex U) n).obj V ≃ₗ[S.obj.obj V]
      ((openDirectImage U).obj ((SheafOfModules.restrictScalars ψ).obj (I.X n))).val.obj V where
  toFun := fun (z : Sections I (freeComplex (R := R) U) n φ V.unop) =>
    freeCochainEquiv I U n V.unop z
  invFun := fun (t : (I.X n).val.obj (op (U ⊓ V.unop))) =>
    (freeCochainEquiv I U n V.unop).symm t
  left_inv := fun (z : Sections I (freeComplex (R := R) U) n φ V.unop) =>
    (freeCochainEquiv I U n V.unop).left_inv z
  right_inv := fun (t : (I.X n).val.obj (op (U ⊓ V.unop))) =>
    (freeCochainEquiv I U n V.unop).right_inv t
  map_add' := fun (z z' : Sections I (freeComplex (R := R) U) n φ V.unop) =>
    (freeCochainEquiv I U n V.unop).map_add z z'
  map_smul' := fun P (z : Sections I (freeComplex (R := R) U) n φ V.unop) =>
    freeCochainEquiv_smul hcomm I U n V.unop P z

/-- In each degree the homomorphisms out of the free module on `U` are the target on `U`. -/
def freeCochainIso (n : ℤ) :
    cochainSheaf hcomm I (freeComplex U) n ≅ (target ψ I U).X n :=
  (SheafOfModules.fullyFaithfulForget S).preimageIso <|
    PresheafOfModules.isoMk
      (fun V => (freeLinearEquiv hcomm I U n V).toModuleIso)
      fun _ _ i => ModuleCat.hom_ext (LinearMap.ext fun z =>
        freeCochainEquiv_restrict I U n i.unop.le z)

/-- The complex of homomorphisms out of the free module on `U` is the direct image of the target
from `U` with the second action. -/
def freeOnIso : complex hcomm I (freeComplex U) ≅ target ψ I U :=
  HomologicalComplex.Hom.isoOfComponents (freeCochainIso hcomm I U) fun n m hnm => by
    obtain rfl : n + 1 = m := hnm
    exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext
      (LinearMap.ext fun (z : Sections I (freeComplex (R := R) U) n φ V.unop) =>
        (freeCochainEquiv_δ I U n V.unop z).symm))

/-- Right multiplication of the generator is the first action on the target. -/
theorem complexMap_generatorMul_freeOnIso (a : R.obj.obj (op U)) :
    complexMap hcomm I ((CochainComplex.singleFunctor _ 0).map (generatorMul U a)) ≫
        (freeOnIso hcomm I U).hom =
      (freeOnIso hcomm I U).hom ≫ targetAction (fun V s r => (hcomm V r s).symm) I U a := by
  refine HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext
      fun (z : Sections I (freeComplex (R := R) U) n φ V.unop) => ?_))
  obtain ⟨g, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (freeCochainEquiv I U n V.unop) (HomComplex.Cochain.fromSingleMk_precomp
    (generatorMul U a) g (zero_add n)).symm).trans
      (freeCochainEquiv_fromSingleMk I U n V.unop _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : (I.X n).val.obj (op (U ⊓ V.unop)) =>
    φ.hom.app _ (R.obj.map (homOfLE (inf_le_left : U ⊓ V.unop ≤ U)).op a) • t)
    (freeCochainEquiv_fromSingleMk I U n V.unop g)).symm
  have e : (g.val.app (op U) ((generatorMul U a).val.app (op U) (freeOnSection R U)) :
      (I.X n).val.obj (op (V.unop ⊓ U))) =
      φ.hom.app _ (R.obj.map (homOfLE (inf_le_right : V.unop ⊓ U ≤ U)).op a) •
        (show (I.X n).val.obj (op (V.unop ⊓ U)) from g.val.app (op U) (freeOnSection R U)) := by
    rw [generatorMul, sectionHom_app]
    exact (g.val.app (op U)).hom.map_smul a (freeOnSection R U)
  refine (congrArg (restrictSection (I.X n)
    (le_inf inf_le_right inf_le_left : U ⊓ V.unop ≤ V.unop ⊓ U)) e).trans ?_
  refine (map_smul_action (ψ := φ) (I.X n) (le_inf inf_le_right inf_le_left) _ _).trans ?_
  exact congrArg (fun s : R.obj.obj (op (U ⊓ V.unop)) => φ.hom.app (op (U ⊓ V.unop)) s •
      restrictSection (I.X n) (le_inf inf_le_right inf_le_left : U ⊓ V.unop ≤ V.unop ⊓ U)
        (show (I.X n).val.obj (op (V.unop ⊓ U)) from g.val.app (op U) (freeOnSection R U)))
    (map_map_operators _ _ a)

end ClassicalLanglands.SheafHomComplex

end
