/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.SheafHomComplex
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

/-!
# Homomorphisms out of the free module of rank one

The complex of sheaves of homomorphisms out of the sheaf of rings in degree zero is the target
complex, with the second action.

## Main results

* `ClassicalLanglands.SheafHomComplex.unitIso`.
* `ClassicalLanglands.SheafHomComplex.unitHomologyIso`: its homology, when the target resolves a
  complex with zero differential.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- A section over `U`, as a map from the free module of rank one to the direct image from `U`. -/
def unitHomOfSection {M : SheafOfModules.{u} R} (U : Opens T) (t : M.val.obj (op U)) :
    SheafOfModules.unit R ⟶ (openDirectImage U).obj M :=
  ((openDirectImage U).obj M).unitHomEquiv.symm
    ⟨fun W => restrictSection M (inf_le_left : U ⊓ W.unop ≤ U) t,
      fun {W W'} i => restrictSection_restrictSection M _ _ t⟩

/-- Maps from the free module of rank one to the direct image from `U` are sections over `U`. -/
def unitSectionEquiv (M : SheafOfModules.{u} R) (U : Opens T) :
    (SheafOfModules.unit R ⟶ (openDirectImage U).obj M) ≃+ M.val.obj (op U) where
  toFun f := restrictSection M (le_inf le_rfl le_rfl : U ≤ U ⊓ U)
    (f.val.app (op U) (1 : R.obj.obj (op U)))
  invFun t := unitHomOfSection U t
  left_inv f := by
    refine ((openDirectImage U).obj M).unitHomEquiv.injective ?_
    refine (Equiv.apply_symm_apply _ _).trans ?_
    refine Subtype.ext (funext fun W => ?_)
    obtain ⟨W⟩ := W
    have h₁ : (f.val.app (op (U ⊓ W)) (1 : R.obj.obj (op (U ⊓ W))) :
          M.val.obj (op (U ⊓ (U ⊓ W)))) =
        restrictSection M (inf_le_inf_left U (inf_le_left : U ⊓ W ≤ U))
          (f.val.app (op U) (1 : R.obj.obj (op U))) := by
      refine (congrArg (f.val.app (op (U ⊓ W))) (map_one (R.obj.map (homOfLE inf_le_left).op).hom).symm).trans ?_
      exact (restrictSection_app f (inf_le_left : U ⊓ W ≤ U) (1 : R.obj.obj (op U))).symm
    have h₂ : (f.val.app (op (U ⊓ W)) (1 : R.obj.obj (op (U ⊓ W))) :
          M.val.obj (op (U ⊓ (U ⊓ W)))) =
        restrictSection M (inf_le_inf_left U (inf_le_right : U ⊓ W ≤ W))
          (f.val.app (op W) (1 : R.obj.obj (op W))) := by
      refine (congrArg (f.val.app (op (U ⊓ W))) (map_one (R.obj.map (homOfLE inf_le_right).op).hom).symm).trans ?_
      exact (restrictSection_app f (inf_le_right : U ⊓ W ≤ W) (1 : R.obj.obj (op W))).symm
    have h := congrArg (restrictSection M (le_inf inf_le_left le_rfl : U ⊓ W ≤ U ⊓ (U ⊓ W)))
      (h₁.symm.trans h₂)
    exact (restrictSection_restrictSection M _ _ _).trans
      (((restrictSection_restrictSection M _ _ _).symm.trans
        (h.trans (restrictSection_restrictSection M _ _ _))).trans (restrictSection_self M _))
  right_inv t := by
    refine (congrArg (restrictSection M _) (congrArg
      (fun s : ((openDirectImage U).obj M).sections => (s.val (op U) : M.val.obj (op (U ⊓ U))))
      (Equiv.apply_symm_apply ((openDirectImage U).obj M).unitHomEquiv _))).trans ?_
    exact (restrictSection_restrictSection M _ _ t).trans (restrictSection_self M t)
  map_add' f g := map_add (restrictSection M _) _ _

theorem unitSectionEquiv_comp {M N : SheafOfModules.{u} R} {U : Opens T} (p : M ⟶ N)
    (f : SheafOfModules.unit R ⟶ (openDirectImage U).obj M) :
    unitSectionEquiv N U (f ≫ (openDirectImage U).map p) =
      p.val.app (op U) (unitSectionEquiv M U f) :=
  restrictSection_app p _ _

variable {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)

/-- The free module of rank one in degree zero. -/
abbrev unitComplex (R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    CochainComplex (SheafOfModules.{u} R) ℤ :=
  (CochainComplex.singleFunctor (SheafOfModules.{u} R) 0).obj (SheafOfModules.unit R)

/-- The cochains out of the free module of rank one are the sections of the target. -/
def unitCochainEquiv (n : ℤ) (U : Opens T) :
    Sections I (unitComplex R) n φ U ≃+ (I.X n).val.obj (op U) :=
  (HomComplex.Cochain.fromSingleEquiv (zero_add n)).trans
    (unitSectionEquiv ((SheafOfModules.restrictScalars φ).obj (I.X n)) U)

theorem unitCochainEquiv_fromSingleMk (n : ℤ) (U : Opens T)
    (f : SheafOfModules.unit R ⟶
      (openDirectImage U).obj ((SheafOfModules.restrictScalars φ).obj (I.X n))) :
    unitCochainEquiv I n U (HomComplex.Cochain.fromSingleMk (K := target φ I U) f (zero_add n)) =
      unitSectionEquiv ((SheafOfModules.restrictScalars φ).obj (I.X n)) U f :=
  congrArg (unitSectionEquiv ((SheafOfModules.restrictScalars φ).obj (I.X n)) U)
    (HomComplex.Cochain.fromSingleEquiv_fromSingleMk (K := target φ I U) f (zero_add n))

theorem unitCochainEquiv_smul (n : ℤ) (U : Opens T) (P : S.obj.obj (op U))
    (z : Sections I (unitComplex R) n φ U) :
    unitCochainEquiv I n U
        (z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U P)) (add_zero n)) =
      (ψ.hom.app (op U) P • unitCochainEquiv I n U z : (I.X n).val.obj (op U)) := by
  obtain ⟨f, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (unitCochainEquiv I n U) (HomComplex.Cochain.fromSingleMk_postcomp f
    (zero_add n) (targetAction hcomm I U P)).symm).trans
      (unitCochainEquiv_fromSingleMk I n U _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t : (I.X n).val.obj (op U) => ψ.hom.app (op U) P • t)
    (unitCochainEquiv_fromSingleMk I n U f)).symm
  refine (map_smul_action (I.X n) (le_inf le_rfl le_rfl : U ≤ U ⊓ U) _
    (show (I.X n).val.obj (op (U ⊓ U)) from f.val.app (op U) (1 : R.obj.obj (op U)))).trans ?_
  exact congrArg (fun s : S.obj.obj (op U) => ψ.hom.app (op U) s •
      (show (I.X n).val.obj (op U) from restrictSection (I.X n) (le_inf le_rfl le_rfl : U ≤ U ⊓ U)
        (show (I.X n).val.obj (op (U ⊓ U)) from f.val.app (op U) (1 : R.obj.obj (op U)))))
    ((map_map_operators _ _ P).trans (ConcreteCategory.congr_hom (S.obj.map_id (op U)) P))

theorem unitCochainEquiv_restrict (n : ℤ) {U U' : Opens T} (h : U' ≤ U)
    (z : Sections I (unitComplex R) n φ U) :
    unitCochainEquiv I n U' (restrictCochain I (unitComplex R) n h z) =
      restrictSection (I.X n) h (unitCochainEquiv I n U z) := by
  obtain ⟨f, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (unitCochainEquiv I n U') (HomComplex.Cochain.fromSingleMk_postcomp f
    (zero_add n) (targetRestrict φ I h)).symm).trans
      (unitCochainEquiv_fromSingleMk I n U' _)).trans ?_
  refine Eq.trans ?_ (congrArg (restrictSection (I.X n) h)
    (unitCochainEquiv_fromSingleMk I n U f)).symm
  let N : SheafOfModules.{u} R := (SheafOfModules.restrictScalars φ).obj (I.X n)
  let a : N.val.obj (op (U ⊓ U)) := f.val.app (op U) (1 : R.obj.obj (op U))
  let a' : N.val.obj (op (U ⊓ U')) := f.val.app (op U') (1 : R.obj.obj (op U'))
  have e : a' = restrictSection N (inf_le_inf_left U h) a :=
    (congrArg (f.val.app (op U')) (map_one (R.obj.map (homOfLE h).op).hom).symm).trans
      (restrictSection_app f h (1 : R.obj.obj (op U))).symm
  change restrictSection N (le_inf le_rfl le_rfl : U' ≤ U' ⊓ U')
      (restrictSection N (inf_le_inf_right U' h) a') =
    restrictSection N h (restrictSection N (le_inf le_rfl le_rfl : U ≤ U ⊓ U) a)
  rw [e, restrictSection_restrictSection, restrictSection_restrictSection,
    restrictSection_restrictSection]

theorem unitCochainEquiv_δ (n : ℤ) (U : Opens T) (z : Sections I (unitComplex R) n φ U) :
    unitCochainEquiv I (n + 1) U (HomComplex.δ n (n + 1) z) =
      (I.d n (n + 1)).val.app (op U) (unitCochainEquiv I n U z) := by
  obtain ⟨f, rfl⟩ := HomComplex.Cochain.fromSingleMk_surjective z n (zero_add n)
  refine ((congrArg (unitCochainEquiv I (n + 1) U) (HomComplex.Cochain.δ_fromSingleMk f
    (zero_add n) (n + 1) (n + 1) (zero_add (n + 1)))).trans
      (unitCochainEquiv_fromSingleMk I (n + 1) U _)).trans ?_
  refine Eq.trans ?_ (congrArg ((I.d n (n + 1)).val.app (op U))
    (unitCochainEquiv_fromSingleMk I n U f)).symm
  exact unitSectionEquiv_comp ((SheafOfModules.restrictScalars φ).map (I.d n (n + 1))) f

/-- On each open the comparison is linear for the second action. -/
def unitLinearEquiv (n : ℤ) (U : (Opens T)ᵒᵖ) :
    (cochainObj hcomm I (unitComplex R) n).obj U ≃ₗ[S.obj.obj U]
      ((SheafOfModules.restrictScalars ψ).obj (I.X n)).val.obj U where
  toFun := fun (z : Sections I (unitComplex R) n φ U.unop) => unitCochainEquiv I n U.unop z
  invFun := fun (t : (I.X n).val.obj (op U.unop)) => (unitCochainEquiv I n U.unop).symm t
  left_inv := fun (z : Sections I (unitComplex R) n φ U.unop) =>
    (unitCochainEquiv I n U.unop).left_inv z
  right_inv := fun (t : (I.X n).val.obj (op U.unop)) => (unitCochainEquiv I n U.unop).right_inv t
  map_add' := fun (z z' : Sections I (unitComplex R) n φ U.unop) =>
    (unitCochainEquiv I n U.unop).map_add z z'
  map_smul' := fun P (z : Sections I (unitComplex R) n φ U.unop) =>
    unitCochainEquiv_smul hcomm I n U.unop P z

/-- In each degree the homomorphisms out of the free module of rank one are the target. -/
def unitCochainIso (n : ℤ) :
    cochainSheaf hcomm I (unitComplex R) n ≅
      (SheafOfModules.restrictScalars ψ).obj (I.X n) :=
  (SheafOfModules.fullyFaithfulForget S).preimageIso <|
    PresheafOfModules.isoMk
      (fun U => (unitLinearEquiv hcomm I n U).toModuleIso)
      fun U V i => ModuleCat.hom_ext (LinearMap.ext fun z =>
        unitCochainEquiv_restrict I n i.unop.le z)

/-- The complex of homomorphisms out of the free module of rank one is the target complex with
the second action. -/
def unitIso : complex hcomm I (unitComplex R) ≅
    ((SheafOfModules.restrictScalars ψ).mapHomologicalComplex _).obj I :=
  HomologicalComplex.Hom.isoOfComponents (unitCochainIso hcomm I) fun n m hnm => by
    obtain rfl : n + 1 = m := hnm
    exact SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext
      (LinearMap.ext fun (z : Sections I (unitComplex R) n φ U.unop) =>
        (unitCochainEquiv_δ I n U.unop z).symm))

/-- Forgetting the action is exact. -/
theorem preservesHomology_toSheaf (A : Sheaf (Opens.grothendieckTopology T) RingCat.{u}) :
    (SheafOfModules.toSheaf.{u} A).PreservesHomology :=
  have : (SheafOfModules.toSheaf.{u} A).PreservesEpimorphisms :=
    ⟨fun g _ => AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map A g⟩
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- A functor keeps quasi-isomorphisms if its composite with a conservative exact one is exact. -/
theorem quasiIso_map_of_comp_eq {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C] [CategoryWithHomology A]
    [CategoryWithHomology B] [CategoryWithHomology C] {F : A ⥤ B} {G : B ⥤ C} {H : A ⥤ C}
    [F.Additive] [G.Additive] [H.Additive] (h : F ⋙ G = H) [G.PreservesHomology]
    [H.PreservesHomology] [G.ReflectsIsomorphisms] {K L : CochainComplex A ℤ} (η : K ⟶ L)
    [QuasiIso η] : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map η) := by
  subst h
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ G]
  exact (inferInstance : QuasiIso (((F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ)).map η))

/-- Restriction of scalars keeps quasi-isomorphisms. -/
theorem quasiIso_restrictScalars {B : CochainComplex (SheafOfModules.{u} E) ℤ} (η : B ⟶ I)
    [QuasiIso η] : QuasiIso (((SheafOfModules.restrictScalars.{u} ψ).mapHomologicalComplex
      (ComplexShape.up ℤ)).map η) := by
  have := preservesHomology_toSheaf E
  have := preservesHomology_toSheaf S
  exact quasiIso_map_of_comp_eq (G := SheafOfModules.toSheaf.{u} S)
    (H := SheafOfModules.toSheaf.{u} E) rfl η

/-- If the target resolves a complex with zero differential, the homology of the homomorphisms out
of the free module of rank one is that complex with the second action. -/
def unitHomologyIso {B : CochainComplex (SheafOfModules.{u} E) ℤ} (η : B ⟶ I) [QuasiIso η]
    (hB : ∀ i j, B.d i j = 0) (j : ℤ) :
    (complex hcomm I (unitComplex R)).homology j ≅
      (SheafOfModules.restrictScalars ψ).obj (B.X j) :=
  haveI : QuasiIso (((SheafOfModules.restrictScalars.{u} ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).map η) := quasiIso_restrictScalars (ψ := ψ) I η
  haveI : IsIso (HomologicalComplex.homologyMap (((SheafOfModules.restrictScalars.{u}
      ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map η) j) :=
    (quasiIsoAt_iff_isIso_homologyMap _ j).1 ((quasiIso_iff _).1 (quasiIso_restrictScalars (ψ := ψ) I η) j)
  let B' := ((SheafOfModules.restrictScalars.{u} ψ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj B
  have hd : ∀ i l, B'.d i l = 0 := fun i l =>
    (congrArg (SheafOfModules.restrictScalars.{u} ψ).map (hB i l)).trans (Functor.map_zero _ _ _)
  (HomologicalComplex.homologyFunctor _ _ j).mapIso (unitIso hcomm I) ≪≫
    (asIso (HomologicalComplex.homologyMap (((SheafOfModules.restrictScalars.{u}
      ψ).mapHomologicalComplex (ComplexShape.up ℤ)).map η) j)).symm ≪≫
    (ShortComplex.HomologyData.ofZeros (B'.sc j) (hd _ _) (hd _ _)).left.homologyIso

end ClassicalLanglands.SheafHomComplex

end
