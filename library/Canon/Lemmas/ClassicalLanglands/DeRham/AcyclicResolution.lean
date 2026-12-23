import Canon.ClassicalLanglands.DeRhamCohomology
import Canon.Lemmas.Algebra.Homology.KInjectiveQuasiIso
import Canon.Lemmas.Algebra.Homology.TotalColumns
import Canon.Lemmas.Algebra.Homology.Totalisation
import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.CategoryTheory.ExtResolutionHomology
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.DeRham.DeRhamFunctor
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# De Rham cohomology from a resolution with acyclic forms

Let `C` be a bounded below resolution of `O_X` by `D_X`-modules whose sheaves of forms have no
higher cohomology. Then `Ext^m(O_X, O_X)` is the `m`-th homology of the total complex of the
global forms with values in `C`: an injective resolution receives a map from `C`, the two have the
same sections of forms in each degree, and on the injective one the forms resolve the maps out of
`O_X`.

## Main results

* `ClassicalLanglands.globalDeRham`: the total complex of global forms.
* `ClassicalLanglands.nonempty_ext_linearEquiv_homology`: the comparison.
-/

universe w u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
open CategoryTheory.Abelian

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The total complex of the global forms with values in a complex of `D_X`-modules. -/
abbrev globalDeRham :
    CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ ⥤
      CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℤ :=
  HomologicalComplex₂.totalisation (formsFunctorInt X)

variable {X}

/-- The sheaves of forms with values in the terms of a complex have no higher cohomology. -/
def HasAcyclicForms (C : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    Prop :=
  ∀ (j : ℕ) (n : ℤ),
    ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj (C.X n))).IsAcyclicOn ⊤

variable [CharZero k] [Smooth X.hom]
  {C L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}

/-- Complexes of injective modules have acyclic forms. -/
theorem hasAcyclicForms_of_injective (hL : ∀ n, Injective (L.X n)) : HasAcyclicForms L := fun _ n =>
  (isFlasque_relativeForms
    (haveI := hL n; isFlasque_forgetAction_of_injective (L.X n))).isAcyclicOn ⊤

/-- The global forms of one degree carry quasi-isomorphisms of complexes with acyclic forms to
quasi-isomorphisms. -/
theorem quasiIso_globalForms_map (φ : C ⟶ L) [QuasiIso φ] [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hC : HasAcyclicForms C) (hL : HasAcyclicForms L) (j : ℕ) :
    QuasiIso (((globalForms X j).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
  have : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have : (forgetAction X ⋙ relativeForms (𝟙 X) j).PreservesHomology :=
    haveI := preservesHomology_relativeForms_id (X := X) (i := j)
    Functor.preservesHomology_comp _ _
  let G := forgetAction X ⋙ relativeForms (𝟙 X) j
  have := Scheme.Modules.sectionsFunctor_additive (A := CommRingCat.of k) (structureMap X)
  have := Scheme.Modules.sectionsFunctor_preservesFiniteLimits (A := CommRingCat.of k)
    (structureMap X)
  exact (Scheme.Modules.isAcyclicClass_isAcyclicOn_top
    (A := CommRingCat.of k) (structureMap X)).quasiIso_map
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) 0 0 (hC j) (hL j)

/-- The total complex of global forms carries quasi-isomorphisms of bounded below complexes with
acyclic forms to quasi-isomorphisms. -/
theorem quasiIso_globalDeRham_map (φ : C ⟶ L) [QuasiIso φ] [C.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hC : HasAcyclicForms C) (hL : HasAcyclicForms L) : QuasiIso ((globalDeRham X).map φ) := by
  let Φ := formsFunctorInt X
  let ψ := (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map φ
  have hzero : ∀ (M : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
      [M.IsStrictlyGE 0] (p q : ℤ), q < 0 →
      IsZero (((HomologicalComplex₂.flip
        ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).X p).X q) :=
    fun M _ p q hq => (HomologicalComplex.eval _ (ComplexShape.up ℤ) p).map_isZero
      (Φ.map_isZero (M.isZero_of_isStrictlyGE 0 q hq))
  have hflip : QuasiIso (HomologicalComplex₂.total.map (HomologicalComplex₂.flipMap ψ)
      (ComplexShape.up ℤ)) := by
    refine HomologicalComplex₂.quasiIso_total_map_of_columns_bounded_below _ 0 (hzero C) (hzero L)
      fun q => ?_
    change QuasiIso (((Φ ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) q).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)
    rcases lt_or_ge q 0 with hq | hq
    · refine ⟨fun n => ?_⟩
      rw [quasiIsoAt_iff_exactAt]
      all_goals exact ShortComplex.exact_of_isZero_X₂ _ (isZero_formsFunctorInt_X X _ hq)
    · lift q to ℕ using hq
      have := quasiIso_globalForms_map φ hC hL q
      let e := NatIso.mapHomologicalComplex (formsFunctorIntEvalIso X q) (ComplexShape.up ℤ)
      exact (quasiIso_iff_of_arrow_mk_iso _ _
        (Arrow.isoMk (e.app C) (e.app L) (e.hom.naturality φ).symm)).2 this
  change QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.up ℤ))
  rw [show HomologicalComplex₂.total.map ψ (ComplexShape.up ℤ) =
      (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ)).inv ≫
      HomologicalComplex₂.total.map (HomologicalComplex₂.flipMap ψ) (ComplexShape.up ℤ) ≫
        (HomologicalComplex₂.totalFlipIso _ (ComplexShape.up ℤ)).hom by
    rw [HomologicalComplex₂.totalFlipIso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

/-- On a bounded below complex of injective modules the augmentation by the maps out of `O_X`
totalises to a quasi-isomorphism. -/
theorem quasiIso_totalisationMap_homToFormsFunctor (hL : ∀ n, Injective (L.X n)) :
    QuasiIso ((HomologicalComplex₂.totalisationMap (homToFormsFunctor X)).app L) :=
  HomologicalComplex₂.quasiIso_total_map_of_columns_bounded_below _ 0
    (fun _ q hq => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ q hq.ne)
    (fun _ _ hq => isZero_formsFunctorInt_X X _ hq)
    fun p => haveI := hL p; quasiIso_homToFormsFunctor (L.X p)

attribute [local instance] hasExt_differentialOperatorSheaf

/-- **De Rham cohomology is computed by the global forms with values in a resolution with acyclic
forms.** -/
theorem nonempty_ext_linearEquiv_homology [C.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor _ 0).obj (structureModule X) ⟶ C) [QuasiIso ι]
    (hC : HasAcyclicForms C) (m : ℕ) :
    Nonempty (Ext (structureModule X) (structureModule X) m ≃ₗ[k]
      ((globalDeRham X).obj C).homology (m : ℤ)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf X))
  have := SheafOfModules.isGrothendieckAbelian.{u} (differentialOperatorSheaf X)
  let R : InjectiveResolution (structureModule X) := InjectiveResolution.of _
  have := CochainComplex.isKInjective_of_injective R.cochainComplex 0
  obtain ⟨φ, hφ⟩ := CochainComplex.exists_quasiIso_of_isKInjective ι R.ι'
  have h₁ := quasiIso_globalDeRham_map φ hC (hasAcyclicForms_of_injective fun _ => inferInstance)
  have h₂ := quasiIso_totalisationMap_homToFormsFunctor (L := R.cochainComplex)
    fun _ => inferInstance
  obtain ⟨e, he⟩ := R.exists_homologyExtEquiv k (X := structureModule X) m
  let F := (linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
    (op (structureModule X))
  let i₁ : (R.homComplex k (structureModule X)).homology m ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology (m : ℤ) :=
    (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl).symm ≪≫
      (HomologicalComplex.homologyMapIso (HomologicalComplex.mapExtendIso F R.cocomplex
        ComplexShape.embeddingUpNat) _).symm
  let i₂ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj R.cochainComplex).homology (m : ℤ) ≅
      ((globalDeRham X).obj C).homology (m : ℤ) :=
    (HomologicalComplex.homologyMapIso
      ((HomologicalComplex₂.totalisationSingleIso F).app R.cochainComplex) _).symm ≪≫
    isoOfQuasiIsoAt ((HomologicalComplex₂.totalisationMap (homToFormsFunctor X)).app
      R.cochainComplex) _ ≪≫ (isoOfQuasiIsoAt ((globalDeRham X).map φ) _).symm
  exact ⟨(LinearEquiv.ofBijective e he).symm ≪≫ₗ (i₁ ≪≫ i₂).toLinearEquiv⟩

end ClassicalLanglands

end
