import Canon.Lemmas.ClassicalLanglands.Coherent.Cohomology.FlasqueResolution
import Canon.Lemmas.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.ClassicalLanglands.DeRham.GlobalForms
import Canon.Lemmas.ClassicalLanglands.DModule.Exact

/-!
# Global forms on an injective resolution of a D-module

For an injective resolution `I` of a left D-module `M` the complex of global `j`-forms with values
in `I` computes the cohomology of the `j`-forms with values in `M`, since it consists of the
sections of a flasque resolution, and the complexes of closed forms fit in short exact sequences
with these, by the exactness of closed forms with values in injective D-modules.

## Main results

* `ClassicalLanglands.closedFormsSequence_shortExact`.
* `ClassicalLanglands.finite_homology_formsComplex`, `isZero_homology_formsComplex`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
  (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

/-- A composite of functors preserving homology preserves homology. -/
theorem preservesHomology_comp [F.PreservesHomology] [G.PreservesHomology] :
    (F ⋙ G).PreservesHomology :=
  preservesHomology_of_map_exact _ fun _ hS => (hS.map F).map G

end CategoryTheory.Functor

namespace CategoryTheory.InjectiveResolution

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of k))
  {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] {M : C} (I : InjectiveResolution M)
  {F : C ⥤ Y.Modules} [F.Additive] [F.PreservesHomology]
  {H : C ⥤ ModuleCat.{u} (CommRingCat.of k)} [H.PreservesZeroMorphisms]
  (hH : F ⋙ Scheme.Modules.sectionsFunctor (A := CommRingCat.of k) f = H)
  {K : CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℕ}
  (hK : K = (H.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)
  (hI : ∀ n, (F.obj (I.cocomplex.X n)).IsFlasque)

/-- The image of an injective resolution under an exact functor, as a map from the image of the
object. -/
def mapι : (CochainComplex.single₀ Y.Modules).obj (F.obj M) ⟶
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).app M).inv ≫
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).map I.ι

instance [CategoryWithHomology C] : QuasiIso (I.mapι (F := F)) := by
  unfold mapι
  infer_instance

include hH hK hI in
/-- The sections of a flasque image of an injective resolution, on a proper scheme, have finite
homology when the image of the object is coherent. -/
theorem finite_homology_map [IsProper f] [CategoryWithHomology C]
    (hM : Scheme.Modules.coherent (F.obj M)) (m : ℕ) :
    Module.Finite (CommRingCat.of k) (K.homology m) := by
  subst hH hK
  exact Scheme.Modules.finite_homology_of_flasque_resolution (A := CommRingCat.of k) f I.mapι hI
    hM m

include hH hK hI in
/-- They have no homology in the positive degrees in which the image of the object has no
cohomology. -/
theorem isZero_homology_map [CategoryWithHomology C] {m : ℕ}
    (h : ∀ α : Scheme.Modules.openCohomology (⊤ : Y.Opens) (F.obj M) (m + 1), α = 0) :
    IsZero (K.homology (m + 1)) := by
  subst hH hK
  exact Scheme.Modules.isZero_homology_of_openCohomology_eq_zero (A := CommRingCat.of k) f I.mapι
    hI h

end CategoryTheory.InjectiveResolution

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (I : InjectiveResolution M) (j : ℕ)

/-- The complex of global `j`-forms with values in a resolution. -/
abbrev formsComplex : CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℕ :=
  ((globalForms X j).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- The de Rham differential between the complexes of forms. -/
abbrev formsComplexD : formsComplex I j ⟶ formsComplex I (j + 1) :=
  (NatTrans.mapHomologicalComplex (globalFormsD X j) (ComplexShape.up ℕ)).app I.cocomplex

/-- The complex of forms, unfolded. The equation holds already between the functions, which is
quick to check. -/
theorem formsComplex_eq : formsComplex I j =
    ((globalForms X j).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex :=
  congrFun (congrFun (show @formsComplex k _ X M = fun I j =>
    ((globalForms X j).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex from rfl) I) j

theorem formsComplexD_comp : formsComplexD I j ≫ formsComplexD I (j + 1) = 0 :=
  HomologicalComplex.hom_ext _ _ fun n =>
    congr_app (globalFormsD_comp (X := X) j) (I.cocomplex.X n)

/-- The complex of closed global `j`-forms with values in a resolution. -/
def closedFormsComplex : CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℕ :=
  kernel (formsComplexD I j)

/-- The inclusion of the closed forms. -/
def closedFormsι : closedFormsComplex I j ⟶ formsComplex I j := kernel.ι _

instance : Mono (closedFormsι I j) := inferInstanceAs (Mono (kernel.ι _))

/-- The differential, onto the closed forms. -/
def toClosedForms : formsComplex I j ⟶ closedFormsComplex I (j + 1) :=
  kernel.lift _ (formsComplexD I j) (formsComplexD_comp I j)

theorem toClosedForms_ι : toClosedForms I j ≫ closedFormsι I (j + 1) = formsComplexD I j :=
  kernel.lift_ι _ _ _

/-- Closed `j`-forms, all `j`-forms, closed `j + 1`-forms. -/
abbrev closedFormsSequence :
    ShortComplex (CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℕ) :=
  ShortComplex.mk (closedFormsι I j) (toClosedForms I j) (by
    rw [← cancel_mono (closedFormsι I (j + 1)), Category.assoc, toClosedForms_ι, zero_comp]
    exact kernel.condition _)

variable [CharZero k] [Smooth X.hom]

/-- Closed forms of positive degree are exact, so the sequence is short exact. -/
theorem closedFormsSequence_shortExact : (closedFormsSequence I j).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T} g hg =>
    ⟨kernel.lift _ g (by
      have := hg =≫ closedFormsι I (j + 1)
      rwa [zero_comp, Category.assoc, toClosedForms_ι] at this), kernel.lift_ι _ _ _⟩)
  epi_g := by
    have : ∀ n, Epi ((toClosedForms I j).f n) := fun n =>
      (ModuleCat.epi_iff_surjective _).2 fun z => by
        obtain ⟨ξ, hξ⟩ := exists_globalFormsD_eq (I.cocomplex.X n) j
          ((closedFormsι I (j + 1)).f n z) (ConcreteCategory.congr_hom
            (HomologicalComplex.congr_hom (kernel.condition (formsComplexD I (j + 1))) n) z)
        exact ⟨ξ, (ModuleCat.mono_iff_injective ((closedFormsι I (j + 1)).f n)).1 inferInstance
          ((ConcreteCategory.congr_hom
            (HomologicalComplex.congr_hom (toClosedForms_ι I j) n) ξ).trans hξ)⟩
    exact HomologicalComplex.epi_of_epi_f _ this

omit [CharZero k] [Smooth X.hom] in
/-- `O_X` is coherent. -/
theorem coherent_forgetAction_structureModule :
    Scheme.Modules.coherent ((forgetAction X).obj (structureModule X)) :=
  ObjectProperty.prop_of_iso Scheme.Modules.coherent (forgetActionStructureModuleIso X).symm
    ⟨unit_isQuasicoherent X, fun U _ => inferInstanceAs (Module.Finite Γ(X.left, U) Γ(X.left, U))⟩

/-- Taking forms with values in the underlying module preserves homology. -/
theorem preservesHomology_forgetAction_relativeForms :
    (forgetAction X ⋙ relativeForms (𝟙 X) j).PreservesHomology := by
  have : (forgetAction X).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  have := preservesHomology_relativeForms_id (X := X) (i := j)
  exact CategoryTheory.Functor.preservesHomology_comp _ _

/-- The global forms on the resolution have no homology in the positive degrees in which the forms
with values in the module have no cohomology. -/
theorem isZero_homology_formsComplex {m : ℕ}
    (h : ∀ α : Scheme.Modules.openCohomology (⊤ : X.left.Opens)
      ((relativeForms (𝟙 X) j).obj ((forgetAction X).obj M)) (m + 1), α = 0) :
    IsZero ((formsComplex I j).homology (m + 1)) :=
  have := preservesHomology_forgetAction_relativeForms (X := X) j
  I.isZero_homology_map (structureMap X) (F := forgetAction X ⋙ relativeForms (𝟙 X) j)
    (H := globalForms X j) (Functor.assoc _ _ _) (formsComplex_eq I j)
    (fun n => isFlasque_relativeForms (isFlasque_forgetAction_of_injective (I.cocomplex.X n))) h

/-- On a proper scheme the global forms on a resolution of `O_X` have finite homology. -/
theorem finite_homology_formsComplex [IsProper X.hom]
    (I : InjectiveResolution (structureModule X)) (j m : ℕ) :
    Module.Finite (CommRingCat.of k) ((formsComplex I j).homology m) :=
  have := preservesHomology_forgetAction_relativeForms (X := X) j
  I.finite_homology_map (structureMap X) (F := forgetAction X ⋙ relativeForms (𝟙 X) j)
    (H := globalForms X j) (Functor.assoc _ _ _) (formsComplex_eq I j)
    (fun n => isFlasque_relativeForms (isFlasque_forgetAction_of_injective (I.cocomplex.X n)))
    (coherent_relativeForms coherent_forgetAction_structureModule) m

end ClassicalLanglands

end
