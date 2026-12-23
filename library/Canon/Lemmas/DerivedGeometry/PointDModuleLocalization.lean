import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.DerivedGeometry.EmptyFamilyComparison
import Canon.Lemmas.DerivedGeometry.EmptySchemeTuples
import Canon.Lemmas.InfinityCat.EquivalentOverSelf

/-!
# Complexes of D-modules localised to a point

The complexes of quasi-coherent D-modules have a zero complex, so inverting the maps out of it
collapses them to a point, such as the D-modules on a prestack without points.  At all maps this
always happens; at the quasi-isomorphisms it happens on schemes without points.

## Main results

* `DerivedGeometry.PointDModules.isLocalization_toPoint`
* `DerivedGeometry.PointDModules.toAllComplexes`, `DerivedGeometry.PointDModules.singleFibre`,
  `DerivedGeometry.PointDModules.compatible_toPoint`.
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat AlgebraicGeometry

namespace DerivedGeometry.PointDModules

open scoped ZeroObject

variable {k : Type u} [CommRing k]

/-- A category with an initial object localises to a point at any class holding the maps out of
it. -/
theorem isLocalization_toPoint {A : Type (u + 1)} [Category.{u} A] {B : SSet.{u + 1}}
    [Quasicategory B] (hB : ∀ d, Subsingleton (B.obj d)) (b : B _⦋0⦌) (z : A) (hz : IsInitial z)
    (W : Set ((nerve A) _⦋1⦌)) (hW : ∀ a, ComposableArrows.mk₁ (hz.to a) ∈ W)
    (L : nerve A ⟶ B) : InfinityCat.IsLocalization L W := by
  refine isLocalization_of_isLocalizationAt_mem (SSet.isLocalizationAt_of_retraction L
    (SSet.const (nerveEquiv.symm z)) (SSet.hom_eq_of_subsingleton hB _ _) (fun e _ => ?_)
    (nerveHomotopy (J := A) (F := (Functor.const A).obj z) (F' := 𝟭 A)
      { app := fun a => hz.to a, naturality := fun _ _ _ => hz.hom_ext _ _ }) ?_ ?_ fun a => ?_)
  · rw [(hB _).elim (L.app _ e) (B.σ 0 b)]
    exact ⟨(⟨Edge.id b, Edge.CompStruct.idComp _, Edge.CompStruct.idComp _⟩ :
      (Edge.id b).InvStruct).ofEq rfl⟩
  · exact ((ι₀_nerveHomotopy _).trans (nerveMap_const z)).trans (SSet.comp_const L _).symm
  · exact (ι₁_nerveHomotopy _).trans rfl
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
    rw [component_nerveHomotopy]
    exact hW a

variable (X : Over (Spec (CommRingCat.of k)))

/-- A K-flat complex of D-modules has quasi-coherent terms. -/
def toAllComplexes :
    (isKFlatDModuleComplex X).FullSubcategory ⥤ CochainComplex (DModule X) ℤ where
  obj K :=
    { X := fun n => ⟨K.obj.X n, K.property.1 n⟩
      d := fun i j => ObjectProperty.homMk (K.obj.d i j)
      shape := fun i j h => ObjectProperty.hom_ext _ (K.obj.shape i j h)
      d_comp_d' := fun i j l _ _ => ObjectProperty.hom_ext _ (K.obj.d_comp_d i j l) }
  map φ :=
    { f := fun n => ObjectProperty.homMk (φ.hom.f n)
      comm' := fun i j _ => ObjectProperty.hom_ext _ (φ.hom.comm i j) }

/-- Followed by the inclusion in all sheaves of D-modules it is the inclusion. -/
def toAllComplexesIso :
    toAllComplexes X ⋙ (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (isKFlatDModuleComplex X).ι :=
  NatIso.ofComponents fun K => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    fun i j _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- The zero sheaf is quasi-coherent. -/
theorem isQuasicoherentDModule_zero :
    isQuasicoherentDModule X (0 : SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  (Scheme.Modules.qcProp X.left).prop_of_isZero ((forgetAction X).map_isZero (isZero_zero _))

/-- The zero complex. -/
def zeroComplex : CochainComplex (DModule X) ℤ where
  X _ := ⟨0, isQuasicoherentDModule_zero X⟩
  d _ _ := ObjectProperty.homMk 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := ObjectProperty.hom_ext _ (Limits.zero_comp)

/-- It is initial. -/
def isInitialZeroComplex : IsInitial (zeroComplex X) :=
  IsInitial.ofUniqueHom
    (fun _ => { f := fun _ => ObjectProperty.homMk 0
                comm' := fun _ _ _ => ObjectProperty.hom_ext _ (by exact (isZero_zero _).eq_of_src _ _) })
    fun _ _ => HomologicalComplex.hom_ext _ _ fun _ =>
      ObjectProperty.hom_ext _ ((isZero_zero _).eq_of_src _ _)

/-- Its homology vanishes. -/
theorem isZero_homology_zeroComplex (n : ℤ) :
    IsZero ((((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (zeroComplex X)).homology n) :=
  (HomologicalComplex.ExactAt.of_isZero (isZero_zero _)).isZero_homology

/-- On a scheme without points every map of complexes is a quasi-isomorphism. -/
theorem quasiIso_of_isEmpty [IsEmpty X.left] {K L : CochainComplex (DModule X) ℤ} (φ : K ⟶ L) :
    QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ) := by
  have hzero : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf X), IsZero M :=
    fun M => (IsZero.iff_id_eq_zero M).2 (SheafOfModules.hom_ext
      (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun z =>
        (EmptySchemeTuples.subsingleton_sections ((forgetAction X).obj M) U.unop).elim _ _)))
  have : ∀ n, IsIso ((((isQuasicoherentDModule X).ι.mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ).f n) := fun n => (hzero _).isIso (hzero _) _
  have := HomologicalComplex.Hom.isIso_of_components
    (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
  infer_instance

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (X₀ : P.FullSubcategory)

/-- A complex as a tuple of length one, as simplices over its scheme. -/
def singleFibre : nerve (isKFlatDModuleComplex X₀.obj).FullSubcategory ⟶
    (operatorFibre (DModuleTuple.proj (P := P)) X₀ : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (DModuleTuple.single X₀)) (InfinityCat.range_le_fibre _ _ _
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
      (CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq rfl) : _ =
        ((Functor.const _).obj (op X₀) : ComposableArrows P.FullSubcategoryᵒᵖ d.unop.len)).trans
          (const_app_nerve (op X₀) d x).symm)))

variable [Algebra ℚ k] {Y : Prestack k} (hY : ∀ d, IsEmpty (Y.points.obj d))

omit [Algebra ℚ k] in
/-- The lengths of tuples of length one. -/
theorem singleFibre_toNFin :
    singleFibre X₀ ≫ (operatorFibre DModuleTuple.proj X₀).ι ≫ operatorToNFin DModuleTuple.proj =
      SSet.const (NFin.pt.{u + 1} 1) := by
  rw [singleFibre, Subcomplex.lift_ι_assoc]
  exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

include hY in
/-- Into the D-modules on a prestack without points every functor on all complexes agrees, on
tuples of length one, with the tuples of sheaves of each length. -/
theorem compatible_toPoint (L : nerve (CochainComplex (DModule X₀.obj) ℤ) ⟶ Prestack.DMod Y) :
    nerveMap (toAllComplexes X₀.obj) ≫ L ≫ (Prestack.DMod Y).ι =
      singleFibre X₀ ≫ (operatorFibre DModuleTuple.proj X₀).ι ≫
        operatorToNFin DModuleTuple.proj ≫
          Prestack.tensorOfEmpty (Prestack.isEmpty_points_deRham hY) := by
  refine hom_QCohTensor_ext_of_isEmpty (Prestack.isEmpty_points_deRham hY) ?_
  simp only [Category.assoc, tensorOfEmpty_proj, Category.comp_id]
  rw [singleFibre_toNFin]
  exact (congrArg (_ ≫ ·) ((congrArg (L ≫ ·) (InfinityCat.fibre_ι_comp _ _)).trans
    (SSet.comp_const _ _))).trans (SSet.comp_const _ _)

include hY in
/-- The D-modules on a prestack without points are a point. -/
theorem quasicategory_dmod : Quasicategory (Prestack.DMod Y : SSet.{u + 1}) :=
  have := Prestack.isIso_qcohProj_of_isEmpty (k := k) (Prestack.isEmpty_points_deRham hY)
  quasicategory_fibre (Prestack.qcohProj (Prestack.deRham Y)) _

end DerivedGeometry.PointDModules

end
