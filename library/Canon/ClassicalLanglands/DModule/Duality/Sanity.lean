import Canon.ClassicalLanglands.DModule.Duality
import Canon.ClassicalLanglands.DModule.DualityTarget.Sanity
import Canon.ClassicalLanglands.DModule.Transpose.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.DualityConcentration
import Canon.Lemmas.ClassicalLanglands.DModule.PointFunctors
import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomPostcomp
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomUnit
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Iso
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicPoint
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Etale.Field

/-!
# Tests for duality of D-modules

The dual of `D_X` is `D_X ⊗ ω⁻¹` with its second action, in degree minus the dimension: on the
affine line it is non-zero in degree `-1` and in no other, so it is neither `D_X` in degree zero
nor shifted the other way.  On the rational point `D` is its own dual.  The dual of zero is zero,
and any other K-injective resolution of the bimodule gives the same functor up to isomorphism.  The
dual of a holonomic module lives in degree zero, and duality is an involution on coherent modules.

In a chart the dual of `D_X` is `D_X` in degree minus the dimension, so on `Spec ℂ` over `ℝ` it is
`D_X`.  The functions on a smooth variety are their own dual.
-/

namespace ClassicalLanglands.DualityTests

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry DerivedGeometry.DifferentialOperatorSheafTests
  Limits Opposite TopologicalSpace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- `D_X` in degree zero. -/
abbrev operatorsObject : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  DerivedCategory.Q.obj (SheafHomComplex.unitComplex (differentialOperatorSheaf X))

/-- The cohomology of the dual of `D_X` in degree `j`. -/
abbrev dualOperatorsHomology (j : ℤ) : SheafOfModules.{u} (differentialOperatorSheaf X) :=
  (DerivedCategory.homologyFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) j).obj
    ((duality X).obj (op (operatorsObject X)))

/-- The cohomology of the dual of `D_X` is the bimodule on its locus, with the second action. -/
def dualOperatorsHomologyIso (j : ℤ) : dualOperatorsHomology X j ≅
    (SheafOfModules.restrictScalars (secondFactor X)).obj ((dualityComplex X).X j) :=
  (DerivedCategory.homologyFunctor _ j).mapIso
      ((dualityQIso X).app (op (SheafHomComplex.unitComplex (differentialOperatorSheaf X)))) ≪≫
    (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
    SheafHomComplex.unitHomologyIso (φ := firstFactor X) (ψ := secondFactor X)
      (fun U => firstFactor_mul_secondFactor X U.unop) (dualityResolution X) (dualityResolutionι X)
      (fun _ _ => rfl) j

omit [CharZero k] [Smooth X.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
theorem dimensionLocus_eq_bot_of_top {n : ℕ} (h : dimensionLocus X n = ⊤) {m : ℕ} (hm : m ≠ n) :
    dimensionLocus X m = ⊥ := by
  have e := DimensionTests.dimensionLocus_inf_eq_bot (X := X) hm
  rwa [h, inf_top_eq] at e

/-- In pure dimension `n` the dual of `D_X` has no cohomology outside degree `-n`. -/
theorem isZero_dualOperatorsHomology {n : ℕ} (h : dimensionLocus X n = ⊤) {j : ℤ}
    (hj : j ≠ -n) : IsZero (dualOperatorsHomology X j) := by
  refine (DualityTargetTests.isZero_supported_bot ?_).of_iso (dualOperatorsHomologyIso X j)
  refine le_bot_iff.1 (iSup₂_le fun m hm => ?_)
  rw [dimensionLocus_eq_bot_of_top X h (by omega : m ≠ n)]

/-- In pure dimension `n` the cohomology of the dual of `D_X` in degree `-n` is all of
`D_X ⊗ ω⁻¹`, with the second action. -/
theorem exists_dualOperatorsHomology_iso {n : ℕ} (h : dimensionLocus X n = ⊤) :
    ∃ L : X.left.Opens, L = ⊤ ∧ Nonempty (dualOperatorsHomology X (-n) ≅
      (SheafOfModules.restrictScalars (secondFactor X)).obj
        (sectionsSupportedIn (dualityTarget X) L)) :=
  ⟨_, top_le_iff.1 (h.ge.trans (le_iSup₂_of_le (f := fun (m : ℕ) (_ : (m : ℤ) = -(-(n : ℤ))) =>
    dimensionLocus X m) n (neg_neg _).symm le_rfl)), ⟨dualOperatorsHomologyIso X (-n)⟩⟩

section Line

variable (k : Type u) [Field k] [CharZero k]
  [HasDerivedCategory.{w}
    (SheafOfModules.{u} (differentialOperatorSheaf (specOver k (Polynomial k))))]

/-- On the affine line the dual of `D` is not zero in degree `-1`. -/
theorem not_isZero_dualOperatorsHomology_line :
    ¬ IsZero (dualOperatorsHomology (specOver k (Polynomial k)) (-1)) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_dualOperatorsHomology_iso (specOver k (Polynomial k))
    (DimensionTests.dimensionLocus_eq_top (X := specOver k (Polynomial k)) 1)
  exact fun h => DualityTargetTests.not_isZero_supported_line k hL (h.of_iso e.symm)

/-- On the affine line the dual of `D` is zero in every degree but `-1`, in particular in degrees
zero and one. -/
theorem isZero_dualOperatorsHomology_line (j : ℤ) (hj : j ≠ -1) :
    IsZero (dualOperatorsHomology (specOver k (Polynomial k)) j) :=
  isZero_dualOperatorsHomology (specOver k (Polynomial k))
    (DimensionTests.dimensionLocus_eq_top (X := specOver k (Polynomial k)) 1) (by simpa using hj)

/-- So on the affine line duality does not send `D` to `D` in degree zero. -/
theorem not_iso_operatorsObject_line :
    IsEmpty ((duality (specOver k (Polynomial k))).obj
      (op (operatorsObject (specOver k (Polynomial k)))) ≅
        operatorsObject (specOver k (Polynomial k))) := by
  refine ⟨fun e => not_isZero_dualOperatorsHomology_line k ?_⟩
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ (-1)).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ (-1)).app _)
  exact (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0 _ (-1)
    (by decide)).isZero_homology

end Line

section Point

open RationalPoint

attribute [local instance] HasDerivedCategory.standard

/-- On the rational point, where `D` is the field and `ω` is trivial, `D` is its own dual. -/
theorem nonempty_duality_rationalPoint :
    Nonempty ((duality rationalPoint).obj (op (operatorsComplex rationalPoint)) ≅
      operatorsComplex rationalPoint) := by
  have := subsingleton_rationalPoint
  exact nonempty_duality_unit_iso algebraMap_surjective_rationalPoint dimensionLocus_rationalPoint

end Point

/-- Some smooth scheme of pure dimension one has a dual of `D` that lives in degree `-1`. -/
theorem exists_dual_operators_ne_zero :
    ∃ (k : Type) (_ : Field k) (_ : CharZero k) (X : Over (Spec (CommRingCat.of k)))
      (_ : Smooth X.hom),
      letI := HasDerivedCategory.standard (SheafOfModules.{0} (differentialOperatorSheaf X))
      dimensionLocus X 1 = ⊤ ∧
        ¬ IsZero ((DerivedCategory.homologyFunctor
            (SheafOfModules.{0} (differentialOperatorSheaf X)) (-1)).obj
          ((duality X).obj (op (DerivedCategory.Q.obj
            (SheafHomComplex.unitComplex (differentialOperatorSheaf X)))))) := by
  let X := specOver ℚ (Polynomial ℚ)
  let := HasDerivedCategory.standard (SheafOfModules.{0} (differentialOperatorSheaf X))
  exact ⟨ℚ, inferInstance, inferInstance, X, inferInstance,
    DimensionTests.dimensionLocus_eq_top (X := X) 1, not_isZero_dualOperatorsHomology_line ℚ⟩

/-- The dual of zero is zero. -/
theorem isZero_duality_zero
    (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) (hK : IsZero K) :
    IsZero ((duality X).obj (op (DerivedCategory.Q.obj K))) := by
  refine IsZero.of_iso ?_ ((dualityQIso X).app (op K))
  refine DerivedCategory.Q.map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
  refine HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun
      (z : SheafHomComplex.Sections (dualityResolution X) K n (firstFactor X) U.unop) =>
        CochainComplex.HomComplex.Cochain.ext _ _ fun p q hpq => ?_))
  exact ((HomologicalComplex.eval _ _ p).map_isZero hK).eq_of_src _ _

/-- The choice of resolution is harmless: every K-injective resolution of the bimodule gives
duality. -/
theorem nonempty_dualityQ_iso_of_resolution
    (I : CochainComplex (SheafOfModules.{u} (biOperatorSheaf X)) ℤ) [I.IsKInjective]
    (η : dualityComplex X ⟶ I) [QuasiIso η] :
    Nonempty (DerivedCategory.Q.op ⋙ duality X ≅ dualComplexFunctor X I ⋙ DerivedCategory.Q) := by
  obtain ⟨w, a, hw, e⟩ := CochainComplex.HomComplex.exists_cocycle_of_quasiIso
    (dualityResolutionι X) (show (-1 : ℤ) + 1 = 0 by omega)
    (CochainComplex.HomComplex.Cochain.ofHom η)
    (CochainComplex.HomComplex.δ_ofHom η)
  let f : dualityResolution X ⟶ I :=
    (CochainComplex.HomComplex.Cocycle.mk w 1 (by omega) hw).homOf
  have hf : CochainComplex.HomComplex.Cochain.ofHom f = w :=
    CochainComplex.HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe _
  have hq : QuasiIso (dualityResolutionι X ≫ f) := by
    have h : Homotopy η (dualityResolutionι X ≫ f) :=
      (CochainComplex.HomComplex.Cochain.equivHomotopy _ _).symm ⟨a, by
        rw [← e, CochainComplex.HomComplex.Cochain.ofHom_comp, hf, add_comm]⟩
    refine ⟨fun i => ?_⟩
    have hi : IsIso (HomologicalComplex.homologyMap η i) :=
      (quasiIsoAt_iff_isIso_homologyMap η i).1 ((quasiIso_iff η).1 inferInstance i)
    rw [quasiIsoAt_iff_isIso_homologyMap, ← h.homologyMap_eq i]
    exact hi
  have : QuasiIso f := quasiIso_of_comp_left (dualityResolutionι X) f
  have := isKInjective_firstFactor X (dualityResolution X)
  have := isKInjective_firstFactor X I
  have hφ : ∀ U r s, (firstFactor X).hom.app U r * (secondFactor X).hom.app U s =
      (secondFactor X).hom.app U s * (firstFactor X).hom.app U r :=
    fun U => firstFactor_mul_secondFactor X U.unop
  let t : dualComplexFunctor X (dualityResolution X) ⟶ dualComplexFunctor X I :=
    SheafHomComplex.postcomp hφ f
  have : ∀ K, IsIso ((Functor.whiskerRight t DerivedCategory.Q).app K) := fun K => by
    have : QuasiIso (t.app K) := SheafHomComplex.quasiIso_postcomp hφ f K.unop
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map (t.app K)))
  have := NatIso.isIso_of_isIso_app (Functor.whiskerRight t DerivedCategory.Q)
  exact ⟨dualityQIso X ≪≫ asIso (Functor.whiskerRight t DerivedCategory.Q)⟩

section Holonomic

variable {X}

/-- The dual of a holonomic module lives in degree zero alone: the shift is by the dimension. -/
theorem isZero_dual_of_isHolonomic {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsHolonomicDModule M) {n : ℤ} (hn : n ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((duality X).obj (op ((DerivedCategory.singleFunctor _ 0).obj M)))) :=
  isZero_homology_duality_single hM hn

/-- On a coherent module duality is an involution. -/
theorem nonempty_dual_dual_iso {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsCoherentDModule M) :
    Nonempty ((duality X).obj (op ((duality X).obj
      (op ((DerivedCategory.singleFunctor _ 0).obj M)))) ≅
        (DerivedCategory.singleFunctor _ 0).obj M) :=
  have := isIso_biduality_app_single X hM 0
  ⟨(asIso ((biduality X).app ((DerivedCategory.singleFunctor _ 0).obj M))).symm⟩

end Holonomic

section Functions

open DerivedCategory Point

attribute [local instance] sectionsAlgebra operatorsRing

/-- In a chart with `m` coordinates the dual of `D_X` is `D_X`, in degree `-m`. -/
theorem nonempty_duality_chart {m : ℕ} (hX : IsAffineOpen (⊤ : X.left.Opens))
    (c : CoordinateSystem k Γ(X.left, ⊤) (Fin m)) (hm : dimensionLocus X m = ⊤) :
    Nonempty ((duality X).obj (op (operatorsObject X)) ≅
      (singleFunctor _ (-m)).obj (SheafOfModules.unit (differentialOperatorSheaf X))) := by
  let f := sectionHom ⊤ (chartGenerator hX c hm.ge (-m) rfl)
  let G := SheafOfModules.forget (differentialOperatorSheaf X) ⋙ PresheafOfModules.toPresheaf _
  have h : ∀ V, IsIso ((G.map f).app V) := fun V => (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_sectionHom_chartGenerator hX c hm.ge rfl le_top)
  have : IsIso (G.map f) := NatIso.isIso_of_isIso_app _
  have : IsIso f := isIso_of_reflects_iso f G
  let K := (duality X).obj (op (operatorsObject X))
  have : K.IsGE (-m) := (isGE_iff _ _).2 fun j hj => isZero_dualOperatorsHomology X hm hj.ne
  have : K.IsLE (-m) := (isLE_iff _ _).2 fun j hj => isZero_dualOperatorsHomology X hm hj.ne'
  obtain ⟨A, ⟨a⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE K (-m)
  exact ⟨a ≪≫ (singleFunctor _ (-m)).mapIso
    (((singleFunctorCompHomologyFunctorIso _ (-m)).app A).symm ≪≫
      (homologyFunctor _ (-m)).mapIso a.symm ≪≫
      dualOperatorsHomologyIso X (-m) ≪≫ (asIso f).symm ≪≫ freeOnTopIso)⟩

/-- On the point `Spec ℂ` over `ℝ` the operators are their own dual. -/
theorem exists_dual_operators_plane :
    ∃ _ : Smooth (specOver ℝ ℂ).hom,
      letI := HasDerivedCategory.standard
        (SheafOfModules.{0} (differentialOperatorSheaf (specOver ℝ ℂ)))
      dimensionLocus (specOver ℝ ℂ) 0 = ⊤ ∧
        Nonempty ((DerivedCategory.homologyFunctor _ 0).obj ((duality (specOver ℝ ℂ)).obj
          (op (DerivedCategory.Q.obj
            (SheafHomComplex.unitComplex (differentialOperatorSheaf (specOver ℝ ℂ)))))) ≅
          SheafOfModules.unit (differentialOperatorSheaf (specOver ℝ ℂ))) := by
  have : Algebra.FormallyEtale ℝ ℂ := .of_isSeparable ℝ ℂ
  have : Algebra.FinitePresentation ℝ ℂ := .of_finiteType.1 inferInstance
  have : Algebra.Etale ℝ ℂ := { }
  have : Etale (specOver ℝ ℂ).hom := by
    change Etale (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom]
    exact RingHom.etale_algebraMap.2 this
  have hs : Smooth (specOver ℝ ℂ).hom := inferInstance
  have hd := DimensionTests.dimensionLocus_eq_top (X := specOver ℝ ℂ) 0
  let := HasDerivedCategory.standard (SheafOfModules.{0} (differentialOperatorSheaf (specOver ℝ ℂ)))
  have := Algebra.FormallyUnramified.of_equiv
    (AlgEquiv.ofRingEquiv (A₁ := ℂ) (A₂ := Γ((specOver ℝ ℂ).left, ⊤))
      (f := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv)
      fun _ => germ_injective fun x => (germ_algebraMap _ x).symm)
  have : IsAffine (specOver ℝ ℂ).left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨a⟩ := nonempty_duality_chart (specOver ℝ ℂ) (isAffineOpen_top _)
    ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩ hd
  exact ⟨hs, hd, ⟨(homologyFunctor _ 0).mapIso a ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app _⟩⟩

/-- On the point the functions are the free module over the operators. -/
theorem nonempty_unit_iso_functions_point (k : Type u) [Field k] :
    Nonempty (SheafOfModules.unit (differentialOperatorSheaf (point k)) ≅
      structureModule (point k)) := by
  have h : ∀ c : k, (algebraMap k (differentialOperatorsOn (point k) ⊤) c).1 ⟨⊤, le_rfl⟩ 1 =
      algebraMap k Γ((point k).left, ⊤) c := fun c =>
    (Algebra.algebraMap_eq_smul_one (A := Γ((point k).left, ⊤)) c).symm
  refine RationalPoint.nonempty_iso_unit_of_bijective (structureModule (point k))
    (1 : Γ((point k).left, ⊤)) ⟨fun (P Q : differentialOperatorsOn (point k) ⊤) hPQ => ?_,
      fun s => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_eq_algebraMap ⊤ P
    obtain ⟨d, rfl⟩ := exists_eq_algebraMap ⊤ Q
    exact congrArg _ (algebraMap_top_bijective.1 ((h c).symm.trans (hPQ.trans (h d))))
  · obtain ⟨c, hc⟩ := algebraMap_surjective ⊤ s
    exact ⟨algebraMap k (differentialOperatorsOn (point k) ⊤) c, (h c).trans hc⟩

/-- On the point `Spec k` the functions are their own dual. -/
theorem nonempty_duality_functions_point (k : Type u) [Field k] [CharZero k]
    [Smooth (point k).hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))] :
    Nonempty ((duality (point k)).obj (op ((singleFunctor _ 0).obj (structureModule (point k)))) ≅
      (singleFunctor _ 0).obj (structureModule (point k))) := by
  have : SmoothOfRelativeDimension 0 (point k).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 _))
  have : Subsingleton (Ω[Γ((point k).left, ⊤)⁄k]) :=
    KaehlerDifferential.subsingleton_of_surjective _ _ (algebraMap_surjective ⊤)
  obtain ⟨a⟩ := nonempty_duality_chart (point k) (isAffineOpen_top _)
    ⟨Fin.elim0, Module.Basis.empty _, fun i => i.elim0⟩
    (DimensionTests.dimensionLocus_eq_top (X := point k) 0)
  obtain ⟨b⟩ := nonempty_unit_iso_functions_point k
  exact ⟨(duality (point k)).mapIso ((singleFunctorIsoCompQ _ 0).app _ ≪≫
      DerivedCategory.Q.mapIso ((HomologicalComplex.single _ _ 0).mapIso b.symm)).op.symm ≪≫
    a ≪≫ (singleFunctor _ 0).mapIso b⟩

/-- The functions on a smooth scheme of dimension `d` are their own dual. -/
theorem nonempty_duality_functions [IsAlgClosed k] (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (structureModule X))) ≅
      (singleFunctor _ 0).obj (structureModule X)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf (point k)))
  have : Smooth (point k).hom := inferInstanceAs (Smooth (𝟙 _))
  let f : X ⟶ point k := Over.homMk X.hom
  have : SmoothOfRelativeDimension d f.left := ‹_›
  obtain ⟨c⟩ := nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f d
  obtain ⟨e⟩ := nonempty_duality_functions_point k
  let a := derivedInverseImageStructureIso f
  exact ⟨(duality X).mapIso a.op ≪≫ (c.app (op ⟨_, ProperComparison.holonomicComplexes_single _
    isHolonomicDModule_structureModule⟩)).symm ≪≫ (derivedInverseImage f).mapIso e ≪≫ a⟩

end Functions

end

end ClassicalLanglands.DualityTests
