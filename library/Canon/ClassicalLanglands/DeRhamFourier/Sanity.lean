import Canon.ClassicalLanglands.CoherentCohomology.Sanity
import Canon.ClassicalLanglands.DeRhamFourier
import Canon.ClassicalLanglands.RelativeDeRham.Sanity
import Canon.ClassicalLanglands.TensorConnection.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.Fibrant
import Canon.Lemmas.Algebra.Homology.KInjectiveQuasiIso
import Canon.Lemmas.Algebra.Homology.PeriodicComplex
import Canon.Lemmas.Algebra.Homology.TotalisationDegreeZero
import Canon.Lemmas.AlgebraicGeometry.DoubledLine
import Canon.Lemmas.AlgebraicGeometry.PuncturedPlane
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.DerivedEssentialImage
import Canon.Lemmas.ClassicalLanglands.Connection.DualNumberKernel
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantDifferentialFrame
import Canon.Lemmas.ClassicalLanglands.Connection.InvariantFrame
import Canon.Lemmas.ClassicalLanglands.Connection.OneForms
import Canon.Lemmas.ClassicalLanglands.Connection.PointKernel
import Canon.Lemmas.ClassicalLanglands.Connection.UnitConnection
import Canon.Lemmas.ClassicalLanglands.Fourier.DeRhamExact
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDModule
import Canon.Lemmas.ClassicalLanglands.Fourier.InducedDeRham
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.FlatPullback
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.UnitNonzero
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineDirectImage
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.LocalizationInverse
import Canon.Lemmas.InfinityCat.LocalizationQuasiIso
import Mathlib.Algebra.Homology.Double

/-!
# Tests for the Fourier transform for D-modules

The transform with kernel `P` exists on a group scheme, such as an abelian variety, for every line
bundle `P` with connection. It respects quasi-isomorphisms, does not depend on the resolution and is
unique between the derived categories. On a point it sends `M` to `M ⊗ P`, so that it determines
`P`; for a module that is not flat it does not exist. The transform of an induced D-module is the
derived direct image of the top forms. The transform of the functions has cohomology in the lowest
degree exactly if `P` has horizontal sections: on the affine line for `d`, but not for `d + dx`.

The derived categories exist and invert exactly the quasi-isomorphisms; their homotopy categories
are Mathlib's derived categories. The one of quasi-coherent sheaves is the part of that of all
modules with quasi-coherent cohomology, and on `Spec R` it is that of `R`-modules. On smooth schemes
every quasi-coherent module induces a D-module. Derived direct images exist, are unique, have the
higher direct images as cohomology, are direct images for affine maps and quasi-coherent sheaves,
and differ from direct images in general.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry Limits SSet
  Simplicial MonoidalCategory CartesianMonoidalCategory ZeroObject

namespace ClassicalLanglands.DeRhamFourierSanity

open InfinityCat ConnectionAlong CobordismGeneral.Localisation

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

section Tools

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A]

/-- A quasi-isomorphism between K-injective complexes is preserved by every additive functor. -/
theorem quasiIso_map_of_isKInjective {B : Type*} [Category B] [Abelian B] (F : A ⥤ B)
    [F.Additive] {K L : CochainComplex A ℤ} [K.IsKInjective] [L.IsKInjective] (f : K ⟶ L)
    [QuasiIso f] : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 inferInstance
  exact (F.mapHomotopyEquiv e).quasiIso_hom

/-- K-injective resolutions of one complex are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_resolutions {P I I' : CochainComplex A ℤ} [I.IsKInjective]
    [I'.IsKInjective] (j : P ⟶ I) (j' : P ⟶ I') [QuasiIso j] [QuasiIso j'] :
    Nonempty (HomotopyEquiv I I') := by
  let := HasDerivedCategory.standard A
  obtain ⟨f, hf⟩ := CochainComplex.exists_quasiIso_of_isKInjective j j'
  obtain ⟨e, -⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1 hf
  exact ⟨e⟩

/-- A functorial resolution respects quasi-isomorphisms. -/
theorem quasiIso_resolution_map {R : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (ρ : 𝟭 _ ⟶ R)
    (hρ : ∀ K, QuasiIso (ρ.app K)) {K L : CochainComplex A ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (R.map f) := by
  have := hρ K
  have := hρ L
  have : QuasiIso (ρ.app K ≫ R.map f) := by
    rw [← show f ≫ ρ.app L = ρ.app K ≫ R.map f from ρ.naturality f]
    infer_instance
  exact quasiIso_of_comp_left (ρ.app K) _

/-- In the lowest degree a left exact functor need not be derived. -/
theorem nonempty_homology_map_iso {B : Type*} [Category B] [Abelian B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [EnoughInjectives A] {K I : CochainComplex A ℤ} (a : ℤ)
    [K.IsStrictlyGE a] [I.IsKInjective] (i : K ⟶ I) [QuasiIso i] :
    Nonempty (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology a ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I).homology a) := by
  obtain ⟨J, j, hj, hJ, hJa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K := K) a
  have := CochainComplex.isKInjective_of_injective J a
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_resolutions j i
  have h (L : CochainComplex A ℤ) [L.IsStrictlyGE a] : F.PreservesLeftHomologyOf (L.sc a) :=
    F.preservesLeftHomology_of_zero_f _ ((L.isZero_of_isStrictlyGE a _ (by simp)).eq_of_src _ _)
  have := h K
  have := h J
  exact ⟨(K.sc a).mapHomologyIso F ≪≫ F.mapIso (isoOfQuasiIsoAt j a) ≪≫
    ((J.sc a).mapHomologyIso F).symm ≪≫ (F.mapHomotopyEquiv e).toHomologyIso a⟩

end Tools

section Localisations

/-- Some quasi-isomorphism of complexes is not invertible: the zero map of a contractible
complex with a nonzero term. -/
theorem exists_quasiIso_map_not_isIso {A : Type*} [Category A] [Preadditive A] [HasZeroObject A]
    {B : Type*} [Category B] [Abelian B] (F : A ⥤ B) [F.Additive] {M : A} (hM : ¬ IsZero M) :
    ∃ (K : CochainComplex A ℤ) (f : K ⟶ K),
      QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ∧ ¬ IsIso f := by
  have h01 : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have h12 : (ComplexShape.up ℤ).Rel 1 2 := rfl
  have h10 : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
  let K := HomologicalComplex.double (𝟙 M) h01
  let e₀ := HomologicalComplex.doubleXIso₀ (𝟙 M) h01
  let e₁ := HomologicalComplex.doubleXIso₁ (𝟙 M) h01 zero_ne_one
  let s : ∀ i j, (ComplexShape.up ℤ).Rel j i → (K.X i ⟶ K.X j) := fun i j _ =>
    if h : i = 1 ∧ j = 0 then eqToHom (congrArg K.X h.1) ≫ (e₁.hom ≫ e₀.inv) ≫
      eqToHom (congrArg K.X h.2.symm) else 0
  have hs : Homotopy.nullHomotopicMap' s = 𝟙 K := by
    refine HomologicalComplex.from_double_hom_ext ?_ ?_
    · rw [Homotopy.nullHomotopicMap'_f h10 h01]
      simp [s, K, e₀, e₁, HomologicalComplex.double_d _ h01 zero_ne_one]
    · rw [Homotopy.nullHomotopicMap'_f h01 h12]
      simp [s, K, e₀, e₁, HomologicalComplex.double_d _ h01 zero_ne_one]
  let H : Homotopy (𝟙 K) 0 := (Homotopy.ofEq hs.symm).trans (Homotopy.nullHomotopy' s)
  refine ⟨K, 0, ?_, fun h => hM ?_⟩
  · exact (F.mapHomotopyEquiv
      { hom := (0 : K ⟶ K), inv := 0
        homotopyHomInvId := (Homotopy.ofEq comp_zero).trans H.symm
        homotopyInvHomId := (Homotopy.ofEq comp_zero).trans H.symm }).quasiIso_hom
  · have hK : IsZero K := (IsZero.iff_id_eq_zero K).2
      ((IsIso.hom_inv_id (0 : K ⟶ K)).symm.trans zero_comp)
    exact ((HomologicalComplex.eval _ _ 0).map_isZero hK).of_iso e₀.symm

/-- If the identity is a localisation then everything inverted is already invertible. -/
theorem isIso_of_isLocalization_id {A : Type (u + 1)} [Category.{u} A] {W : MorphismProperty A}
    (h : IsLocalization (𝟙 (nerve A)) {e | W (e : ComposableArrows A 1).hom}) {a b : A}
    (f : a ⟶ b) (hf : W f) : IsIso f :=
  (EquivalenceSanity.isInvertibleEdge_nerve_iff _).1
    (InfinityCat.isInvertibleEdge_of_edge_eq rfl (isInvertibleEdge_map_of_isLocalization h f hf))

/-- Two localisations of a category at the same maps are equivalent under it. -/
theorem exists_isEquivalence_of_isLocalization {A : Type (u + 1)} [Category.{u} A]
    {W : MorphismProperty A} {D D' : SSet.{u + 1}} {L : nerve A ⟶ D} {L' : nerve A ⟶ D'}
    (h : IsLocalization L {e | W (e : ComposableArrows A 1).hom})
    (h' : IsLocalization L' {e | W (e : ComposableArrows A 1).hom}) :
    ∃ E : D ⟶ D', IsEquivalence E ∧ AreNaturallyEquivalent (L ≫ E) L' := by
  have := h.1
  have := h'.1
  obtain ⟨E, hE, hEL⟩ := exists_isEquivalence_of_inverse_functors (T := W) (S := W)
    (isLocalizationAt_mem_of_isLocalization h) (isLocalizationAt_mem_of_isLocalization h')
    (𝟭 _) (𝟭 _) (fun _ _ _ hf => hf) (fun _ _ _ hf => hf) ⟨Iso.refl _⟩ ⟨Iso.refl _⟩
  exact ⟨E, hE, areNaturallyEquivalent_of_natEquiv hEL⟩

/-- In a quasicategory invertible edges can be composed and inverted. -/
theorem exists_isInvertibleEdge_trans {D : SSet.{u}} [Quasicategory D] {x y z : D _⦋0⦌}
    {e : Edge x z} (he : IsInvertibleEdge e) {e' : Edge y z} (he' : IsInvertibleEdge e') :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  have h {a : D _⦋0⦌} {e : Edge a z} (he : IsInvertibleEdge e) :
      AreNaturallyEquivalent (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D) (SSet.const z) := by
    refine ⟨CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm e.edge, ?_, ?_, fun k => ?_⟩
    · rw [ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero, e.src_eq]
    · rw [ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, e.tgt_eq]
    · refine isInvertibleEdge_of_edge_eq (f := e) ?_ he
      rw [CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      rfl
  have hc (a : D _⦋0⦌) : D.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a := by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  have key := EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent
    ((h he).trans (h he').symm) (stdSimplex.obj₀Equiv.symm 0)
  change ∃ e : Edge (D.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)
    (D.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y), IsInvertibleEdge e at key
  rwa [hc, hc] at key

end Localisations

section DerivedCategories

/-! The derived categories of D-modules and of all modules. -/

/-- The quasi-isomorphisms of complexes of D-modules. -/
abbrev IsQuasi {M N : CochainComplex (DModule X) ℤ} (f : M ⟶ N) : Prop :=
  QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f)

/-- The derived category of D-modules exists. -/
theorem exists_isDerivedCategoryOfDModules (X : Over (Spec (CommRingCat.of k))) :
    ∃ (D : SSet.{u + 1}) (L : nerve (CochainComplex (DModule X) ℤ) ⟶ D),
      IsDerivedCategoryOfDModules X L :=
  exists_isLocalization_nerve fun _ _ f => IsQuasi f

/-- The derived category of all modules exists. -/
theorem exists_isDerivedCategoryOfModules (Y : Scheme.{u}) :
    ∃ (D' : SSet.{u + 1}) (L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D'),
      IsDerivedCategoryOfModules Y L' :=
  exists_isLocalization_nerve fun _ _ f => QuasiIso f

/-- The derived category of D-modules inverts the quasi-isomorphisms. -/
theorem isInvertibleEdge_of_isDerivedCategoryOfDModules {D : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D} (h : IsDerivedCategoryOfDModules X L)
    {a b : CochainComplex (DModule X) ℤ} (f : a ⟶ b) (hf : QuasiIso
      (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    IsInvertibleEdge ((nerve.edgeMk f).map L) :=
  isInvertibleEdge_map_of_isLocalization (W := fun _ _ g => IsQuasi g) h f hf

/-- The category of complexes of D-modules is not the derived category, on a nonempty scheme. -/
theorem not_isDerivedCategoryOfDModules_id [Nonempty X.left] :
    ¬ IsDerivedCategoryOfDModules X (𝟙 _) := fun h => by
  have hM : ¬ IsZero (DModule.structureSheaf X) := fun h₀ =>
    Scheme.Modules.not_isZero_structureSheaf (Y := X.left) ((((isQuasicoherentDModule X).ι ⋙
      forgetAction X).map_isZero h₀).of_iso (forgetActionStructureModuleIso X).symm)
  obtain ⟨K, f, hf, hf'⟩ := exists_quasiIso_map_not_isIso (isQuasicoherentDModule X).ι hM
  exact hf' (isIso_of_isLocalization_id (W := fun _ _ g => IsQuasi g) h f hf)

/-- The localisation inverts exactly the maps that are bijective on cohomology in every degree. -/
theorem invertsEdge_iff_of_isDerivedCategoryOfDModules {D : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D} (h : IsDerivedCategoryOfDModules X L)
    {K M : CochainComplex (DModule X) ℤ} (φ : K ⟶ M) :
    InfinityCat.InvertsEdge L (ComposableArrows.mk₁ φ) ↔
      QuasiIso (((isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
  invertsEdge_iff_quasiIso h φ

/-- Two derived infinity-categories of left D-modules are equivalent under the complexes. -/
theorem exists_isEquivalence_of_isDerivedCategoryOfDModules {D : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D} (h : IsDerivedCategoryOfDModules X L)
    {D' : SSet.{u + 1}} {L' : nerve (CochainComplex (DModule X) ℤ) ⟶ D'}
    (h' : IsDerivedCategoryOfDModules X L') :
    ∃ E : D ⟶ D', InfinityCat.IsEquivalence E ∧
      InfinityCat.AreNaturallyEquivalent (L ≫ E) L' :=
  exists_isEquivalence_of_isLocalization (W := fun _ _ f => IsQuasi f) h h'

/-- On a non-empty scheme the structure sheaf, in any degree, is not identified with zero. -/
theorem not_invertsEdge_zero_structureSheaf [Nonempty X.left] {D : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
    (h : IsDerivedCategoryOfDModules X L) (n : ℤ) :
    ¬ InfinityCat.InvertsEdge L (ComposableArrows.mk₁
      (0 : (0 : CochainComplex (DModule X) ℤ) ⟶
        (HomologicalComplex.single (DModule X) (ComplexShape.up ℤ) n).obj
          (DModule.structureSheaf X))) := by
  rw [invertsEdge_iff_of_isDerivedCategoryOfDModules h]
  intro hq
  let Φ := (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  let S := (HomologicalComplex.single (DModule X) (ComplexShape.up ℤ) n).obj
    (DModule.structureSheaf X)
  have h0 : IsZero ((Φ.obj 0).homology n) :=
    (HomologicalComplex.homologyFunctor _ _ n).map_isZero (Φ.map_isZero (isZero_zero _))
  have h1 : IsZero (structureModule X) := h0.of_iso
    ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) n _).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ n).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex (isQuasicoherentDModule X).ι
          (ComplexShape.up ℤ) n).app (DModule.structureSheaf X)).symm ≪≫
      (@asIso _ _ _ _ (HomologicalComplex.homologyMap (Φ.map (0 : 0 ⟶ S)) n)
        ((quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n))).symm)
  exact Scheme.Modules.not_isZero_structureSheaf
    (((forgetAction X).map_isZero h1).of_iso (forgetActionStructureModuleIso X).symm)

/-- The homotopy category of the derived infinity-category of left D-modules is the localisation of
their complexes at the quasi-isomorphisms, in the sense of categories. -/
theorem isLocalization_homotopyCategory_of_isDerivedCategoryOfDModules {D : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D} (h : IsDerivedCategoryOfDModules X L) :
    (nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L)).IsLocalization
      fun _ _ f => IsQuasi f := by
  have := h.1
  exact isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization h)

/-- The homotopy category of the derived infinity-category of all modules is Mathlib's derived
category. -/
theorem exists_equivalence_derivedCategory {Y : Scheme.{u}} [HasDerivedCategory.{w} Y.Modules]
    {D' : SSet.{u + 1}} {L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D'}
    (h : IsDerivedCategoryOfModules Y L') :
    ∃ E : ((truncation 2).obj D').HomotopyCategory ≌ DerivedCategory Y.Modules,
      Nonempty ((nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L')) ⋙ E.functor ≅
        DerivedCategory.Q) := by
  have := h.1
  let W := HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)
  have : (nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L')).IsLocalization W :=
    isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization h)
  exact ⟨Localization.uniq _ DerivedCategory.Q W, ⟨Localization.compUniqFunctor _ _ W⟩⟩

/-- The category of complexes of modules is not the derived category, on a nonempty scheme. -/
theorem not_isDerivedCategoryOfModules_id {Y : Scheme.{u}} [Nonempty Y] :
    ¬ IsDerivedCategoryOfModules Y (𝟙 _) := fun h => by
  obtain ⟨K, f, hf, hf'⟩ := exists_quasiIso_map_not_isIso (𝟭 _)
    (Scheme.Modules.not_isZero_structureSheaf (Y := Y))
  exact hf' (isIso_of_isLocalization_id (W := fun _ _ g => QuasiIso g) h f hf)

end DerivedCategories

section Transform

/-! The transform on complexes. -/

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} (C : ConnectionAlong p q P) (n : ℕ)

/-- The de Rham complex of a D-module is zero below degree `-n`. -/
theorem isZero_deRhamFunctor_X (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℤ)
    (hj : j < -(n : ℤ)) : IsZero (((C.deRhamFunctor n).obj M).X j) :=
  HomologicalComplex.isZero_extend_X _ _ _ fun i h => by
    have : -(n : ℤ) + i = j := h
    omega

/-- The `i`-forms with values in `p^* M ⊗ P` sit in degree `i - n`. -/
theorem nonempty_deRhamFunctor_XIso (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (i : ℕ) :
    Nonempty (((C.deRhamFunctor n).obj M).X (-(n : ℤ) + i) ≅
      ConnectionAlong.formsModule p (ConnectionAlong.tensorSheaf p P M) q i) :=
  ⟨HomologicalComplex.extendXIso _ _ rfl⟩

/-- A D-module placed in degree zero is sent to its de Rham complex. -/
theorem nonempty_totalDeRham_single_iso (M : DModule X) :
    Nonempty ((C.totalDeRham n).obj
        ((HomologicalComplex.single (DModule X) (ComplexShape.up ℤ) 0).obj M) ≅
      (C.deRhamFunctor n).obj M.obj) := by
  let F := (isQuasicoherentDModule X).ι ⋙ C.deRhamFunctor n
  obtain ⟨e⟩ := HomologicalComplex₂.nonempty_total_iso_of_isZero
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((HomologicalComplex.single (DModule X) (ComplexShape.up ℤ) 0).obj M))
    fun a ha => F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ ha)
  exact ⟨e ≪≫ F.mapIso (HomologicalComplex.singleObjXSelf _ _ _)⟩

/-- A resolution exists exactly if `M ↦ DR(p^* M ⊗ P)` respects quasi-isomorphisms. -/
theorem nonempty_deRhamResolution_iff :
    Nonempty (C.DeRhamResolution n) ↔ ∀ ⦃M N : CochainComplex (DModule X) ℤ⦄ (f : M ⟶ N),
      IsQuasi f → QuasiIso ((C.totalDeRham n).map f) := by
  refine ⟨fun ⟨I, ⟨η, hη⟩, hI⟩ M N f hf => ?_, fun h => ?_⟩
  · have := hI f hf
    have := (hη M).1
    have := (hη N).1
    have : QuasiIso ((C.totalDeRham n).map f ≫ η.app N) := by
      rw [η.naturality f]
      infer_instance
    exact quasiIso_of_comp_right _ (η.app N)
  · have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
    obtain ⟨R, ρ, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
      (SheafOfModules.{u} (pulledBackSheaf q.left))
    exact ⟨C.totalDeRham n ⋙ R, ⟨Functor.whiskerLeft (C.totalDeRham n) ρ,
      fun M => ⟨(hR _).2.1, (hR _).2.2.1⟩⟩, fun M N f hf =>
        haveI := h f hf
        quasiIso_resolution_map ρ (fun K => (hR K).2.1) _⟩

variable {C n}

/-- The transform respects quasi-isomorphisms. -/
theorem quasiIso_deRhamTransform_map (I : C.DeRhamResolution n)
    {M N : CochainComplex (DModule X) ℤ} (f : M ⟶ N) (hf : IsQuasi f) :
    QuasiIso ((C.deRhamTransform n I).map f) := by
  obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
  have := hI f hf
  have := (hη M).2
  have := (hη N).2
  exact quasiIso_map_of_isKInjective (relativePushforward q.left) (I.map f)

/-- The values of the transform do not depend on the resolution, up to homotopy. -/
theorem nonempty_homotopyEquiv_deRhamTransform (I J : C.DeRhamResolution n)
    (M : CochainComplex (DModule X) ℤ) : Nonempty (HomotopyEquiv
      ((C.deRhamTransform n I).obj M) ((C.deRhamTransform n J).obj M)) := by
  obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
  obtain ⟨J, ⟨θ, hθ⟩, hJ⟩ := J
  obtain ⟨e⟩ := @nonempty_homotopyEquiv_of_resolutions _ _ _ ((C.totalDeRham n).obj M) _ _
    (hη M).2 (hθ M).2 (η.app M) (θ.app M) (hη M).1 (hθ M).1
  exact ⟨(relativePushforward q.left).mapHomotopyEquiv e⟩

/-- More generally the transform of `M` is `R q_*` of any complex with a quasi-isomorphism to the
de Rham complex: the direct image of a K-injective resolution. -/
theorem nonempty_homotopyEquiv_of_quasiIso (I : C.DeRhamResolution n)
    (M : CochainComplex (DModule X) ℤ)
    {V J : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ}
    (f : V ⟶ (C.totalDeRham n).obj M) [QuasiIso f] (j : V ⟶ J) [QuasiIso j] [J.IsKInjective] :
    Nonempty (HomotopyEquiv ((C.deRhamTransform n I).obj M)
      (((relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) := by
  obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
  have := (hη M).1
  have := (hη M).2
  obtain ⟨e⟩ := nonempty_homotopyEquiv_of_resolutions (f ≫ η.app M) j
  exact ⟨(relativePushforward q.left).mapHomotopyEquiv e⟩

end Transform

section Horizontal

/-! The horizontal sections of the kernel. -/

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} {C : ConnectionAlong p q P} {n : ℕ}

/-- The direct image of sheaves of modules is left exact. -/
theorem preservesFiniteLimits_pushforward {Z S : Scheme.{u}} {q : Z ⟶ S}
    {R' : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
    (φ : R ⟶ ((Opens.map q.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology Z)).obj R') :
    PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ) := by
  have : (PresheafOfModules.pushforward.{u} φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (SheafOfModules.pushforward.{u} φ) :=
    (SheafOfModules.pullbackPushforwardAdjunction φ).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

/-- As `p^* O ⊗ P` is `P` with its own connection, the functions go to the de Rham complex of
`P`. -/
theorem nonempty_deRhamFunctor_structureModule_iso (C : ConnectionAlong p q P) (n : ℕ) :
    Nonempty (C.relativeDeRhamComplex n ≅ (C.deRhamFunctor n).obj (structureModule X)) := by
  let φ : P ⟶ tensorSheaf p P (structureModule X) := Scheme.Modules.homOfSections
    (TensorConnectionSanity.insertOne p P) (fun h s => (restrict_tensorSection h _ s _).symm)
    fun _ r s => (smul_tensorSection _ r s _).symm
  have : IsIso φ := Scheme.Modules.Hom.isIso_iff_isIso_app.2 fun V =>
    (ConcreteCategory.isIso_iff_bijective _).2 (TensorConnectionSanity.insertOne_bijective V)
  have hφ {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
      (s : Γ(P, V)) : (φ.app V).hom (C.act h v s) =
        (C.tensor (structureModule X)).act h v ((φ.app V).hom s) := by
    have e := (TensorConnectionSanity.insertOne_bijective (p := p) V).1
      (TensorConnectionSanity.insertOne_contract (TensorConnectionSanity.insertOne p P V s))
    have e' := TensorConnectionSanity.contract_act C h v (TensorConnectionSanity.insertOne p P V s)
    rw [e] at e'
    exact (congrArg (TensorConnectionSanity.insertOne p P V) e'.symm).trans
      (TensorConnectionSanity.insertOne_contract _)
  let ψ := C.deRhamMapNat (C.tensor (structureModule X)) φ hφ
  have (i : ℕ) : IsIso (ψ.f i) := ((SheafOfModules.restrictScalars
    (pulledBackInclusion q.left)).mapIso ((relativeForms p i).mapIso (asIso φ))).isIso_hom
  have : IsIso ψ := HomologicalComplex.Hom.isIso_of_components ψ
  exact ⟨((ComplexShape.embeddingUpIntGE (-(n : ℤ))).extendFunctor _).mapIso (asIso ψ)⟩

/-- A section of `P` is horizontal if the vector fields kill it. -/
def IsHorizontalSection (C : ConnectionAlong p q P) {V : Z.left.Opens} (s : Γ(P, V)) : Prop :=
  ∀ (U : X.left.Opens) (W : Z.left.Opens) (i : W ≤ V) (h : W ≤ p.left ⁻¹ᵁ U)
    (v : vectorFields X U), C.act h v (restrictModuleSection P i s) = 0

/-- The horizontal sections are the closed forms of degree zero. -/
theorem formDiff_formOfSection_eq_zero_iff {V : Z.left.Opens} (s : Γ(P, V)) :
    C.formDiff 0 V (formOfSection p s) = 0 ↔ IsHorizontalSection C s := by
  refine ⟨fun h U W i hW v => ?_, fun h => RelativeForm.ext fun D v => ?_⟩
  · exact (RelativeDeRhamSanity.eval_diff_ofSection C s (.mk U W i hW) v).symm.trans
      (congrArg (fun η => η.eval (.mk U W i hW) ![v]) h)
  · obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, funext fun j => by
      obtain rfl := Fin.fin_one_eq_zero j
      rfl⟩
    exact (RelativeDeRhamSanity.eval_diff_ofSection C s D w).trans (h _ _ _ _ _)

/-- The lowest cohomology of the transform of the functions is zero exactly if `P` has no
horizontal sections but zero over the preimages of the opens of `S`. -/
theorem isZero_homology_deRhamTransform_iff (I : C.DeRhamResolution n) :
    IsZero (((C.deRhamTransform n I).obj ((HomologicalComplex.single (DModule X)
        (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf X))).homology (-n)) ↔
      ∀ (W : S.left.Opens) (s : Γ(P, q.left ⁻¹ᵁ W)), IsHorizontalSection C s → s = 0 := by
  obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  let F := relativePushforward q.left
  have : PreservesFiniteLimits F :=
    preservesFiniteLimits_pushforward (toPushforwardPulledBack q.left)
  obtain ⟨e₁⟩ := nonempty_deRhamFunctor_structureModule_iso C n
  obtain ⟨e₂⟩ := nonempty_totalDeRham_single_iso C n (DModule.structureSheaf X)
  let O := (HomologicalComplex.single (DModule X) (ComplexShape.up ℤ) 0).obj
    (DModule.structureSheaf X)
  have := (hη O).1
  have := (hη O).2
  let K := C.relativeDeRhamComplex n
  have : K.IsStrictlyGE (-n) := (CochainComplex.isStrictlyGE_iff _ _).2 fun j hj =>
    RelativeDeRhamSanity.isZero_X_below C n j hj
  let e : K ≅ (C.totalDeRham n).obj O := e₁ ≪≫ e₂.symm
  let i : K ⟶ I.obj O := e.hom ≫ η.app O
  have : QuasiIso i := (quasiIso_iff_comp_left _ _).2 ‹_›
  obtain ⟨t⟩ := nonempty_homology_map_iso F (-n) i
  let T := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have h₀ : -(n : ℤ) + (0 : ℕ) = -n := by simp
  have h₁ : -(n : ℤ) + (0 + 1 : ℕ) = -n + 1 := by simp
  let E (W : S.left.Opens) : (T.X (-n)).val.obj (op W) ≃+ RelativeForm p P 0 (q.left ⁻¹ᵁ W) :=
    AffineLineForms.complexForms (C := C) h₀ (q.left ⁻¹ᵁ W)
  have hE (W : S.left.Opens) (x : (T.X (-n)).val.obj (op W)) :
      (T.d (-n) (-n + 1)).val.app (op W) x = 0 ↔ C.formDiff 0 _ (E W x) = 0 := by
    have hd := AffineLineForms.complexForms_d (C := C) h₀ h₁ (q.left ⁻¹ᵁ W) x
    exact ⟨fun h => hd.symm.trans ((congrArg _ h).trans (map_zero _)), fun h =>
      (AffineLineForms.complexForms (C := C) h₁ _).injective ((hd.trans h).trans (map_zero _).symm)⟩
  have h0 {V : Z.left.Opens} : formOfSection p (0 : Γ(P, V)) = 0 :=
    RelativeForm.ext fun D _ => map_zero (restrictModuleSection P D.le)
  refine Iff.trans (b := (T.sc' (-n - 1) (-n) (-n + 1)).Exact) ?_ ⟨fun hT W s hs => ?_, fun h =>
    exact_of_locally_exact _ fun W x hx y hy => ⟨W, le_rfl, hy, 0, ?_⟩⟩
  · rw [← HomologicalComplex.exactAt_iff' T _ _ _ (by simp) (by simp),
      HomologicalComplex.exactAt_iff_isZero_homology]
    exact t.symm.isZero_iff
  · have hf : (T.sc' (-n - 1) (-n) (-n + 1)).f = 0 :=
      (F.map_isZero (K.isZero_of_isStrictlyGE (-n) (-n - 1) (by simp))).eq_of_src _ _
    have : Mono (T.sc' (-n - 1) (-n) (-n + 1)).g := (ShortComplex.exact_iff_mono _ hf).1 hT
    have hx := (hE W ((E W).symm (formOfSection p s))).2 (by
      rw [AddEquiv.apply_symm_apply]
      exact (formDiff_formOfSection_eq_zero_iff s).2 hs)
    have h₂ := Scheme.Modules.app_injective_of_mono (T.sc' (-n - 1) (-n) (-n + 1)).g W
      (hx.trans (map_zero _).symm)
    exact (formOfSection_bijective p _).1 (((AddEquiv.symm_apply_eq _).1 h₂).trans
      ((map_zero (E W)).trans h0.symm))
  · obtain ⟨s, hs⟩ := (formOfSection_bijective p _).2 (E W x)
    have hs' := h W s ((formDiff_formOfSection_eq_zero_iff s).1
      ((congrArg (C.formDiff 0 _) hs).trans ((hE W x).1 hx)))
    have hx' : x = 0 := (E W).injective (hs.symm.trans ((congrArg _ hs').trans
      (h0.trans (map_zero (E W)).symm)))
    rw [hx', map_zero, map_zero]

end Horizontal

section DerivedTransform

/-! The transform between derived categories. -/

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} {C : ConnectionAlong p q P} {n : ℕ}
  {D D' : SSet.{u + 1}} {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
  {L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D'}

/-- If the kernel is a line bundle, every resolution gives a transform between the derived
categories. -/
theorem exists_isDerivedTransform (hX : SmoothOfRelativeDimension n X.hom) (hp : Flat p.left)
    (hP : P.IsInvertible) (I : C.DeRhamResolution n) (hL : IsDerivedCategoryOfDModules X L)
    (hL' : IsDerivedCategoryOfModules S.left L') : ∃ G, C.IsDerivedTransform n L L' G := by
  obtain ⟨G, hG⟩ := exists_functor_of_isLocalization (W := fun _ _ f => IsQuasi f)
    (V := fun _ _ f => QuasiIso f) hL hL' (C.deRhamTransform n I)
    fun f hf => quasiIso_deRhamTransform_map I f hf
  exact ⟨G, hX, hp, hP, hL, hL', I, hG⟩

/-- Two resolutions give naturally equivalent maps to the derived category. -/
theorem areNaturallyEquivalent_deRhamTransform (hL' : IsDerivedCategoryOfModules S.left L')
    (I J : C.DeRhamResolution n) :
    AreNaturallyEquivalent (nerveMap (C.deRhamTransform n I) ≫ L')
      (nerveMap (C.deRhamTransform n J) ≫ L') := by
  have := hL'.1
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf q.left)
  obtain ⟨R, ρ, hR⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (pulledBackSheaf q.left))
  let push := (relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)
  have key : ∀ I : C.DeRhamResolution n, AreNaturallyEquivalent
      (nerveMap (C.deRhamTransform n I) ≫ L') (nerveMap (C.totalDeRham n ⋙ R ⋙ push) ≫ L') := by
    rintro ⟨I, ⟨η, hη⟩, hI⟩
    refine AreNaturallyEquivalent.trans (g := nerveMap ((I ⋙ R) ⋙ push) ≫ L') ?_
      (AreNaturallyEquivalent.symm ?_)
    · refine areNaturallyEquivalent_of_app (W := fun _ _ f => QuasiIso f) hL'
        (Functor.whiskerRight (Functor.whiskerLeft I ρ) push) fun M => ?_
      have := (hη M).2
      have := (hR (I.obj M)).2.1
      have := (hR (I.obj M)).2.2.1
      exact quasiIso_map_of_isKInjective (relativePushforward q.left)
        (show I.obj M ⟶ R.obj (I.obj M) from ρ.app (I.obj M))
    · refine areNaturallyEquivalent_of_app (W := fun _ _ f => QuasiIso f) hL'
        (Functor.whiskerRight (Functor.whiskerRight η R) push) fun M => ?_
      have := (hR (I.obj M)).2.2.1
      have := (hR ((C.totalDeRham n).obj M)).2.2.1
      have := (hη M).1
      have := quasiIso_resolution_map ρ (fun K => (hR K).2.1) (η.app M)
      exact quasiIso_map_of_isKInjective (relativePushforward q.left) (R.map (η.app M))
  exact (key I).trans (key J).symm

/-- The transform is unique up to natural equivalence. -/
theorem isDerivedTransform_unique {G G' : D ⟶ D'} (hG : C.IsDerivedTransform n L L' G)
    (hG' : C.IsDerivedTransform n L L' G') : AreNaturallyEquivalent G G' := by
  obtain ⟨-, -, -, hL, hL', I, e⟩ := hG
  obtain ⟨-, -, -, -, -, J, e'⟩ := hG'
  have := hL'.1
  exact areNaturallyEquivalent_of_isLocalization (W := fun _ _ f => IsQuasi f) hL
    ((e.trans (areNaturallyEquivalent_deRhamTransform hL' I J)).trans e'.symm)

/-- On a complex its value is that of the transform on complexes. -/
theorem exists_edge_deRhamTransform {G : D ⟶ D'} (hG : C.IsDerivedTransform n L L' G)
    (I : C.DeRhamResolution n) (M : CochainComplex (DModule X) ℤ) :
    ∃ e : Edge (G.app _ (L.app _ (nerveEquiv.symm M)))
      (L'.app _ (nerveEquiv.symm ((C.deRhamTransform n I).obj M))), IsInvertibleEdge e := by
  obtain ⟨-, -, -, -, hL', J, e⟩ := hG
  have := hL'.1
  have h : (nerveMap (C.deRhamTransform n I)).app (op ⦋0⦌) (nerveEquiv.symm M) =
    nerveEquiv.symm ((C.deRhamTransform n I).obj M) := ComposableArrows.ext₀ rfl
  rw [← h]
  exact EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent
    (e.trans (areNaturallyEquivalent_deRhamTransform hL' J I)) (nerveEquiv.symm M)

/-- The complexes of D-modules on a nonempty scheme are not their derived category, so they are not
the source of a transform. -/
theorem not_isDerivedTransform_id [Nonempty X.left] (G : _ ⟶ D') :
    ¬ C.IsDerivedTransform n (𝟙 _) L' G :=
  fun h => not_isDerivedCategoryOfDModules_id h.2.2.2.1

/-- The complexes of modules on a nonempty scheme are not the target of a transform. -/
theorem not_isDerivedTransform_to_id [Nonempty S.left] (G : D ⟶ _) :
    ¬ C.IsDerivedTransform n L (𝟙 _) G :=
  fun h => not_isDerivedCategoryOfModules_id h.2.2.2.2.1

/-- The kernel of a transform is not zero. -/
theorem not_isDerivedTransform_of_isZero [Nonempty Z.left] (hP : IsZero P) (G : D ⟶ D') :
    ¬ C.IsDerivedTransform n L L' G := fun h => by
  obtain ⟨U, hU, ⟨e⟩⟩ := h.2.2.1 (Classical.arbitrary Z.left)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  exact Scheme.Modules.not_isZero_structureSheaf
    (((Scheme.Modules.restrictFunctor U.ι).map_isZero hP).of_iso e.symm)

/-- The number `n`, by which the de Rham complexes are shifted, is the dimension of `X`. -/
theorem topologicalKrullDim_eq_of_isDerivedTransform {K : Type u} [Field K] [IsAlgClosed K]
    {X Z S : Over (Spec (CommRingCat.of K))} [Nonempty X.left] {p : Z ⟶ X} {q : Z ⟶ S}
    {P : Z.left.Modules} {C : ConnectionAlong p q P} {n : ℕ} {D D' : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule X) ℤ) ⟶ D}
    {L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D'} {G : D ⟶ D'}
    (h : C.IsDerivedTransform n L L' G) : topologicalKrullDim X.left = n :=
  have := h.1
  topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom n

end DerivedTransform

section Group

variable {K : Type u} [Field K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  [LocallyOfFiniteType A.hom]

variable {A} in
omit [LocallyOfFiniteType A.hom] in
/-- On a group scheme `A` the de Rham complexes have resolutions for every line bundle on `A × T`
with a connection along `A`. -/
theorem nonempty_deRhamResolution (F : InvariantFrame A) {T : Over (Spec (CommRingCat.of K))}
    {P : (A ⊗ T).left.Modules} (C : ConnectionAlong (fst A T) (snd A T) P) (hP : P.IsInvertible) :
    Nonempty (C.DeRhamResolution F.rank) := by
  have : Flat (fst A T).left := inferInstanceAs (Flat (pullback.fst A.hom T.hom))
  exact (nonempty_deRhamResolution_iff C _).2 fun M N f hf =>
    C.quasiIso_totalDeRham_map F.field F.bijective this hP f hf

/-- On a group scheme `A`, such as an abelian variety, every line bundle on `A × T` with a
connection along `A` is the kernel of a transform. -/
theorem exists_deRhamResolution : ∃ n : ℕ, ∀ (T : Over (Spec (CommRingCat.of K)))
    (P : (A ⊗ T).left.Modules) (C : ConnectionAlong (fst A T) (snd A T) P), P.IsInvertible →
      Nonempty (C.DeRhamResolution n) := by
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  exact ⟨F.rank, fun _ _ C hP => nonempty_deRhamResolution F C hP⟩

end Group

section AbelianVariety

variable {K : Type u} [Field K] [IsAlgClosed K] (A : Over (Spec (CommRingCat.of K))) [GrpObj A]
  [IsAbelianVariety A] {g : ℕ} (hg : topologicalKrullDim A.left = g)

include hg in
/-- On an abelian variety `A` of dimension `g` every line bundle on `A × T` with a connection along
`A` is the kernel of a transform between the derived categories. -/
theorem exists_isDerivedTransform_of_isInvertible {T : Over (Spec (CommRingCat.of K))}
    {P : (A ⊗ T).left.Modules} (C : ConnectionAlong (fst A T) (snd A T) P) (hP : P.IsInvertible)
    {D D' : SSet.{u + 1}} {L : nerve (CochainComplex (DModule A) ℤ) ⟶ D}
    {L' : nerve (CochainComplex T.left.Modules ℤ) ⟶ D'} (hL : IsDerivedCategoryOfDModules A L)
    (hL' : IsDerivedCategoryOfModules T.left L') : ∃ G, C.IsDerivedTransform g L L' G := by
  have := IsAbelianVariety.smooth A
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  obtain rfl : F.rank = g := F.rank_eq hg
  obtain ⟨I⟩ := nonempty_deRhamResolution F C hP
  exact exists_isDerivedTransform F.smoothOfRelativeDimension
    (inferInstanceAs (Flat (pullback.fst A.hom T.hom))) hP I hL hL'

include hg in
/-- The trivial line bundle on `A × T` gives a transform between the derived categories. -/
theorem exists_isDerivedTransform_unit (T : Over (Spec (CommRingCat.of K))) :
    ∃ C : ConnectionAlong (fst A T) (snd A T) (SheafOfModules.unit (A ⊗ T).left.ringCatSheaf),
      ∀ {D D' : SSet.{u + 1}} {L : nerve (CochainComplex (DModule A) ℤ) ⟶ D}
        {L' : nerve (CochainComplex T.left.Modules ℤ) ⟶ D'}, IsDerivedCategoryOfDModules A L →
          IsDerivedCategoryOfModules T.left L' → ∃ G, C.IsDerivedTransform g L L' G := by
  have := IsAbelianVariety.smooth A
  obtain ⟨C, -⟩ := exists_connectionAlong_unit A T
  exact ⟨C, exists_isDerivedTransform_of_isInvertible A hg C (Scheme.Modules.isInvertible_unit _)⟩

end AbelianVariety

attribute [local instance] sectionsAlgebra

section Point

/-! Over a point without vector fields the transform with kernel `P` is `M ↦ M ⊗ P`. -/

variable [Subsingleton (PrimeSpectrum k)] (P : S.left.Modules)

/-- The functor `M ↦ M ⊗ P`. -/
abbrev pointTensor : DModule (basePoint k) ⥤
    SheafOfModules.{u} (pulledBackSheaf (𝟙 S : S ⟶ S).left) :=
  ((isQuasicoherentDModule _).ι ⋙ (pointKernel P).deRhamFunctor 0) ⋙
    HomologicalComplex.eval _ (ComplexShape.up ℤ) 0

/-- The total de Rham complexes are the tensor products, term by term. -/
def pointTotalIso : (pointKernel P).totalDeRham 0 ≅
    (pointTensor P).mapHomologicalComplex (ComplexShape.up ℤ) :=
  HomologicalComplex₂.totalisationDegreeZeroIso
    ((isQuasicoherentDModule _).ι ⋙ (pointKernel P).deRhamFunctor 0)
    fun M => isZero_pointDeRham_X ((pointKernel P).tensor M.obj)

/-- The functor sends the functions to `P`. -/
theorem nonempty_pointTensor_iso :
    Nonempty ((relativePushforward (𝟙 S : S ⟶ S).left).obj
      ((pointTensor P).obj (DModule.structureSheaf (basePoint k))) ≅ P) :=
  nonempty_pointDeRham_iso P

/-- An exact functor sends a resolution of an object to one of its value. -/
theorem exists_quasiIso_single {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.Additive] [F.PreservesHomology] {x : A} {y : B} (e : F.obj x ≅ y) {a : ℤ}
    {K T : CochainComplex A ℤ}
    (i : K ≅ (HomologicalComplex.single A (ComplexShape.up ℤ) a).obj x) (η : K ⟶ T)
    [QuasiIso η] : ∃ f : (HomologicalComplex.single B (ComplexShape.up ℤ) a).obj y ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj T, QuasiIso f :=
  ⟨(HomologicalComplex.single B (ComplexShape.up ℤ) a).map e.inv ≫
    (HomologicalComplex.singleMapHomologicalComplex F _ a).inv.app x ≫
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (i.inv ≫ η), inferInstance⟩

/-- The transform with kernel `P` sends the functions on the point, in degree `a`, to `P` in
degree `a`. -/
theorem exists_quasiIso_pointTransform (I : (pointKernel P).DeRhamResolution 0) (a : ℤ) :
    ∃ f : (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj P ⟶
      ((pointKernel P).deRhamTransform 0 I).obj
        ((HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
          (DModule.structureSheaf (basePoint k))), QuasiIso f := by
  obtain ⟨I, ⟨η, hη⟩, hI⟩ := I
  have := preservesHomology_relativePushforward_id S.left
  obtain ⟨e⟩ := nonempty_pointTensor_iso P
  have := (hη ((HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
    (DModule.structureSheaf (basePoint k)))).1
  exact exists_quasiIso_single (relativePushforward (𝟙 S : S ⟶ S).left) e
    ((pointTotalIso P).app _ ≪≫
      (HomologicalComplex.singleMapHomologicalComplex (pointTensor P) _ a).app _) (η.app _)

variable {P} in
/-- The transform determines its kernel. -/
theorem nonempty_iso_of_isDerivedTransform {P' : S.left.Modules} {D D' : SSet.{u + 1}}
    {L : nerve (CochainComplex (DModule (basePoint k)) ℤ) ⟶ D}
    {L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D'} {G : D ⟶ D'}
    (h : (pointKernel P).IsDerivedTransform 0 L L' G)
    (h' : (pointKernel P').IsDerivedTransform 0 L L' G) : Nonempty (P ≅ P') := by
  let O := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (DModule.structureSheaf (basePoint k))
  have key {P : S.left.Modules} (h : (pointKernel P).IsDerivedTransform 0 L L' G) :
      ∃ (K : CochainComplex S.left.Modules ℤ) (_ : Nonempty (P ≅ K.homology 0))
        (e : Edge (G.app _ (L.app _ (nerveEquiv.symm O))) (L'.app _ (nerveEquiv.symm K))),
        IsInvertibleEdge e := by
    obtain ⟨-, -, -, -, -, I, -⟩ := id h
    obtain ⟨e, he⟩ := exists_edge_deRhamTransform h I O
    obtain ⟨f, hf⟩ := exists_quasiIso_pointTransform P I 0
    exact ⟨_, ⟨(HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 P).symm ≪≫
      isoOfQuasiIsoAt f 0⟩, e, he⟩
  obtain ⟨K, ⟨a⟩, e, he⟩ := key h
  obtain ⟨K', ⟨a'⟩, e', he'⟩ := key h'
  obtain ⟨i⟩ := nonempty_homology_iso (Φ := 𝟭 _) h.2.2.2.2.1 he he' 0
  exact ⟨a ≪≫ i ≪≫ a'.symm⟩

/-- There is no transform if `P` is not zero but is killed by a constant `c` which kills only its
own multiples: multiplication by `c` on the functions on the point gives an exact complex whose
tensor product with `P` is not exact. -/
theorem isEmpty_deRhamResolution (c : k) (hc : c * c = 0) (hc' : ∀ a, c * a = 0 → c ∣ a)
    (hP : ∀ V (t : Γ(P, V)), algebraMap k Γ(S.left, V) c • t = 0) (hP' : ¬ IsZero P) :
    IsEmpty ((pointKernel P).DeRhamResolution 0) := by
  let f : DModule.structureSheaf (basePoint k) ⟶ DModule.structureSheaf (basePoint k) :=
    ObjectProperty.homMk (constantSmul c (𝟙 _))
  have hf' : constantSmul c (𝟙 (structureModule (basePoint k))) ≫ constantSmul c (𝟙 _) = 0 := by
    change (c • 𝟙 (structureModule (basePoint k))) ≫ (c • 𝟙 (structureModule (basePoint k))) = 0
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, hc, zero_smul]
  have hf : f ≫ f = 0 := ObjectProperty.hom_ext _ hf'
  let M := CochainComplex.periodic f hf
  refine ⟨fun I => hP' ?_⟩
  have hM : IsQuasi (0 : M ⟶ M) := by
    change QuasiIso (((isQuasicoherentDModule _).ι.mapHomologicalComplex _).map (0 : M ⟶ M))
    rw [Functor.map_zero, CochainComplex.quasiIso_zero_iff]
    exact (CochainComplex.acyclic_map_periodic_iff _ _ _).2 (exact_constantSmul hc' hf')
  have h := (nonempty_deRhamResolution_iff _ _).1 ⟨I⟩ _ hM
  have hT : QuasiIso (((pointTensor P).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (0 : M ⟶ M)) := by
    have : QuasiIso ((pointTotalIso P).hom.app M ≫
        ((pointTensor P).mapHomologicalComplex (ComplexShape.up ℤ)).map (0 : M ⟶ M)) := by
      rw [← (pointTotalIso P).hom.naturality]
      infer_instance
    exact quasiIso_of_comp_left ((pointTotalIso P).hom.app M) _
  rw [Functor.map_zero, CochainComplex.quasiIso_zero_iff,
    CochainComplex.acyclic_map_periodic_iff] at hT
  have h₀ : (pointTensor P).map f = 0 := by
    have : ((pointKernel P).deRhamFunctor 0).map ((isQuasicoherentDModule _).ι.map f) = 0 :=
      relativeDeRhamMap_zero _ 0 _ _ (tensorSheafMap_constantSmul _ P _ c hP)
        ((pointKernel P).tensorSheafMap_act _)
    rw [Functor.comp_map, Functor.comp_map, this, Functor.map_zero]
  obtain ⟨e⟩ := nonempty_pointTensor_iso P
  exact ((relativePushforward _).map_isZero (hT.isZero_of_both_zeros h₀ h₀)).of_iso e.symm

end Point

/-- Over a field every line bundle `P` on `S` is the kernel of a transform from the point to `S`,
which sends the functions on the point to `P`, in each degree. -/
theorem exists_pointTransform {K : Type u} [Field K] {S : Over (Spec (CommRingCat.of K))}
    (P : S.left.Modules) (hP : P.IsInvertible) :
    ∃ I : (pointKernel P).DeRhamResolution 0, ∀ a : ℤ,
      ∃ f : (HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj P ⟶
        ((pointKernel P).deRhamTransform 0 I).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) a).obj
            (DModule.structureSheaf (basePoint K))), QuasiIso f := by
  have : Flat (Over.homMk S.hom : S ⟶ basePoint K).left := inferInstanceAs (Flat S.hom)
  obtain ⟨I⟩ := (nonempty_deRhamResolution_iff (pointKernel P) 0).2 fun M N f hf =>
    (pointKernel P).quasiIso_totalDeRham_map (n := 0) Fin.elim0
      (fun U => ⟨fun _ _ _ => Subsingleton.elim _ _, fun v => ⟨Fin.elim0, by
        rw [vectorField_basePoint_eq_zero v]
        simp⟩⟩) this hP f hf
  exact ⟨I, exists_quasiIso_pointTransform P I⟩

open DualNumber in
attribute [local instance] subsingleton_primeSpectrum_dualNumber in
/-- Over the dual numbers the functions on the reduced point are not flat, and give no
transform. -/
theorem exists_isEmpty_deRhamResolution (K : Type u) [Field K] :
    ∃ (S : Over (Spec (CommRingCat.of K[ε]))) (P : S.left.Modules),
      IsEmpty ((pointKernel P).DeRhamResolution 0) := by
  obtain ⟨S, P, hP, hP'⟩ := exists_module_dualNumber K
  exact ⟨S, P, isEmpty_deRhamResolution P ε eps_mul_eps (fun _ => eps_dvd_of_eps_mul_eq_zero)
    hP hP'⟩

open DualNumber in
attribute [local instance] subsingleton_primeSpectrum_dualNumber in
/-- Over the dual numbers the functions on the reduced point are the kernel of no transform between
the derived categories. -/
theorem exists_not_isDerivedTransform (K : Type u) [Field K] :
    ∃ (S : Over (Spec (CommRingCat.of K[ε]))) (P : S.left.Modules), ∀ {D D' : SSet.{u + 1}}
      (L : nerve (CochainComplex (DModule (basePoint K[ε])) ℤ) ⟶ D)
      (L' : nerve (CochainComplex S.left.Modules ℤ) ⟶ D') (G : D ⟶ D'),
        ¬ (pointKernel P).IsDerivedTransform 0 L L' G := by
  obtain ⟨S, P, h⟩ := exists_isEmpty_deRhamResolution K
  exact ⟨S, P, fun _ _ _ hG => hG.2.2.2.2.2.elim fun I _ => h.false I⟩

section Line

open ConnectionAlongSanity

variable {K : Type u} [Field K] [CharZero K]

/-- The connections on the functions on the affine line. -/
abbrev LineConnection (K : Type u) [Field K] : Type _ :=
  ConnectionAlong (𝟙 (affineSpaceOver K 1)) (toPoint (affineSpaceOver K 1))
    (functionsModule (affineSpaceOver K 1))

/-- The connection is `d + a dx`, for a function `a`: along `d/dx` the derivative of `1` is `a`. -/
def LineConnection.IsTwist (C : LineConnection K) (a : Γ((affineSpaceOver K 1).left, ⊤)) : Prop :=
  toFun (C.act (le_self _) (partialField K 1 0) (ofFun 1)) = a

/-- There is exactly one such connection for each function. -/
theorem existsUnique_isTwist (a : Γ((affineSpaceOver K 1).left, ⊤)) :
    ∃! C : LineConnection K, C.IsTwist a :=
  existsUnique_line K a

/-- Every connection on the functions on the affine line is the kernel of a transform. -/
theorem nonempty_deRhamResolution_line (C : LineConnection K) : Nonempty (C.DeRhamResolution 1) :=
  (nonempty_deRhamResolution_iff C 1).2 fun _ _ f hf =>
    C.quasiIso_totalDeRham_map (partialField K 1) (TensorForms.bijective_coordinateField
      (isAffineOpen_affineSpace K 1) (affineSpaceCoordinates K 1))
        (inferInstanceAs (Flat (𝟙 (affineSpaceOver K 1).left)))
          (Scheme.Modules.isInvertible_unit _) f hf

/-- For `d` the transform of the functions has cohomology in degree `-1`, the constants. -/
theorem not_isZero_homology_line {C : LineConnection K} (hC : C.IsTwist 0)
    (I : C.DeRhamResolution 1) : ¬ IsZero (((C.deRhamTransform 1 I).obj
      ((HomologicalComplex.single (DModule _) (ComplexShape.up ℤ) 0).obj
        (DModule.structureSheaf _))).homology (-1)) := fun hz => by
  have : Nontrivial Γ((affineSpaceOver K 1).left, ⊤) :=
    (functionsOnSpec K (MvPolynomial (Fin 1) K)).injective.nontrivial
  refine one_ne_zero (α := Γ((affineSpaceOver K 1).left, ⊤))
    ((isZero_homology_deRhamTransform_iff I).1 hz ⊤ (ofFun 1) fun U W i h v => ?_)
  obtain ⟨b, rfl⟩ := exists_eq_smul_partialField K U v
  refine (C.act_smul h b _ _).trans ((congrArg _ ((C.act_restrict le_top h _ _).trans
    ((C.act_map (le_self _) i _ _).symm.trans ((congrArg _ hC).trans (map_zero _))))).trans
      (smul_zero _))

/-- For `d + dx` it has none, as no polynomial but zero is minus its derivative. -/
theorem isZero_homology_line {C : LineConnection K} (hC : C.IsTwist 1) (I : C.DeRhamResolution 1) :
    IsZero (((C.deRhamTransform 1 I).obj ((HomologicalComplex.single (DModule _)
      (ComplexShape.up ℤ) 0).obj (DModule.structureSheaf _))).homology (-1)) :=
  (isZero_homology_deRhamTransform_iff I).2 fun _ s hs => eq_zero_of_act_eq_zero K hC s
    ((congrArg _ (ConcreteCategory.congr_hom
      ((functionsModule (affineSpaceOver K 1)).presheaf.map_id _) s).symm).trans
        (hs _ _ le_rfl (le_self _) _))

variable {D D' : SSet.{u + 1}} {L : nerve (CochainComplex (DModule (affineSpaceOver K 1)) ℤ) ⟶ D}
  {L' : nerve (CochainComplex (base K).left.Modules ℤ) ⟶ D'}

/-- Every connection on the functions on the affine line is the kernel of a transform between the
derived categories. -/
theorem exists_isDerivedTransform_line (C : LineConnection K)
    (hL : IsDerivedCategoryOfDModules (affineSpaceOver K 1) L)
    (hL' : IsDerivedCategoryOfModules (base K).left L') : ∃ G, C.IsDerivedTransform 1 L L' G := by
  obtain ⟨I⟩ := nonempty_deRhamResolution_line C
  exact exists_isDerivedTransform inferInstance
    (inferInstanceAs (Flat (𝟙 (affineSpaceOver K 1).left))) (Scheme.Modules.isInvertible_unit _) I
      hL hL'

/-- The transform depends on the connection of its kernel: `d` and `d + dx` have no common one. -/
theorem not_isDerivedTransform_line {C C' : LineConnection K} (hC : C.IsTwist 0)
    (hC' : C'.IsTwist 1) {G : D ⟶ D'} (h : C.IsDerivedTransform 1 L L' G) :
    ¬ C'.IsDerivedTransform 1 L L' G := fun h' => by
  obtain ⟨-, -, -, -, hL', I, -⟩ := id h
  obtain ⟨-, -, -, -, -, I', -⟩ := id h'
  let O := (HomologicalComplex.single (DModule (affineSpaceOver K 1)) (ComplexShape.up ℤ) 0).obj
    (DModule.structureSheaf _)
  obtain ⟨e, he⟩ := exists_edge_deRhamTransform h I O
  obtain ⟨e', he'⟩ := exists_edge_deRhamTransform h' I' O
  obtain ⟨i⟩ := nonempty_homology_iso (Φ := 𝟭 _) hL' he he' (-1)
  exact not_isZero_homology_line hC I ((isZero_homology_line hC' I').of_iso i)

end Line

section Translations

variable {K : Type u} [Field K]

/-- The top forms with values in `p^* M ⊗ P`. -/
abbrev topForms {X Z S : Over (Spec (CommRingCat.of K))} (p : Z ⟶ X) (q : Z ⟶ S)
    (P : Z.left.Modules) (n : ℕ) (M : X.left.Modules) :
    SheafOfModules.{u} (pulledBackSheaf q.left) :=
  (SheafOfModules.restrictScalars.{u} (pulledBackInclusion q.left)).obj
    ((relativeForms p n).obj ((moduleBimodule p P).sheafTensor.obj M.val))

/-- The complex `T` is `R q_* V`, up to homotopy: the direct image of a K-injective resolution of
`V`. -/
def IsDerivedDirectImage {Z S : Over (Spec (CommRingCat.of K))} (q : Z ⟶ S)
    (V : SheafOfModules.{u} (pulledBackSheaf q.left)) (T : CochainComplex S.left.Modules ℤ) :
    Prop :=
  ∃ (J : CochainComplex (SheafOfModules.{u} (pulledBackSheaf q.left)) ℤ)
    (j : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj V ⟶ J),
    QuasiIso j ∧ J.IsKInjective ∧ Nonempty (HomotopyEquiv T
      (((relativePushforward q.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj J))

/-- On a smooth commutative group scheme `A` in characteristic zero, such as an abelian variety,
the transform of the D-module induced from `M` is `R q_*` of the top forms with values in
`p^* M ⊗ P`. -/
theorem exists_isDerivedDirectImage_induced [CharZero K] (A : Over (Spec (CommRingCat.of K)))
    [GrpObj A] [IsCommMonObj A] [Smooth A.hom] : ∃ n : ℕ, ∀ (T : Over (Spec (CommRingCat.of K)))
      (P : (A ⊗ T).left.Modules) (C : ConnectionAlong (fst A T) (snd A T) P)
      (I : C.DeRhamResolution n) (M : A.left.Modules), P.IsQuasicoherent → M.IsQuasicoherent →
      ∃ N : DModule A, IsInducedDModule M N ∧
        IsDerivedDirectImage (snd A T) (topForms (fst A T) (snd A T) P n M)
          ((C.deRhamTransform n I).obj
            ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N)) := by
  obtain ⟨F⟩ := exists_invariantFrame (G := A)
  refine ⟨F.rank, fun T P C I M hP hM => ?_⟩
  let N := (induceQuasicoherent A).obj ⟨M, hM⟩
  let V := (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
    (topForms (fst A T) (snd A T) P F.rank M)
  have := SheafOfModules.isGrothendieckAbelian (pulledBackSheaf (snd A T).left)
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u}
    (SheafOfModules.{u} (pulledBackSheaf (snd A T).left))
  have := (h V).2.1
  have := (h V).2.2.1
  refine ⟨N, isInducedDModule_induceQuasicoherent A ⟨M, hM⟩, R.obj V, η.app V, ‹_›, ‹_›, ?_⟩
  obtain ⟨e⟩ := nonempty_totalDeRham_single_iso C F.rank N
  have := C.quasiIso_inducedAugmentation F.field F.bijective (fun x => by
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨U, hx, hU, F.exists_differentialFrame hU⟩) ⟨M, hM⟩
  let f : V ⟶ (C.totalDeRham F.rank).obj
      ((HomologicalComplex.single (DModule A) (ComplexShape.up ℤ) 0).obj N) :=
    (C.inducedAugmentation F.field F.bijective).app ⟨M, hM⟩ ≫ e.inv
  have hf : QuasiIso f := (quasiIso_iff_comp_right _ _).2 this
  exact nonempty_homotopyEquiv_of_quasiIso I _ f (η.app V)

end Translations

section Quasicoherent

/-! Quasi-coherent sheaves among all modules. -/

/-- The quasi-coherent sheaves on `Y`. -/
abbrev Qcoh (Y : Scheme.{u}) : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : Y.Modules => F.IsQuasicoherent

/-- The inclusion of the complexes of quasi-coherent sheaves. -/
abbrev qcohInclusion (Y : Scheme.{u}) :
    CochainComplex (Qcoh Y) ℤ ⥤ CochainComplex Y.Modules ℤ :=
  (ObjectProperty.ι fun F : Y.Modules => F.IsQuasicoherent).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- On a quasi-compact separated scheme the derived categories exist, with the map induced by the
inclusion. -/
theorem exists_isDerivedCategoryOfQuasicoherent (Y : Scheme.{u}) [CompactSpace Y]
    [Y.IsSeparated] : ∃ (Dq D' : SSet.{u + 1}) (Lq : nerve (CochainComplex (Qcoh Y) ℤ) ⟶ Dq)
      (L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D') (incl : Dq ⟶ D'),
      IsDerivedCategoryOfQuasicoherent Y Lq L' incl := by
  let W : MorphismProperty (CochainComplex (Qcoh Y) ℤ) := fun _ _ f =>
    QuasiIso ((qcohInclusion Y).map f)
  obtain ⟨Dq, Lq, hLq⟩ := exists_isLocalization_nerve W
  obtain ⟨D', L', hL'⟩ := exists_isDerivedCategoryOfModules Y
  obtain ⟨incl, h⟩ := exists_functor_of_isLocalization (W := W) (V := fun _ _ f => QuasiIso f)
    hLq hL' (qcohInclusion Y) fun _ hf => hf
  exact ⟨Dq, D', Lq, L', incl, inferInstance, inferInstance, hLq, hL', h⟩

/-- The sheaf of a module is exact in the module. -/
theorem preservesHomology_tilde (R : CommRingCat.{u}) :
    (tilde.functor R).PreservesHomology := by
  have : (tilde.functor R).PreservesMonomorphisms := ⟨fun {M N} f hf => by
    have h : (kernel ((tilde.functor R).map f)).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_kernel _
    let i := asIso (Scheme.Modules.fromTildeΓ (kernel ((tilde.functor R).map f)))
    let e : (tilde.functor R).obj _ ≅ kernel ((tilde.functor R).map f) := i
    refine Preadditive.mono_of_kernel_zero ?_
    obtain ⟨g, hg⟩ := (tilde.functor R).map_surjective
      (e.hom ≫ kernel.ι ((tilde.functor R).map f))
    have hz : g = 0 := by
      rw [← cancel_mono f, zero_comp]
      refine (tilde.functor R).map_injective ?_
      rw [Functor.map_comp, hg, Category.assoc, kernel.condition, comp_zero, Functor.map_zero]
    rw [← cancel_epi e.hom, ← hg, hz, Functor.map_zero, comp_zero]⟩
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- Quasi-coherent sheaves on `Spec R` are `R`-modules. -/
abbrev specEquiv (R : CommRingCat.{u}) : ModuleCat.{u} R ≌ Qcoh (Spec R) := tildeEquiv

local instance (R : CommRingCat.{u}) : (specEquiv R).functor.Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ ((tilde.functor R).map_add (f := f) (g := g))

/-- On `Spec R` the derived category of quasi-coherent sheaves is that of `R`-modules. -/
theorem isLocalization_tilde {R : CommRingCat.{u}} {Dq D' : SSet.{u + 1}}
    {Lq : nerve (CochainComplex (Qcoh (Spec R)) ℤ) ⟶ Dq}
    {L' : nerve (CochainComplex (Spec R).Modules ℤ) ⟶ D'} {incl : Dq ⟶ D'}
    (h : IsDerivedCategoryOfQuasicoherent (Spec R) Lq L' incl) : IsLocalization
      (nerveMap ((specEquiv R).functor.mapHomologicalComplex (ComplexShape.up ℤ)) ≫ Lq)
      {e | QuasiIso (e : ComposableArrows (CochainComplex (ModuleCat.{u} R) ℤ) 1).hom} := by
  have := h.2.2.1.1
  have := preservesHomology_tilde R
  have := (specEquiv R).inverse_additive
  let E := (specEquiv R).mapHomologicalComplex (ComplexShape.up ℤ)
  have key {K L : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ L) :
      QuasiIso ((qcohInclusion (Spec R)).map (E.functor.map f)) ↔ QuasiIso f :=
    HomologicalComplex.quasiIso_map_iff_of_preservesHomology f (tilde.functor R)
  refine isLocalization_of_isLocalizationAt_mem (isLocalizationAt_nerveMap_comp_of_deformation
    (S := fun _ _ f => QuasiIso ((qcohInclusion _).map f)) (T := fun _ _ f => QuasiIso f)
    (isLocalizationAt_mem_of_isLocalization h.2.2.1) E.functor E.inverse
    (fun _ _ f hf => (key f).2 hf) (fun K L f hf => (key _).1 ?_) E.unitIso.hom
    (fun _ => inferInstance) E.counitIso.inv fun _ => inferInstance)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ ((qcohInclusion (Spec R)).mapArrow.mapIso
    (Arrow.isoMk (f := .mk (E.functor.map (E.inverse.map f))) (g := .mk f) (E.counitIso.app K)
      (E.counitIso.app L) (E.counitIso.hom.naturality f).symm))).2 hf

variable {Y : Scheme.{u}} {Dq D' : SSet.{u + 1}} {Lq : nerve (CochainComplex (Qcoh Y) ℤ) ⟶ Dq}
  {L' : nerve (CochainComplex Y.Modules ℤ) ⟶ D'} {incl : Dq ⟶ D'}

/-- A map of complexes of quasi-coherent sheaves is inverted exactly when it is a
quasi-isomorphism. -/
theorem invertsEdge_iff_of_isDerivedCategoryOfQuasicoherent
    (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl) {K M : CochainComplex (Qcoh Y) ℤ}
    (φ : K ⟶ M) :
    InvertsEdge Lq (ComposableArrows.mk₁ φ) ↔ QuasiIso ((qcohInclusion Y).map φ) :=
  invertsEdge_iff_quasiIso h.2.2.1 φ

local instance : Abelian (Qcoh Y) :=
  inferInstanceAs (Abelian (Scheme.Modules.qcProp Y).FullSubcategory)

/-- The homotopy category of the derived infinity-category of quasi-coherent sheaves is Mathlib's
derived category of the abelian category of quasi-coherent sheaves. -/
theorem exists_equivalence_derivedCategory_qcoh [HasDerivedCategory.{w} (Qcoh Y)]
    (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl) :
    ∃ E : ((truncation 2).obj Dq).HomotopyCategory ≌ DerivedCategory (Qcoh Y),
      Nonempty ((nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map Lq)) ⋙ E.functor ≅
        DerivedCategory.Q) := by
  have := h.2.2.1.1
  let W := HomologicalComplex.quasiIso (Qcoh Y) (ComplexShape.up ℤ)
  have hW : W = fun _ _ f => QuasiIso ((qcohInclusion Y).map f) := by
    ext K M f
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f
      (Scheme.Modules.qcProp Y).ι).symm
  have : (nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map Lq)).IsLocalization W :=
    hW ▸ isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization h.2.2.1)
  exact ⟨Localization.uniq _ DerivedCategory.Q W, ⟨Localization.compUniqFunctor _ _ W⟩⟩

/-- On homotopy categories the functor is the one induced by the inclusion of quasi-coherent sheaves
on Mathlib's derived categories. -/
theorem exists_equivalence_incl [HasDerivedCategory.{w} (Qcoh Y)]
    [HasDerivedCategory.{w'} Y.Modules] (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl) :
    ∃ (Eq : ((truncation 2).obj Dq).HomotopyCategory ≌ DerivedCategory (Qcoh Y))
      (E : ((truncation 2).obj D').HomotopyCategory ≌ DerivedCategory Y.Modules),
      Nonempty ((nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L')) ⋙ E.functor ≅
        DerivedCategory.Q) ∧
      Nonempty (Truncated.mapHomotopyCategory ((truncation 2).map incl) ⋙ E.functor ≅
        Eq.functor ⋙ (Scheme.Modules.qcProp Y).ι.mapDerivedCategory) := by
  obtain ⟨_, _, hq, h', hi⟩ := id h
  have := hq.1
  have := h'.1
  obtain ⟨Eq, ⟨eq⟩⟩ := exists_equivalence_derivedCategory_qcoh h
  obtain ⟨E, ⟨e⟩⟩ := exists_equivalence_derivedCategory h'
  let F := (Scheme.Modules.qcProp Y).ι.mapDerivedCategory
  let I := Truncated.mapHomotopyCategory ((truncation 2).map incl)
  let Q := nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map Lq)
  let W : MorphismProperty (CochainComplex (Qcoh Y) ℤ) := fun _ _ f =>
    QuasiIso ((qcohInclusion Y).map f)
  have hQ : Q.IsLocalization W :=
    isLocalization_nerveToHo_comp (isLocalizationAt_mem_of_isLocalization hq)
  obtain ⟨η⟩ := hi.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at η
  let i : Q ⋙ I ≅ qcohInclusion Y ⋙ nerveToHo ⋙
      Truncated.mapHomotopyCategory ((truncation 2).map L') :=
    Functor.isoWhiskerLeft nerveToHo η ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap (qcohInclusion Y)))
        (Truncated.mapHomotopyCategory ((truncation 2).map L'))
  let j : Q ⋙ I ⋙ E.functor ≅ Q ⋙ Eq.functor ⋙ F :=
    Functor.isoWhiskerRight i E.functor ≪≫ Functor.isoWhiskerLeft (qcohInclusion Y) e ≪≫
      (Scheme.Modules.qcProp Y).ι.mapDerivedCategoryFactors.symm ≪≫
        (Functor.isoWhiskerRight eq F).symm
  have : Localization.Lifting Q W (Q ⋙ I ⋙ E.functor) (I ⋙ E.functor) := ⟨Iso.refl _⟩
  have : Localization.Lifting Q W (Q ⋙ Eq.functor ⋙ F) (Eq.functor ⋙ F) := ⟨Iso.refl _⟩
  exact ⟨Eq, E, ⟨e⟩, ⟨Localization.liftNatIso Q W _ _ _ _ j⟩⟩

/-- **The derived category of quasi-coherent sheaves is a full subcategory of that of all modules**,
on homotopy categories. -/
theorem full_faithful_incl (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl) :
    (Truncated.mapHomotopyCategory ((truncation 2).map incl)).Full ∧
      (Truncated.mapHomotopyCategory ((truncation 2).map incl)).Faithful := by
  have := h.1
  have := h.2.1
  have := HasDerivedCategory.standard (Qcoh Y)
  have := HasDerivedCategory.standard Y.Modules
  obtain ⟨Eq, E, -, ⟨k⟩⟩ := exists_equivalence_incl h
  let I := Truncated.mapHomotopyCategory ((truncation 2).map incl)
  have := (Scheme.Modules.full_faithful_mapDerivedCategory Y).1
  have := (Scheme.Modules.full_faithful_mapDerivedCategory Y).2
  have : (I ⋙ E.functor).Full := .of_iso k.symm
  have : (I ⋙ E.functor).Faithful := .of_iso k.symm
  exact ⟨.of_comp_faithful I E.functor, .of_comp I E.functor⟩

/-- **A complex of modules lies in this subcategory exactly if its cohomology is
quasi-coherent.** -/
theorem essImage_incl_iff (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl)
    (K : CochainComplex Y.Modules ℤ) :
    (Truncated.mapHomotopyCategory ((truncation 2).map incl)).essImage
        ((nerveToHo ⋙ Truncated.mapHomotopyCategory ((truncation 2).map L')).obj K) ↔
      ∀ n, (K.homology n).IsQuasicoherent := by
  have := h.1
  have := h.2.1
  have := HasDerivedCategory.standard (Qcoh Y)
  have := HasDerivedCategory.standard Y.Modules
  obtain ⟨Eq, E, ⟨e⟩, ⟨k⟩⟩ := exists_equivalence_incl h
  have hK := DerivedCategory.homologyIn_Q_obj_iff (Scheme.Modules.qcProp Y) K
  rw [← Scheme.Modules.essImage_mapDerivedCategory] at hK
  refine Iff.trans ⟨fun ⟨x, ⟨a⟩⟩ => ?_, fun ⟨M, ⟨a⟩⟩ => ?_⟩ hK
  · exact ⟨Eq.functor.obj x, ⟨k.symm.app x ≪≫ E.functor.mapIso a ≪≫ e.app K⟩⟩
  · exact ⟨Eq.inverse.obj M, ⟨E.functor.preimageIso (k.app _ ≪≫
      (Scheme.Modules.qcProp Y).ι.mapDerivedCategory.mapIso (Eq.counitIso.app M) ≪≫ a ≪≫
        (e.app K).symm)⟩⟩

/-- A map of complexes of sheaves of modules is inverted exactly when it is a quasi-isomorphism. -/
theorem invertsEdge_all_iff_of_isDerivedCategoryOfQuasicoherent
    (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl) {K M : CochainComplex Y.Modules ℤ}
    (φ : K ⟶ M) : InvertsEdge L' (ComposableArrows.mk₁ φ) ↔ QuasiIso φ :=
  invertsEdge_iff_quasiIso (Φ := 𝟭 _) h.2.2.2.1 φ

/-- The functor sends a complex of quasi-coherent sheaves to the same complex of modules. -/
theorem exists_edge_incl (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl)
    (K : CochainComplex (Qcoh Y) ℤ) :
    ∃ e : Edge (incl.app _ (Lq.app _ (nerveEquiv.symm K)))
      (L'.app _ (nerveEquiv.symm ((qcohInclusion Y).obj K))), IsInvertibleEdge e :=
  EquivalenceSanity.exists_invertible_edge_of_areNaturallyEquivalent h.2.2.2.2 (nerveEquiv.symm K)

/-- The map induced by the inclusion is unique up to natural equivalence. -/
theorem areNaturallyEquivalent_of_isDerivedCategoryOfQuasicoherent {incl' : Dq ⟶ D'}
    (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl)
    (h' : IsDerivedCategoryOfQuasicoherent Y Lq L' incl') : AreNaturallyEquivalent incl incl' := by
  have := h.2.2.2.1.1
  exact areNaturallyEquivalent_of_isLocalization
    (W := fun _ _ f => QuasiIso ((qcohInclusion Y).map f)) h.2.2.1 (h.2.2.2.2.trans h'.2.2.2.2.symm)

/-- The two derived categories and the map between them are unique up to equivalences under the
complexes. -/
theorem exists_isEquivalence_of_isDerivedCategoryOfQuasicoherent {Dq₁ D₁ : SSet.{u + 1}}
    {Lq₁ : nerve (CochainComplex (Qcoh Y) ℤ) ⟶ Dq₁}
    {L₁ : nerve (CochainComplex Y.Modules ℤ) ⟶ D₁} {incl₁ : Dq₁ ⟶ D₁}
    (h : IsDerivedCategoryOfQuasicoherent Y Lq L' incl)
    (h₁ : IsDerivedCategoryOfQuasicoherent Y Lq₁ L₁ incl₁) :
    ∃ (Eq : Dq ⟶ Dq₁) (E : D' ⟶ D₁), IsEquivalence Eq ∧ IsEquivalence E ∧
      AreNaturallyEquivalent (Lq ≫ Eq) Lq₁ ∧ AreNaturallyEquivalent (L' ≫ E) L₁ ∧
        AreNaturallyEquivalent (incl ≫ E) (Eq ≫ incl₁) := by
  let W : MorphismProperty (CochainComplex (Qcoh Y) ℤ) := fun _ _ f =>
    QuasiIso ((qcohInclusion Y).map f)
  obtain ⟨Eq, hEq, hq⟩ := exists_isEquivalence_of_isLocalization (W := W) h.2.2.1 h₁.2.2.1
  obtain ⟨E, hE, hL⟩ := exists_isEquivalence_of_isLocalization (W := fun _ _ f => QuasiIso f)
    h.2.2.2.1 h₁.2.2.2.1
  have := h₁.2.2.2.1.1
  refine ⟨Eq, E, hEq, hE, hq, hL,
    areNaturallyEquivalent_of_isLocalization (W := W) h.2.2.1 ?_⟩
  have e₁ := h.2.2.2.2.comp_right E
  have e₂ := hL.comp_left (nerveMap (qcohInclusion Y))
  have e₃ := hq.comp_right incl₁
  rw [Category.assoc] at e₁ e₃
  rw [Category.assoc] at e₁
  exact (e₁.trans e₂).trans (h₁.2.2.2.2.symm.trans e₃.symm)

/-- The category of complexes of quasi-coherent sheaves is not the derived category. -/
theorem not_isDerivedCategoryOfQuasicoherent_id [Nonempty Y] (incl : _ ⟶ D') :
    ¬ IsDerivedCategoryOfQuasicoherent Y (𝟙 _) L' incl := fun h => by
  let P : ObjectProperty Y.Modules := fun F => F.IsQuasicoherent
  have hz : P.ContainsZero := inferInstanceAs (Scheme.Modules.qcProp Y).ContainsZero
  let O : P.FullSubcategory :=
    ⟨SheafOfModules.unit Y.ringCatSheaf, Scheme.Modules.isQuasicoherent_unit Y⟩
  have hM : ¬ IsZero O := fun h₀ =>
    Scheme.Modules.not_isZero_structureSheaf (Y := Y) (P.ι.map_isZero h₀)
  obtain ⟨K, f, hf, hf'⟩ := exists_quasiIso_map_not_isIso P.ι hM
  exact hf' (isIso_of_isLocalization_id (W := fun _ _ g => QuasiIso ((qcohInclusion Y).map g))
    h.2.2.1 f hf)

/-- A constant map is not the map induced by the inclusion. -/
theorem not_isDerivedCategoryOfQuasicoherent_const [Nonempty Y] (K₀ : CochainComplex Y.Modules ℤ) :
    ¬ IsDerivedCategoryOfQuasicoherent Y Lq L' (SSet.const (L'.app _ (nerveEquiv.symm K₀))) :=
  fun h => by
    let P : ObjectProperty Y.Modules := fun F => F.IsQuasicoherent
    have hz : P.ContainsZero := inferInstanceAs (Scheme.Modules.qcProp Y).ContainsZero
    let O : P.FullSubcategory :=
      ⟨SheafOfModules.unit Y.ringCatSheaf, Scheme.Modules.isQuasicoherent_unit Y⟩
    let S (i : ℤ) := (HomologicalComplex.single P.FullSubcategory (ComplexShape.up ℤ) i).obj O
    obtain ⟨e, he⟩ := exists_edge_incl h (S 0)
    obtain ⟨e', he'⟩ := exists_edge_incl h (S 1)
    obtain ⟨i⟩ := nonempty_homology_iso (Φ := 𝟭 _) h.2.2.2.1 he he' 0
    let σ (j : ℤ) := (HomologicalComplex.homologyFunctor _ _ 0).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex P.ι (ComplexShape.up ℤ) j).app O)
    exact Scheme.Modules.not_isZero_structureSheaf (Y := Y)
      ((HomologicalComplex.exactAt_single_obj _ 1 O.obj 0 zero_ne_one).isZero_homology.of_iso
        ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 O.obj).symm ≪≫
          (σ 0).symm ≪≫ i ≪≫ σ 1))

/-- The line with a doubled point is not separated, and is excluded. -/
theorem not_isDerivedCategoryOfQuasicoherent_doubledLine (K : Type u) [Field K]
    (Lq : nerve (CochainComplex (Qcoh (DoubledLine.doubledLine K)) ℤ) ⟶ Dq)
    (L' : nerve (CochainComplex (DoubledLine.doubledLine K).Modules ℤ) ⟶ D') :
    ¬ IsDerivedCategoryOfQuasicoherent _ Lq L' incl := fun h =>
  have := h.2.1
  DoubledLine.not_isSeparated_toSpec K inferInstance

/-- A union of countably many disjoint copies of `Spec ℤ` is not quasi-compact, and is excluded. -/
theorem not_isDerivedCategoryOfQuasicoherent_countable {Dq D' : SSet.{1}}
    (Lq : nerve (CochainComplex (Qcoh countableCopiesSpecInt) ℤ) ⟶ Dq)
    (L' : nerve (CochainComplex countableCopiesSpecInt.Modules ℤ) ⟶ D') (incl : Dq ⟶ D') :
    ¬ IsDerivedCategoryOfQuasicoherent _ Lq L' incl :=
  fun h => not_compactSpace_countableCopiesSpecInt h.1

end Quasicoherent

section Induced

/-! Induced D-modules. -/

/-- Zero is induced from zero. -/
theorem isInducedDModule_of_isZero {M : X.left.Modules} (hM : IsZero M) {N : DModule X}
    (hN : IsZero N.obj) : IsInducedDModule M N :=
  ⟨0, fun _ => ⟨fun f g _ => hN.eq_of_src f g, fun g => ⟨0, hM.eq_of_src _ g⟩⟩⟩

/-- The induced module is unique. -/
theorem nonempty_iso_of_isInducedDModule {M : X.left.Modules} {N N' : DModule X}
    (h : IsInducedDModule M N) (h' : IsInducedDModule M N') : Nonempty (N.obj ≅ N'.obj) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  obtain ⟨f, hf⟩ := (hu N'.obj).2 v
  obtain ⟨g, hg⟩ := (hv N.obj).2 u
  dsimp only at hf hg
  refine ⟨⟨f, g, (hu N.obj).1 ?_, (hv N'.obj).1 ?_⟩⟩
  · simp only [Functor.map_comp, ← Category.assoc, hf, hg, CategoryTheory.Functor.map_id,
      Category.comp_id]
  · simp only [Functor.map_comp, ← Category.assoc, hg, hf, CategoryTheory.Functor.map_id,
      Category.comp_id]

/-- The sheaf of differential operators, when quasi-coherent, is induced from the functions. -/
theorem isInducedDModule_differentialOperatorSheaf
    (h : isQuasicoherentDModule X (SheafOfModules.unit.{u} (differentialOperatorSheaf X))) :
    IsInducedDModule (SheafOfModules.unit.{u} X.left.ringCatSheaf)
      ⟨SheafOfModules.unit (differentialOperatorSheaf X), h⟩ := by
  let one := (SheafOfModules.unit.{u} (differentialOperatorSheaf X)).unitHomEquiv (𝟙 _)
  let one' : ((forgetAction X).obj (SheafOfModules.unit.{u}
      (differentialOperatorSheaf X))).sections := ⟨one.1, one.2⟩
  refine ⟨((forgetAction X).obj _).unitHomEquiv.symm one', fun N' => ?_⟩
  let ψ : N'.sections ≃ ((forgetAction X).obj N').sections :=
    { toFun := fun s => ⟨s.1, s.2⟩, invFun := fun s => ⟨s.1, s.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  refine (show (fun f : SheafOfModules.unit (differentialOperatorSheaf X) ⟶ N' =>
      ((forgetAction X).obj _).unitHomEquiv.symm one' ≫ (forgetAction X).map f) =
    fun f => ((forgetAction X).obj N').unitHomEquiv.symm (ψ (N'.unitHomEquiv f)) from
      funext fun f => ?_) ▸ (N'.unitHomEquiv.trans
        (ψ.trans ((forgetAction X).obj N').unitHomEquiv.symm)).bijective
  exact (SheafOfModules.unitHomEquiv_symm_comp _ _).trans rfl

/-- The counit of tilde and sections is invertible on global sections. -/
theorem isIso_fromTildeΓ_app_top {R : CommRingCat.{u}} (M : (Spec R).Modules) :
    IsIso ((modulesSpecToSheaf.map (Scheme.Modules.fromTildeΓ (R := R) M)).1.app (op ⊤)) := by
  rw [← isIso_comp_left_iff (tilde.toOpen ((modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)) ⊤),
    Scheme.Modules.toOpen_fromTildeΓ_app]
  simpa using IsIso.id _

/-- On the spectrum of a field every sheaf of modules is quasi-coherent. -/
theorem isQuasicoherent_spec_field (K : Type u) [Field K] (M : (Spec (CommRingCat.of K)).Modules) :
    M.IsQuasicoherent := by
  let φ := Scheme.Modules.fromTildeΓ (R := CommRingCat.of K) M
  have : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have h : IsIso (modulesSpecToSheaf.map φ) := by
    rw [← isIso_iff_of_reflects_iso _ (TopCat.Sheaf.forget _ _), NatTrans.isIso_iff_isIso_app]
    rintro ⟨V⟩
    rcases eq_bot_or_eq_top_of_subsingleton (Y := Spec (CommRingCat.of K)) V with rfl | rfl
    · exact isIso_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty _)
        (TopCat.Sheaf.isTerminalOfEmpty _) _
    · exact isIso_fromTildeΓ_app_top (R := CommRingCat.of K) M
  have : IsIso φ := (isIso_iff_of_reflects_iso _ modulesSpecToSheaf).1 h
  let e : _ ≅ M := asIso φ
  exact (SheafOfModules.isQuasicoherent.{u} (Spec (CommRingCat.of K)).ringCatSheaf).prop_of_iso e
    inferInstance

/-- On a point the differential operators are the module induced from the functions. -/
theorem exists_isInducedDModule_basePoint (K : Type u) [Field K] : ∃ N : DModule (basePoint K),
    IsInducedDModule (SheafOfModules.unit.{u} (basePoint K).left.ringCatSheaf) N :=
  ⟨_, isInducedDModule_differentialOperatorSheaf (isQuasicoherent_spec_field K
    ((forgetAction (basePoint K)).obj (SheafOfModules.unit.{u} _)))⟩

/-- Only zero is induced from zero: the factorisations are unique. -/
theorem isZero_of_isInducedDModule {M : X.left.Modules} {N : DModule X} (hM : IsZero M)
    (h : IsInducedDModule M N) : IsZero N.obj := by
  obtain ⟨u, hu⟩ := h
  exact (IsZero.iff_id_eq_zero _).2 ((hu N.obj).1 (hM.eq_of_src _ _))

/-- On a smooth scheme in characteristic zero every quasi-coherent module induces a D-module,
quasi-coherent as a module. -/
theorem exists_isInducedDModule_smooth {K : Type u} [Field K] [CharZero K]
    (Y : Over (Spec (CommRingCat.of K))) [Smooth Y.hom] (M : Y.left.Modules)
    (hM : M.IsQuasicoherent) : ∃ N : DModule Y, IsInducedDModule M N :=
  ⟨_, isInducedDModule_induceQuasicoherent Y ⟨M, hM⟩⟩

/-- On a nonempty scheme zero is not induced from the functions. -/
theorem not_isInducedDModule_of_isZero [Nonempty X.left] {N : DModule X} (hN : IsZero N.obj) :
    ¬ IsInducedDModule (SheafOfModules.unit.{u} X.left.ringCatSheaf) N := by
  rintro ⟨u, hu⟩
  obtain ⟨f, hf⟩ := (hu (structureModule X)).2 (forgetActionStructureModuleIso X).inv
  dsimp only at hf
  have h₀ : IsZero ((forgetAction X).obj N.obj : X.left.Modules) :=
    (forgetAction X).map_isZero hN
  have hid := ((forgetActionStructureModuleIso X).inv_hom_id.symm.trans
    (congrArg (· ≫ (forgetActionStructureModuleIso X).hom) hf.symm)).trans (Category.assoc u _ _)
  exact Scheme.Modules.not_isZero_structureSheaf (Y := X.left) ((IsZero.iff_id_eq_zero _).2
    (hid.trans ((congrArg (u ≫ ·) (h₀.eq_of_src _ 0)).trans comp_zero)))

end Induced

section Pushforward

/-! Inverse images of derived direct images. -/

variable {Z Y T : Scheme.{u}} {f : Z ⟶ Y} {π : T ⟶ Y} {F : Z.Modules} {D' : SSet.{u + 1}}
  {L' : nerve (CochainComplex T.Modules ℤ) ⟶ D'}

/-- A pullback of a derived pushforward exists, if the map is flat. -/
theorem exists_isPullbackOfDerivedPushforward [Flat π] (hL' : IsDerivedCategoryOfModules T L') :
    ∃ x, IsPullbackOfDerivedPushforward f π F L' x := by
  have := SheafOfModules.isGrothendieckAbelian Z.ringCatSheaf
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} Z.Modules
  let S := (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F
  exact ⟨_, ‹_›, hL', R.obj S, η.app S, (h S).2.1, (h S).2.2.1, Edge.id _,
    EquivalenceSanity.isInvertibleEdge_id _⟩

/-- Pullbacks of derived pushforwards are unique up to an invertible edge. -/
theorem isPullbackOfDerivedPushforward_unique {x x' : D' _⦋0⦌}
    (hx : IsPullbackOfDerivedPushforward f π F L' x)
    (hx' : IsPullbackOfDerivedPushforward f π F L' x') : ∃ e : Edge x x', IsInvertibleEdge e := by
  obtain ⟨-, hL', I, j, hj, hI, e, he⟩ := hx
  obtain ⟨-, -, I', j', hj', hI', e', he'⟩ := hx'
  have := hL'.1
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_of_resolutions j' j
  obtain ⟨e₁, he₁⟩ := exists_isInvertibleEdge_trans he
    (isInvertibleEdge_map_of_isLocalization (W := fun _ _ f => QuasiIso f) hL' _
      ((Scheme.Modules.pullback π).mapHomotopyEquiv
        ((Scheme.Modules.pushforward f).mapHomotopyEquiv φ)).quasiIso_hom)
  exact exists_isInvertibleEdge_trans he₁ he'

/-- Its cohomology in degree `n` is the inverse image of the higher direct image `Rⁿ f_* F`. -/
theorem nonempty_homology_iso_higherDirectImage [EnoughInjectives Z.Modules]
    {K : CochainComplex T.Modules ℤ}
    (h : IsPullbackOfDerivedPushforward f π F L' (L'.app _ (nerveEquiv.symm K))) (n : ℕ) :
    Nonempty (K.homology n ≅ (Scheme.Modules.pullback π).obj
      (((Scheme.Modules.pushforward f).rightDerived n).obj F)) := by
  obtain ⟨hπ, hL, I, j, hj, hI, e, he⟩ := h
  let R := injectiveResolution F
  have : R.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  have hq : QuasiIso R.ι' := inferInstance
  obtain ⟨E⟩ := @nonempty_homotopyEquiv_of_resolutions _ _ _
    ((HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F) I R.cochainComplex hI this
    j R.ι' hj hq
  obtain ⟨i⟩ := nonempty_homology_iso (Φ := 𝟭 _) hL (EquivalenceSanity.isInvertibleEdge_id _) he n
  let X₀ : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) := Over.mk (specULiftZIsTerminal.from Y)
  let g : Over.mk (π ≫ X₀.hom) ⟶ X₀ := Over.homMk π
  have : Flat g.left := hπ
  have : (Scheme.Modules.pullback π).PreservesHomology := preservesHomology_pullback g
  let G := Scheme.Modules.pushforward f
  exact ⟨i ≪≫ (((G.mapHomologicalComplex (.up ℤ)).obj I).sc n).mapHomologyIso
      (Scheme.Modules.pullback π) ≪≫ (Scheme.Modules.pullback π).mapIso
        ((G.mapHomotopyEquiv E).toHomologyIso n ≪≫
          (HomologicalComplex.homologyFunctor _ _ (n : ℤ)).mapIso
            (Scheme.Modules.mapExtendIso G R.cocomplex) ≪≫
          (((G.mapHomologicalComplex _).obj R.cocomplex).extendHomologyIso
            ComplexShape.embeddingUpNat (j := n) (by simp)) ≪≫
          (R.isoRightDerivedObj G n).symm)⟩

/-- For an affine map `f` and a quasi-coherent sheaf `F` it is `π^* f_* F`, in degree `0`. -/
theorem isPullbackOfDerivedPushforward_of_isAffineHom [Flat π] [IsAffineHom f] [F.IsQuasicoherent]
    (hL' : IsDerivedCategoryOfModules T L') :
    IsPullbackOfDerivedPushforward f π F L' (L'.app _ (nerveEquiv.symm
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward f).obj F))))) := by
  have := SheafOfModules.isGrothendieckAbelian Z.ringCatSheaf
  obtain ⟨R, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} Z.Modules
  let S := (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F
  let j : S ⟶ R.obj S := η.app S
  have : QuasiIso j := (h S).2.1
  have := (h S).2.2.1
  have : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.pushforward f) :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).rightAdjoint_preservesLimits
  have : PreservesFiniteLimits (Scheme.Modules.pushforward f) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : EnoughInjectives Z.Modules :=
    inferInstanceAs (EnoughInjectives (SheafOfModules.{u} Z.ringCatSheaf))
  have hC : (Scheme.Modules.pushforward f).IsAcyclicClass
      (HasAcyclicPreimages (𝟙 Z.ringCatSheaf) f) :=
    isAcyclicClass_pushforward_preimages (𝟙 Z.ringCatSheaf) f f.toRingCatSheafHom
  let P := (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)
  let Q := (Scheme.Modules.pullback π).mapHomologicalComplex (ComplexShape.up ℤ)
  have hP : QuasiIso (P.map j) := hC.quasiIso_map_of_isKInjective 0 (fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact hC.of_iso (HomologicalComplex.singleObjXSelf _ _ F).symm
        fun V hV => Scheme.Modules.isAcyclicOn_of_isAffineOpen (M := F) (hV.preimage f)
    · exact hC.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)) _
  let X₀ : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) := Over.mk (specULiftZIsTerminal.from Y)
  let g : Over.mk (π ≫ X₀.hom) ⟶ X₀ := Over.homMk π
  have : Flat g.left := ‹Flat π›
  have : (Scheme.Modules.pullback π).PreservesHomology := preservesHomology_pullback g
  let φ : (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
      ((Scheme.Modules.pullback π).obj ((Scheme.Modules.pushforward f).obj F)) ⟶
        Q.obj (P.obj (R.obj S)) :=
    (HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback π) _ 0).inv.app _ ≫
      Q.map ((HomologicalComplex.singleMapHomologicalComplex
        (Scheme.Modules.pushforward f) _ 0).inv.app F ≫ P.map j)
  exact ⟨‹_›, hL', R.obj S, j, ‹_›, ‹_›, _,
    isInvertibleEdge_map_of_isLocalization (W := fun _ _ f => QuasiIso f) hL' φ inferInstance⟩

/-- Along identities it is the sheaf itself in degree `0`. -/
theorem isPullbackOfDerivedPushforward_id {L' : nerve (CochainComplex Z.Modules ℤ) ⟶ D'}
    (hL' : IsDerivedCategoryOfModules Z L') :
    IsPullbackOfDerivedPushforward (𝟙 Z) (𝟙 Z) F L' (L'.app _ (nerveEquiv.symm
      ((HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F))) := by
  have := SheafOfModules.isGrothendieckAbelian Z.ringCatSheaf
  obtain ⟨R, η, hR⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (C := Z.Modules)
  let F₀ := (HomologicalComplex.single Z.Modules (ComplexShape.up ℤ) 0).obj F
  let t : 𝟭 Z.Modules ≅ Scheme.Modules.pushforward (𝟙 Z) ⋙ Scheme.Modules.pullback (𝟙 Z) :=
    (Scheme.Modules.pushforwardId Z).symm ≪≫ (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft _ (Scheme.Modules.pullbackId Z).symm
  let T : R.obj F₀ ≅ ((Scheme.Modules.pullback (𝟙 Z)).mapHomologicalComplex (.up ℤ)).obj
      (((Scheme.Modules.pushforward (𝟙 Z)).mapHomologicalComplex (.up ℤ)).obj (R.obj F₀)) :=
    HomologicalComplex.Hom.isoOfComponents (fun n => t.app ((R.obj F₀).X n))
      fun m n _ => (t.hom.naturality ((R.obj F₀).d m n)).symm
  let j : F₀ ⟶ R.obj F₀ := η.app F₀
  have : QuasiIso j := (hR F₀).2.1
  exact ⟨inferInstance, hL', R.obj F₀, j, this, (hR _).2.2.1, _,
    isInvertibleEdge_map_of_isLocalization (W := fun _ _ f => QuasiIso f) hL' (j ≫ T.hom)
      inferInstance⟩

/-- Zero is not the pullback of the derived pushforward of a nonzero sheaf along identities. -/
theorem not_isPullbackOfDerivedPushforward_zero (L' : nerve (CochainComplex Z.Modules ℤ) ⟶ D')
    (hF : ¬ IsZero F) : ¬ IsPullbackOfDerivedPushforward (𝟙 Z) (𝟙 Z) F L'
      (L'.app _ (nerveEquiv.symm (0 : CochainComplex Z.Modules ℤ))) := fun h => by
  obtain ⟨e, he⟩ := isPullbackOfDerivedPushforward_unique h
    (isPullbackOfDerivedPushforward_id h.2.1)
  obtain ⟨i⟩ := nonempty_homology_iso (Φ := 𝟭 _) h.2.1
    (EquivalenceSanity.isInvertibleEdge_id _) he 0
  exact hF (((HomologicalComplex.homologyFunctor _ _ 0).map_isZero (isZero_zero _)).of_iso
    (i ≪≫ HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 F).symm)

/-- The inclusion of the origin in the line is not flat, so there is no pullback along it. -/
theorem not_isPullbackOfDerivedPushforward_origin (K : Type u) [Field K]
    {f : Z ⟶ Spec (CommRingCat.of (Polynomial K))}
    {L' : nerve (CochainComplex (Spec (CommRingCat.of K)).Modules ℤ) ⟶ D'} {x : D' _⦋0⦌} :
    ¬ IsPullbackOfDerivedPushforward f
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K)))) F L' x := fun h => by
  have h₁ := Flat.SpecMap_iff.1 h.1
  let := (Polynomial.evalRingHom (0 : K)).toAlgebra
  have h₂ : Module.Flat (Polynomial K) K := h₁
  have h₃ := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := K)
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.X_ne_zero (R := K)))
  exact one_ne_zero (h₃ (show Polynomial.X • (1 : K) = Polynomial.X • (0 : K) by
    rw [smul_zero, Algebra.smul_def, mul_one]
    exact Polynomial.eval_X))

/-- An ideal generated by `X` in a polynomial ring over a field is a point whose local ring is not
generated by the polynomials. -/
lemma exists_not_surjective_germ (K : Type u) [Field K] :
    ∃ x : Spec (CommRingCat.of (Polynomial K)), IsClosed ({x} : Set (Spec _)) ∧
      ¬ Function.Surjective ((Spec (CommRingCat.of (Polynomial K))).presheaf.Γgerm x) := by
  let A := Polynomial K
  let x : PrimeSpectrum A := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime Polynomial.X_ne_zero).2 Polynomial.prime_X⟩
  have : x.asIdeal.IsPrime := x.isPrime
  refine ⟨x, (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.prime_X.irreducible), fun hs => ?_⟩
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  let L := (Spec (CommRingCat.of A)).presheaf.stalk x
  let : Algebra A L := (e.inv ≫ (Spec (CommRingCat.of A)).presheaf.Γgerm x).hom.toAlgebra
  have hloc : IsLocalization.AtPrime L x.asIdeal := StructureSheaf.IsLocalization.to_stalk A x
  have ha : (Polynomial.X - 1 : A) ∈ x.asIdeal.primeCompl := by
    show (Polynomial.X - 1 : A) ∉ Ideal.span {Polynomial.X}
    rw [Ideal.mem_span_singleton, Polynomial.X_dvd_iff, Polynomial.coeff_sub,
      Polynomial.coeff_X_zero, Polynomial.coeff_one_zero, zero_sub]
    exact neg_ne_zero.2 one_ne_zero
  obtain ⟨v, hv⟩ := IsLocalization.map_units L (⟨_, ha⟩ : x.asIdeal.primeCompl)
  obtain ⟨t, ht⟩ := hs (↑v⁻¹ : L)
  have hb : algebraMap A L (e.hom t) = (↑v⁻¹ : L) := by
    change (Spec (CommRingCat.of A)).presheaf.Γgerm x (e.inv (e.hom t)) = _
    rw [← ConcreteCategory.comp_apply e.hom e.inv, e.hom_inv_id]
    exact ht
  have h := IsLocalization.injective L x.asIdeal.primeCompl_le_nonZeroDivisors
    (show algebraMap A L ((Polynomial.X - 1) * e.hom t) = algebraMap A L 1 by
      rw [map_mul, map_one, hb, ← hv]
      exact v.mul_inv)
  have h1 : IsUnit (Polynomial.X - Polynomial.C (1 : K)) :=
    IsUnit.of_mul_eq_one _ (by rw [Polynomial.C_1]; exact h)
  exact Polynomial.not_isUnit_X_sub_C 1 h1

/-- On an affine scheme with one point the global sections of sheaves of modules form an exact
functor. -/
lemma preservesHomology_moduleSpecΓFunctor (R : CommRingCat.{u}) [Subsingleton (Spec R)]
    [Nonempty (Spec R)] :
    (moduleSpecΓFunctor (R := R)).PreservesHomology := by
  have := (tilde.adjunction (R := R)).isRightAdjoint
  have : (moduleSpecΓFunctor (R := R)).PreservesEpimorphisms := ⟨fun {M N} p hp₀ => by
    refine (ModuleCat.epi_iff_surjective _).2 fun t => ?_
    have hp : Epi (Scheme.Modules.toAbSheaf.map p) := Scheme.Modules.epi_toSheaf_map _ p (hg := hp₀)
    have hl := (TopCat.Sheaf.isLocallySurjective_iff_epi _).2 hp
    rw [TopCat.Presheaf.isLocallySurjective_iff] at hl
    obtain ⟨y⟩ : Nonempty (Spec R) := inferInstance
    obtain ⟨V, hV, ⟨s, hs⟩, hy⟩ := hl ⊤ t y trivial
    obtain rfl : V = ⊤ := top_le_iff.1 fun z _ => Subsingleton.elim y z ▸ hy
    refine ⟨s, hs.trans ?_⟩
    exact congrArg (fun φ => (Scheme.Modules.toAbSheaf.obj N).obj.map φ t)
      (Subsingleton.elim (homOfLE hV).op (𝟙 _)) |>.trans
        (by rw [CategoryTheory.Functor.map_id]; rfl)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- The direct image is derived: for the line over a field some sheaf has a derived direct image
that differs from its direct image in degree `0`. -/
theorem exists_not_isPullbackOfDerivedPushforward_underived (K : Type u) [Field K] :
    ∃ F : (DoubledLine.line K).Modules, ∀ {D' : SSet.{u + 1}}
      (L' : nerve (CochainComplex (Spec (CommRingCat.of K)).Modules ℤ) ⟶ D'),
      ¬ IsPullbackOfDerivedPushforward (DoubledLine.lineToSpec K) (𝟙 _) F L'
        (L'.app _ (nerveEquiv.symm ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
          ((Scheme.Modules.pullback (𝟙 _)).obj
            ((Scheme.Modules.pushforward (DoubledLine.lineToSpec K)).obj F))))) := by
  let A := CommRingCat.of (Polynomial K)
  let f : Spec A ⟶ Spec (CommRingCat.of K) := Spec.map (CommRingCat.ofHom Polynomial.C)
  obtain ⟨x, hx, hns⟩ := exists_not_surjective_germ K
  let p : (SheafOfModules.unit (Spec A).ringCatSheaf : (Spec A).Modules) ⟶
      Scheme.Modules.skyscraper x := Scheme.Modules.toSkyscraper x
  have : Epi p := Scheme.Modules.epi_toSkyscraper x hx
  refine ⟨kernel p, fun L' h => hns fun s => ?_⟩
  let := HasDerivedCategory.standard (Spec A).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of K))
  obtain ⟨-, hL, I, j, hj, hI, e, he⟩ := h
  have := SheafOfModules.isGrothendieckAbelian (Spec A).ringCatSheaf
  have : EnoughInjectives (Spec A).Modules := inferInstance
  let R := injectiveResolution (kernel p)
  have : R.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  have hq : QuasiIso R.ι' := inferInstance
  obtain ⟨E⟩ := @nonempty_homotopyEquiv_of_resolutions _ _ _
    ((HomologicalComplex.single (Spec A).Modules (ComplexShape.up ℤ) 0).obj (kernel p))
    R.cochainComplex I this hI R.ι' j hq hj
  obtain ⟨i₁⟩ := nonempty_homology_iso (Φ := 𝟭 _) hL
    (EquivalenceSanity.isInvertibleEdge_id _) he 1
  let G := Scheme.Modules.pushforward f
  let t : ((Scheme.Modules.pullback (𝟙 _)).mapHomologicalComplex (.up ℤ)).obj
      ((G.mapHomologicalComplex (.up ℤ)).obj I) ≅ (G.mapHomologicalComplex (.up ℤ)).obj I :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => (Scheme.Modules.pullbackId _).app (G.obj (I.X n)))
      fun m n _ => ((Scheme.Modules.pullbackId _).hom.naturality (G.map (I.d m n))).symm
  have hz : IsZero (((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).homology 1) :=
    (HomologicalComplex.isZero_single_obj_homology _ 0 _ 1 (by decide)).of_iso
      ((G.mapHomotopyEquiv E).toHomologyIso 1 ≪≫
        (HomologicalComplex.homologyFunctor _ _ 1).mapIso t.symm ≪≫ i₁.symm)
  have : Subsingleton (Spec (CommRingCat.of K)) := by
    refine ⟨fun (a b : PrimeSpectrum K) => PrimeSpectrum.ext ?_⟩
    have hbot (z : PrimeSpectrum K) : z.asIdeal = ⊥ :=
      (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
    rw [hbot a, hbot b]
  have : Nonempty (Spec (CommRingCat.of K)) :=
    ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)⟩
  have := preservesHomology_moduleSpecΓFunctor (CommRingCat.of K)
  have : (moduleSpecΓFunctor (R := CommRingCat.of K) : (Spec (CommRingCat.of K)).Modules ⥤
      ModuleCat.{u} (CommRingCat.of K)).Additive := moduleSpecΓFunctor_additive
  have := Scheme.Modules.sectionsFunctor_additive f
  have hΓ : IsZero ((((Scheme.Modules.sectionsFunctor f).mapHomologicalComplex (.up ℤ)).obj
      R.cochainComplex).homology 1) :=
    ((moduleSpecΓFunctor (R := CommRingCat.of K)).map_isZero hz).of_iso
      ((((G.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex).sc 1).mapHomologyIso
        (moduleSpecΓFunctor (R := CommRingCat.of K)))
  obtain ⟨c⟩ := Scheme.Modules.nonempty_cohomology_iso_resolution f R 1
  obtain ⟨a, ha⟩ := @Scheme.Modules.surjective_app_top_of_isZero_cohomology_one _ _ f _ _ _ _
    p ‹Epi p› (hΓ.of_iso c) (fun _ => s)
  exact ⟨a, congr_fun ha ⟨trivial⟩⟩

end Pushforward

end ClassicalLanglands.DeRhamFourierSanity

end
