import Canon.AlgebraicGeometry.Sites.FlatCohomology
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact

universe w w' v u

open CategoryTheory Limits MonoidalCategory Opposite

attribute [local instance] Sheaf.monoidalCategory

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type w} [CommRing R]
  [HasSheafify J (ModuleCat.{w} R)] [(J.W (A := ModuleCat.{w} R)).IsMonoidal]

/-- The unit sheaf `R` is flat: `- ⊗ R` is isomorphic to the identity functor. -/
theorem isFlat_unit : (𝟙_ (Sheaf J (ModuleCat.{w} R))).IsFlat :=
  ⟨preservesFiniteLimits_of_natIso (rightUnitorNatIso _).symm,
    preservesFiniteColimits_of_natIso (rightUnitorNatIso _).symm⟩

/-- Tensoring with a flat sheaf preserves monomorphisms (the left exactness that is the content
of flatness, since `- ⊗ P` is always right exact). -/
theorem IsFlat.mono_whiskerRight {P : Sheaf J (ModuleCat.{w} R)} (hP : P.IsFlat)
    {F G : Sheaf J (ModuleCat.{w} R)} (f : F ⟶ G) [Mono f] : Mono (f ▷ P) :=
  have := hP.1
  (tensorRight P).map_mono f

/-- Every component of a flat resolution is flat, so tensoring with it preserves
monomorphisms. -/
theorem FlatResolution.mono_whiskerRight {A : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ}
    (F : FlatResolution A) (n : ℤ) {G H : Sheaf J (ModuleCat.{w} R)} (f : G ⟶ H) [Mono f] :
    Mono (f ▷ F.P.X n) :=
  (F.flat n).mono_whiskerRight f

section DerivedTensor

variable [(curriedTensor (Sheaf J (ModuleCat.{w} R))).Additive]
  [∀ X : Sheaf J (ModuleCat.{w} R), ((curriedTensor (Sheaf J (ModuleCat.{w} R))).obj X).Additive]
  [HasDerivedCategory (Sheaf J (ModuleCat.{w} R))]

/-- The derived tensor product is invariant under quasi-isomorphisms of the first argument: a
flat resolution `P → A` composed with a quasi-isomorphism `A → A'` resolves `A'`, and gives the
same `A ⊗^L B = A' ⊗^L B`. It fails for the underived `A ⊗ B`. -/
theorem derivedTensor_comp_quasiIso {A A' B : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ}
    (F : FlatResolution A) (f : A ⟶ A') [QuasiIso f] [HomologicalComplex.HasTensor F.P B] :
    derivedTensor (A := A')
      { P := F.P, π := F.π ≫ f, quasiIso := by have := F.quasiIso; infer_instance,
        flat := F.flat, boundedAbove := F.boundedAbove } B = derivedTensor F B :=
  rfl

/-- The unit complex `R[0]` is its own flat resolution (identity map): its component in degree
`0` is the flat unit sheaf, and the others are zero, hence flat. -/
noncomputable abbrev flatResolutionTensorUnit :
    FlatResolution (HomologicalComplex.tensorUnit (Sheaf J (ModuleCat.{w} R))
      (ComplexShape.up ℤ)) where
  P := HomologicalComplex.tensorUnit _ _
  π := 𝟙 _
  quasiIso := inferInstance
  flat n := by
    by_cases hn : n = 0
    · subst hn
      have e := tensoringRight (Sheaf J (ModuleCat.{w} R)) |>.mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ _))
      exact ⟨@preservesFiniteLimits_of_natIso _ _ _ _ _ _ e isFlat_unit.1,
        @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e isFlat_unit.2⟩
    · have hZ : IsZero (tensorRight ((HomologicalComplex.tensorUnit
          (Sheaf J (ModuleCat.{w} R)) (ComplexShape.up ℤ)).X n)) :=
        Functor.isZero _ fun X => Functor.map_isZero ((curriedTensor _).obj X)
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
      exact ⟨⟨fun _ _ _ => Functor.preservesLimitsOfShape_of_isZero _ hZ _⟩,
        ⟨fun _ _ _ => Functor.preservesColimitsOfShape_of_isZero _ hZ _⟩⟩
  boundedAbove := ⟨0, inferInstance⟩

/-- The unit is neutral for the derived tensor product: computed with the unit resolution,
`R[0] ⊗^L B ≅ B` in the derived category. (The hypothesis that `- ⊗ X` preserves the initial
object follows from the additivity of the tensor in the first variable.) -/
theorem nonempty_derivedTensor_tensorUnit_iso
    [∀ X₂ : Sheaf J (ModuleCat.{w} R),
      PreservesColimit (Functor.empty.{0} _) ((curriedTensor _).flip.obj X₂)]
    (B : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ) :
    Nonempty (derivedTensor flatResolutionTensorUnit B ≅ DerivedCategory.Q.obj B) :=
  ⟨DerivedCategory.Q.mapIso (HomologicalComplex.leftUnitor B)⟩

/-- If the resolving complex is zero (so `A` is acyclic), then `A ⊗^L B` is zero. -/
theorem isZero_derivedTensor_of_isZero {A B : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ}
    (F : FlatResolution A) [HomologicalComplex.HasTensor F.P B] (hP : IsZero F.P) :
    IsZero (derivedTensor F B) := by
  refine Functor.map_isZero _ ((IsZero.iff_id_eq_zero _).2 ?_)
  refine HomologicalComplex.hom_ext _ _ fun n =>
    HomologicalComplex.mapBifunctor.hom_ext fun p q _ => ?_
  exact ((Functor.map_isZero (curriedTensor _) (Functor.map_isZero
    (HomologicalComplex.eval (Sheaf J (ModuleCat.{w} R)) (ComplexShape.up ℤ) p) hP)).obj _)
    |>.eq_of_src _ _

end DerivedTensor

/-- `Ext^0_m(F, G)` is the group of morphisms of sheaves of `ℤ/mℤ`-modules. -/
theorem nonempty_extMod_zero_addEquiv {m : ℕ} [HasSheafify J (ModuleCat.{w} (ZMod m))]
    [HasExt.{w'} (Sheaf J (ModuleCat.{w} (ZMod m)))] (F G : Sheaf J (ModuleCat.{w} (ZMod m))) :
    Nonempty (ExtMod F G 0 ≃+ (F ⟶ G)) :=
  ⟨Abelian.Ext.addEquiv₀⟩

/-- For `m = 1`, `ℤ/1ℤ` is the zero ring, every sheaf of modules over it is zero, and all the
groups `Ext^r_1(F, G)` are trivial. -/
theorem subsingleton_extMod_one [HasSheafify J (ModuleCat.{w} (ZMod 1))]
    [HasExt.{w'} (Sheaf J (ModuleCat.{w} (ZMod 1)))] (F G : Sheaf J (ModuleCat.{w} (ZMod 1)))
    (r : ℕ) : Subsingleton (ExtMod F G r) := by
  have hF : IsZero F := (IsZero.iff_id_eq_zero _).2 (by
    ext U x
    have := Module.subsingleton (ZMod 1) (F.obj.obj U)
    exact Subsingleton.elim _ _)
  let := HasDerivedCategory.standard (Sheaf J (ModuleCat.{w} (ZMod 1)))
  exact ⟨fun a b => Abelian.Ext.homEquiv.injective
    ((Functor.map_isZero (DerivedCategory.singleFunctor _ 0) hF).eq_of_src _ _)⟩

/-- The Ext sheaf into a zero sheaf is zero. -/
theorem isZero_extSheaf_of_isZero {R : Type v} [CommRing R] [HasSheafify J (ModuleCat.{v} R)]
    [(J.W (A := ModuleCat.{v} R)).IsMonoidal] [HasExt.{w'} (Sheaf J (ModuleCat.{v} R))]
    (K : GrothendieckTopology C) [HasSheafify K AddCommGrpCat.{w'}]
    (F F' : Sheaf J (ModuleCat.{v} R)) (hF' : IsZero F') (r : ℕ) :
    IsZero (extSheaf K F F' r) := by
  let := HasDerivedCategory.standard (Sheaf J (ModuleCat.{v} R))
  refine Functor.map_isZero _ (Functor.isZero _ fun V => ?_)
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => Abelian.Ext.homEquiv.injective ?_⟩
  exact (Functor.map_isZero _
    (Functor.map_isZero (DerivedCategory.singleFunctor _ 0) hF')).eq_of_tgt _ _

/-- The Ext sheaf out of a zero sheaf is zero (the tensor is additive in its first variable, so
`0 ⊗ R[V] = 0`). -/
theorem isZero_extSheaf_of_isZero_left {R : Type v} [CommRing R]
    [HasSheafify J (ModuleCat.{v} R)] [(J.W (A := ModuleCat.{v} R)).IsMonoidal]
    [(curriedTensor (Sheaf J (ModuleCat.{v} R))).Additive]
    [HasExt.{w'} (Sheaf J (ModuleCat.{v} R))] (K : GrothendieckTopology C)
    [HasSheafify K AddCommGrpCat.{w'}] (F F' : Sheaf J (ModuleCat.{v} R)) (hF : IsZero F)
    (r : ℕ) : IsZero (extSheaf K F F' r) := by
  let := HasDerivedCategory.standard (Sheaf J (ModuleCat.{v} R))
  refine Functor.map_isZero _ (Functor.isZero _ fun V => ?_)
  refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun a b => Abelian.Ext.homEquiv.injective ?_⟩
  exact (Functor.map_isZero (DerivedCategory.singleFunctor _ 0)
    ((Functor.map_isZero (curriedTensor _) hF).obj _)).eq_of_src _ _

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Scheme

/-- `f_*` does not change sections: it is the identity on underlying presheaves. -/
theorem flatToEtale_obj_obj (X : Scheme.{u}) (A : Type w) [Category.{w'} A]
    (F : Sheaf (fppfTopology.over X) A) : ((flatToEtale X A).obj F).obj = F.obj :=
  rfl

/-- `f_*` is fully faithful: a morphism of étale sheaves between fppf sheaves is a morphism of
fppf sheaves. -/
theorem flatToEtale_full_faithful (X : Scheme.{u}) (A : Type w) [Category.{w'} A] :
    (flatToEtale X A).Full ∧ (flatToEtale X A).Faithful :=
  ⟨ObjectProperty.full_ιOfLE _, ObjectProperty.faithful_ιOfLE _⟩

variable (K : Type u) [Field K]

/-- The degree-`0` Čech cochains for `Spec L → Spec K` are the sections `F(L)`. -/
theorem nonempty_cechComplex_X_zero_iso (L : Type u) [Field L] [Algebra K L]
    (F : Sheaf (fppfTopology.over (Spec (.of K))) AddCommGrpCat.{u}) :
    Nonempty ((((cechComplexFunctor (fun _ : Unit => Over.mk (Spec.map (CommRingCat.ofHom
      (algebraMap K L))))).obj F.obj).X 0) ≅
        F.obj.obj (op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))))) :=
  ⟨productUniqueIso (β := Fin 1 → Unit) _ ≪≫
    F.obj.mapIso (productUniqueIso (β := Fin 1) _).symm.op⟩

/-- The Čech cohomology of the zero sheaf vanishes. -/
theorem isZero_cechCohomologyOfExtension (L : Type u) [Field L] [Algebra K L]
    [FiniteDimensional K L] (F : Sheaf (fppfTopology.over (Spec (.of K))) AddCommGrpCat.{u})
    (hF : IsZero F) (r : ℕ) : IsZero (cechCohomologyOfExtension K L F r) := by
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2 ?_)
  refine Pi.hom_ext _ _ fun i => ?_
  exact (Functor.map_isZero ((sheafToPresheaf _ _) ⋙ (CategoryTheory.evaluation _ _).obj _)
    hF).eq_of_tgt _ _

/-- The colimit `Ȟ^r(K, F)` of the zero sheaf vanishes. -/
theorem isZero_cechCohomology (Ka : Type u) [Field Ka] [Algebra K Ka] [IsAlgClosure K Ka]
    (F : Sheaf (fppfTopology.over (Spec (.of K))) AddCommGrpCat.{u}) (hF : IsZero F) (r : ℕ) :
    IsZero (cechCohomology K Ka F r) := by
  refine (IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun j => ?_)
  refine IsZero.eq_of_src ?_ _ _
  refine ShortComplex.isZero_homology_of_isZero_X₂ _ ((IsZero.iff_id_eq_zero _).2 ?_)
  refine Pi.hom_ext _ _ fun i => ?_
  exact (Functor.map_isZero ((sheafToPresheaf _ _) ⋙ (CategoryTheory.evaluation _ _).obj _)
    hF).eq_of_tgt _ _

end AlgebraicGeometry.Scheme

namespace CategoryTheory.Sheaf

section DerivedCategoryAgreement

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type w) [CommRing R]
  [HasSheafify J (ModuleCat.{w} R)] [HasDerivedCategory (Sheaf J (ModuleCat.{w} R))]

/-- Mathlib's `DerivedCategory` of the sheaves of `R`-modules on a site is the source's `D(X)`:
the functor `Qh` from the homotopy category `K(X)` (complexes, with homotopy classes of maps)
is a localization at the quasi-isomorphisms, the functor `Q` from the category of complexes
`C(X)` factors through `K(X)` by `Qh`, and `Q` sends exactly the quasi-isomorphisms to
isomorphisms. Catalogue: nt-def-derived-category. -/
theorem derivedCategory_agreement :
    (DerivedCategory.Qh : HomotopyCategory (Sheaf J (ModuleCat.{w} R)) (ComplexShape.up ℤ) ⥤
        DerivedCategory (Sheaf J (ModuleCat.{w} R))).IsLocalization
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ∧
    Nonempty (HomotopyCategory.quotient _ _ ⋙ DerivedCategory.Qh ≅
      (DerivedCategory.Q : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ ⥤
        DerivedCategory (Sheaf J (ModuleCat.{w} R)))) ∧
    ∀ {A B : CochainComplex (Sheaf J (ModuleCat.{w} R)) ℤ} (f : A ⟶ B),
      IsIso (DerivedCategory.Q.map f) ↔ QuasiIso f :=
  ⟨inferInstance, ⟨DerivedCategory.quotientCompQhIso _⟩,
    fun f => DerivedCategory.isIso_Q_map_iff_quasiIso _ f⟩

end DerivedCategoryAgreement

namespace FlatResolutionPrep

/-- The sheaf tensor `X ⊗ Z` with a zero sheaf `Z` is zero: it is the sheafification of the
presheaf `U ↦ X(U) ⊗ Z(U)`, whose values are zero. -/
theorem isZero_tensorObj_of_isZero {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Type w} [CommRing R] [HasSheafify J (ModuleCat.{w} R)]
    [(J.W (A := ModuleCat.{w} R)).IsMonoidal] (X : Sheaf J (ModuleCat.{w} R))
    {Z : Sheaf J (ModuleCat.{w} R)} (hZ : IsZero Z) : IsZero (X ⊗ Z) := by
  let L := presheafToSheaf J (ModuleCat.{w} R)
  let ι := sheafToPresheaf J (ModuleCat.{w} R)
  have hιZ : IsZero (ι.obj Z) := Functor.map_isZero ι hZ
  have hP : IsZero (ι.obj X ⊗ ι.obj Z) :=
    Functor.isZero _ fun U => Functor.map_isZero (tensorLeft ((ι.obj X).obj U))
      (hιZ.obj U)
  exact (Functor.map_isZero L hP).of_iso
    ((sheafificationIso X ⊗ᵢ sheafificationIso Z) ≪≫ Functor.Monoidal.μIso L _ _)

/-- The base scheme `Spec ℤ`. -/
noncomputable abbrev specZ : AlgebraicGeometry.Scheme.{0} := AlgebraicGeometry.Spec (.of ℤ)

/-- The big flat site `(Spec ℤ)_fl`: schemes over `Spec ℤ` with the fppf topology. -/
noncomputable abbrev flatSiteZ : GrothendieckTopology (Over specZ) :=
  AlgebraicGeometry.Scheme.fppfTopology.over specZ

/-- The forgetful functor of abelian groups (`ULift ℤ`-modules) preserves the filtered colimits
over the covers of `(Spec ℤ)_fl`, whose morphisms live in a smaller universe. -/
instance preservesColimitsOfShape_cover_forget (X : Over specZ) :
    PreservesColimitsOfShape (flatSiteZ.Cover X)ᵒᵖ (forget (ModuleCat.{1} (ULift.{1} ℤ))) :=
  have : IsFiltered (ULiftHom.{1} (flatSiteZ.Cover X)ᵒᵖ) :=
    IsFiltered.of_equivalence ULiftHom.equiv
  have := PreservesFilteredColimitsOfSize.preserves_filtered_colimits
    (F := forget (ModuleCat.{1} (ULift.{1} ℤ))) (ULiftHom.{1} (flatSiteZ.Cover X)ᵒᵖ)
  preservesColimitsOfShape_of_equiv ULiftHom.equiv.symm _

/-- Sheaves of abelian groups on the big flat site `(Spec ℤ)_fl`. -/
abbrev FlatSheafZ := Sheaf flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ))

/-- The constant sheaf `ℤ` on `(Spec ℤ)_fl`, the unit of the sheaf tensor. -/
noncomputable abbrev constZ : FlatSheafZ := 𝟙_ FlatSheafZ

/-- Multiplication by `2` on the constant sheaf `ℤ`. -/
noncomputable def two : constZ ⟶ constZ := (2 : ℤ) • 𝟙 _

/-- The short exact sequence `0 → ℤ → ℤ → ℤ/2 → 0` of sheaves on `(Spec ℤ)_fl`, with
`ℤ/2` realised as the cokernel of multiplication by `2`. -/
noncomputable def twoSeq : ShortComplex FlatSheafZ :=
  ShortComplex.mk two (cokernel.π two) (cokernel.condition two)

/-- The sequence `0 → ℤ → ℤ → ℤ/2 → 0` as complexes concentrated in degree `0`. -/
noncomputable def twoSeqComplex : ShortComplex (CochainComplex FlatSheafZ ℤ) :=
  twoSeq.map (HomologicalComplex.single FlatSheafZ (ComplexShape.up ℤ) 0)

/-- `0 → ℤ[0] → ℤ[0] → (ℤ/2)[0] → 0` is short exact: multiplication by `2` on the constant
sheaf is the sheafification of the injective multiplication by `2` on the constant presheaf,
hence mono, as sheafification is left exact. -/
theorem twoSeqComplex_shortExact : twoSeqComplex.ShortExact := by
  have hpre : Mono ((2 : ℤ) • 𝟙 (𝟙_ ((Over specZ)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ)))) := by
    have (U : (Over specZ)ᵒᵖ) : Mono (((2 : ℤ) • 𝟙 (𝟙_ ((Over specZ)ᵒᵖ ⥤
        ModuleCat.{1} (ULift.{1} ℤ)))).app U) := by
      rw [NatTrans.app_zsmul, NatTrans.id_app, ModuleCat.mono_iff_injective]
      intro (x : ULift.{1} ℤ) (y : ULift.{1} ℤ) h
      have h2 : (2 : ULift.{1} ℤ) * x = 2 * y := by simpa using h
      have h3 := congrArg ULift.down h2
      change 2 * x.down = 2 * y.down at h3
      exact ULift.ext _ _ (by omega)
    exact NatTrans.mono_of_mono_app _
  have hmono : Mono two := by
    let L := presheafToSheaf flatSiteZ (ModuleCat.{1} (ULift.{1} ℤ))
    have h : two = Functor.LaxMonoidal.ε L ≫ L.map ((2 : ℤ) • 𝟙 _) ≫
        (Functor.Monoidal.εIso L).inv := by
      rw [L.map_zsmul, L.map_id]
      simp [two]
    rw [h]
    infer_instance
  have hseq : twoSeq.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel two)
      mono_f := hmono
      epi_g := inferInstanceAs (Epi (cokernel.π two)) }
  exact hseq.map_of_exact _

/-- A sheaf isomorphic to a flat sheaf is flat. -/
theorem isFlat_of_iso {X Y : FlatSheafZ} (e : X ≅ Y) (hY : Y.IsFlat) : X.IsFlat :=
  have e' := (tensoringRight FlatSheafZ).mapIso e.symm
  ⟨@preservesFiniteLimits_of_natIso _ _ _ _ _ _ e' hY.1,
    @preservesFiniteColimits_of_natIso _ _ _ _ _ _ e' hY.2⟩

/-- A zero sheaf is flat: tensoring with it is the zero functor. -/
theorem isFlat_of_isZero {X : FlatSheafZ} (hX : IsZero X) : X.IsFlat :=
  have hZ : IsZero (tensorRight X) :=
    Functor.isZero _ fun Y => isZero_tensorObj_of_isZero Y hX
  ⟨⟨fun _ _ _ => Functor.preservesLimitsOfShape_of_isZero _ hZ _⟩,
    ⟨fun _ _ _ => Functor.preservesColimitsOfShape_of_isZero _ hZ _⟩⟩

/-- The flat resolution `ℤ --2--> ℤ` (in degrees `-1` and `0`) of the sheaf `ℤ/2` placed in
degree `0`, on the big flat site `(Spec ℤ)_fl`: the mapping cone of multiplication by `2`,
mapped to its cokernel. Both terms are the constant sheaf `ℤ`, which is flat.
See more: Milne, Arithmetic duality theorems, pp. 230–231, prose.
Catalogue: nt-con-derived-tensor-product. -/
noncomputable def res2_prepWitness :
    FlatResolution (C := Over specZ) (J := flatSiteZ) (R := ULift.{1} ℤ)
      ((HomologicalComplex.single FlatSheafZ (ComplexShape.up ℤ) 0).obj (cokernel two)) where
  P := CochainComplex.mappingCone twoSeqComplex.f
  π := CochainComplex.mappingCone.descShortComplex twoSeqComplex
  quasiIso := CochainComplex.mappingCone.quasiIso_descShortComplex twoSeqComplex_shortExact
  flat n := by
    have hZ : constZ.IsFlat := isFlat_unit (C := Over specZ) (J := flatSiteZ) (R := ULift.{1} ℤ)
    have e := HomologicalComplex.homotopyCofiber.XIsoBiprod twoSeqComplex.f n (n + 1) rfl
    by_cases h₁ : n = -1
    · subst h₁
      exact isFlat_of_iso (e ≪≫ (isoBiprodZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))).symm ≪≫
          HomologicalComplex.singleObjXIsoOfEq _ _ _ _ (by omega)) hZ
    by_cases h₀ : n = 0
    · subst h₀
      exact isFlat_of_iso (e ≪≫ (isoZeroBiprod
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega))).symm ≪≫
          HomologicalComplex.singleObjXIsoOfEq _ _ _ _ (by omega)) hZ
    refine isFlat_of_isZero ((CochainComplex.mappingCone.isZero_X_iff _ _).2
      ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
        HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩)
  boundedAbove := ⟨0, by
    rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega),
      HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)⟩⟩

end FlatResolutionPrep

end CategoryTheory.Sheaf
