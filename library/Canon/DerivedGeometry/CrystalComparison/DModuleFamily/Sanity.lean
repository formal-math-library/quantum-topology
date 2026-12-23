import Canon.ClassicalLanglands.QuasiCoherentFamily.Sanity
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.FamilyFibre

/-!
# Tests for the family of derived categories of D-modules

Every class of smooth schemes over a field of characteristic zero has a family, which is unique and
a coCartesian fibration.  Its coCartesian edges are inverse images and tensor products of K-flat
complexes.  It inverts exactly the quasi-isomorphisms, and over a quasi-compact separated scheme its
fibre is the localisation of all complexes of quasi-coherent D-modules at the quasi-isomorphisms.

If some scheme is not empty, then neither the tuples themselves nor their schemes and lengths alone
are a family.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry
open CochainComplex HomologicalComplex InfinityCat.RelativeLocalization
open AlgebraicGeometry.Scheme (KFlatTuple IsDerivedQCohFamily operatorBase)
open DerivedGeometry.SmoothCrystals
open scoped ZeroObject

namespace DerivedGeometry.DModuleFamilySanity

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom]

variable (P) in
/-- Every class of smooth schemes has a family, and it is a coCartesian fibration. -/
theorem exists_family :
    ∃ (E : SSet.{u + 1}) (L : nerve (DModuleTuple P) ⟶ E) (q : E ⟶ operatorBase P),
      IsDerivedDModuleFamily L q ∧ IsCoCartesianFibration q := by
  obtain ⟨E, L, q, hE, hq, hLq, hL⟩ := exists_localization_over_large
    (DModuleTuple.hasCoCartesianLifts_of_smooth fun X hX => hP ⟨X, hX⟩)
    (DModuleTuple.isStableVertical_verticalPart fun X hX => hP ⟨X, hX⟩)
  exact ⟨E, L, q, ⟨hLq, isLocalization_of_isLocalizationAt_mem
    ((IsDerivedDModuleFamily.isLocalizationAt_verticalPart_iff L).1 hL)⟩, hq⟩

section Family

variable {E E' : SSet.{u + 1}} {L : nerve (DModuleTuple P) ⟶ E} {q : E ⟶ operatorBase P}
  {L' : nerve (DModuleTuple P) ⟶ E'} {q' : E' ⟶ operatorBase P}

/-- Every family is a coCartesian fibration. -/
theorem isCoCartesianFibration (hq : IsDerivedDModuleFamily L q) : IsCoCartesianFibration q :=
  hq.isCoCartesianFibration

/-- A family is unique up to equivalence over the base, compatibly with the complexes. -/
theorem exists_equivalence (hq : IsDerivedDModuleFamily L q) (hq' : IsDerivedDModuleFamily L' q') :
    ∃ T : E ⟶ E', IsEquivalence T ∧ T ≫ q' = q ∧ AreNaturallyEquivalentOver q' (L ≫ T) L' :=
  have := hq.isLocalization.1
  have := hq'.isLocalization.1
  exists_equivalence_over_of_isLocalizationAt hq'.isCoCartesianFibration hq.isLocalizationAt
    hq'.isLocalizationAt (hq.comp_proj.trans hq'.comp_proj.symm)

/-- What is equivalent to a family over the base, compatibly with the complexes, is a family: the
families form one class up to equivalence. -/
theorem isDerivedDModuleFamily_iff (hq : IsDerivedDModuleFamily L q) :
    IsDerivedDModuleFamily L' q' ↔ ∃ T : E ⟶ E', IsEquivalence T ∧ T ≫ q' = q ∧
      AreNaturallyEquivalentOver q' (L ≫ T) L' := by
  refine ⟨exists_equivalence hq, ?_⟩
  rintro ⟨T, hT, hTq, h⟩
  have := hT.2.1
  refine ⟨?_, isLocalization_of_isLocalizationAt_mem
    (CobordismGeneral.Localisation.isLocalizationAt_of_natEquiv inferInstance hT.2.1
      (isLocalizationAt_comp_of_isEquivalence hq.isLocalizationAt hT)
      (CobordismGeneral.Localisation.natEquiv_of_areNaturallyEquivalent
        h.areNaturallyEquivalent))⟩
  obtain ⟨-, H, -, h₁, hH, -⟩ := h
  rw [← h₁, Category.assoc, hH, ← Category.assoc, Category.assoc L, hTq, hq.comp_proj]
  simp

/-- A tuple goes to an object over its scheme and its length. -/
theorem app_proj (hq : IsDerivedDModuleFamily L q) (A : DModuleTuple P) :
    q.app (op ⦋0⦌) (L.app (op ⦋0⦌) (nerveEquiv.symm A)) =
      nerveEquiv.symm (DModuleTuple.proj.{u}.obj A) :=
  (congrArg (fun t => t.app (op ⦋0⦌) (nerveEquiv.symm A)) hq.comp_proj).trans
    (ComposableArrows.ext₀ rfl)

/-- Derived inverse images and tensor products are given by those of K-flat complexes. -/
theorem isCoCartesianEdge_app (hq : IsDerivedDModuleFamily L q) {A B : DModuleTuple P} (f : A ⟶ B)
    (hf : DModuleTuple.proj.{u}.IsStronglyCocartesian (DModuleTuple.proj.{u}.map f) f) :
    IsCoCartesianEdge q (L.app _ (ComposableArrows.mk₁ f)) :=
  hq.isCoCartesianEdge_app f hf

/-- Forgetting the action of differential operators is a functor from the family of derived
categories of D-modules to that of quasi-coherent sheaves. -/
theorem exists_forget (hq : IsDerivedDModuleFamily L q) {E₀ : SSet.{u + 1}}
    {L₀ : nerve (KFlatTuple P) ⟶ E₀} {q₀ : E₀ ⟶ operatorBase P}
    (hq₀ : IsDerivedQCohFamily P L₀ q₀) :
    ∃ T : E ⟶ E₀, T ≫ q₀ = q ∧
      AreNaturallyEquivalentOver q₀ (L ≫ T) (nerveMap DModuleTuple.forget ≫ L₀) := by
  have := hq.isLocalization.1
  have := hq₀.isLocalization.1
  refine exists_extension_over_of_isLocalizationAt hq₀.isCoCartesianFibration hq.isLocalizationAt
    (fun e he => (isLocalizationAt_mem_of_isLocalization hq₀.isLocalization).1 _ he) ?_
  rw [hq.comp_proj, Category.assoc, hq₀.comp_proj]
  rfl

end Family

section Fibre

variable (X : P.FullSubcategory) {E : SSet.{u + 1}} {L : nerve (DModuleTuple P) ⟶ E}
  {q : E ⟶ operatorBase P}

/-- **A family inverts exactly the quasi-isomorphisms** among the maps of complexes of D-modules. -/
theorem isInvertibleEdge_iff (hq : IsDerivedDModuleFamily L q)
    {K M : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ M) :
    E.IsInvertibleEdge (L.app _ (ComposableArrows.mk₁ ((DModuleTuple.single X).map φ))) ↔
      QuasiIso φ.hom := by
  have : Quasicategory E := hq.isLocalization.1
  refine ⟨fun h => ?_, fun h => hq.isLocalizationAt.1 _ ?_⟩
  · let e := (nerve.edgeMk φ).map (hq.singles X)
    have he : InfinityCat.IsInvertibleEdge e :=
      isInvertibleEdge_of_map_fibre (isInvertibleEdge_of_edge_eq ?_
        (CobordismGeneral.Localisation.isInvertibleEdge_mk' h))
    · refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
      let G := (isKFlatDModuleComplex X.obj).ι ⋙ HomologicalComplex.homologyFunctor _ _ n ⋙
        (ULiftHom.up : _ ⥤ ULiftHom.{u + 1} _)
      obtain ⟨F, ⟨θ⟩⟩ := exists_extension_of_isLocalizationAt (hq.isLocalizationAt_singles X) G
        fun K M f (hf : QuasiIso f.hom) => by
          have : IsIso (HomologicalComplex.homologyMap f.hom n) :=
            (quasiIsoAt_iff_isIso_homologyMap f.hom n).1 (hf.quasiIsoAt n)
          exact inferInstanceAs (IsIso (ULiftHom.up.map (HomologicalComplex.homologyMap f.hom n)))
      have h₁ : IsIso ((functorOfMap (hq.singles X ≫ F)).map φ) :=
        (isInvertibleEdge_iff_isIso_homEquiv _).1 (he.map F)
      have h₂ : IsIso (G.map φ) := (NatIso.isIso_map_iff θ φ).1 h₁
      exact Functor.map_isIso ULiftHom.down (G.map φ)
    · exact (congrArg (L.app _) (nerveMap_app_mk₁ (F := DModuleTuple.single X) φ)).symm.trans
        (congrArg (fun t => t.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) (hq.singles_ι X)).symm
  · change DModuleTuple.quasiIso P (DModuleTuple.singleMap X φ)
    rw [DModuleTuple.singleMap_eq_tupleMap]
    exact ((DModuleTuple.verticalPart_tupleMap_single_iff X φ).2 h).2

/-- **Over a quasi-compact separated scheme the fibre is the derived category**: the localisation of
all complexes of quasi-coherent D-modules at the quasi-isomorphisms. -/
theorem exists_isLocalization_complexes (hq : IsDerivedDModuleFamily L q) [X.obj.left.IsSeparated]
    [CompactSpace X.obj.left] :
    ∃ j : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ IsDerivedDModuleFamily.fibreAt q X,
      InfinityCat.IsLocalization j {e | qcQuasiIso X.obj (e : ComposableArrows _ 1).hom} ∧
      AreNaturallyEquivalentOver q (nerveMap (fromKFlat X.obj) ≫ j ≫ (fibre q _).ι)
        (nerveMap (DModuleTuple.single X) ≫ L) :=
  hq.exists_isLocalization_complexes X

end Fibre

section Examples

variable (X : P.FullSubcategory)

/-- The zero complex. -/
def zeroKFlat (X : Over (Spec (CommRingCat.of k))) : (isKFlatDModuleComplex X).FullSubcategory :=
  ⟨0, Scheme.isKFlatQuasicoherent_of_isZero _ ((forgetActionComplex X).map_isZero (isZero_zero _))⟩

/-- The map from the structure sheaf to zero. -/
def structureToZero (X : Over (Spec (CommRingCat.of k))) : structureKFlat X ⟶ zeroKFlat X :=
  ObjectProperty.homMk 0

omit [CharZero k] in
/-- The structure sheaf of a non-empty scheme does not vanish. -/
theorem not_isZero_structureModule (X : Over (Spec (CommRingCat.of k))) [Nonempty X.left] :
    ¬ IsZero ((forgetAction X).obj (structureModule X)) := fun h => by
  have hu : IsZero (SheafOfModules.unit X.left.ringCatSheaf : X.left.Modules) :=
    h.of_iso (forgetActionStructureModuleIso X).symm
  have : Nonempty (⊤ : X.left.Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
  exact one_ne_zero (α := Γ(X.left, ⊤))
    (Scheme.KFlatEmpty.eq_zero_of_isZero hu (U := ⊤) (1 : Γ(X.left, ⊤)))

omit [CharZero k] in
/-- It is no quasi-isomorphism on a non-empty scheme. -/
theorem not_quasiIso_structureToZero (X : Over (Spec (CommRingCat.of k))) [Nonempty X.left] :
    ¬ QuasiIso (structureToZero X).hom := fun h => by
  have h0 : IsIso (homologyMap (structureToZero X).hom 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (h.quasiIsoAt 0)
  exact not_isZero_structureModule X ((forgetAction X).map_isZero
    (((homologyFunctor _ (ComplexShape.up ℤ) 0).map_isZero (isZero_zero _)).of_iso
      ((singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (structureModule X)).symm ≪≫
        @asIso _ _ _ _ _ h0)))

/-- Scheme and length alone are no family if a scheme is not empty. -/
theorem not_isDerivedDModuleFamily_proj [Nonempty X.obj.left] :
    ¬ IsDerivedDModuleFamily (nerveMap (DModuleTuple.proj.{u} (P := P))) (𝟙 _) := fun h => by
  refine not_quasiIso_structureToZero X.obj
    ((isInvertibleEdge_iff X h (structureToZero X.obj)).1 ?_)
  rw [nerveMap_app_mk₁]
  have : IsIso (DModuleTuple.proj.{u}.map ((DModuleTuple.single X).map (structureToZero X.obj))) :=
    inferInstanceAs (IsIso (𝟙 ((op X, FinPtd.of.{u + 1} 1) :
      P.FullSubcategoryᵒᵖ × FinPtd.{u + 1})))
  exact isInvertibleEdge_nerve_mk₁ _

/-- The cone of the identity of the structure sheaf, a contractible complex. -/
def coneKFlat (X : Over (Spec (CommRingCat.of k))) : (isKFlatDModuleComplex X).FullSubcategory :=
  ⟨mappingCone (𝟙 (structureKFlat X).obj), isKFlatQuasicoherent_of_iso
    (mappingCone.mapHomologicalComplexIso (𝟙 (structureKFlat X).obj) (forgetAction X) ≪≫
      eqToIso (by rw [CategoryTheory.Functor.map_id])).symm
    (Scheme.isKFlatQuasicoherent_cone_id _ (structureKFlat X).property)⟩

/-- The map from zero to the contractible complex. -/
def zeroToCone (X : Over (Spec (CommRingCat.of k))) : zeroKFlat X ⟶ coneKFlat X :=
  ObjectProperty.homMk 0

omit [CharZero k] in
/-- It is a quasi-isomorphism. -/
theorem quasiIso_zeroToCone (X : Over (Spec (CommRingCat.of k))) :
    QuasiIso (zeroToCone X).hom := by
  refine ⟨fun n => (quasiIsoAt_iff_exactAt _ _ ?_).2 ?_⟩
  · exact ShortComplex.exact_of_isZero_X₂ _ ((eval _ _ n).map_isZero (isZero_zero _))
  · exact (CochainComplex.quasiIso_iff_acyclic_mappingCone _).1 inferInstance n

omit [CharZero k] hP in
/-- It has no inverse as a map of tuples on a non-empty scheme. -/
theorem not_isIso_zeroToCone [Nonempty X.obj.left] :
    ¬ IsIso ((DModuleTuple.single X).map (zeroToCone X.obj)) := fun h => by
  have hf : IsIso (DModuleTuple.forget.map ((DModuleTuple.single X).map (zeroToCone X.obj))) :=
    inferInstance
  let e₀ : Scheme.KFlatEmpty.zeroFlat X ≅ (underlyingKFlat X.obj).obj (zeroKFlat X.obj) :=
    ObjectProperty.isoMk _ ((isZero_zero _).iso
      ((forgetActionComplex X.obj).map_isZero (isZero_zero _)))
  let e := (KFlatTuple.single X).mapIso e₀ ≪≫ @asIso _ _ _ _ _ hf
  have hz : IsZero ((forgetAction X.obj).obj ((coneKFlat X.obj).obj.X 0)) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    ext U t
    exact congrFun (Scheme.QuasiCoherentFamilySanity.eq_zero_of_iso X e U fun _ => t)
      ⟨0, Nat.one_pos⟩
  let K := (structureKFlat X.obj).obj
  have hK : 𝟙 ((forgetAction X.obj).obj (K.X 0)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← mappingCone.inr_f_snd_v (𝟙 K) 0,
      CategoryTheory.Functor.map_comp]
    exact (congrArg (· ≫ _) (hz.eq_zero_of_tgt _)).trans zero_comp
  exact not_isZero_structureModule X.obj (((IsZero.iff_id_eq_zero _).2 hK).of_iso
    ((forgetAction X.obj).mapIso (singleObjXSelf (ComplexShape.up ℤ) 0 _)).symm)

/-- The tuples themselves are no family if a scheme is not empty. -/
theorem not_isDerivedDModuleFamily_id [Nonempty X.obj.left] :
    ¬ IsDerivedDModuleFamily (𝟙 (nerve (DModuleTuple P)))
      (nerveMap (DModuleTuple.proj.{u} (P := P))) := fun h =>
  not_isIso_zeroToCone X (SSet.isIso_of_isInvertibleEdge_nerve_mk₁ _
    ((isInvertibleEdge_iff X h (zeroToCone X.obj)).2 (quasiIso_zeroToCone X.obj)))

end Examples

end DerivedGeometry.DModuleFamilySanity

end
