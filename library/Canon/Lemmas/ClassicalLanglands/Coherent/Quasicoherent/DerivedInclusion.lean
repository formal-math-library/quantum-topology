import Canon.Lemmas.Algebra.Homology.DerivedCategory.ExactLeftAdjointHom
import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.CategoryTheory.RestrictedEquivalence
import Canon.Lemmas.CategoryTheory.Triangulated.FamilyDuals
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KInjectiveSections
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.FlatPullback
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.SmallFamily

/-!
# The derived category of quasi-coherent modules as a full subcategory

On a quasi-compact separated scheme the derived category of quasi-coherent modules is a full
subcategory of that of all modules. On an affine scheme this holds because global sections are right
adjoint to the sheaf of a module, and see a complex of quasi-coherent modules as they see its
K-injective resolution. In general the direct images from the members of an affine cover generate.

## Main results

* `AlgebraicGeometry.Scheme.Modules.full_faithful_mapDerivedCategory`
* `AlgebraicGeometry.Scheme.Modules.full_faithful_spec`: the affine case.
-/

universe w w' w'' u

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

section Affine

variable (R : CommRingCat.{u})

/-- Quasi-coherent modules on the spectrum of `R` are `R`-modules. -/
abbrev qcEquivSpec : ModuleCat.{u} R ≌ (qcProp (Spec R)).FullSubcategory := tildeEquiv

instance : (qcEquivSpec R).functor.Additive where
  map_add {_ _ f g} := ObjectProperty.hom_ext _ ((tilde.functor R).map_add (f := f) (g := g))

/-- The sheaf of a module, through quasi-coherent modules. -/
abbrev tildeFunctor : ModuleCat.{u} R ⥤ (Spec R).Modules :=
  (qcEquivSpec R).functor ⋙ (qcProp (Spec R)).ι

/-- Global sections on the spectrum of `R`, as `R`-modules. -/
def specSections : (Spec R).Modules ⥤ ModuleCat.{u} R := moduleSpecΓFunctor

/-- The sheaf of a module is left adjoint to global sections. -/
def tildeFunctorAdjunction : tildeFunctor R ⊣ specSections R := tilde.adjunction

instance : (specSections R).Additive where
  map_add := rfl

/-- The underlying groups are those of global sections. -/
def specSectionsForgetIso :
    specSections R ⋙ forget₂ (ModuleCat.{u} R) Ab.{u} ≅ openSectionsFunctor ⊤ :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

instance : IsIso (tildeFunctorAdjunction R).unit :=
  inferInstanceAs (IsIso (tilde.adjunction (R := R)).unit)

variable [HasDerivedCategory.{w} (Spec R).Modules]

/-- The derived category of `R`-modules is a full subcategory of that of modules on the
spectrum. -/
theorem map_bijective_tildeFunctor [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
    (X N : DerivedCategory (ModuleCat.{u} R)) :
    Function.Bijective ((tildeFunctor R).mapDerivedCategory.map : (X ⟶ N) → _) := by
  have := SheafOfModules.isGrothendieckAbelian (Spec R).ringCatSheaf
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} (Spec R).Modules
  let M := DerivedCategory.Q.objPreimage N
  refine (tildeFunctor R).mapDerivedCategory.map_bijective_of_iso (Iso.refl X)
    (DerivedCategory.Q.objObjPreimageIso N) ?_
  let F := (tildeFunctor R).mapHomologicalComplex (ComplexShape.up ℤ)
  let φ : F.obj M ⟶ I.obj (F.obj M) := η.app _
  have : QuasiIso φ := (h _).2.1
  have := (h (F.obj M)).2.2.1
  refine (tildeFunctorAdjunction R).map_bijective_of_resolution φ ?_ X
  have : IsIso ((tildeFunctorAdjunction R).mapComplexes.unit.app M) := by
    have (n : ℤ) : IsIso (((tildeFunctorAdjunction R).mapComplexes.unit.app M).f n) :=
      inferInstanceAs (IsIso ((tildeFunctorAdjunction R).unit.app (M.X n)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have : QuasiIso (((specSections R).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (ModuleCat.{u} R) Ab.{u})]
    let α := NatIso.mapHomologicalComplex (specSectionsForgetIso R) (ComplexShape.up ℤ)
    have : QuasiIso (((openSectionsFunctor ⊤).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) :=
      quasiIso_openSections_map_resolution η (fun L => ⟨(h L).2.1, (h L).2.2.1⟩)
      (((qcEquivSpec R).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
      (isAffineOpen_top (Spec R))
    have : QuasiIso (((specSections R ⋙ forget₂ (ModuleCat.{u} R) Ab.{u}).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ) := by
      rw [← NatIso.naturality_2 α φ]
      infer_instance
    exact this
  infer_instance

/-- On the spectrum of a ring the derived category of quasi-coherent modules is a full subcategory
of that of all modules. -/
theorem full_faithful_spec [HasDerivedCategory.{w'} (qcProp (Spec R)).FullSubcategory] :
    (qcProp (Spec R)).ι.mapDerivedCategory.Full ∧
      (qcProp (Spec R)).ι.mapDerivedCategory.Faithful := by
  have := HasDerivedCategory.standard (ModuleCat.{u} R)
  let E := (qcEquivSpec R).functor.mapDerivedCategory
  let e : (tildeFunctor R).mapDerivedCategory ≅ E ⋙ (qcProp (Spec R)).ι.mapDerivedCategory :=
    Functor.mapDerivedComp _ _
  have h (X N : DerivedCategory (ModuleCat.{u} R)) :=
    Functor.map_bijective_of_natIso e (map_bijective_tildeFunctor R X N)
  have : (E ⋙ (qcProp (Spec R)).ι.mapDerivedCategory).Full := ⟨fun {X Y} => (h X Y).2⟩
  have : (E ⋙ (qcProp (Spec R)).ι.mapDerivedCategory).Faithful := ⟨fun {X Y} => @(h X Y).1⟩
  let i : E.inv ⋙ E ⋙ (qcProp (Spec R)).ι.mapDerivedCategory ≅
      (qcProp (Spec R)).ι.mapDerivedCategory :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  exact ⟨.of_iso i, .of_iso i⟩

end Affine

section OpenImmersion

variable {X Y : Scheme.{u}} (j : X ⟶ Y)

/-- Inverse image along a flat morphism is exact. -/
theorem preservesHomology_pullback_of_flat [Flat j] : (pullback j).PreservesHomology :=
  let Y₀ : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) := Over.mk (specULiftZIsTerminal.from Y)
  let g : Over.mk (j ≫ Y₀.hom) ⟶ Y₀ := Over.homMk j
  have : Flat g.left := ‹Flat j›
  ClassicalLanglands.preservesHomology_pullback g

variable [IsOpenImmersion j]

section Hom

variable [IsAffineHom j]

instance : PreservesFiniteLimits (pullback j) :=
  have := preservesHomology_pullback_of_flat j
  Functor.preservesFiniteLimits_of_preservesHomology _

instance : PreservesFiniteColimits (pullback j) :=
  have := preservesHomology_pullback_of_flat j
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- Restriction to an open subscheme is bijective on morphisms to the direct image of a complex of
quasi-coherent modules. -/
theorem map_bijective_pullback [HasDerivedCategory.{w} Y.Modules]
    [HasDerivedCategory.{w'} X.Modules] (A : DerivedCategory Y.Modules)
    (N : CochainComplex (qcProp X).FullSubcategory ℤ) :
    Function.Bijective ((pullback j).mapDerivedCategory.map :
      (A ⟶ DerivedCategory.Q.obj (((pushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((qcComplexes X).obj N))) → _) := by
  have := SheafOfModules.isGrothendieckAbelian X.ringCatSheaf
  obtain ⟨I, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} X.Modules
  let K := (qcComplexes X).obj N
  let adj := pullbackPushforwardAdjunction j
  let c := adj.mapComplexes.counit.app K
  have : IsIso c := by
    have (n : ℤ) : IsIso (c.f n) := inferInstanceAs (IsIso (adj.counit.app (K.X n)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have := (h K).2.1
  have := (h K).2.2.1
  refine adj.map_bijective_of_resolution (c ≫ η.app K) ?_ A
  rw [Functor.map_comp, adj.mapComplexes.right_triangle_components_assoc]
  exact quasiIso_of_openSections _ fun W hW => quasiIso_openSections_map_resolution η
    (fun L => ⟨(h L).2.1, (h L).2.2.1⟩) N (hW.preimage j)

end Hom

/-- Sections of an inverse image along an open immersion are sections over the image. -/
def pullbackSectionsIso (V : X.Opens) :
    pullback j ⋙ openSectionsFunctor V ≅ openSectionsFunctor (j ''ᵁ V) :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback j).symm (openSectionsFunctor V) ≪≫
    NatIso.ofComponents (fun M => M.restrictAppIso j V) fun _ => rfl

/-- A complex of quasi-coherent modules is exact on an open subscheme exactly if its sections over
the affine opens in there are. -/
theorem acyclic_qcPullback_iff (K : CochainComplex (qcProp Y).FullSubcategory ℤ) :
    (((qcPullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic ↔
      ∀ W : Y.Opens, IsAffineOpen W → W ≤ j.opensRange →
        (((affineSections W).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  let e (V : X.Opens) : qcPullback j ⋙ affineSections V ≅ affineSections (j ''ᵁ V) :=
    Functor.isoWhiskerLeft (qcProp Y).ι (pullbackSectionsIso j V)
  have he (V : X.Opens) (n : ℤ) : (((((qcPullback j).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).sc n).map (affineSections V)).Exact ↔
        ((K.sc n).map (affineSections (j ''ᵁ V))).Exact :=
    ShortComplex.exact_iff_of_iso ((K.sc n).mapNatIso (e V))
  refine ⟨fun h W hW hWj n => ?_, fun h n => ?_⟩
  · have hW' : j ''ᵁ (j ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hWj]
    have := (he (j ⁻¹ᵁ W) n).1
      (exact_affineSections (hW.preimage_of_isOpenImmersion j hWj) (h n))
    rw [hW'] at this
    exact this
  · exact exact_of_exact_affineSections (fun _ : Unit => (⊤ : X.Opens)) ciSup_const
      fun V hV _ => (he V n).2 (h _ (hV.image_of_isOpenImmersion j) (by
        rw [← j.image_top_eq_opensRange]; exact Scheme.Hom.image_mono _ le_top) n)

/-- The direct image of the part of a complex over an affine open of a separated scheme is exact
where the complex is. -/
theorem acyclic_qcPullback_qcPushforward [Y.IsSeparated] [IsAffine X] [QuasiCompact j]
    [QuasiSeparated j] {X' : Scheme.{u}} (j' : X' ⟶ Y) [IsOpenImmersion j']
    (K : CochainComplex (qcProp Y).FullSubcategory ℤ)
    (h : (((qcPullback j').mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    (((qcPullback j').mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((qcPushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((qcPullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))).Acyclic := by
  rw [acyclic_qcPullback_iff] at h ⊢
  intro W hW hWj n
  refine (ShortComplex.exact_iff_of_iso ((K.sc n).mapNatIso (Functor.isoWhiskerLeft (qcProp Y).ι
    (pullbackSectionsIso j (j ⁻¹ᵁ W))))).2 (h (j ''ᵁ (j ⁻¹ᵁ W)) ?_ ?_ n)
  · rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact (isAffineOpen_opensRange j).inf hW
  · exact (j.image_preimage_le W).trans hWj

end OpenImmersion

section AffineOpen

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (j : Spec R ⟶ Y) [IsOpenImmersion j]
  [IsAffineHom j] [HasDerivedCategory.{w} (qcProp Y).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp (Spec R)).FullSubcategory]

instance : IsIso (derivedAffinePushforwardAdjunction j).counit := by
  have : (qcPushforward j).Full := inferInstanceAs
    ((qcProp Y).lift ((qcProp (Spec R)).ι ⋙ pushforward j) _).Full
  have : (qcPushforward j).Faithful := inferInstanceAs
    ((qcProp Y).lift ((qcProp (Spec R)).ι ⋙ pushforward j) _).Faithful
  exact SatakeTheory.isIso_mapDerived_counit (qcPullbackPushforwardAdjunction j)

/-- The inclusion of quasi-coherent modules is bijective on morphisms to the direct image of a
complex of quasi-coherent modules from an affine open. -/
theorem map_bijective_qcPushforward [HasDerivedCategory.{w''} Y.Modules]
    (A : DerivedCategory (qcProp Y).FullSubcategory)
    (B : DerivedCategory (qcProp (Spec R)).FullSubcategory) :
    Function.Bijective ((qcProp Y).ι.mapDerivedCategory.map :
      (A ⟶ (qcPushforward j).mapDerivedCategory.obj B) → _) := by
  have := HasDerivedCategory.standard (Spec R).Modules
  have := (full_faithful_spec R).1
  have := (full_faithful_spec R).2
  let F := (qcProp Y).ι.mapDerivedCategory
  let P := (qcPushforward j).mapDerivedCategory
  let L := (pullback j).mapDerivedCategory
  let e : (qcPullback j).mapDerivedCategory ⋙ (qcProp (Spec R)).ι.mapDerivedCategory ≅ F ⋙ L :=
    (Functor.mapDerivedComp (qcPullback j) (qcProp (Spec R)).ι).symm ≪≫
      Functor.mapDerivedComp (qcProp Y).ι (pullback j)
  let adj := derivedAffinePushforwardAdjunction j
  have : IsIso (adj.unit.app (P.obj B)) :=
    have : IsIso (adj.unit.app (P.obj B) ≫ P.map (adj.counit.app B)) :=
      adj.right_triangle_components B ▸ IsIso.id _
    .of_isIso_comp_right _ (P.map (adj.counit.app B))
  have h₁ : Function.Bijective ((F ⋙ L).map : (A ⟶ P.obj B) → _) :=
    Functor.map_bijective_of_natIso e <|
      ((Functor.FullyFaithful.ofFullyFaithful
        (qcProp (Spec R)).ι.mapDerivedCategory).map_bijective _ _).comp
          (adj.map_bijective_of_isIso_unit A _)
  let N := DerivedCategory.Q.objPreimage B
  let i : F.obj (P.obj B) ≅ DerivedCategory.Q.obj
      (((pushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((qcComplexes (Spec R)).obj N)) :=
    F.mapIso (P.mapIso (DerivedCategory.Q.objObjPreimageIso B).symm ≪≫
      (qcPushforward j).mapDerivedCategoryFactors.app N) ≪≫
      (qcProp Y).ι.mapDerivedCategoryFactors.app _
  have h₂ : Function.Bijective (L.map : (F.obj A ⟶ F.obj (P.obj B)) → _) :=
    L.map_bijective_of_iso (Iso.refl _) i.symm (map_bijective_pullback j _ N)
  exact (Function.Bijective.of_comp_iff' h₂ _).1 h₁

end AffineOpen

variable (Y : Scheme.{u}) [HasDerivedCategory.{w} Y.Modules]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

/-- **On a quasi-compact separated scheme the derived category of quasi-coherent modules is a full
subcategory of that of all modules.** -/
theorem full_faithful_mapDerivedCategory [CompactSpace Y] [Y.IsSeparated] :
    (qcProp Y).ι.mapDerivedCategory.Full ∧ (qcProp Y).ι.mapDerivedCategory.Faithful := by
  obtain ⟨n, U, hU, hcov⟩ := exists_finite_affine_cover Y
  have (i : Fin n) := HasDerivedCategory.standard (qcProp (Spec Γ(Y, U i))).FullSubcategory
  let j (i : Fin n) : Spec Γ(Y, U i) ⟶ Y := (hU i).fromSpec
  have (i : Fin n) : IsAffineHom (j i) :=
    have : IsAffineHom (j i ≫ terminal.from Y) := isAffineHom_of_isAffine _
    .of_comp (j i) (terminal.from Y)
  have (i : Fin n) : (qcPushforward (j i)).mapDerivedCategory.Full :=
    (derivedAffinePushforwardAdjunction (j i)).fullyFaithfulROfIsIsoCounit.full
  have (i : Fin n) : (qcPushforward (j i)).mapDerivedCategory.Faithful :=
    (derivedAffinePushforwardAdjunction (j i)).fullyFaithfulROfIsIsoCounit.faithful
  have hz (M : DerivedCategory (qcProp Y).FullSubcategory) (i : Fin n) :
      IsZero ((qcPullback (j i)).mapDerivedCategory.obj M) ↔
        (((qcPullback (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (DerivedCategory.Q.objPreimage M)).Acyclic :=
    ((qcPullback (j i)).mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso M)).isZero_iff.symm.trans
        (SatakeTheory.isZero_mapDerivedCategory_iff _ _)
  let F := (qcProp Y).ι.mapDerivedCategory
  have key (A : DerivedCategory (qcProp Y).FullSubcategory) : ∀ B, F.homBijectiveFrom A B := by
    refine Triangulated.prop_of_family_all (fun i => derivedAffinePushforwardAdjunction (j i))
      (fun M hM => ?_) (fun i i' M hM => ?_) _ fun i B m => ?_
    · refine ((DerivedCategory.isZero_Q_obj_iff_exactAt _).2 fun m => ?_).of_iso
        (DerivedCategory.Q.objObjPreimageIso M).symm
      refine exact_of_exact_affineSections U hcov fun W hW ⟨i, hi⟩ =>
        (acyclic_qcPullback_iff (j i) _).1 ((hz M i).1 (hM i)) W hW ?_ m
      exact hi.trans (hU i).opensRange_fromSpec.ge
    · let P := (qcPushforward (j i)).mapDerivedCategory
      let L := (qcPullback (j i)).mapDerivedCategory
      let K := DerivedCategory.Q.objPreimage M
      let e : P.obj (L.obj M) ≅ DerivedCategory.Q.obj
          (((qcPushforward (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (((qcPullback (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
        P.mapIso (L.mapIso (DerivedCategory.Q.objObjPreimageIso M).symm ≪≫
          (qcPullback (j i)).mapDerivedCategoryFactors.app K) ≪≫
            (qcPushforward (j i)).mapDerivedCategoryFactors.app _
      exact ((SatakeTheory.isZero_mapDerivedCategory_iff _ _).2
        (acyclic_qcPullback_qcPushforward (j i) (j i') K ((hz M i').1 hM))).of_iso
          ((qcPullback (j i')).mapDerivedCategory.mapIso e)
    · exact F.map_bijective_of_iso (Iso.refl A)
        ((qcPushforward (j i)).mapDerivedCategory.commShiftIso m |>.app B)
        (map_bijective_qcPushforward (j i) A (B⟦m⟧))
  have h (A B) : Function.Bijective (F.map : (A ⟶ B) → _) :=
    F.map_bijective_of_iso (Iso.refl A) ((shiftFunctorZero _ ℤ).app B) (key A B 0)
  exact ⟨⟨fun {A B} => (h A B).2⟩, ⟨fun {A B} => @(h A B).1⟩⟩

end AlgebraicGeometry.Scheme.Modules
