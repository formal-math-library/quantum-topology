import Canon.Lemmas.CategoryTheory.Triangulated.FamilyMaps
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.AcyclicSections
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.DerivedInclusion
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Extension
import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn
import Canon.Lemmas.ClassicalLanglands.SquareRoot.SheafExact
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Complexes of modules with quasi-coherent cohomology

On a quasi-compact separated scheme the derived category of quasi-coherent modules is the part of
that of all modules with quasi-coherent cohomology. On an affine scheme such a complex, replaced by
a K-injective one, is the sheaf of its global sections. In general it is glued from direct images
from the members of an affine cover.

## Main results

* `AlgebraicGeometry.Scheme.Modules.essImage_mapDerivedCategory`
* `AlgebraicGeometry.Scheme.Modules.exists_qcComplexes_iso_spec`: the affine case.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry ClassicalLanglands DerivedCategory

universe w w' v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms]

/-- The cohomology of a complex does not change in the derived category. -/
theorem homologyIn_Q_obj_iff (K : CochainComplex C ℤ) :
    homologyIn S (Q.obj K) ↔ ∀ n, S (K.homology n) :=
  forall_congr' fun n => S.prop_iff_of_iso ((homologyFunctorFactors C n).app K)

end DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

instance (X : Scheme.{u}) : (qcProp X).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : S.X₁.IsQuasicoherent := h₁
    have : S.X₃.IsQuasicoherent := h₃
    exact isQuasicoherent_X₂_of_shortExact hS

/-- The cohomology of a complex of quasi-coherent modules is quasi-coherent. -/
theorem homologyIn_qcComplexes {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    homologyIn (qcProp X) (Q.obj ((qcComplexes X).obj K)) :=
  (homologyIn_Q_obj_iff _ _).2 fun n =>
    (qcProp X).prop_of_iso ((K.sc n).mapHomologyIso (qcProp X).ι).symm (K.homology n).property

section Affine

variable (R : CommRingCat.{u}) [HasDerivedCategory.{w} (Spec R).Modules]

/-- On the spectrum of a ring, the sheaf of the sections of a K-injective complex with
quasi-coherent cohomology is this complex. -/
theorem quasiIso_counit_of_isKInjective {I : CochainComplex (Spec R).Modules ℤ} [I.IsKInjective]
    (hI : homologyIn (qcProp (Spec R)) (Q.obj I)) :
    QuasiIso ((tildeFunctorAdjunction R).mapComplexes.counit.app I) := by
  have := SheafOfModules.isGrothendieckAbelian (Spec R).ringCatSheaf
  obtain ⟨J, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} (Spec R).Modules
  have hη (L) := (h L).2.1
  have hJ (L) := (h L).2.2.1
  let L := (qcComplexes (Spec R)).obj (((qcEquivSpec R).functor.mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (((specSections R).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
  let c : L ⟶ I := (tildeFunctorAdjunction R).mapComplexes.counit.app I
  let α : L ⟶ J.obj L := η.app L
  let β : I ⟶ J.obj I := η.app I
  have : QuasiIso α := hη L
  have : QuasiIso β := hη I
  have := hJ L
  have := hJ I
  let φ : J.obj L ⟶ J.obj I := J.map c
  have e : α ≫ φ = c ≫ β := (η.naturality c).symm
  let Γ := (openSectionsFunctor (⊤ : (Spec R).Opens)).mapHomologicalComplex (ComplexShape.up ℤ)
  have hΓ : QuasiIso (Γ.map φ) := by
    have : IsIso (Γ.map c) := by
      have (n : ℤ) : IsIso ((Γ.map c).f n) := by
        have : IsIso ((tildeFunctorAdjunction R).unit.app ((specSections R).obj (I.X n)) ≫
            (specSections R).map ((tildeFunctorAdjunction R).counit.app (I.X n))) := by
          rw [Adjunction.right_triangle_components]
          infer_instance
        have := IsIso.of_isIso_comp_left ((tildeFunctorAdjunction R).unit.app
          ((specSections R).obj (I.X n))) ((specSections R).map
            ((tildeFunctorAdjunction R).counit.app (I.X n)))
        exact (NatIso.isIso_map_iff (specSectionsForgetIso R) _).1
          (inferInstanceAs (IsIso ((forget₂ (ModuleCat.{u} R) Ab.{u}).map
            ((specSections R).map ((tildeFunctorAdjunction R).counit.app (I.X n))))))
      exact HomologicalComplex.Hom.isIso_of_components _
    have : QuasiIso (Γ.map α) :=
      quasiIso_openSections_map_resolution η (fun L => ⟨hη L, hJ L⟩) _ (isAffineOpen_top (Spec R))
    have : QuasiIso (Γ.map β) := by
      obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff β).1 inferInstance
      rw [← he]
      exact ((openSectionsFunctor (⊤ : (Spec R).Opens)).mapHomotopyEquiv e).quasiIso_hom
    have : QuasiIso (Γ.map α ≫ Γ.map φ) := by
      rw [← Γ.map_comp, e, Γ.map_comp]
      infer_instance
    exact quasiIso_of_comp_left (Γ.map α) _
  have hφ : QuasiIso φ := by
    refine (CochainComplex.quasiIso_iff_acyclic_mappingCone φ).2 ?_
    have : (CochainComplex.mappingCone φ).IsKInjective :=
      CochainComplex.isKInjective_mappingCone (φ := φ)
    refine acyclic_of_acyclic_sections ((homologyIn_Q_obj_iff _ _).1 ?_) fun n =>
      ((CochainComplex.quasiIso_iff_acyclic_mappingCone (Γ.map φ)).1 hΓ n).of_iso
        (CochainComplex.mappingCone.mapHomologicalComplexIso φ (openSectionsFunctor ⊤)).symm
    have hQ {M N : CochainComplex (Spec R).Modules ℤ} (f : M ⟶ N) (hf : QuasiIso f)
        (hM : homologyIn (qcProp (Spec R)) (Q.obj M)) : homologyIn (qcProp (Spec R)) (Q.obj N) :=
      (homologyIn (qcProp (Spec R))).prop_of_iso (asIso (Q.map f)) hM
    exact (homologyIn (qcProp (Spec R))).ext_of_isTriangulatedClosed₃ _
      (mappingCone_triangle_distinguished φ) (hQ α (hη L) (homologyIn_qcComplexes _))
      (hQ β (hη I) hI)
  have : QuasiIso (c ≫ β) := by
    rw [← e]
    infer_instance
  exact quasiIso_of_comp_right c β

/-- On the spectrum of a ring, an object of the derived category with quasi-coherent cohomology
comes from a complex of quasi-coherent modules. -/
theorem exists_qcComplexes_iso_spec {M : DerivedCategory (Spec R).Modules}
    (hM : homologyIn (qcProp (Spec R)) M) :
    ∃ K, Nonempty (Q.obj ((qcComplexes (Spec R)).obj K) ≅ M) := by
  have := SheafOfModules.isGrothendieckAbelian (Spec R).ringCatSheaf
  obtain ⟨J, η, h⟩ := CochainComplex.exists_functorial_kInjective_resolution.{u} (Spec R).Modules
  let L := Q.objPreimage M
  have := (h L).2.2.1
  have : IsIso (Q.map (η.app L)) := (isIso_Q_map_iff_quasiIso _ _).2 (h L).2.1
  let e : M ≅ Q.obj (J.obj L) := (Q.objObjPreimageIso M).symm ≪≫ asIso (Q.map (η.app L))
  let K := ((qcEquivSpec R).functor.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (((specSections R).mapHomologicalComplex (ComplexShape.up ℤ)).obj (J.obj L))
  let c : (qcComplexes (Spec R)).obj K ⟶ J.obj L :=
    (tildeFunctorAdjunction R).mapComplexes.counit.app (J.obj L)
  have : IsIso (Q.map c) := (isIso_Q_map_iff_quasiIso _ _).2 <|
    quasiIso_counit_of_isKInjective R ((homologyIn (qcProp (Spec R))).prop_of_iso e hM)
  exact ⟨K, ⟨asIso (Q.map c) ≪≫ e.symm⟩⟩

end Affine

/-- The inverse image of a complex along a composite is exact exactly if the successive inverse
images are. -/
theorem acyclic_pullback_comp_iff {X Y Z : Scheme.{u}} (u : Z ⟶ X) (j : X ⟶ Y)
    (K : CochainComplex Y.Modules ℤ) :
    (((pullback (u ≫ j)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic ↔
      (((pullback u).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).Acyclic :=
  forall_congr' fun n =>
    (ShortComplex.exact_iff_of_iso ((K.sc n).mapNatIso (pullbackComp u j))).symm

/-- Let a complex of quasi-coherent modules on an affine open of a separated scheme be isomorphic in
the derived category to a part of a complex on the scheme. Then its direct image is exact where the
latter is. -/
theorem acyclic_qcPullback_qcPushforward_of_iso {X X' Y : Scheme.{u}} [Y.IsSeparated] [IsAffine X]
    [HasDerivedCategory.{w} X.Modules] (j : X ⟶ Y) [IsOpenImmersion j] [IsAffineHom j]
    (j' : X' ⟶ Y) [IsOpenImmersion j'] {M : CochainComplex Y.Modules ℤ}
    {K : CochainComplex (qcProp X).FullSubcategory ℤ}
    (e : Q.obj ((qcComplexes X).obj K) ≅
      Q.obj (((pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj M))
    (h : (((pullback j').mapHomologicalComplex (ComplexShape.up ℤ)).obj M).Acyclic) :
    (((qcPullback j').mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((qcPushforward j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).Acyclic := by
  rw [acyclic_qcPullback_iff]
  intro W hW hWj n
  let V := j ⁻¹ᵁ W
  refine (acyclic_qcPullback_iff V.ι K).1 ?_ V (hW.preimage j) (by simp) n
  let v : (V : Scheme.{u}) ⟶ X' := IsOpenImmersion.lift j' (V.ι ≫ j) <| by
    rintro _ ⟨x, rfl⟩
    exact hWj x.2
  have hv : v ≫ j' = V.ι ≫ j := IsOpenImmersion.lift_fac _ _ _
  have h₁ : (((pullback V.ι).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).Acyclic := by
    rw [← acyclic_pullback_comp_iff, ← hv, acyclic_pullback_comp_iff]
    have : IsOpenImmersion (v ≫ j') := hv ▸ inferInstance
    have : IsOpenImmersion v := .of_comp v j'
    have := preservesHomology_pullback_of_flat v
    exact fun n => (h n).map (pullback v)
  have := HasDerivedCategory.standard (V : Scheme.{u}).Modules
  have : IsAffine V := hW.preimage j
  have : IsAffineHom V.ι := isAffineHom_of_isAffine _
  have h₂ := (SatakeTheory.isZero_mapDerivedCategory_iff (pullback V.ι) _).1 <|
    ((SatakeTheory.isZero_mapDerivedCategory_iff (pullback V.ι) _).2 h₁).of_iso
      ((pullback V.ι).mapDerivedCategory.mapIso e)
  exact fun n => (ShortComplex.exact_map_iff_of_faithful _ (qcProp V).ι).1 (h₂ n)

/-- **On a quasi-compact separated scheme the derived category of quasi-coherent modules is the part
of that of all modules with quasi-coherent cohomology.** -/
theorem essImage_mapDerivedCategory (Y : Scheme.{u}) [CompactSpace Y] [Y.IsSeparated]
    [HasDerivedCategory.{w} Y.Modules] [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory] :
    (qcProp Y).ι.mapDerivedCategory.essImage = homologyIn (qcProp Y) := by
  let F := (qcProp Y).ι.mapDerivedCategory
  refine le_antisymm (fun M ⟨N, ⟨e⟩⟩ => (homologyIn (qcProp Y)).prop_of_iso
    (((qcProp Y).ι.mapDerivedCategoryFactors.app _).symm ≪≫ F.mapIso (Q.objObjPreimageIso N) ≪≫ e)
      (homologyIn_qcComplexes _)) fun M hM => ?_
  obtain ⟨n, U, hU, hcov⟩ := exists_finite_affine_cover Y
  have (i : Fin n) := HasDerivedCategory.standard (Spec Γ(Y, U i)).Modules
  let j (i : Fin n) : Spec Γ(Y, U i) ⟶ Y := (hU i).fromSpec
  have (i : Fin n) : IsAffineHom (j i) :=
    have : IsAffineHom (j i ≫ terminal.from Y) := isAffineHom_of_isAffine _
    .of_comp (j i) (terminal.from Y)
  have : F.Full := (full_faithful_mapDerivedCategory Y).1
  have hz (M : DerivedCategory Y.Modules) (i : Fin n) :
      IsZero ((pullback (j i)).mapDerivedCategory.obj M) ↔
        (((pullback (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Q.objPreimage M)).Acyclic :=
    ((pullback (j i)).mapDerivedCategory.mapIso (Q.objObjPreimageIso M)).isZero_iff.symm.trans
      (SatakeTheory.isZero_mapDerivedCategory_iff _ _)
  refine Triangulated.prop_of_maps (fun i => (pullback (j i)).mapDerivedCategory)
    (homologyIn (qcProp Y)) F.essImage (fun M hM => ?_) (fun i M hM => ?_) hM
  · refine ((isZero_Q_obj_iff_exactAt _).2 fun m => ?_).of_iso (Q.objObjPreimageIso M).symm
    rw [exactAt_iff_isZero_homology]
    refine isZero_of_restrict _ U (fun x => TopologicalSpace.Opens.mem_iSup.1 (hcov ▸ trivial))
      fun i => ?_
    have h : IsZero ((pullback (j i)).obj ((Q.objPreimage M).homology m)) :=
      ((exactAt_iff_isZero_homology _ _).1 ((hz M i).1 (hM i) m)).of_iso
        (((Q.objPreimage M).sc m).mapHomologyIso (pullback (j i))).symm
    exact ((pullback (hU i).isoSpec.hom).map_isZero h).of_iso
      ((restrictFunctorIsoPullback (U i).ι ≪≫ pullbackCongr (hU i).isoSpec_hom_fromSpec.symm ≪≫
        (pullbackComp (hU i).isoSpec.hom (j i)).symm).app _)
  · let L := (pullback (j i)).mapDerivedCategory
    have hL : homologyIn (qcProp (Spec Γ(Y, U i))) (L.obj M) := fun m =>
      have : ((homologyFunctor _ m).obj M).IsQuasicoherent := hM m
      (qcProp _).prop_of_iso (((pullback (j i)).mapDerivedHomologyIso m).app M).symm
        (isQuasicoherent_pullback_obj (j i) _)
    obtain ⟨K, ⟨e⟩⟩ := exists_qcComplexes_iso_spec _ hL
    let K' := ((qcPushforward (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let c : ((pullback (j i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((qcComplexes Y).obj K') ⟶ (qcComplexes _).obj K :=
      (pullbackPushforwardAdjunction (j i)).mapComplexes.counit.app ((qcComplexes _).obj K)
    have : IsIso c := by
      have (m : ℤ) : IsIso (c.f m) :=
        inferInstanceAs (IsIso ((pullbackPushforwardAdjunction (j i)).counit.app _))
      exact HomologicalComplex.Hom.isIso_of_components _
    let c' : L.obj (Q.obj ((qcComplexes Y).obj K')) ≅ Q.obj ((qcComplexes _).obj K) :=
      (pullback (j i)).mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso (asIso c)
    obtain ⟨f, hf⟩ := (map_bijective_pullback (j i) M K).2 (e.symm ≪≫ c'.symm).hom
    refine ⟨Q.obj ((qcComplexes Y).obj K'), f, homologyIn_qcComplexes K',
      ⟨Q.obj K', ⟨(qcProp Y).ι.mapDerivedCategoryFactors.app K'⟩⟩, ?_, fun i' hi' => ?_⟩
    · exact hf ▸ (e.symm ≪≫ c'.symm).isIso_hom
    · refine (SatakeTheory.isZero_mapDerivedCategory_iff _ _).2 fun m =>
        (acyclic_qcPullback_qcPushforward_of_iso (j i) (j i') (M := Q.objPreimage M)
          (e ≪≫ L.mapIso (Q.objObjPreimageIso M).symm ≪≫
            (pullback (j i)).mapDerivedCategoryFactors.app _) ((hz M i').1 hi') m).map
              (qcProp _).ι

end AlgebraicGeometry.Scheme.Modules
