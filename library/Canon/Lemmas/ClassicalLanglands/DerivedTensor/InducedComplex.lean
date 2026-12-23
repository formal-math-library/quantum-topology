import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedAcyclic
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafResolution

/-!
# Acyclicity of the resolutions by induced modules

The resolution `K'` of a complex of sheaves of modules by sums of sheafified induced modules has,
over a field, terms that are acyclic for the tensor product with any relative bimodule. So on
complexes bounded above the augmentation `T ⊗^L K' ⟶ T ⊗ K'` is a quasi-isomorphism, and
`K ↦ T ⊗ K'` respects quasi-isomorphisms.

## Main results

* `ClassicalLanglands.RelativeBimodule.quasiIso_tensorComplexAugmentation_app_sheafResolution`
* `ClassicalLanglands.RelativeBimodule.quasiIso_sheafTensor_sheafResolution_map`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe u

namespace HomologicalComplex₂

/-- An additive functor that keeps sums commutes with the terms of totalisations. -/
theorem nonempty_totalisation_X_iso {A B C : Type*} [Category A] [Category B] [Category C]
    [Preadditive A] [Preadditive B] [Preadditive C]
    [∀ L : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    [∀ L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)]
    (G : B ⥤ C) [G.Additive] [∀ J : Type, PreservesColimitsOfShape (Discrete J) G]
    (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms] {Ψ : A ⥤ CochainComplex C ℤ}
    [Ψ.PreservesZeroMorphisms] (h : Φ ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) = Ψ)
    {Θ : CochainComplex A ℤ ⥤ CochainComplex C ℤ} (hΘ : totalisation Ψ = Θ)
    (K : CochainComplex A ℤ) (n : ℤ) :
    Nonempty (G.obj (((totalisation Φ).obj K).X n) ≅ (Θ.obj K).X n) := by
  subst h hΘ
  exact ⟨(HomologicalComplex.eval _ (ComplexShape.up ℤ) n).mapIso
    ((totalisationMapIso G Φ).app K).symm⟩

end HomologicalComplex₂

namespace ClassicalLanglands

section

variable {Y : TopCat.{u}} {k : Type u} [CommRing k]
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)

/-- The resolution of a complex in degrees `≤ b` lies in degrees `≤ b`. -/
theorem isZero_sheafResolution_X (K : CochainComplex (SheafOfModules.{u} R) ℤ) {b : ℤ}
    (hK : ∀ p, b < p → IsZero (K.X p)) (n : ℤ) (hn : b < n) :
    IsZero (((sheafResolution α).obj K).X n) := by
  rw [IsZero.iff_id_eq_zero]
  refine total.hom_ext _ fun i j hij => IsZero.eq_of_src ?_ _ _
  change i + j = n at hij
  rcases le_or_gt i b with hi | hi
  · exact (PresheafOfModules.sheafification (𝟙 R.obj)).map_isZero
      (HomologicalComplex.isZero_extend_X _ _ j fun m (hm : -(m : ℤ) = j) => by omega)
  · exact (HomologicalComplex.eval _ _ j).map_isZero
      ((sheafResolutionColumn α).map_isZero (hK i hi))

instance (K : HomologicalComplex₂ (PresheafOfModules.{u} R.obj) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)) : K.HasTotal (ComplexShape.up ℤ) :=
  have := hasColimitsOfSizeShrink.{0, 0, u, u} (PresheafOfModules.{u} R.obj)
  fun j => by infer_instance

/-- The terms of the resolution are associated to presheaves with split action. -/
theorem exists_sheafResolution_X_iso (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) :
    ∃ M : PresheafOfModules.{u} R.obj, IsSplitEpi ((inducedAction α).app M) ∧
      Nonempty ((PresheafOfModules.sheafification (𝟙 R.obj)).obj M ≅
        ((sheafResolution α).obj K).X n) := by
  have := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).isLeftAdjoint
  let Φ := SheafOfModules.forget R ⋙ (inducedResolution α).chainComplexFunctor ⋙
    ComplexShape.embeddingDownNat.extendFunctor _
  exact ⟨((totalisation Φ).obj K).X n,
    (inducedResolution α).isSplitEpi_π_app_total_X ((Φ.mapHomologicalComplex _).obj K)
      (ComplexShape.up ℤ)
      (fun p q => (inducedResolution α).isSplitEpi_π_app_extend_X
        (isSplitEpi_inducedAction_app_induced α) ((SheafOfModules.forget R).obj (K.X p)) q) n,
    nonempty_totalisation_X_iso (PresheafOfModules.sheafification (𝟙 R.obj)) Φ
      (Ψ := sheafResolutionColumn α)
      ((Functor.assoc _ _ _).trans (congrArg (_ ⋙ ·) (Functor.assoc _ _ _)))
      (Θ := sheafResolution α) rfl K n⟩

end

namespace RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- The resolution of a complex bounded above computes the derived tensor product. -/
theorem quasiIso_tensorComplexAugmentation_app_sheafResolution
    (K : CochainComplex (SheafOfModules.{u} R) ℤ) {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p)) :
    QuasiIso ((tensorComplexAugmentation α T).app ((sheafResolution α).obj K)) :=
  quasiIso_tensorComplexAugmentation_app α T _ (isZero_sheafResolution_X α K hK) fun n => by
    obtain ⟨M, hM, ⟨e⟩⟩ := exists_sheafResolution_X_iso α K n
    exact (quasiIso_iff_of_arrow_mk_iso ((tensorResolutionAugmentation α T).app _)
      ((tensorResolutionAugmentation α T).app _) (Arrow.isoMk ((tensorResolution α T).mapIso e)
        ((T.sheafTensorOnSheaves ⋙ HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e)
        ((tensorResolutionAugmentation α T).naturality e.hom))).1
      (quasiIso_tensorResolutionAugmentation_app_sheafification α T M hM)

/-- The termwise tensor product with the resolution respects quasi-isomorphisms. -/
theorem quasiIso_sheafTensor_sheafResolution_map {K L : CochainComplex (SheafOfModules.{u} R) ℤ}
    (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso ((T.sheafTensorOnSheaves.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((sheafResolution α).map φ)) :=
  (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk ((sheafResolutionTensorIso α T).app K)
    ((sheafResolutionTensorIso α T).app L)
    ((sheafResolutionTensorIso α T).hom.naturality φ).symm)).2
    (DerivedTensor.quasiIso_tensorComplex_map α T φ)

end RelativeBimodule

end ClassicalLanglands
