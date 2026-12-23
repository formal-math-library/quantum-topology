import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveDerivedTriangulated
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleIso
import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamMinus
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftIdentification

/-!
# The right adjoint of the inverse image along a smooth morphism is the direct image

For `f : X ⟶ Y` smooth of relative dimension `d`, `RHom(D_{X→Y}, -)` is the derived direct image
of `RHom` out of `D_{X→Y}` over `f⁻¹D_Y`, which on bounded above objects is a shifted derived
tensor product with `D_{Y←X}`. So `RHom(D_{X→Y}, -)[d]` is `f_*`.

## Main results

* `SixOperations.nonempty_minus_derivedSheafHom_iso_directImage`.
-/

noncomputable section

universe w w' w'' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory

namespace ClassicalLanglands.SixOperations

open SheafRightQuotient

section Bimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {T : RelativeBimodule f R.obj S.obj}
  (hT : TopCat.Presheaf.IsSheaf T.carrier.presheaf) (hflat : (T.overInverseImage hT).IsStalkFlat)
  {d : ℕ} (h : ∀ x : X, ∃ (U : Opens X) (hx : x ∈ U)
    (e : (T.overInverseImage hT).carrier.obj (op U)) (a : Fin d → R.obj.obj (op U)),
    IsPresentedBy (T.overInverseImage hT) e a ∧ (∀ i i', Commute (a i) (a i')) ∧
      IsLocallyRightRegular R a ∧ IsStalkRegular R a hx (SheafOfModules.unit R))
  {k : Type u} [Field k] (α : constRing X k ⟶ R.obj)
  (T' : RelativeBimodule (𝟙 X) (inverseImageRing f S.obj).obj R.obj)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)] [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w''} (SheafOfModules.{u} (inverseImageRing f S.obj))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (inverseImageRing f S.obj))).IsLeftAdjoint]

include hflat in
/-- On bounded above objects `RHom(T, -)[d]` is the derived tensor product with the top cohomology
of the homomorphisms out of `T` over `f⁻¹S`, pushed forward. -/
theorem nonempty_minus_derivedSheafHom_iso
    (hiso : ∀ {I : SheafOfModules.{u} R ⥤ CochainComplex (SheafOfModules.{u} R) ℤ}
      (η : HomologicalComplex.single _ (ComplexShape.up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
      (hI : ∀ M q, Injective ((I.obj M).X q)),
      Nonempty (RelativeBimodule.IsoOn (topBimodule η hI (exists_presentation h)) T' ⊤)) :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        kInjectiveDerived T.sheafHom ⋙ shiftFunctor _ (d : ℤ) ≅
      (TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        RelativeBimodule.derivedTensor α T' ⋙
          kInjectiveDerived (inverseImagePushforward f S)) := by
  have := SheafOfModules.isGrothendieckAbelian R
  have := SheafOfModules.isGrothendieckAbelian (inverseImageRing f S.obj)
  obtain ⟨E, _, ι, hι, hE⟩ := exists_functorial_injective_mono.{u} (SheafOfModules.{u} R)
  obtain ⟨J, η, hη⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
  let θ : truncatedCoresolution ι d ⟶ truncatedCoresolution ι d ⋙ J :=
    { app M := η.app _, naturality _ _ g := η.naturality _ }
  have : ∀ M, QuasiIso (θ.app M) := fun M ↦ (hη _).2.1
  have hI : ∀ M q, Injective (((truncatedCoresolution ι d ⋙ J).obj M).X q) := fun M ↦ (hη _).2.2.2
  have := quasiIso_resolutionη_app ι θ
  obtain ⟨e⟩ := hiso (resolutionη ι θ) hI
  let push := kInjectiveDerived (inverseImagePushforward f S)
  let := kInjectiveDerivedCommShift (inverseImagePushforward f S)
  obtain ⟨e₁⟩ := nonempty_derivedSheafHomTensorIso h α ι hE θ hI
    fun K ↦ ⟨_, η.app K, (hη K).2.2.1, (hη K).2.1, (hη K).2.2.2⟩
  exact ⟨Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight (T.derivedSheafHomOverInverseImageIso hT hflat).symm _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (push.commShiftIso (d : ℤ)).symm ≪≫
        (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ push ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (e.derivedTensorIso α) push)⟩

end Bimodule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f.left]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- **On bounded above objects `RHom(D_{X→Y}, -)[d]` is the direct image.** -/
theorem nonempty_minus_derivedSheafHom_iso_directImage :
    Nonempty ((TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        kInjectiveDerived (transferBimodule f).sheafHom ⋙ shiftFunctor _ (d : ℤ) ≅
      (TStructure.t (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage f) := by
  have : Smooth f.left := SmoothOfRelativeDimension.smooth d f.left
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj))
  have := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing f.left.base (differentialOperatorSheaf Y).obj)
  exact nonempty_minus_derivedSheafHom_iso (T := transferBimodule f) (functionSetting_isSheaf f)
    ((isStalkFlat_transferBimodule f).overInverseImage (T := transferBimodule f) _)
    (exists_transfer_presentation f d) (constantsHom X) (transferBimoduleLeft f) fun η _ hI ↦
      nonempty_isoOn_topBimodule_transferBimoduleLeft f η hI _ fun c ↦ c.isPresentedBy

end ClassicalLanglands.SixOperations

end
