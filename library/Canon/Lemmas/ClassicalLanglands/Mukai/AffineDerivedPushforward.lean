import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorExact
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.ClassicalLanglands.Mukai.AffineConservative
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedHomotopyCategory
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# Derived direct image along an affine morphism

Direct image of quasi-coherent modules along an affine morphism is exact.  In a family of derived
categories every right adjoint of derived pullback along such a morphism is, on homotopy
categories, the functor it induces on derived categories, by the identifications with the derived
categories of quasi-coherent modules.

## Main results

* `InfinityCat.nonempty_iso_of_nerveMap_square`: squares of nerves on homotopy categories.
* `AlgebraicGeometry.Scheme.Modules.preservesFiniteLimits_qcPushforward_of_isAffineHom` and
  `AlgebraicGeometry.Scheme.Modules.preservesFiniteColimits_qcPushforward_of_isAffineHom`.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_pushforward_of_isAffineHom`: on
  complexes.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.nonempty_iso_mapDerivedCategory`: on derived
  categories.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Simplicial SSet InfinityCat
  CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace InfinityCat

/-- A square of maps out of nerves gives a square of functors to homotopy categories. -/
theorem nonempty_iso_of_nerveMap_square {A A' B B' : Type (u + 1)} [Category.{u} A]
    [Category.{u} A'] [Category.{u} B] [Category.{u} B'] (F : A ⥤ A') (G : A ⥤ B) (H : B ⥤ B')
    {D D' : SSet.{u + 1}} [Quasicategory D] [Quasicategory D'] (l : nerve A' ⟶ D)
    (m : nerve B' ⟶ D') (R : D ⟶ D')
    (h : AreNaturallyEquivalent ((nerveMap F ≫ l) ≫ R) (nerveMap G ≫ nerveMap H ≫ m)) :
    Nonempty ((F ⋙ nerveToHo ⋙ (hoFunctor.map l).toFunctor) ⋙ (hoFunctor.map R).toFunctor ≅
      G ⋙ H ⋙ nerveToHo ⋙ (hoFunctor.map m).toFunctor) := by
  obtain ⟨θ⟩ := h.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp] at θ
  exact ⟨eqToIso (congrArg (· ⋙ (hoFunctor.map l).toFunctor ⋙ (hoFunctor.map R).toFunctor)
      (nerveToHo_comp_nerveMap F).symm) ≪≫ Functor.isoWhiskerLeft nerveToHo θ ≪≫
    eqToIso ((congrArg (· ⋙ (hoFunctor.map (nerveMap H)).toFunctor ⋙ (hoFunctor.map m).toFunctor)
      (nerveToHo_comp_nerveMap G)).trans
      (congrArg (fun K => G ⋙ K ⋙ (hoFunctor.map m).toFunctor) (nerveToHo_comp_nerveMap H)))⟩

end InfinityCat

/-- A natural quasi-isomorphism under an exact functor becomes invertible in the derived
category. -/
theorem DerivedCategory.isIso_whiskerRight_Q {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [CategoryWithHomology A] [Abelian B] [HasDerivedCategory B] (F : A ⥤ B)
    [F.Additive] [F.PreservesHomology]
    {T : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (η : 𝟭 _ ⟶ T) (h : ∀ K, QuasiIso (η.app K)) :
    IsIso (Functor.whiskerRight (Functor.whiskerRight η
      (F.mapHomologicalComplex (ComplexShape.up ℤ))) DerivedCategory.Q) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K =>
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2 (by
        have := h K
        dsimp only [Functor.whiskerRight_app]
        infer_instance))

namespace AlgebraicGeometry.Scheme

namespace Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- Direct image along an affine morphism preserves finite limits. -/
theorem preservesFiniteLimits_qcPushforward_of_isAffineHom :
    PreservesFiniteLimits (qcPushforward f) :=
  have := preservesHomology_qcPushforward_of_isAffineHom f
  (qcPushforward f).preservesFiniteLimits_of_preservesHomology

/-- Direct image along an affine morphism preserves finite colimits. -/
theorem preservesFiniteColimits_qcPushforward_of_isAffineHom :
    PreservesFiniteColimits (qcPushforward f) :=
  have := preservesHomology_qcPushforward_of_isAffineHom f
  (qcPushforward f).preservesFiniteColimits_of_preservesHomology

end Modules

open Modules

variable {S : Scheme.{u}} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  [InnerFibration q]

variable (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
  {X Y : (quasicompactSeparated S).FullSubcategory}
  [X.obj.left.IsSeparated] [CompactSpace X.obj.left] [Y.obj.left.IsSeparated]
  [CompactSpace Y.obj.left] [HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory]
  [HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory]
  (f : X ⟶ Y) [IsAffineHom f.hom.left]

variable (F : derivedQCat (q := q) Y ⟶ derivedQCat (q := q) X)
  (R : derivedQCat (q := q) X ⟶ derivedQCat (q := q) Y)

set_option maxHeartbeats 1000000 in
/-- **Derived direct image along an affine morphism, on complexes.** -/
theorem IsDerivedQCohFamily.nonempty_iso_pushforward_of_isAffineHom
    (adj : InfinityCat.Adjunction F R) (hF : IsFamilyPullback q f F.hom) :
    Nonempty (DerivedCategory.Q ⋙ (h.homotopyEquivalence X).inverse ⋙
        (hoFunctor.map R.hom).toFunctor ⋙ (h.homotopyEquivalence Y).functor ≅
      (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) := by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left f
  have := preservesHomology_qcPushforward_of_isAffineHom f.hom.left
  obtain ⟨nX, UX, hUX, hUXc⟩ := exists_finite_affine_cover X.obj.left
  obtain ⟨nY, UY, hUY, hUYc⟩ := exists_finite_affine_cover Y.obj.left
  let hX (i : ULift.{u} (Fin nX)) : IsAffineOpen (UX i.down) := hUX i.down
  let hY (i : ULift.{u} (Fin nY)) : IsAffineOpen (UY i.down) := hUY i.down
  have hXc : ⨆ i : ULift.{u} (Fin nX), UX i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUXc
  have hYc : ⨆ i : ULift.{u} (Fin nY), UY i.down = ⊤ := Equiv.ulift.iSup_comp.trans hUYc
  have := quasiCompact_finsetInf_ι UX hUX
  have hf := isAffineOpen_finsetInf_inf_preimage UX f.hom.left hUX
  let lX : nerveQCat (isKFlatQuasicoherent X.obj.left).FullSubcategory ⟶ derivedQCat (q := q) X :=
    ObjectProperty.homMk (h.modelLocalization X)
  let lY : nerveQCat (isKFlatQuasicoherent Y.obj.left).FullSubcategory ⟶ derivedQCat (q := q) Y :=
    ObjectProperty.homMk (h.modelLocalization Y)
  obtain ⟨L', R', hL, hR, ⟨adj'⟩⟩ := exists_derivedAdjunction hX hY hYc hXc f.hom.left UX hf hUXc
    (locX := lX) (locY := lY) (h.isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_modelLocalization Y)
  have := (derivedQCat (q := q) X).property
  have := (derivedQCat (q := q) Y).property
  have eF : AreNaturallyEquivalent F.hom L'.hom :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp (h.isLocalizationAt_modelLocalization Y)
      inferInstance (natEquiv_of_areNaturallyEquivalent
        ((hF.areNaturallyEquivalent_modelLocalization h).trans hL.symm)))
  obtain ⟨eR⟩ := (adj.areNaturallyEquivalent_right adj' eF).nonempty_iso_hoFunctor
  obtain ⟨iX⟩ := h.nonempty_iso_Q hX hXc
  obtain ⟨iY⟩ := h.nonempty_iso_Q hY hYc
  let rf := (qcPushforward f.hom.left).mapHomologicalComplex (ComplexShape.up ℤ)
  let GX := toKFlat hX ⋙ h.kFlatToHo X
  let GY := toKFlat hY ⋙ h.kFlatToHo Y
  obtain ⟨a⟩ : Nonempty (GX ⋙ (hoFunctor.map R'.hom).toFunctor ≅
      (cechFunctor UX ⋙ rf) ⋙ GY) :=
    nonempty_iso_of_nerveMap_square (toKFlat hX) (cechFunctor UX ⋙ rf) (toKFlat hY)
      (h.modelLocalization X) (h.modelLocalization Y) R'.hom hR
  have : IsIso (Functor.whiskerRight (Functor.whiskerRight (cechUnit UX) rf) DerivedCategory.Q) :=
    DerivedCategory.isIso_whiskerRight_Q (qcPushforward f.hom.left) (cechUnit UX)
      (quasiIso_cechUnit_app UX hUXc)
  let b : (cechFunctor UX ⋙ rf) ⋙ DerivedCategory.Q ≅ rf ⋙ DerivedCategory.Q :=
    (asIso (Functor.whiskerRight (Functor.whiskerRight (cechUnit UX) rf) DerivedCategory.Q)).symm ≪≫
      Functor.isoWhiskerRight (Functor.leftUnitor rf) _
  let eY := h.homotopyEquivalence Y
  exact ⟨(Functor.associator _ _ _).symm ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight iX.symm _ ≪≫
      Functor.isoWhiskerLeft GX eR ≪≫ a ≪≫
        Functor.isoWhiskerLeft (cechFunctor UX ⋙ rf) iY) eY.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ eY.counitIso ≪≫ Functor.rightUnitor _) ≪≫ b⟩

/-- **Derived direct image along an affine morphism, on derived categories.** -/
theorem IsDerivedQCohFamily.nonempty_iso_mapDerivedCategory
    [PreservesFiniteLimits (qcPushforward f.hom.left)]
    [PreservesFiniteColimits (qcPushforward f.hom.left)]
    (adj : InfinityCat.Adjunction F R) (hF : IsFamilyPullback q f F.hom) :
    Nonempty ((h.homotopyEquivalence X).inverse ⋙ (hoFunctor.map R.hom).toFunctor ⋙
        (h.homotopyEquivalence Y).functor ≅ (qcPushforward f.hom.left).mapDerivedCategory) := by
  obtain ⟨i⟩ := h.nonempty_iso_pushforward_of_isAffineHom f F R adj hF
  exact ⟨Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    (DerivedCategory.Q ⋙ (h.homotopyEquivalence X).inverse ⋙
      (hoFunctor.map R.hom).toFunctor ⋙ (h.homotopyEquivalence Y).functor)
    ((qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q) _ _ i⟩

end AlgebraicGeometry.Scheme

end
