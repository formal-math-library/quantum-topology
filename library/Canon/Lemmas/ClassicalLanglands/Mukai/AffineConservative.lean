import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorExact
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelKernelFunctors
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelObjects
import Canon.Lemmas.InfinityCat.LocalizationRoofs
import Canon.InfinityCat.Conservative
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# Derived direct image along an affine morphism is conservative

Direct image of quasi-coherent modules along an affine morphism is exact and faithful.  So in a
family of derived categories of quasi-coherent sheaves every right adjoint of derived pullback
along an affine morphism of quasi-compact separated schemes is conservative.

## Main results

* `AlgebraicGeometry.Scheme.Modules.reflectsIsomorphisms_qcPushforward_of_isAffineHom`.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isConservative_of_isAffineHom`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Simplicial SSet InfinityCat
  CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

namespace Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- Direct image along an affine morphism reflects exactness of quasi-coherent modules. -/
theorem exact_of_map_qcPushforward {S : ShortComplex (qcProp X).FullSubcategory}
    (h : (S.map (qcPushforward f)).Exact) : S.Exact := by
  refine exact_of_exact_affineSections_cover (fun V : Y.affineOpens => f ⁻¹ᵁ V.1)
    (fun V => V.2.preimage f) ?_ fun V => exact_affineSections V.2 h
  rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top]
  rfl

/-- Direct image along an affine morphism reflects isomorphisms of quasi-coherent modules. -/
theorem reflectsIsomorphisms_qcPushforward_of_isAffineHom :
    (qcPushforward f).ReflectsIsomorphisms where
  reflects {M N} g hg := by
    have hm : Mono g := by
      let S := ShortComplex.mk (0 : M ⟶ M) g zero_comp
      refine (S.exact_iff_mono rfl).1 (exact_of_map_qcPushforward f ?_)
      refine ((S.map (qcPushforward f)).exact_iff_mono ((qcPushforward f).map_zero _ _)).2 ?_
      exact (asIso ((qcPushforward f).map g)).isIso_hom.mono_of_iso _
    have he : Epi g := by
      let S := ShortComplex.mk g (0 : N ⟶ N) comp_zero
      refine (S.exact_iff_epi rfl).1 (exact_of_map_qcPushforward f ?_)
      refine ((S.map (qcPushforward f)).exact_iff_epi ((qcPushforward f).map_zero _ _)).2 ?_
      exact (asIso ((qcPushforward f).map g)).isIso_hom.epi_of_iso _
    exact isIso_of_mono_of_epi g

/-- A map of complexes is a quasi-isomorphism as soon as the direct image along an affine morphism
of the map of its Čech resolutions is one. -/
theorem quasiIso_of_map_cech [X.IsSeparated] {ι : Type} [LinearOrder ι] [Fintype ι]
    (U : ι → X.Opens) [∀ s : Finset ι, QuasiCompact (s.inf U).ι] (hU : ⨆ i, U i = ⊤)
    {K M : CochainComplex (qcProp X).FullSubcategory ℤ} (g : K ⟶ M)
    (h : QuasiIso (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map
      ((cechFunctor U).map g))) : QuasiIso g := by
  have := preservesHomology_qcPushforward_of_isAffineHom f
  have := reflectsIsomorphisms_qcPushforward_of_isAffineHom f
  rw [HomologicalComplex.quasiIso_map_iff_of_preservesHomology] at h
  have := quasiIso_cechUnit_app U hU K
  have := quasiIso_cechUnit_app U hU M
  have : QuasiIso (g ≫ (cechUnit U).app M) := by
    rw [show g ≫ (cechUnit U).app M = (cechUnit U).app K ≫ (cechFunctor U).map g from
      (cechUnit U).naturality g]
    infer_instance
  exact quasiIso_of_comp_right g ((cechUnit U).app M)

end Modules

open Modules

variable {S : Scheme.{u}} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple (quasicompactSeparated S)) ⟶ E}
  {q : E ⟶ operatorBase (quasicompactSeparated S)}
  [InnerFibration q] [S.IsSeparated] [CompactSpace S]

set_option maxHeartbeats 1000000 in
/-- **Derived direct image along an affine morphism is conservative.** -/
theorem IsDerivedQCohFamily.isConservative_of_isAffineHom
    (h : IsDerivedQCohFamily (quasicompactSeparated S) L q)
    {X Y : (quasicompactSeparated S).FullSubcategory} (f : X ⟶ Y) [IsAffineHom f.hom.left]
    (F : derivedQCat (q := q) Y ⟶ derivedQCat X) (R : derivedQCat (q := q) X ⟶ derivedQCat Y)
    (adj : InfinityCat.Adjunction F R) (hF : IsFamilyPullback q f F.hom) :
    IsConservative R.hom := by
  obtain ⟨_, _⟩ := quasiCompact_isSeparated_hom_left f
  have := X.property.1
  have := X.property.2
  have := Y.property.1
  have := Y.property.2
  have : X.obj.left.IsSeparated := isSeparated_left X.obj
  have : Y.obj.left.IsSeparated := isSeparated_left Y.obj
  have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
  have : CompactSpace Y.obj.left := QuasiCompact.compactSpace_of_compactSpace Y.obj.hom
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
  have eR := adj.areNaturallyEquivalent_right adj' eF
  refine IsConservative.of_areNaturallyEquivalent (f := R'.hom) ?_ eR.symm
  let : HasDerivedCategory.{u + 1} (qcProp X.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1} (qcProp Y.obj.left).FullSubcategory :=
    HasDerivedCategory.standard _
  have hiX := isLocalizationAt_nerveMap_toKFlat hX hXc (h.isLocalizationAt_modelLocalization X)
  have hiY := isLocalizationAt_nerveMap_toKFlat hY hYc (h.isLocalizationAt_modelLocalization Y)
  refine isConservative_of_roofs hiX DerivedCategory.Q (fun φ => ?_) R'.hom fun g hg => ?_
  · obtain ⟨X', s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
    exact ⟨X', s, g, (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).1 hs, IsIso.hom_inv_id_assoc _ _⟩
  · refine quasiIso_of_map_cech f.hom.left UX hUXc g ?_
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    refine isIso_map_of_isInvertibleEdge hiY DerivedCategory.Q (g :=
      (cechFunctor UX ⋙ (qcPushforward f.hom.left).mapHomologicalComplex (.up ℤ)).map g) ?_
    have hg' : InfinityCat.IsInvertibleEdge
        ((nerve.edgeMk g).map ((nerveMap (toKFlat hX) ≫ lX.hom) ≫ R'.hom)) :=
      isInvertibleEdge_of_edge_eq rfl hg
    have hq := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hR (nerve.edgeMk g)).1 hg'
    refine isInvertibleEdge_of_edge_eq ?_ hq
    exact congrArg (fun t => (nerveMap (toKFlat hY) ≫ lY.hom).app (op ⦋1⦌) t)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end AlgebraicGeometry.Scheme

end
