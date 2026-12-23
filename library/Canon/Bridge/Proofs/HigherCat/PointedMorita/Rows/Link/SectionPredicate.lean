import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageUple
import Canon.Bridge.Proofs.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Maps into a relative nerve given by images of composite algebras

For a replete inclusion of monoidal quasicategories preserving colimits of simplicial objects the
chains of maps into the relative nerve of the target whose vertices are given by images of stably
composite algebras form the uple space of such families, hence are Segal in the algebra
directions.

## Main results

* `HigherCat.Bridge.nonempty_imageUple_iso_predUple`
* `HigherCat.Bridge.isSegalSpace_predUple_isImageAlg`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open CartesianMonoidalCategory (fst snd lift)
open Canon (NerveSection MultiSimplex relativeNerve IsImageComposite levelProjection)

namespace HigherCat.Bridge

variable {n : ℕ} {R D : Canon.EnMonoidalQuasicategory.{u} n} (ι : R.diagram ⟶ D.diagram)

/-- The maps into the relative nerve given by images of stably composite sections. -/
def IsImageAlg (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ relativeNerve D.diagram) : Prop :=
  ∃ s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op) D.diagram,
    IsImageComposite ι s ∧ (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1 = M

/-- Images of stably composite sections restrict to such images. -/
theorem predStable_isImageAlg : PredStable (diagramBase D.diagram) (IsImageAlg ι) := by
  rintro I J f M - ⟨s, hs, rfl⟩
  refine ⟨_, hs.pullback f, ((congrArg ((overChainIso I).hom ≫ ·)
    (Canon.RelativeNerve.uliftMap_sectionEquiv s (nerveMap (Over.map f).op)).symm).trans
      ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))⟩
  exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

variable {ι} (hι : Canon.IsRepleteInclusion ι) (hline : R.HasLineBarColimits)
  (hpres : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ R.diagram.obj c),
    SSet.PreservesColimitOf (ι.app c) d)

include hline hpres

theorem IsImageAlg.isStableAlg {I : Fin n → SimplexCategory}
    {M : NDelta.over.{u} I ⟶ relativeNerve D.diagram} (hM : IsImageAlg ι I M) :
    IsStableAlg D.diagram I M :=
  hM.imp fun _ h => ⟨h.1.isStablyComposite hline hpres, h.2⟩

include hι

/-- The families of images give the chains of maps with vertices given by images. -/
theorem range_imageFamilyIncl_familyToLevel (K : Fin (n + 1) → SimplexCategory) :
    SSet.Subcomplex.range (Canon.imageFamilyIncl hline hpres ((initFunctor n).obj K)
        (K (Fin.last n)) ≫ familyToLevel (F := D.diagram) ((initFunctor n).obj K) (K (Fin.last n))) =
      SSet.Subcomplex.range (predIncl (diagramBase D.diagram) (IsImageAlg ι) K) := by
  let I := (initFunctor n).obj K
  let b := K (Fin.last n)
  refine le_antisymm ?_ ?_
  · have := Canon.kanComplex_imageCompositeLevels hι (I : MultiSimplex n) (op b)
    refine @range_le_range_core_ι_comp _ _ _ this _ (Functor.map_mono _ _) _ ?_
    rintro ⟨q⟩ _ ⟨t, rfl⟩
    have hle : SSet.Subcomplex.range (MonoidalClosed.curry (sectionMap t.1)) ≤
        predAlg (diagramBase D.diagram) (IsImageAlg ι) I := by
      refine le_inf (range_le_fibre _ _ _ ?_) (range_le_fullSubcomplex _ fun z => ?_)
      · exact (MonoidalClosed.curry_natural_right _ _).symm.trans
          ((congrArg MonoidalClosed.curry (sectionMap_diagramBase t.1)).trans
            (const_homVertexEquiv _).symm)
      · show IsImageAlg ι I _
        rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry]
        exact ⟨_, t.2.1 _ _, (lift_const_sectionMap t.1 z).symm⟩
    refine ⟨SSet.yonedaEquiv (MonoidalClosed.curry (SSet.Subcomplex.lift _ hle)), ?_⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((MonoidalClosed.curry_natural_right _ _).symm.trans
        (congrArg MonoidalClosed.curry (SSet.Subcomplex.lift_ι _ _))))
  rintro ⟨q⟩ _ ⟨z, rfl⟩
  let A := predAlg (diagramBase D.diagram) (IsImageAlg ι) I
  have hAB : A ≤ predAlg (diagramBase D.diagram) (IsStableAlg D.diagram) I := fun _ s hs =>
    ⟨hs.1, fun v => (hs.2 v).isStableAlg hline hpres⟩
  obtain ⟨t, ht⟩ := range_predIncl_le_range_familyToLevel D.isQuasicategory K _
    (⟨(coreMap ((ihom (SSet.stdSimplex.{u}.obj b)).map
      (SSet.Subcomplex.homOfLE hAB))).app _ z, rfl⟩)
  replace ht : (familyToLevel (F := D.diagram) I b).app _ t =
      (predIncl (diagramBase D.diagram) (IsImageAlg ι) K).app _ z := by
    have key : coreMap ((ihom (SSet.stdSimplex.{u}.obj b)).map (SSet.Subcomplex.homOfLE hAB)) ≫
        predIncl (diagramBase D.diagram) (IsStableAlg D.diagram) K =
          predIncl (diagramBase D.diagram) (IsImageAlg ι) K := by
      show _ ≫ (core _).ι ≫ _ = (core _).ι ≫ _
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (coreMap_ι _))).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)
    rw [← key]
    exact ht
  have hσ : MonoidalClosed.curry (sectionMap t.1) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z ≫ (core _).ι) ≫ A.ι := by
    refine MonoidalClosed.curry_injective (Eq.trans ?_ (MonoidalClosed.curry_natural_right _ _).symm)
    rw [MonoidalClosed.curry_uncurry, Category.assoc]
    refine SSet.yonedaEquiv.injective (ht.trans ?_)
    exact ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg _ (SSet.yonedaEquiv.apply_symm_apply z))).symm
  refine ⟨⟨t.1, fun r i => ?_, t.2.2⟩, ht⟩
  let z₀ : (SSet.stdSimplex.{u}.obj b ⊗ SSet.stdSimplex.{u}.obj q : SSet.{u}) _⦋0⦌ :=
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv i),
      SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv r))
  have hmem : (MonoidalClosed.curry (sectionMap t.1)).app _ z₀ ∈ A.obj (op ⦋0⦌) := by
    rw [hσ]
    exact Subtype.prop
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm z ≫ (core _).ι)).app _ z₀)
  have hP := (vertex_mem_fullSubcomplex_iff _).1 hmem.2
  change IsImageAlg ι I _ at hP
  rw [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry, lift_const_sectionMap t.1 z₀] at hP
  obtain ⟨s, hs, he⟩ := hP
  obtain rfl := Canon.RelativeNerve.sectionEquiv.injective (Subtype.ext ((cancel_epi _).1 he))
  exact hs

/-- The uple space of families of images is that of the maps into the relative nerve given by
images of stably composite sections. -/
theorem nonempty_imageUple_iso_predUple :
    Nonempty ((Canon.imageUple hline hpres : NUpleSimplicialSpace.{u} (n + 1)) ≅
      predUple (predStable_isImageAlg ι)) := by
  have e : ∀ K : (Fin (n + 1) → SimplexCategory)ᵒᵖ,
      (Canon.imageUpleIncl hline hpres ≫ moritaUpleIncl D).app K =
        Canon.imageFamilyIncl hline hpres _ _ ≫
          familyToLevel (F := D.diagram) ((initFunctor n).obj K.unop) (K.unop (Fin.last n)) :=
    fun K => (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (Canon.moritaLevelIso D K.unop) _))
  refine @nonempty_iso_of_range_eq _ _ _ _
    (Canon.imageUpleIncl hline hpres ≫ moritaUpleIncl D)
    (predUpleIncl (predStable_isImageAlg ι)) (fun K => ?_)
    (fun K => inferInstanceAs (Mono (predIncl (diagramBase D.diagram) _ K.unop))) fun K => ?_
  · rw [e]
    exact @mono_comp _ _ _ _ _ _ (Canon.mono_imageFamilyIncl hline hpres _ _) _
      (mono_familyToLevel _ _)
  · rw [e]
    exact range_imageFamilyIncl_familyToLevel hι hline hpres K.unop

/-- The chains of maps given by images of composite algebras are Segal in the algebra
directions. -/
theorem isSegalSpace_predUple_isImageAlg (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    IsSegalSpace ((predUple (predStable_isImageAlg ι)).slice i.castSucc K) := by
  obtain ⟨e⟩ := nonempty_imageUple_iso_predUple hι hline hpres
  exact (isSegalSpace_of_canon
    (Canon.isSegalSpace_imageUple_castSucc hι hline hpres i K)).of_iso
      (Functor.isoWhiskerLeft (sliceFunctor i.castSucc K).op e)

end HigherCat.Bridge
