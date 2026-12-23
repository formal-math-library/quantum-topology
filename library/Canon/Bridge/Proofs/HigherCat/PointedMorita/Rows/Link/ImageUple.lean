import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageComposite
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.ImageGluing

/-!
# The uple space of images of composite algebras

For a replete inclusion of monoidal quasicategories preserving colimits of simplicial objects the
families of levels with vertices images of composite algebras form an uple simplicial space inside
that of composite algebras of the target, and it is a Segal space in the algebra directions.

## Main results

* `Canon.imageUple`, `Canon.imageUpleIncl`
* `Canon.isSegalSpace_imageUple_castSucc`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open Canon.MultiSimplex (cellularPostcomp)
open Canon.SimplicialSpace (frontIncl backIncl)
open Canon.MultiSimplicialSpace (directionFunctor)

universe u

namespace Canon

variable {n : ℕ} {R D : EnMonoidalQuasicategory.{u} n} (ι : R.diagram ⟶ D.diagram)

/-- The families of levels with all vertices images of stably composite algebras. -/
abbrev imageFamilySpace (k : MultiSimplex n) (b : SimplexCategory) : SSet.{u} :=
  NerveSection.familySpace (levelProjection k b) D.diagram
    (NerveSection.AtVertices (IsImageComposite ι) b (p := nerveMap (Over.forget k).op))

/-- Restriction of families of images along maps of indices. -/
noncomputable def imageRestrict {k k' : MultiSimplex n} {b b' : SimplexCategory} (h : k' ⟶ k)
    (η : b' ⟶ b) : imageFamilySpace ι k b ⟶ imageFamilySpace ι k' b' :=
  NerveSection.familyMap (F := D.diagram) (p := levelProjection k b) (levelBaseMap h η)
    (P := NerveSection.AtVertices (IsImageComposite ι) b (p := nerveMap (Over.forget k).op))
    (P' := NerveSection.AtVertices (IsImageComposite ι) b' (p := nerveMap (Over.forget k').op))
    fun s hs i ↦ by
      have e : (s.atParam ((SSet.stdSimplex.map η).app _ i)).pullback (nerveMap (Over.map h).op) =
          NerveSection.atParam (p := nerveMap (Over.forget _).op)
            (s.pullback (levelBaseMap h η)) i := by
        refine NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (NerveSection.app_heq s
          (Prod.ext rfl ?_)))
        exact (NatTrans.naturality_apply (SSet.stdSimplex.map η)
          (SimplexCategory.const m.unop ⦋0⦌ 0).op i).symm
      exact e ▸ (hs _).pullback h

variable {ι} (hι : IsRepleteInclusion ι) (hline : R.HasLineBarColimits)
  (hpres : ∀ c (d : SSet.uliftFunctor.{u, 0}.obj (nerve SimplexCategoryᵒᵖ) ⟶ R.diagram.obj c),
    SSet.PreservesColimitOf (ι.app c) d)

include hline hpres

/-- The inclusion of the families of images into those of stably composite levels. -/
noncomputable def imageFamilyIncl (k : MultiSimplex n) (b : SimplexCategory) :
    imageFamilySpace ι k b ⟶
      NerveSection.familySpace (levelProjection k b) D.diagram IsStablyCompositeLevel where
  app _ := ↾fun t ↦ ⟨t.1, fun r i ↦ (t.2.1 r i).isStablyComposite hline hpres, t.2.2⟩

instance mono_imageFamilyIncl (k : MultiSimplex n) (b : SimplexCategory) :
    Mono (imageFamilyIncl hline hpres k b) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun q ↦ (mono_iff_injective _).2 fun _ _ h ↦
    Subtype.ext (congrArg
      (fun z : (NerveSection.familySpace (levelProjection k b) D.diagram
        IsStablyCompositeLevel).obj q ↦ z.1) h :)

/-- The inclusion of a level of images into the space of composite algebras. -/
noncomputable def imageLevelIncl (v : MultiSimplex (n + 1)) :
    imageFamilySpace ι ((MultiSimplex.firstIndices n).obj v) (v (Fin.last n)) ⟶
      D.moritaUple.obj (op v) :=
  imageFamilyIncl hline hpres _ _ ≫ (moritaLevelIso D v).inv

instance mono_imageLevelIncl (v : MultiSimplex (n + 1)) :
    Mono (imageLevelIncl hline hpres v) :=
  mono_comp _ _

theorem imageRestrict_imageLevelIncl {v v' : MultiSimplex (n + 1)} (g : v' ⟶ v) :
    imageRestrict ι ((MultiSimplex.firstIndices n).map g) (g (Fin.last n)) ≫
        imageLevelIncl hline hpres v' =
      imageLevelIncl hline hpres v ≫ D.moritaUple.map g.op := by
  unfold imageLevelIncl
  rw [← cancel_mono (moritaLevelIso D v').hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.assoc, Category.assoc, moritaUple_map_moritaLevelIso,
    Iso.inv_hom_id_assoc]
  rfl

/-- The uple simplicial space of families of images of stably composite algebras. -/
noncomputable def imageUple : MultiSimplicialSpace.{u} (n + 1) where
  obj v := imageFamilySpace ι ((MultiSimplex.firstIndices n).obj v.unop) (v.unop (Fin.last n))
  map g := imageRestrict ι ((MultiSimplex.firstIndices n).map g.unop) (g.unop (Fin.last n))
  map_id v := (cancel_mono (imageLevelIncl hline hpres v.unop)).1 <| by
    rw [imageRestrict_imageLevelIncl, Category.id_comp]
    exact (congrArg (_ ≫ ·) (D.moritaUple.map_id v)).trans (Category.comp_id _)
  map_comp {v v' v''} g g' := (cancel_mono (imageLevelIncl hline hpres v''.unop)).1 <| by
    rw [imageRestrict_imageLevelIncl, Category.assoc, imageRestrict_imageLevelIncl,
      ← Category.assoc, imageRestrict_imageLevelIncl, Category.assoc, ← Functor.map_comp]
    rfl

/-- The inclusion into the uple space of composite algebras of the target. -/
noncomputable def imageUpleIncl : imageUple hline hpres ⟶ D.moritaUple where
  app v := imageLevelIncl hline hpres v.unop
  naturality _ _ g := imageRestrict_imageLevelIncl hline hpres g.unop

/-- A level in one of the first directions, sent to the cellular algebras in the image. -/
noncomputable def directionToImageCellular (i : Fin n) (k : MultiSimplex (n + 1))
    (a : SimplexCategory) :
    ((imageUple hline hpres).direction i.castSucc k).obj (op a) ⟶
      (imageCellularLevels ι ((directionFunctor i ((MultiSimplex.firstIndices
          n).obj k)).obj a)).obj (op (k (Fin.last n))) :=
  eqToHom (congrArg₂ (imageFamilySpace ι) (firstIndices_direction i k a)
    (last_direction i k a)) ≫ (imageCompositeToCellular ι _).app _

theorem directionToImageCellular_incl (i : Fin n) (k : MultiSimplex (n + 1))
    (a : SimplexCategory) :
    directionToImageCellular hline hpres i k a ≫ imageCellularIncl ι _ _ =
      imageLevelIncl hline hpres _ ≫ directionToCellular D i k a := by
  have key : ∀ {k₀ k₁ : MultiSimplex n} {b₀ b₁ : SimplexCategory} (e : k₀ = k₁) (e' : b₀ = b₁),
      eqToHom (congrArg₂ (imageFamilySpace ι) e e') ≫ (imageCompositeToCellular ι k₁).app _ ≫
          imageCellularIncl ι k₁ (op b₁) =
        imageFamilyIncl hline hpres k₀ b₀ ≫ (levelCast e e').hom ≫
          (levelToCellular D.diagram k₁).app _ := by
    intro k₀ k₁ b₀ b₁ e e'
    subst e e'
    rfl
  refine (Category.assoc _ _ _).trans ((key (firstIndices_direction i k a) (last_direction i k a)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc (moritaLevelIso D _) _).symm

theorem directionToImageCellular_naturality (i : Fin n) (k : MultiSimplex (n + 1))
    {a a' : SimplexCategory} (θ : a' ⟶ a)
    (hθ : MultiSimplex.IsInert
      ((directionFunctor i ((MultiSimplex.firstIndices n).obj k)).map θ)) :
    ((imageUple hline hpres).direction i.castSucc k).map θ.op ≫
        directionToImageCellular hline hpres i k a' =
      directionToImageCellular hline hpres i k a ≫
        imageCellularRestrict ι (k (Fin.last n)) _ hθ := by
  rw [← cancel_mono (imageCellularIncl ι _ _), Category.assoc, directionToImageCellular_incl,
    Category.assoc, imageCellularRestrict_incl,
    ← Category.assoc (directionToImageCellular hline hpres i k a),
    directionToImageCellular_incl]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (imageRestrict_imageLevelIncl hline hpres _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (directionToCellular_naturality D i k θ hθ)).trans (Category.assoc _ _ _).symm)))

include hι

theorem kanComplex_imageUple (v : (MultiSimplex (n + 1))ᵒᵖ) :
    SSet.KanComplex ((imageUple hline hpres).obj v) :=
  kanComplex_imageCompositeLevels hι _ (op (v.unop (Fin.last n)))

/-- The uple space of images of composite algebras is a Segal space in the algebra directions. -/
theorem isSegalSpace_imageUple_castSucc (i : Fin n) (k : MultiSimplex (n + 1)) :
    ((imageUple hline hpres).direction i.castSucc k).IsSegalSpace := by
  refine ⟨fun a ↦ kanComplex_imageUple hι hline hpres
    (op ((directionFunctor i.castSucc k).obj a.unop)), fun m l ↦ ?_⟩
  let k₀ := (MultiSimplex.firstIndices n).obj k
  let b := k (Fin.last n)
  have : ∀ a, SSet.KanComplex
      (((imageUple hline hpres).direction i.castSucc k).obj (op a)) :=
    fun a ↦ kanComplex_imageUple hι hline hpres (op ((directionFunctor i.castSucc k).obj a))
  have : ∀ a, SSet.KanComplex
      ((imageCellularLevels ι ((directionFunctor i k₀).obj a)).obj (op b)) :=
    fun a ↦ kanComplex_imageCellularLevels hι _ _
  have hlast := MultiSimplex.isInert_const i k₀ ⦋m⦌ (Fin.last m)
  have := mono_nerveMap_cellularPostcomp hlast b
  have : Fibration (imageCellularRestrict ι b _ hlast) :=
    fibration_imageCellularRestrict hι b _ hlast
  have hw : imageCellularRestrict ι b _ (MultiSimplex.isInert_frontIncl i k₀ m l) ≫
        imageCellularRestrict ι b _ hlast =
      imageCellularRestrict ι b _ (MultiSimplex.isInert_backIncl i k₀ m l) ≫
        imageCellularRestrict ι b _ (MultiSimplex.isInert_const i k₀ ⦋l⦌ 0) := by
    rw [← cancel_mono (imageCellularIncl ι _ _), Category.assoc, Category.assoc,
      imageCellularRestrict_incl, imageCellularRestrict_incl, ← Category.assoc, ← Category.assoc,
      imageCellularRestrict_incl, imageCellularRestrict_incl, Category.assoc, Category.assoc]
    exact congrArg (imageCellularIncl ι _ _ ≫ ·)
      ((cellularRestrict_comp _ _ _ _ _ (MultiSimplex.isInert_directionFunctor_map i k₀
          (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m) ≫ frontIncl m l) fun t ↦ t.elim0)
        ((directionFunctor i k₀).map_comp _ _)).trans
      (cellularRestrict_comp _ _ _ _ _ _ ((congrArg (directionFunctor i k₀).map
        (SimplicialSpace.frontIncl_comp_last m l)).trans
          ((directionFunctor i k₀).map_comp _ _))).symm)
  have he : ∀ a, IsWeakEquivalence (directionToImageCellular hline hpres i k a) := fun a ↦
    (@IsWeakEquivalence.of_isIso _ _ _ (Iso.isIso_hom (eqToIso (congrArg₂ (imageFamilySpace ι)
      (firstIndices_direction i k a) (last_direction i k a))))).comp
      (IsWeakEquivalence.of_rlp (rlp_imageCompositeToCellular hι hline hpres _ _))
  exact (isHomotopyPullback_iff_of_isWeakEquivalence (w' := hw)
    (directionToImageCellular_naturality hline hpres i k _ _)
    (directionToImageCellular_naturality hline hpres i k _ _)
    (directionToImageCellular_naturality hline hpres i k _ _)
    (directionToImageCellular_naturality hline hpres i k _ _)
    (he _) (he _) (he _) (he _)).2
      (isHomotopyPullback_of_exists_lift hw fun q s a c ↦
        exists_lift_imageCellular hι i k₀ b m l q s a c)

end Canon
