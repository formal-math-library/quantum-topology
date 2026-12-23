import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.DeRhamPrestack
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.DiscretePiZero
import Canon.Lemmas.InfinityCat.ElementsPairPullback

/-!
# The points of the prestack of a functor

A functor `F` from commutative algebras to sets gives a prestack on animated algebras by
`A ↦ F(π₀ A)`.  As `π₀` of an ordinary algebra is that algebra, the points of this prestack on
ordinary algebras are the elements of `F`, naturally in `F`.

## Main definitions and results

* `DerivedGeometry.functorPrestack F`, with `DerivedGeometry.functorPrestackMap`.
* `DerivedGeometry.isPullback_elementsInclusion`, `DerivedGeometry.classicalElements`: its points
  on ordinary algebras.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The prestack whose points over an animated algebra are the values on its `π₀`. -/
def functorPrestack (F : CommAlgCat.{u} k ⥤ Type u) : Prestack k :=
  ⟨Over.mk ((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
      (animatedAlgebras.piZero k)).ι ≫ snd _ _),
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_fibreProduct _ _) (ClassicalPrestack.ofFunctor F).leftFibrations_pointsProjection⟩

variable (F : CommAlgCat.{u} k ⥤ Type u)

/-- Elements over the values of `π₀` of discrete animated algebras, seen from `F`. -/
abbrev discreteElements : F.Elements ⥤ F.Elements :=
  CategoryOfElements.map (Functor.whiskerRight (discretePiZeroIso k).inv F) ⋙
    InfinityCat.elementsBaseMap (discretePiZero k) F

/-- The elements of `F` are the points of its prestack on ordinary algebras. -/
def elementsInclusion :
    (nerve F.Elements : SSet.{u + 1}) ⟶ (functorPrestack F).points :=
  SSet.Subcomplex.lift (lift (nerveMap (discreteElements F))
      (nerveMap (CategoryOfElements.π F) ≫ animatedAlgebras.ofAlgebraFunctor k))
    (by
      rintro d _ ⟨x, rfl⟩
      let a := (nerveMap (CategoryOfElements.π F)).app d x
      have h : (nerveMap (discretePiZero k)).app d a = (animatedAlgebras.piZero k).app d
          ((animatedAlgebras.ofAlgebraFunctor k).app d a) := by
        rw [← ofAlgebraFunctor_piZero_eq, NatTrans.comp_app_apply]
      exact h)

/-- They keep the algebras. -/
theorem elementsInclusion_proj :
    elementsInclusion F ≫ (functorPrestack F).proj =
      nerveMap (CategoryOfElements.π F) ≫ animatedAlgebras.ofAlgebraFunctor k :=
  rfl

/-- Isomorphic functors have isomorphic elements. -/
def elementsIso {F G : CommAlgCat.{u} k ⥤ Type u} (e : F ≅ G) :
    (nerve F.Elements : SSet.{u + 1}) ≅ nerve G.Elements where
  hom := nerveMap (CategoryOfElements.map e.hom)
  inv := nerveMap (CategoryOfElements.map e.inv)
  hom_inv_id := (show _ = nerveMap (CategoryOfElements.map (e.hom ≫ e.inv)) from rfl).trans
    (e.hom_inv_id.symm ▸ rfl)
  inv_hom_id := (show _ = nerveMap (CategoryOfElements.map (e.inv ≫ e.hom)) from rfl).trans
    (e.inv_hom_id.symm ▸ rfl)

/-- **The elements of `F` are the pullback of its prestack to ordinary algebras.** -/
theorem isPullback_elementsInclusion :
    IsPullback (elementsInclusion F) (nerveMap (CategoryOfElements.π F))
      (functorPrestack F).proj (animatedAlgebras.ofAlgebraFunctor k) := by
  let θ : (nerve F.Elements : SSet.{u + 1}) ≅ nerve (discretePiZero k ⋙ F).Elements :=
    elementsIso (Functor.isoWhiskerRight (discretePiZeroIso k).symm F)
  have hb : IsPullback (nerveMap (discreteElements F)) (nerveMap (CategoryOfElements.π F))
      (nerveMap (CategoryOfElements.π F))
      (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k) := by
    rw [ofAlgebraFunctor_piZero_eq]
    exact IsPullback.of_iso (InfinityCat.isPullback_nerve_elementsBaseMap _ F).flip θ.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans (θ.inv_hom_id_assoc _).symm)
      ((Category.comp_id _).trans (θ.inv_hom_id_assoc _).symm)
      (by simp) (by simp)
  exact IsPullback.of_right hb rfl (isPullback_fibreProduct _ _)

variable {F} {G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G)

/-- The map of prestacks of a natural transformation. -/
def functorPrestackMap : functorPrestack F ⟶ functorPrestack G :=
  ObjectProperty.homMk (Over.homMk
    (SSet.Subcomplex.lift ((fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
        (animatedAlgebras.piZero k)).ι ≫ nerveMap (CategoryOfElements.map α) ▷ animatedAlgebras k)
      (by rintro d _ ⟨⟨⟨x, a⟩, hx⟩, rfl⟩; exact hx))
    rfl)

/-- The map of prestacks carries elements as the natural transformation does. -/
theorem elementsInclusion_functorPrestackMap :
    elementsInclusion F ≫ Prestack.Hom.points (functorPrestackMap α) =
      nerveMap (CategoryOfElements.map α) ≫ elementsInclusion G := by
  have h : discreteElements F ⋙ CategoryOfElements.map α =
      CategoryOfElements.map α ⋙ discreteElements G :=
    congrArg (fun β : 𝟭 _ ⋙ F ⟶ discretePiZero k ⋙ G =>
        CategoryOfElements.map β ⋙ InfinityCat.elementsBaseMap (discretePiZero k) G)
      (NatTrans.ext (funext fun R => α.naturality ((discretePiZeroIso k).inv.app R)) :
        Functor.whiskerRight (discretePiZeroIso k).inv F ≫
            Functor.whiskerLeft (discretePiZero k) α =
          Functor.whiskerLeft (𝟭 _) α ≫ Functor.whiskerRight (discretePiZeroIso k).inv G)
  refine (cancel_mono (fibreProduct (ClassicalPrestack.ofFunctor G).pointsProjection
    (animatedAlgebras.piZero k)).ι).1 (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact congrArg nerveMap h
  · refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
    refine (congrArg (elementsInclusion F ≫ ·) (Over.w (functorPrestackMap α).hom)).trans ?_
    refine (elementsInclusion_proj F).trans ?_
    refine Eq.trans ?_ (congrArg (nerveMap (CategoryOfElements.map α) ≫ ·)
      (elementsInclusion_proj G)).symm
    exact (congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k)
      (show nerveMap (CategoryOfElements.π F) =
        nerveMap (CategoryOfElements.map α) ≫ nerveMap (CategoryOfElements.π G) from rfl)).trans
      (Category.assoc _ _ _)

/-! ### Points on ordinary algebras -/

variable (F) in
/-- The points of the prestack on ordinary algebras, as elements of `F`. -/
def classicalElements :
    (classicalPoints (functorPrestack F).obj).left ⟶ (nerve F.Elements : SSet.{u + 1}) :=
  ((isPullback_fibreProduct (functorPrestack F).proj
    (animatedAlgebras.ofAlgebraFunctor k)).isoIsPullback _ _
      (isPullback_elementsInclusion F)).hom

variable (F) in
/-- They go back to the points. -/
theorem classicalElements_elementsInclusion :
    classicalElements F ≫ elementsInclusion F =
      (fibreProduct (functorPrestack F).proj (animatedAlgebras.ofAlgebraFunctor k)).ι ≫
        fst _ _ :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

variable (F) in
/-- They keep the algebras. -/
theorem classicalElements_π :
    classicalElements F ≫ nerveMap (CategoryOfElements.π F) =
      (fibreProduct (functorPrestack F).proj (animatedAlgebras.ofAlgebraFunctor k)).ι ≫
        snd _ _ :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

end DerivedGeometry

end
