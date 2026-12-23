/-
The functors that kernels define.
-/
import Canon.Lemmas.ComplementaryLemmas.KernelComposition
import Canon.Lemmas.ComplementaryLemmas.KernelComposition.Associativity

/-!
# The functors that kernels define

The functor of a composite of kernels is the composite of their functors, and the functor of the identity
kernel is the identity.
-/

universe w u v u₂ v₂

noncomputable section

open CategoryTheory Opposite Limits MonoidalCategory
open CategoryTheory.Functor (fiberProduct fiberProductFst fiberProductSnd fiberProductDiag
  fiberProductProj13)
open AlgebraicGeometry.Perfectoid AlgebraicGeometry.Perfectoid.PerfdData
open AlgebraicGeometry.Perfectoid.PerfdData.CompactifiableKernels
open ComplementaryLemmas.TwoFiberProduct

namespace ComplementaryLemmas.KernelComposition

variable {C : Type u} [Category.{v} C] {P : PerfdData.{u, v, w} C} {sm : CohomologicalSmoothness C}
  {D : (Cᵒᵖ ⥤ Cat.{v, v}) → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, MonoidalCategory (D X)]
  {T : P.SheafTheory sm D} (K : CompactifiableKernels T) {S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- `B ⊗ Rq_!M ≅ Rq_!(q^*B ⊗ M)`. -/
def pushTensorLeft {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (q : X ⟶ Y) (hq : K.IsCompactifiable q) (B : D Y) :
    K.lowerShriek q hq ⋙ tensorLeft B ≅
      tensorLeft ((T.pullback q).obj B) ⋙ K.lowerShriek q hq :=
  (sectRTensor (𝟭 _) (K.lowerShriek q hq) (𝟭 _) B).symm ≪≫
    Functor.isoWhiskerLeft (Prod.sectR B _) (K.nonempty_projection' q hq).some.symm ≪≫
    sectRTensor (T.pullback q) (𝟭 _) (K.lowerShriek q hq) B

/-- `q^*(A ⊗ M) ≅ q^*A ⊗ q^*M`. -/
def pullbackTensorLeft {X Y : Cᵒᵖ ⥤ Cat.{v, v}} (q : X ⟶ Y) (A : D Y) :
    tensorLeft A ⋙ T.pullback q ≅ T.pullback q ⋙ tensorLeft ((T.pullback q).obj A) :=
  have := (K.nonempty_pullback_monoidal q).some
  (Functor.Monoidal.commTensorLeft (T.pullback q) A).symm

/-- The second projection from the fibre product with a compactifiable map is compactifiable. -/
theorem isCompactifiable_snd {X Y : Cᵒᵖ ⥤ Cat.{v, v}} {f : X ⟶ S} {g : Y ⟶ S}
    (hf : K.IsCompactifiable f) : K.IsCompactifiable (fiberProductSnd f g) :=
  (K.isCompactifiable_of_isTwoCartesian (isTwoCartesian_fiberProduct f g)).1 hf

/-- The functor `D(X) ⥤ D(Y)`, `M ↦ Rπ₂!(A ⊗ π₁^*M)`, of a morphism `A` of `C_S`. -/
abbrev functor {X Y : (K.IsAdmissible S).FullSubcategory}
    (A : D (fiberProduct X.obj.hom Y.obj.hom)) : D X.obj.left ⥤ D Y.obj.left :=
  T.kernelFunctor (K.lowerShriek _ (isCompactifiable_snd K X.property)) A

/-- The functor of the identity kernel is the identity. -/
theorem nonempty_functor_id (X : (K.IsAdmissible S).FullSubcategory) :
    Nonempty (functor K (K.id X) ≅ 𝟭 (D X.obj.left)) := by
  have hΔ : K.IsCompactifiable (fiberProductDiag X.obj.hom) := isCompactifiable_diag X.property
  have hq : K.IsCompactifiable (fiberProductSnd X.obj.hom X.obj.hom) :=
    isCompactifiable_snd K X.property
  have h₁ : fiberProductDiag X.obj.hom ≫ fiberProductFst _ _ = 𝟙 _ := liftOfIso_fst ..
  have h₂ : fiberProductDiag X.obj.hom ≫ fiberProductSnd _ _ = 𝟙 _ := liftOfIso_snd ..
  exact ⟨Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _))
    (Functor.isoWhiskerRight (tensorLeftLowerShriek K _ hΔ) (K.lowerShriek _ hq)) ≪≫
    Functor.isoWhiskerRight (pullbackSection T h₁) (K.lowerShriek _ hΔ ⋙ K.lowerShriek _ hq) ≪≫
    lowerShriekSection K h₂ hΔ hq⟩

/-- The functor of `A ⋆ B` is the composite of the functors of `A` and `B`. -/
theorem nonempty_functor_comp {X Y Z : (K.IsAdmissible S).FullSubcategory}
    [BraidedCategory (D (fiberProduct (fiberProductSnd X.obj.hom Y.obj.hom)
      (fiberProductFst Y.obj.hom Z.obj.hom)))]
    (A : D (fiberProduct X.obj.hom Y.obj.hom)) (B : D (fiberProduct Y.obj.hom Z.obj.hom)) :
    Nonempty (functor K ((K.comp X Y Z).obj (A, B)) ≅ functor K A ⋙ functor K B) := by
  let p := fiberProductFst (fiberProductSnd X.obj.hom Y.obj.hom) (fiberProductFst Y.obj.hom Z.obj.hom)
  let q := fiberProductSnd (fiberProductSnd X.obj.hom Y.obj.hom) (fiberProductFst Y.obj.hom Z.obj.hom)
  let r := fiberProductProj13 X.obj.hom Y.obj.hom Z.obj.hom
  have hq : K.IsCompactifiable q := isCompactifiable_snd K (isCompactifiable_snd K X.property)
  have hr : K.IsCompactifiable r := isCompactifiable_proj13 Y.property Z.property
  have h₁ : r ≫ fiberProductFst _ _ = p ≫ fiberProductFst _ _ := proj13_fst ..
  have h₂ : r ≫ fiberProductSnd _ _ = q ≫ fiberProductSnd _ _ := proj13_snd ..
  obtain ⟨bc⟩ := K.nonempty_baseChange (isTwoCartesian_fiberProduct
    (fiberProductSnd X.obj.hom Y.obj.hom) (fiberProductFst Y.obj.hom Z.obj.hom))
    (isCompactifiable_snd K X.property)
  let N := (T.pullback p).obj A
  let M := (T.pullback q).obj B
  have hs {X Y : (K.IsAdmissible S).FullSubcategory} :
      K.IsCompactifiable (fiberProductSnd X.obj.hom Y.obj.hom) := isCompactifiable_snd K X.property
  -- `A ⋆ B`
  have e₁ : functor K ((K.comp X Y Z).obj (A, B)) ≅ T.pullback (fiberProductFst _ _) ⋙
      T.pullback p ⋙ tensorLeft (N ⊗ M) ⋙ K.lowerShriek q hq ⋙ K.lowerShriek _ hs :=
    Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _))
      (Functor.isoWhiskerRight (tensorLeftPush K r hr (N ⊗ M)) (K.lowerShriek _ hs)) ≪≫
    Functor.isoWhiskerRight (pullbackSquare T h₁)
      (tensorLeft (N ⊗ M) ⋙ K.lowerShriek r hr ⋙ K.lowerShriek _ hs) ≪≫
    Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _) ⋙ T.pullback p ⋙ tensorLeft (N ⊗ M))
      (lowerShriekSquare K h₂ hr hs hq hs)
  -- `B` after `A`
  have e₂ : functor K A ⋙ functor K B ≅ T.pullback (fiberProductFst _ _) ⋙
      T.pullback p ⋙ tensorLeft N ⋙ tensorLeft M ⋙ K.lowerShriek q hq ⋙ K.lowerShriek _ hs :=
    Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _) ⋙ tensorLeft A)
      (Functor.isoWhiskerRight bc (tensorLeft B ⋙ K.lowerShriek _ hs)) ≪≫
    Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _))
      (Functor.isoWhiskerRight (pullbackTensorLeft K p A)
        (K.lowerShriek q hq ⋙ tensorLeft B ⋙ K.lowerShriek _ hs)) ≪≫
    Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _) ⋙ T.pullback p ⋙ tensorLeft N)
      (Functor.isoWhiskerRight (pushTensorLeft K q hq B) (K.lowerShriek _ hs))
  exact ⟨e₁ ≪≫ Functor.isoWhiskerLeft (T.pullback (fiberProductFst _ _) ⋙ T.pullback p)
    (Functor.isoWhiskerRight ((curriedTensor _).mapIso (β_ N M) ≪≫ tensorLeftTensor M N)
      (K.lowerShriek q hq ⋙ K.lowerShriek _ hs)) ≪≫ e₂.symm⟩

end ComplementaryLemmas.KernelComposition
