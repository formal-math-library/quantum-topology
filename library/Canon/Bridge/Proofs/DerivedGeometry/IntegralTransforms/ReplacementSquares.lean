import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SquareBaseChange
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeSourceEquivalence

/-!
# Base change of a map along a path replacement, over any commutative ring

The fibre product of `f : X ⟶ Y` and `g : U ⟶ Y` and that of the path replacement of `g` and `f`
have the same sheaves, as have `X` and the path replacement of `f`.  So base change of the path
replacement of `f` along that of `g` gives base change of `f` itself along the path replacement of
`g` (Ben-Zvi, Francis and Nadler, proofs of Proposition 3.10 and Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.isExchangeEquivalence_qc_fibreProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory
open CartesianMonoidalCategory (fst)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

include hq in
/-- **Base change descends along maps with the same sheaves.**  In a commutative square over `t`,
if the square obtained from maps `eA` and `eU` inducing equivalences on sheaves has base change,
so does the given one. -/
theorem isExchangeEquivalence_qc_of_equivalence {A B V U X W : Prestack k} {π : A ⟶ V}
    {t : B ⟶ V} {a : U ⟶ A} {b : U ⟶ B} (eA : X ⟶ A) (eU : W ⟶ U) (a' : W ⟶ X) {f : X ⟶ V}
    {f' : W ⟶ B} (hf : eA ≫ π = f) (hf' : eU ≫ b = f') (ha : eU ≫ a = a' ≫ eA)
    (w : a ≫ π = b ≫ t)
    (hA : InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback eA) (qcPullback_proj _)))
    (hU : InfinityCat.IsEquivalence (InfinityCat.underlyingMap (qcPullback eU) (qcPullback_proj _)))
    {Gπ : underlyingQCat (qcMonoidal hq A) ⟶ underlyingQCat (qcMonoidal hq V)}
    (adjπ : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq π)) Gπ)
    {Gb : underlyingQCat (qcMonoidal hq U) ⟶ underlyingQCat (qcMonoidal hq B)}
    (adjb : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b)) Gb)
    {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq V)}
    (adjf : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
    {Gf' : underlyingQCat (qcMonoidal hq W) ⟶ underlyingQCat (qcMonoidal hq B)}
    (adjf' : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f')) Gf')
    (h : IsExchangeEquivalence adjπ adjb
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq t))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq a))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq t) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b)).hom)) :
    IsExchangeEquivalence adjf adjf'
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq t))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq a'))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq t) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f')).hom) := by
  subst hf hf'
  let F := fun {P Q : Prestack k} (φ : P ⟶ Q) =>
    underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq φ)
  have hc : ∀ {P Q R : Prestack k} (p : P ⟶ Q) (q : Q ⟶ R), F (p ≫ q) = F q ≫ F p :=
    fun p q => (underlyingFunctor_qcPullback_comp hq p q).symm
  have hsq : F π ≫ F a = F t ≫ F b := by rw [← hc, ← hc, w]
  have ha' : F a ≫ F eU = F eA ≫ F a' := by rw [← hc, ← hc, ha]
  have key : ∀ {F₁ : underlyingQCat (qcMonoidal hq V) ⟶ underlyingQCat (qcMonoidal hq X)}
      {F₂ : underlyingQCat (qcMonoidal hq B) ⟶ underlyingQCat (qcMonoidal hq W)}
      (_ : F₁ = F π ≫ F eA) (_ : F₂ = F b ≫ F eU) (adj₁ : Adjunction F₁ Gf)
      (adj₂ : Adjunction F₂ Gf'),
      IsExchangeEquivalence adj₁ adj₂ (F t) (F a') (fst _ Δ[1] ≫ (F t ≫ F₂).hom) := by
    rintro _ _ rfl rfl adj₁ adj₂
    have h₁ := adjπ.isExchangeEquivalence_comp_isEquivalence adjb adj₂ (F t) (F a) (E := F eU) hU
      (congrArg (fun φ => φ.hom) hsq) h
    rw [ha'] at h₁
    exact adjπ.isExchangeEquivalence_of_source_equivalence adj₁ adj₂ hA (F t) (F a')
      (congrArg (fun φ => φ.hom) ((Category.assoc _ _ _).trans ((congrArg (F π ≫ ·) ha'.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F eU) hsq).trans
          (Category.assoc _ _ _)))))) h₁
  exact key (hc eA π) (hc eU b) adjf adjf'

/-- The comparison with the fibre product of the path replacement, on the path replacement of the
other factor, is the projection followed by constant paths. -/
theorem toFibreProductProj_comp_toPathReplacement {X U Y : Prestack k} (f : X ⟶ Y) (g : U ⟶ Y) :
    fibreProduct.toFibreProductProj f g ≫
        fibreProduct.toPathReplacement (pathReplacement.proj g) f =
      fibreProduct.fst f g ≫ pathReplacement.incl f := by
  rw [show fibreProduct.toFibreProductProj f g = fibreProduct.lift
      (fibreProduct.toPathReplacement f g) (fibreProduct.fst f g)
      (fibreProduct.toPathReplacement_proj f g) from rfl,
    show pathReplacement.incl f = fibreProduct.lift f (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) from rfl]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · simp [fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst,
      fibreProduct.lift_fst_assoc, fibreProduct.toPathReplacement_proj]
  · simp [fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd]
  · simp only [ObjectProperty.FullSubcategory.comp_hom, Over.comp_left, Category.assoc,
      fibreProduct.toPathReplacement_path, fibreProduct.lift_path]
    simp [← Category.assoc, ← Over.comp_left, ← ObjectProperty.FullSubcategory.comp_hom,
      fibreProduct.toPathReplacement_proj]

variable (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {X U Y : Prestack k} (f : X ⟶ Y) (g : U ⟶ Y)

include hq in
/-- Pullback along the comparison of fibre products is an equivalence of sheaves. -/
theorem isEquivalence_underlyingMap_qcPullback_toFibreProductProj :
    InfinityCat.IsEquivalence (InfinityCat.underlyingMap
      (qcPullback (fibreProduct.toFibreProductProj f g)) (qcPullback_proj _)) := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isEquivalence_underlyingMap_qcPullback _
    (pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom g.hom U.property Y.property)

include hmod in
/-- **Base change of `f` along the path replacement of `g`.** -/
theorem isExchangeEquivalence_qc_fibreProduct (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hU : IsPerfectQC U) (hW : IsPerfectQC (fibreProduct (pathReplacement.proj g) f))
    (hbc : ∀ {Gp : underlyingQCat (qcMonoidal hq (pathReplacement f)) ⟶
        underlyingQCat (qcMonoidal hq Y)}
      (adjp : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj f))) Gp)
      {Gb : underlyingQCat (qcMonoidal hq (fibreProduct (pathReplacement.proj g) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g))}
      (adjb : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
        (fibreProduct.fst (pathReplacement.proj g) f))) Gb),
      IsExchangeEquivalence adjp adjb
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement (pathReplacement.proj g) f)))
        (fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.fst (pathReplacement.proj g) f))).hom))
    {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
    (adjf : Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
    {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
      underlyingQCat (qcMonoidal hq (pathReplacement g))}
    (adjc : Adjunction (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc) :
    IsExchangeEquivalence adjf adjc
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
      (fst _ Δ[1] ≫ (underlyingFunctor
          (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement f g))).hom) := by
  have hT := preservesColimitsInEachVariable_qc hq hmod
  have hP := isPerfectQC_pathReplacement hq hT f hX hY.1
  have hU₁ := isPerfectQC_pathReplacement hq hT g hU hY.1
  obtain ⟨Gπ, adjπ, -, -⟩ := exists_qcPushforward hq hmod (pathReplacement.proj f) hP hY
  obtain ⟨Gb, adjb, -, -⟩ :=
    exists_qcPushforward hq hmod (fibreProduct.fst (pathReplacement.proj g) f) hW hU₁
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  exact isExchangeEquivalence_qc_of_equivalence hq (pathReplacement.incl f)
    (fibreProduct.toFibreProductProj f g) (fibreProduct.fst f g) (pathReplacement.incl_proj f)
    (fibreProduct.toFibreProductProj_fst f g) (toFibreProductProj_comp_toPathReplacement f g)
    (fibreProduct.toPathReplacement_proj _ f)
    (isEquivalence_underlyingMap_qcPullback _ (pathReplacement.isWeakEquivalence_fibre_incl f))
    (isEquivalence_underlyingMap_qcPullback_toFibreProductProj hq f g) adjπ adjb adjf adjc
    (hbc adjπ adjb)

end DerivedGeometry.Prestack
