import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectInvariance
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.InfinityCat.ExchangeComposite
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeTargetEquivalence

/-!
# Base change for squares equivalent to fibre products

A strictly commutative square of perfect stacks over a commutative ring whose comparison with
the fibre product by paths is an equivalence over animated algebras satisfies base change for
quasi-coherent sheaves as soon as the fibre product does: sheaves on the path replacement and on
the fibre product are those on the two corners (Ben-Zvi, Francis and Nadler, Proposition 3.10).
This is how base change applies to the squares of mapping stacks of a cut surface.

## Main results

* `DerivedGeometry.Prestack.fibreProduct.lift_comp_toPathReplacement`.
* `DerivedGeometry.Prestack.isExchangeEquivalence_of_isEquivalenceOver_lift`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W A B C : Prestack k} {a : A ⟶ C} {b : B ⟶ C}

/-- The comparison with the fibre product, followed by the second projection to the path
replacement, is the second map followed by the constant paths. -/
theorem fibreProduct.lift_comp_toPathReplacement (p₁ : W ⟶ A) (p₂ : W ⟶ B)
    (w : p₁ ≫ a = p₂ ≫ b) :
    fibreProduct.lift p₁ p₂ w ≫ fibreProduct.toPathReplacement a b =
      p₂ ≫ pathReplacement.incl b := by
  rw [show pathReplacement.incl b = fibreProduct.lift b (𝟙 B)
    ((Category.comp_id b).trans (Category.id_comp b).symm) from rfl]
  refine fibreProduct.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
      Category.assoc, fibreProduct.lift_fst, w]
  · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
      Category.assoc, fibreProduct.lift_snd, Category.comp_id]
  · refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path a b)).trans ?_)
    refine (fibreProduct.lift_path p₁ p₂ w).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (fibreProduct.lift_path b (𝟙 B) _))).symm
    rw [w, Category.comp_id]
    exact Category.assoc _ _ _

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

/-- The functor of underlying infinity-categories of pullback along a composite. -/
theorem underlyingFunctor_qcPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq g) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f) =
      underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (f ≫ g)) :=
  ObjectProperty.hom_ext _ (underlyingFunctor_comp (C := qcMonoidal hq Z) (D := qcMonoidal hq Y)
    (E := qcMonoidal hq X) _ _ _ (qcPullback_comp f g).symm)

variable (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))

open CartesianMonoidalCategory (fst) in
include hmod in
/-- **Base change for a square equivalent to a fibre product**: pushforward along one side and
pullback along the other commute, given base change for the fibre product. -/
theorem isExchangeEquivalence_of_isEquivalenceOver_lift (p₁ : W ⟶ A) (p₂ : W ⟶ B)
    (w : p₁ ≫ a = p₂ ≫ b)
    (he : IsEquivalenceOver W.obj.hom (fibreProduct a b).obj.hom
      (fibreProduct.lift p₁ p₂ w).hom.left)
    (hW : IsPerfectQC W) (hB : IsPerfectQC B) (hC : IsPerfectQC C)
    {Ga : underlyingQCat (qcMonoidal hq A) ⟶ underlyingQCat (qcMonoidal hq C)}
    (adja : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq a)) Ga)
    {G₂ : underlyingQCat (qcMonoidal hq W) ⟶ underlyingQCat (qcMonoidal hq B)}
    (adj₂ : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₂)) G₂)
    (hbc : ∀ {Gc : underlyingQCat (qcMonoidal hq (fibreProduct a b)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement b))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement a b))) Gc),
      IsExchangeEquivalence adja adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj b)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst a b)))
        (fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj b)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement a b))).hom)) :
    IsExchangeEquivalence adja adj₂
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₁))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₂)).hom) := by
  have := animatedAlgebras.quasicategory k
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  have : SSet.Quasicategory (simplicialModuleFamily k) :=
    quasicategory_of_innerFibration (simplicialModuleFamilyProj k)
  let e := fibreProduct.lift p₁ p₂ w
  have hT := (IsPerfectQC.iff_of_isEquivalenceOver hmod e he).1 hW
  have hU := isPerfectQC_pathReplacement hq (preservesColimitsInEachVariable_qc hq hmod) b hB hC.1
  have hE := isEquivalence_underlyingMap_qcPullback e fun x =>
    he.isWeakEquivalence_onFibre (SSet.const x)
  have hI : InfinityCat.IsEquivalence (underlyingFunctor
      (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl b))).hom :=
    isEquivalence_underlyingMap_qcPullback _
      fun x => pathReplacement.isWeakEquivalence_fibre_incl b x
  obtain ⟨Gc, ⟨adjc⟩⟩ := exists_adjunction_qcPullback hq (fibreProduct.toPathReplacement a b) hT hU
  obtain ⟨G', ⟨adj'⟩⟩ :=
    exists_adjunction_qcPullback hq (e ≫ fibreProduct.toPathReplacement a b) hW hU
  have hcomp := underlyingFunctor_qcPullback_comp hq p₂ (pathReplacement.incl b)
  rw [← fibreProduct.lift_comp_toPathReplacement p₁ p₂ w,
    ← underlyingFunctor_qcPullback_comp] at hcomp
  rw [← underlyingFunctor_qcPullback_comp] at adj'
  have hsq := (underlyingFunctor_qcPullback_comp hq (fibreProduct.fst a b) a).trans
    ((congrArg (fun v => underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq v))
      (fibreProduct.toPathReplacement_proj a b).symm).trans
      (underlyingFunctor_qcPullback_comp hq _ _).symm)
  have h₁ := adja.isExchangeEquivalence_comp_isEquivalence adjc adj' _ _ hE
    (congrArg (·.hom) hsq) (hbc adjc)
  have hb := (underlyingFunctor_qcPullback_comp hq (pathReplacement.incl b)
    (pathReplacement.proj b)).trans
      (congrArg (fun v => underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq v))
        (pathReplacement.incl_proj b))
  have hp := (underlyingFunctor_qcPullback_comp hq e (fibreProduct.fst a b)).trans
    (congrArg (fun v => underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq v))
      (fibreProduct.lift_fst p₁ p₂ w))
  rw [← hb, ← hp]
  refine adja.isExchangeEquivalence_of_target_equivalence adj' adj₂ hcomp hI _ _ ?_ h₁
  exact congrArg (·.hom) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq e)) hsq).trans
      (Category.assoc _ _ _)))

end DerivedGeometry.Prestack
