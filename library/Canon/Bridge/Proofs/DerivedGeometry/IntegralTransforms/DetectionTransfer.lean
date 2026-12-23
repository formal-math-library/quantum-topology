import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectFibreProduct
import Canon.Lemmas.InfinityCat.Operators.ColourSquares

/-!
# Detection on a fibre product from detection on the path replacement, over any commutative ring

Sheaves on `X ×_Y Z` are those on the fibre product of the path replacement of `Z` with `X`.  So
when exterior products of detecting families of dualisable sheaves detect zero sheaves there, they
do so on `X ×_Y Z` (Ben-Zvi, Francis and Nadler, proofs of Proposition 3.24 and Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.isPerfectQC_pathReplacement`
* `DerivedGeometry.Prestack.qc_isZero_of_detection`
* `DerivedGeometry.Prestack.qc_isZero_of_exterior_products`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hT : ∀ (V : Prestack k) (T), (qcMonoidal hq V).IsTensorProduct T →
    PreservesColimitsInEachVariable.{u} T)
  {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

include hq in
/-- The family of modules over simplicial algebras is an infinity-category. -/
private theorem quasicategory_simplicialModuleFamily :
    SSet.Quasicategory (simplicialModuleFamily k) := by
  have := hq.1.1
  have : SSet.Quasicategory InfinityCat.NFin.{u + 1} :=
    inferInstanceAs (SSet.Quasicategory (nerve InfinityCat.FinPtd.{u + 1}))
  have := quasicategory_tensor
    (X := (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}))
    (Y := InfinityCat.NFin.{u + 1})
  exact quasicategory_of_innerFibration (simplicialModuleFamilyProj k)

include hq hT in
/-- **The path replacement of a map of perfect stacks is perfect.** -/
theorem isPerfectQC_pathReplacement (hX₂ : IsPerfectQC X₂) (hY : HasAffineDiagonal Y.proj) :
    IsPerfectQC (pathReplacement g) := by
  have := hq.1.1
  have := quasicategory_simplicialModuleFamily hq
  exact isPerfectQC_iff.2 ⟨hasAffineDiagonal_fibreProduct (𝟙 Y) g hY hX₂.1 hY,
    qc_perfect_of_isEquivalence hq hT (fibreProduct.snd (𝟙 Y) g) hX₂.compact
      (isEquivalence_underlyingMap_qcPullback_snd g)⟩

variable (hdet : ∀ {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X₁))),
    (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
    (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
    (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
    ∀ Z, (∀ i j, Subsingleton
      ((colourMap (C := qcMonoidal hq (pathReplacement g))
          (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
        (colourMap (C := qcMonoidal hq X₁)
          (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ Z)) →
        Limits.IsZero Z)

include hdet in
/-- **Detection on the fibre product.**  Pullback along the comparison with the fibre product of
the path replacement is an equivalence, which carries the tensor products of pullbacks on the one
to those on the other, with the factors exchanged. -/
theorem qc_isZero_of_detection {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X₁)))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z)
    (hndet : ∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z)
    (Z : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct f g))))
    (hZ : ∀ i j, Subsingleton
      ((colourMap (C := qcMonoidal hq X₁) (D := qcMonoidal hq (fibreProduct f g))
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).obj (m i) ⊗
        (colourMap (C := qcMonoidal hq (pathReplacement g))
          (D := qcMonoidal hq (fibreProduct f g))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).obj (n j) ⟶ Z)) :
    Limits.IsZero Z := by
  have := hq.1.1
  have := quasicategory_simplicialModuleFamily hq
  let e := fibreProduct.toFibreProductProj f g
  let E := colourMap (C := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
    (D := qcMonoidal hq (fibreProduct f g)) (isSymmetricMonoidalFunctor_qcPullback hq e)
  have : E.IsEquivalence := isEquivalence_colourMap (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isEquivalence_underlyingMap_qcPullback _
      (pathFibreProduct.isWeakEquivalence_fibre_lift_mapFirst f.hom g.hom X₂.property Y.property))
  let c₁ := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    ((qcPullback_comp _ _).symm.trans
      (congrArg qcPullback (fibreProduct.toFibreProductProj_fst f g)))
  let c₂ := colourMapComp
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.snd (pathReplacement.proj g) f))
    (isSymmetricMonoidalFunctor_qcPullback hq e)
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))
    ((qcPullback_comp _ _).symm.trans
      (congrArg qcPullback (fibreProduct.toFibreProductProj_snd f g)))
  refine Limits.IsZero.of_full_of_faithful_of_isZero E.inv Z ?_
  refine hdet n m hn hm hndet hmdet (E.inv.obj Z) fun j i => ?_
  let j' : E.obj
      ((colourMap (C := qcMonoidal hq (pathReplacement g))
          (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.fst (pathReplacement.proj g) f))).obj (n j) ⊗
        (colourMap (C := qcMonoidal hq X₁)
          (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.snd (pathReplacement.proj g) f))).obj (m i)) ≅
      (colourMap (C := qcMonoidal hq X₁) (D := qcMonoidal hq (fibreProduct f g))
          (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).obj (m i) ⊗
        (colourMap (C := qcMonoidal hq (pathReplacement g))
          (D := qcMonoidal hq (fibreProduct f g))
          (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).obj (n j) :=
    (Functor.Monoidal.μIso E _ _).symm ≪≫ (c₁.app (n j) ⊗ᵢ c₂.app (m i)) ≪≫ β_ _ _
  exact @Equiv.subsingleton _ _ ((Functor.FullyFaithful.ofFullyFaithful E).homEquiv.trans
    (j'.homCongr (E.asEquivalence.counitIso.app Z))) (hZ i j)

include hT hdet in
/-- **Exterior products detect zero objects on a fibre product**, given that they do on the fibre
product of the path replacement. -/
theorem qc_isZero_of_exterior_products (hX₁ : IsPerfectQC X₁)
    (hU : IsPerfectQC (pathReplacement g))
    (Z : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (fibreProduct f g))))
    (hZ : ∀ (m : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X₁)))
      (n : Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g)))),
      (∃ d, Nonempty (ExactPairing m d)) →
        Subsingleton ((colourMap (C := qcMonoidal hq X₁) (D := qcMonoidal hq (fibreProduct f g))
            (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g))).obj m ⊗
          (colourMap (C := qcMonoidal hq (pathReplacement g))
            (D := qcMonoidal hq (fibreProduct f g))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.toPathReplacement f g))).obj n ⟶ Z)) :
    Limits.IsZero Z := by
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq hT hX₁.compact
  obtain ⟨κ, n, hn, hndet⟩ := qc_exists_dualisable_detecting hq hT hU.compact
  exact qc_isZero_of_detection hq f g hdet m n hm hn hmdet hndet Z fun i j => hZ _ _ (hm i)

end DerivedGeometry.Prestack
