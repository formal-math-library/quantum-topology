import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.ValueGeneration
import Canon.Lemmas.DerivedGeometry.IntegralTransform.FibreProductSquares

/-!
# Exterior products detect zero objects on a self-product

Constant paths compare `fibreProduct f f` with the fibre product of the path replacement of `f`
and `f`, and the source of `f` with that path replacement, both inducing equivalences on sheaves.
So exterior products of dualisable sheaves detect zero objects on the self-product when they do
on the other fibre product (Ben-Zvi, Francis and Nadler, Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.isZero_of_selfProduct_boxes`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y : Prestack k} (f : X ⟶ Y)

/-- **Exterior products detect zero objects on a self-product**, if they do on the fibre product
of the path replacement and the map. -/
theorem isZero_of_selfProduct_boxes
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement f))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq (fibreProduct.fst (pathReplacement.proj f) f)).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd (pathReplacement.proj f) f)).obj (n j) ⟶ Z)) →
          Limits.IsZero Z)
    {ι κ : Type u}
    (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)))
    (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z)
    (hndet : ∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z)
    (Z : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))))
    (hZ : ∀ i j, Subsingleton
      ((colourPullback hq (fibreProduct.fst f f)).obj (m i) ⊗
        (colourPullback hq (fibreProduct.snd f f)).obj (n j) ⟶ Z)) : Limits.IsZero Z := by
  let S := colourPullback hq (fibreProduct.snd (𝟙 Y) f)
  have : S.IsEquivalence :=
    isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 Y) f))
      (pathReplacement.isEquivalence_underlyingPullback_snd f)
  let e : S ⋙ colourPullback hq (fibreProduct.toPathReplacement f f) ≅
      colourPullback hq (fibreProduct.snd f f) :=
    colourMapComp _ _ _ ((pullback_comp _ _).symm.trans
      (congrArg pullback (fibreProduct.toPathReplacement_snd f f)))
  refine fibreProduct.isZero_of_detection hq f f hdet m (fun j => S.obj (n j)) hm (fun j => ?_)
    hmdet (fun W hW => ?_) Z fun i j => ?_
  · obtain ⟨d, ⟨_⟩⟩ := hn j
    exact ⟨S.obj d, ⟨Functor.Monoidal.mapExactPairing S (n j) d⟩⟩
  · refine Limits.IsZero.of_full_of_faithful_of_isZero S.inv W (hndet _ fun j => ?_)
    exact @Equiv.subsingleton _ _ ((Functor.FullyFaithful.ofFullyFaithful S).homEquiv.trans
      ((Iso.refl _).homCongr (S.asEquivalence.counitIso.app W))) (hW j)
  · exact @Equiv.subsingleton _ _ ((Iso.refl _ ⊗ᵢ e.app (n j)).homCongr (Iso.refl Z)) (hZ i j)

end DerivedGeometry.Prestack
