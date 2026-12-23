import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.Pushforward
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExchangeOfGenerators
import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.IntegralTransform
import Canon.Lemmas.DerivedGeometry.IntegralTransform.TargetSquares
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits

/-!
# Pushforward commutes with pullback of the target factor, over any commutative ring

For a map `v : X'' ⟶ X'` over `Y` of the target factors of two fibre products with a perfect stack
`X`, let the fibre products and the path replacements be perfect, let both squares over `Y` have
base change and let exterior products detect zero sheaves on the first fibre product.  Then values
of pushforward to the path replacement pull back to values: base change holds on exterior products
by that over `Y` and the projection formula, and these generate (Ben-Zvi, Francis and Nadler,
*Integral transforms and Drinfeld centers*, Proposition 4.6 and Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.isRightAdjointValue_qc_mapRight`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  (hmod : ∀ (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌)
    (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1})
        (familyFibreProj (simplicialModuleFamilyProj k) A))
  {X Y X' X'' : Prestack k} (f : X ⟶ Y) {g : X' ⟶ Y} {g' : X'' ⟶ Y} (v : X'' ⟶ X')
  (h : v ≫ g = g')

open CartesianMonoidalCategory (fst) in
include hq hmod in
/-- **Values of pushforward commute with pullback of the target factor.** -/
theorem isRightAdjointValue_qc_mapRight (hX : IsPerfectQC X) (hY : IsPerfectQC Y)
    (hU : IsPerfectQC (pathReplacement g)) (hW : IsPerfectQC (fibreProduct f g))
    (hU' : IsPerfectQC (pathReplacement g')) (hW' : IsPerfectQC (fibreProduct f g'))
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq (pathReplacement g))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcMonoidal hq X))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ W, (∀ i, Subsingleton (m i ⟶ W)) → Limits.IsZero W) →
      (∀ W, (∀ j, Subsingleton (n j ⟶ W)) → Limits.IsZero W) →
      ∀ W, (∀ i j, Subsingleton
        ((colourMap (C := qcMonoidal hq (pathReplacement g))
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.fst (pathReplacement.proj g) f))).obj (m i) ⊗
          (colourMap (C := qcMonoidal hq X)
            (D := qcMonoidal hq (fibreProduct (pathReplacement.proj g) f))
            (isSymmetricMonoidalFunctor_qcPullback hq
              (fibreProduct.snd (pathReplacement.proj g) f))).obj (n j) ⟶ W)) →
          Limits.IsZero W)
    (hbc : ∀ {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
      (adjf : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
      {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))) Gc),
      IsExchangeEquivalence adjf adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g)))
        (fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g)) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g))).hom))
    (hbc' : ∀ {Gf : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y)}
      (adjf : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) Gf)
      {Gc : underlyingQCat (qcMonoidal hq (fibreProduct f g')) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement g'))}
      (adjc : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g'))) Gc),
      IsExchangeEquivalence adjf adjc
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g')))
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst f g')))
        (fst _ Δ[1] ≫ (underlyingFunctor
            (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.proj g')) ≫
          underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.toPathReplacement f g'))).hom))
    {c e} (he : IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g))
      (qcMonoidalPullback_proj _) c e) :
    IsRightAdjointValue (qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
      (qcMonoidalPullback_proj _)
      ((qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)).app _ c)
      ((qcMonoidalPullback (fibreProduct.mapRight f v h)).app _ e) := by
  have hT := preservesColimitsInEachVariable_qc hq hmod
  obtain ⟨Gf, adjf, -, -⟩ := exists_qcPushforward hq hmod f hX hY
  obtain ⟨Gc, adjc, hGc, hpf⟩ :=
    exists_qcPushforward hq hmod (fibreProduct.toPathReplacement f g) hW hU
  obtain ⟨Gc', adjc', hGc', hpf'⟩ :=
    exists_qcPushforward hq hmod (fibreProduct.toPathReplacement f g') hW' hU'
  obtain ⟨ι, m, hm, hmdet⟩ := qc_exists_dualisable_detecting hq hT hX.compact
  obtain ⟨κ, n, hn, hndet⟩ := qc_exists_dualisable_detecting hq hT hU.compact
  let hs := fun {A B : Prestack k} (q : A ⟶ B) => isSymmetricMonoidalFunctor_qcPullback hq q
  have hgen := (exists_tensorImages_generate (B := qcMonoidal hq X)
    (C := qcMonoidal hq (pathReplacement g)) (E := qcMonoidal hq (fibreProduct f g))
    (hs (fibreProduct.fst f g)) (hs (fibreProduct.toPathReplacement f g)) hW.compact.1
    (qc_stable_cocomplete hq _).1 (fun x => (hW.compact.2 x).2) m n hm hn fun Z hZ =>
      qc_isZero_of_detection hq f g hdet m n hm hn hmdet hndet Z hZ).mono
    (S' := {s | ∃ x y, Nonempty (colourAt (qcMonoidal hq (fibreProduct f g)) s ≅
      (colourMap (hs (fibreProduct.fst f g))).obj x ⊗
        (colourMap (hs (fibreProduct.toPathReplacement f g))).obj y)})
    (fun _ ⟨i, j, hij⟩ => ⟨m i, n j, hij⟩)
  have hex := isExchangeEquivalence_of_generators (Y := qcMonoidal hq Y) (X := qcMonoidal hq X)
    (P := qcMonoidal hq (pathReplacement g)) (T := qcMonoidal hq (fibreProduct f g))
    (P' := qcMonoidal hq (pathReplacement g')) (T' := qcMonoidal hq (fibreProduct f g'))
    (hs f) (hs (pathReplacement.proj g)) (hs (fibreProduct.fst f g))
    (hs (fibreProduct.toPathReplacement f g)) (hs (fibreProduct.mapRight (𝟙 Y) v h))
    (hs (fibreProduct.mapRight f v h)) (hs (fibreProduct.toPathReplacement f g'))
    (hs (pathReplacement.proj g')) (hs (fibreProduct.fst f g'))
    (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_proj])
    (by rw [← qcPullback_comp, ← qcPullback_comp, fibreProduct.toPathReplacement_mapRight])
    (by rw [← qcPullback_comp, fibreProduct.mapRight_proj])
    (by rw [← qcPullback_comp, fibreProduct.mapRight_fst])
    adjf adjc adjc' (hbc adjf adjc) (hbc' adjf adjc') hpf hpf'
    hGc hGc' (preservesSmallColimits_qcPullback_of_commRing _)
    (preservesSmallColimits_qcPullback_of_commRing _) hgen
  exact IsRightAdjointValue.map_of_underlying_exchange (P := qcMonoidal hq (pathReplacement g))
    (T := qcMonoidal hq (fibreProduct f g)) (P' := qcMonoidal hq (pathReplacement g'))
    (T' := qcMonoidal hq (fibreProduct f g'))
    (hs (fibreProduct.toPathReplacement f g)) (hs (fibreProduct.mapRight (𝟙 Y) v h))
    (hs (fibreProduct.mapRight f v h)) (hs (fibreProduct.toPathReplacement f g'))
    (hC := qcMonoidalPullback (fibreProduct.toPathReplacement f g))
    (hC' := qcMonoidalPullback (fibreProduct.toPathReplacement f g'))
    (v := qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h))
    (k := qcMonoidalPullback (fibreProduct.mapRight f v h))
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (qcMonoidalPullback_proj _) (qcMonoidalPullback_proj _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_mapRight])
    adjc hGc (isPresentablySymmetricMonoidal_qc hq hmod hU.compact.1).1.2 adjc' hGc'
    (isPresentablySymmetricMonoidal_qc hq hmod hU'.compact.1).1.2 hex he

end DerivedGeometry.Prestack
