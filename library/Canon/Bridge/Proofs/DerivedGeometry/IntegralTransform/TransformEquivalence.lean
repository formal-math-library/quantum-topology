import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.DetectionTransfer
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.TransformMates
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.EquivalenceOfPerfect

/-!
# Integral transforms of sheaves on fibre products are equivalences

For maps of perfect Artin stacks `f : X₁ ⟶ Y` and `g : X₂ ⟶ Y` over a field of characteristic
zero with perfect fibre product, on whose path replacement exterior products of dualisable
generators detect zero objects, every integral transform of the sheaves on the fibre product is an
equivalence onto the colimit-preserving linear functors (Ben-Zvi, Francis and Nadler, *Integral
transforms and Drinfeld centers*, Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isEquivalence_of_isIntegralTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X₁ X₂ Y : Prestack k} (f : X₁ ⟶ Y) (g : X₂ ⟶ Y)

open leftModuleOfFunctor in
include hq in
/-- **Every integral transform of sheaves on a fibre product is an equivalence.** -/
theorem isEquivalence_of_isIntegralTransform (hY : IsPerfectArtinStack Y)
    (hX₁ : IsPerfectArtinStack X₁) (hX₂ : IsPerfectArtinStack X₂)
    (hT : IsPerfectArtinStack (fibreProduct f g))
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (pathReplacement g))))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X₁))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq (fibreProduct.fst (pathReplacement.proj g) f)).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd (pathReplacement.proj g) f)).obj (n j) ⟶ Z)) →
          Limits.IsZero Z)
    {Φ : (deltaUnderlying 1 (associativeMonoidal (qcohProj (fibreProduct f g))) : SSet.{u + 1}) ⟶
      cocontinuousLinearFunctors.{u} (associativeMonoidal (qcohProj Y))
        (toAlgebra (associativeMonoidal (qcohProj X₁)) (monoidalPullback f))
        (toAlgebra (associativeMonoidal (qcohProj (pathReplacement g)))
          (monoidalPullback (pathReplacement.proj g)))}
    (hΦ : IsIntegralTransform.{u} (associativeMonoidal (qcohProj Y))
      (associativeMonoidal (qcohProj X₁)) (monoidalPullback f)
      (monoidalPullback (pathReplacement.proj g)) (monoidalPullback (fst f g))
      (monoidalPullback (toPathReplacement f g))
      (monoidalPullback_proj (toPathReplacement f g)) Φ) :
    IsEquivalence Φ := by
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  have hU := pathReplacement.isPerfectArtinStack hq hsm hpres hst hmod hadj g hX₂ hY
  let t := toPathReplacement f g
  have hfg : monoidalPullback f ≫ monoidalPullback (fst f g) =
      monoidalPullback (pathReplacement.proj g) ≫ monoidalPullback t := by
    rw [← monoidalPullback_comp, ← monoidalPullback_comp, toPathReplacement_proj]
  have hpb : ∀ {U V : Prestack k} (h : U ⟶ V),
      SSet.PreservesSmallColimits.{u} (underlyingPullback h) := fun h =>
    preservesSmallColimits_underlyingPullback hq h
      fun Z => (qcoh_stable_cocomplete hq.1 hpres hst hadj Z).2.2
  obtain ⟨Gf, ⟨af⟩⟩ := exists_adjunction_underlyingPullback hq hpres hst hadj f hX₁.2.1.1
    hY.2.1.1 hX₁ hY
  obtain ⟨Gt, ⟨at'⟩⟩ := exists_adjunction_underlyingPullback hq hpres hst hadj t hT.2.1.1
    hU.2.1.1 hT hU
  have hp := fun {Z : Prestack k} (hZ : IsPerfectArtinStack Z) =>
    isPresentablySymmetricMonoidal_qcoh hq hsm hpres hst hmod hadj hZ.2.1
  exact IsIntegralTransform.isEquivalence_of_perfect
    (A := qcohMonoidal hq Y) (B := qcohMonoidal hq X₁)
    (C := qcohMonoidal hq (pathReplacement g)) (E := qcohMonoidal hq (fibreProduct f g))
    (isSymmetricMonoidalFunctor_pullback hq f)
    (isSymmetricMonoidalFunctor_pullback hq (pathReplacement.proj g))
    (isSymmetricMonoidalFunctor_pullback hq (fst f g)) (isSymmetricMonoidalFunctor_pullback hq t)
    (isMonoidalFunctor_monoidalPullback hq f) (isMonoidalFunctor_monoidalPullback hq _)
    (isMonoidalFunctor_monoidalPullback hq _) (isMonoidalFunctor_monoidalPullback hq t)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_fst _ _ _)
    hfg (hp hY) (hp hX₁) (hp hU) (hp hT) (qcoh_stable_cocomplete hq.1 hpres hst hadj _).1
    hY.2.1 (fun x hx => (hY.2.2 x).1 hx) hX₁.2.1 hX₁.2.2 (hpb _) (hpb _)
    af (preservesSmallColimits_of_adjunction hq hpres hst hadj f _ _ af hX₁ hY)
    at' (preservesSmallColimits_of_adjunction hq hpres hst hadj t _ _ at' hT hU)
    (satisfiesProjectionFormula_pullback hq hsm hpres hst hmod hadj t hT hU at')
    (fun adjg _ adjp h x =>
      isIso_exchangeMap_toPathReplacement_of_perfect hq f g hX₁ hY adjg adjp h x)
    (isZero_of_exterior_products hq f g hX₁ hX₂ hY hdet) hΦ

end DerivedGeometry.Prestack.fibreProduct
