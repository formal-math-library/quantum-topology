import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.DualisablePoint
import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.ProductPoints
import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceData
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation

/-!
# Pushforward to the point is pointwise

Let `Z` be a prestack over a field of characteristic zero whose quasi-coherent sheaves are
compactly generated, the compact objects being the dualisable ones.  The point is affine, so
pushforward to it exists and preserves colimits, and it is pointwise: over the slice of the point
under a dg algebra it is pushforward from the strict pullback of `Z`, which is affine over `Z`
(Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.exists_pushforward_toPoint`: the pushforward.
* `DerivedGeometry.Prestack.hasPointwisePushforward_toPoint`: it is pointwise.
* `DerivedGeometry.Prestack.isPointwiseFinal_counitObject_toPoint`: so is every counit.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))

include hq in
/-- Pullback along an identity has a right adjoint that preserves small colimits and is
conservative. -/
theorem exists_adjunction_pullback_id (Y : Prestack k) :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Y)
          (isSymMonFunctor_pullback hq (𝟙 Y))) G,
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have he : underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq Y)
      (isSymMonFunctor_pullback hq (𝟙 Y)) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (underlyingPullback_id Y)
  have : Quasicategory (underlyingQCat (qcohMonoidal hq Y)).obj :=
    (underlyingQCat (qcohMonoidal hq Y)).property
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory
    (𝟙 (underlyingQCat (qcohMonoidal hq Y))) (𝟙 _)).2 ⟨Bicategory.Adjunction.id _⟩
  refine ⟨𝟙 _, he ▸ adj, (preservesSmallColimits_iff _).2 fun _ _ _ _ h => h, fun _ _ _ h => h⟩

variable (Z : Prestack k) (hZ : InfinityCat.IsCompactlyGenerated.{u} (QCoh Z : SSet.{u + 1}))
  (hZc : ∀ x : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj Z) x)

include hq hZ hZc in
/-- **Pushforward to the point** exists and preserves small colimits. -/
theorem exists_pushforward_toPoint :
    ∃ G, ∃ _ : InfinityCat.Adjunction
        (underlyingFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq Z)
          (isSymMonFunctor_pullback hq (toPoint Z))) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_point (k := k)
  obtain ⟨adjv₀, adjv, -⟩ := exists_adjunction_pullback_id hq Z
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial (point k) hy
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_localPushforward (π' := toPoint Z) hq
    InfinityFoundations.exists_isTriangulated_hoFunctor hE hZ adjv
  refine ⟨G, adj, ?_⟩
  have hP := isCompactlyGenerated_of_isStronglyInitial hy
  have : Quasicategory (QCoh Z : SSet.{u + 1}) := hZ.1
  have : Quasicategory (QCoh (point k) : SSet.{u + 1}) := hP.1
  obtain ⟨S, -, hS, hSdet⟩ := hP.exists_detectsInvertible
  obtain ⟨T, _, hT, hTdet⟩ := hZ.exists_detectsInvertible
  exact adj.preservesSmallColimits_of_detectsInvertible (isStableCategory_qcoh (point k))
    (isStableCategory_qcoh Z) hP.2.1 hZ.2.1 hP.2.2.1 hZ.2.2.1 hS
    (fun s hs => (hZc _).2 (Operators.isDualisable_map (C := qcohMonoidal hq (point k))
      (D := qcohMonoidal hq Z) (isSymMonFunctor_pullback hq (toPoint Z))
      (isDualisable_qcoh_point (hS s hs)))) hSdet T hT hTdet

include hq hZ hZc in
/-- **Pushforward to the point is pointwise.** -/
theorem hasPointwisePushforward_toPoint : HasPointwisePushforward (toPoint Z) := by
  have hT := isEquivalence_toAnimated k
  obtain ⟨y, hy⟩ := exists_isStronglyInitial_point (k := k)
  have hE := isEquivalence_underlyingEvaluation_of_isStronglyInitial (point k) hy
  obtain ⟨Gu, adju, huc, hucons⟩ := exists_adjunction_pullback_id hq (point k)
  obtain ⟨Gv, adjv, hvc, hvcons⟩ := exists_adjunction_pullback_id hq Z
  obtain ⟨Gπ, adjπ, hπ⟩ := exists_pushforward_toPoint hq Z hZ hZc
  have hπl := leftFibrations_dgPointsMap_toPoint Z
  refine hasPointwisePushforward_local hq InfinityFoundations.exists_isTriangulated_hoFunctor hE hZ
    adjv adjπ hπ adju huc hucons hvc (fun e => (hZc e).1) hvcons
    ((Category.comp_id _).trans (Category.id_comp _).symm) hπl fun p => ?_
  have := quasicategory_dgPoints (point k)
  have := quasicategory_dgPoints Z
  let r := pointSlice.toBase (point k) p.1.1
  have hr : leftFibrations (dgPointsMap r) := pointSlice.leftFibrations_dgPointsMap (point k) p.1.1
  have hra : IsAffineMorphism (dgPointsMap r) :=
    isAffineMorphism_of_hasPushouts (hasPushouts_dgAlgebra k)
      (leftFibrations_dgPointsAlgebra (point k))
      (by rw [dgPointsMap_algebra]; exact leftFibrations_dgPointsAlgebra _)
      hy (pointSlice.isStronglyInitial_identityDGPoint (point k) p hT)
  have hg : SSet.leftFibrations (Hom.points (toPoint Z)) := Z.property
  have hsq := (strictPullback.isPullback_dgPointsMap r (toPoint Z) hg).flip
  obtain ⟨Ga, adja, hac, -⟩ := exists_adjunction_affine hq (strictPullback.snd r (toPoint Z) hg)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq.flip hr)
    (hra.of_isPullback hsq.flip hπl)
  obtain ⟨hPr, hGr⟩ := hasPointwisePushforward_and_forall_adjoint _ hr hra
    (underlyingQCat (qcohMonoidal hq (point k))).property
    (underlyingQCat (qcohMonoidal hq (pointSlice (point k) p.1.1))).property
  exact ⟨_, _, r, strictPullback.snd r (toPoint Z) hg, strictPullback.fst r (toPoint Z) hg,
    pointSlice.identityDGPoint _ p, strictPullback.condition r (toPoint Z) hg, hsq, hr,
    pointSlice.dgPointsMap_identityDGPoint _ p, pointSlice.isStronglyInitial_identityDGPoint _ p hT,
    pointSlice.isEquivalence_underlyingEvaluation _ p hT hq.1, hPr, hGr, Ga, adja, hac⟩

variable {hX : Quasicategory (QCoh Z : SSet.{u + 1})}
  {hY : Quasicategory (QCoh (point k) : SSet.{u + 1})}
  {G : (⟨_, hX⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY⟩}
  (adj : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback (toPoint Z))) G)

include hq hZ hZc in
/-- **The counits of pushforward to the point are pointwise final.** -/
theorem isPointwiseFinal_counitObject_toPoint (d : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    IsPointwiseFinal ((toComma (moduleOneProj k) (dgPoints.algebra (point k))
      (dgPointsMap (toPoint Z)) _).app _
        ((extensionsMap hq.1 (toPoint Z) rfl d).app _ (adj.counitObject d))) := by
  have := quasicategory_dgPoints (point k)
  exact isPointwiseFinal_counitObject hq.1 (toPoint Z) rfl
    (hq.1.of_isPullback isPullback_moduleOneProj) (hasPointwisePushforward_toPoint hq Z hZ hZc)
    adj d

end DerivedGeometry.Prestack
