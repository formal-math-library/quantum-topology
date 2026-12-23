import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.SliceExchange
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.BaseChange.PointwiseFinal
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge

/-!
# Pushforward along a map of perfect stacks is pointwise

Let `π : X ⟶ Y` be a left fibration on dg points, for instance a path replacement, with sheaves
on both sides compactly generated with dualisable compact objects and with pushforward satisfying
the projection formula.  Over a slice of `Y` under a dg point whose pushforward is pointwise,
preserves colimits and is conservative, pushforward along `π` commutes with pullback to the
slice.  So when this holds for all slices it is pointwise itself (Ben-Zvi, Francis and Nadler,
proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.isStronglyFinal_mapSquare_slice`: one slice.
* `DerivedGeometry.Prestack.exists_isPointwiseFinal_pathReplacement_proj`: the path replacement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.LocalComma
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))

variable {X Y U W : Prestack k} {π : X ⟶ Y} {u : U ⟶ Y} {v : W ⟶ X} {π' : W ⟶ U}

include hsm hmod hpres hst hadj in
/-- **One slice.**  Pullback to the slice sends the counits of pushforward along `π` to final
objects. -/
theorem isStronglyFinal_mapSquare_slice (w : π' ≫ u = v ≫ π)
    (hsq : IsPullback (dgPointsMap π') (dgPointsMap v) (dgPointsMap u) (dgPointsMap π))
    (hπl : leftFibrations (dgPointsMap π)) (hu' : HasPointwisePushforward u)
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}))
    (hYdual : ∀ y : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ y → IsDualisable (qcohProj Y) y)
    (hX : InfinityCat.IsCompactlyGenerated.{u} (QCoh X : SSet.{u + 1}))
    (hXdual : ∀ x : (QCoh X : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj X) x)
    {Gπ : underlyingQCat (qcohMonoidal hq X) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adjπ : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
        (isSymMonFunctor_pullback hq π)) Gπ)
    (hπ : SatisfiesProjectionFormula (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X)
      (isSymMonFunctor_pullback hq π) adjπ)
    {Gu : underlyingQCat (qcohMonoidal hq U) ⟶ underlyingQCat (qcohMonoidal hq Y)}
    (adju : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq U)
        (isSymMonFunctor_pullback hq u)) Gu)
    (hu : SSet.PreservesSmallColimits.{u} Gu.hom) (huc : IsConservative Gu.hom)
    {Gv : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq X)}
    (adjv : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq X) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq v)) Gv)
    (hv : SSet.PreservesSmallColimits.{u} Gv.hom)
    {G' : underlyingQCat (qcohMonoidal hq W) ⟶ underlyingQCat (qcohMonoidal hq U)}
    (adj' : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq U) (D := qcohMonoidal hq W)
        (isSymMonFunctor_pullback hq π')) G')
    (hQ : underlyingPullback π ≫ underlyingPullback v =
      underlyingPullback u ≫ underlyingPullback π')
    (d : (QCoh X : SSet.{u + 1}) _⦋0⦌) :
    IsStronglyFinal ((overObjects.mapSquare (underlyingPullback u) (underlyingPullback v)
      hQ rfl).app _ (adjπ.counitObject d)) := by
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints X
  exact Adjunction.isStronglyFinal_mapSquare_counitObject adjπ adj'
    (ObjectProperty.homMk (underlyingPullback u)) (ObjectProperty.homMk (underlyingPullback v)) hQ
    (isExchangeEquivalence_slice hq hsm hpres hst hmod hadj w hY hYdual hX hXdual adjπ hπ adju hu
      huc adjv hv adj' (Adjunction.isExchangeEquivalence_of_isStronglyFinal adju adjv
        (ObjectProperty.homMk (underlyingPullback π)) (ObjectProperty.homMk (underlyingPullback π'))
        hQ.symm fun y => isStronglyFinal_mapSquare_counitObject hq.1 u rfl
          (hq.1.of_isPullback isPullback_moduleOneProj) hu' adju hπl hsq hQ.symm y)) d

include hsm hmod hpres hst hadj in
/-- **Pushforward along the path replacement is pointwise** once pushforwards along the slices of
`Y` under its dg points and along their base changes are pointwise, colimit preserving and, for
the slices, conservative, and pullback along the maps from the base changes to the slices has
right adjoints. -/
theorem exists_isPointwiseFinal_pathReplacement_proj (hT : InfinityCat.IsEquivalence (toAnimated k))
    {X : Prestack k} (f : X ⟶ Y)
    (hY : InfinityCat.IsCompactlyGenerated.{u} (QCoh Y : SSet.{u + 1}))
    (hYdual : ∀ y : (QCoh Y : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ y → IsDualisable (qcohProj Y) y)
    (hP : InfinityCat.IsCompactlyGenerated.{u} (QCoh (pathReplacement f) : SSet.{u + 1}))
    (hPdual : ∀ x : (QCoh (pathReplacement f) : SSet.{u + 1}) _⦋0⦌,
      SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (qcohProj (pathReplacement f)) x)
    {Gπ : underlyingQCat (qcohMonoidal hq (pathReplacement f)) ⟶
      underlyingQCat (qcohMonoidal hq Y)}
    (adjπ : InfinityCat.Adjunction
      (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pathReplacement f))
        (isSymMonFunctor_pullback hq (pathReplacement.proj f))) Gπ)
    (hπ : SatisfiesProjectionFormula (C := qcohMonoidal hq Y)
      (D := qcohMonoidal hq (pathReplacement f))
      (isSymMonFunctor_pullback hq (pathReplacement.proj f)) adjπ)
    (hslice : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      HasPointwisePushforward (pointSlice.toBase Y y.1.1) ∧
        (∀ (G : underlyingQCat (qcohMonoidal hq (pointSlice Y y.1.1)) ⟶
            underlyingQCat (qcohMonoidal hq Y))
          (_ : InfinityCat.Adjunction
            (underlyingFunctor (C := qcohMonoidal hq Y) (D := qcohMonoidal hq (pointSlice Y y.1.1))
              (isSymMonFunctor_pullback hq (pointSlice.toBase Y y.1.1))) G),
          SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom) ∧
        (∃ G, ∃ _ : InfinityCat.Adjunction
            (underlyingFunctor (C := qcohMonoidal hq (pathReplacement f))
              (D := qcohMonoidal hq (fibreProduct (pointSlice.toBase Y y.1.1) f))
              (isSymMonFunctor_pullback hq
                (fibreProduct.toPathReplacement (pointSlice.toBase Y y.1.1) f))) G,
          SSet.PreservesSmallColimits.{u} G.hom) ∧
        ∃ G, Nonempty (InfinityCat.Adjunction
          (underlyingFunctor (C := qcohMonoidal hq (pointSlice Y y.1.1))
            (D := qcohMonoidal hq (fibreProduct (pointSlice.toBase Y y.1.1) f))
            (isSymMonFunctor_pullback hq (fibreProduct.fst (pointSlice.toBase Y y.1.1) f))) G)) :
    HasPointwisePushforward (pathReplacement.proj f) := by
  have := quasicategory_dgPoints Y
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hq.1.of_isPullback isPullback_moduleOneProj
  refine exists_isPointwiseFinal_of_isStronglyFinal_mapSquare hq.1 hq₁ (pathReplacement.proj f)
    rfl adjπ fun y => ?_
  obtain ⟨hu', hG, ⟨Gv, adjv, hv⟩, ⟨G', ⟨adj'⟩⟩⟩ := hslice y
  obtain ⟨Gu, ⟨adju⟩⟩ := exists_adjunction_of_extensions hq.1 (pointSlice.toBase Y y.1.1) rfl hq₁
    hu' (underlyingQCat (qcohMonoidal hq (pointSlice Y y.1.1))).property hY.1
  have w := fibreProduct.toPathReplacement_proj (pointSlice.toBase Y y.1.1) f
  have hsq := isPullback_dgPoints_toPathReplacement (pointSlice.toBase Y y.1.1) f
  have hQ : underlyingPullback (pathReplacement.proj f) ≫
      underlyingPullback (fibreProduct.toPathReplacement (pointSlice.toBase Y y.1.1) f) =
        underlyingPullback (pointSlice.toBase Y y.1.1) ≫
          underlyingPullback (fibreProduct.fst (pointSlice.toBase Y y.1.1) f) := by
    rw [← underlyingPullback_comp, ← underlyingPullback_comp, w]
  exact ⟨_, _, pointSlice.toBase Y y.1.1, _, _, hQ, pointSlice.identityDGPoint Y y, hsq,
    pointSlice.leftFibrations_dgPointsMap Y _, pointSlice.dgPointsMap_identityDGPoint Y y,
    pointSlice.isStronglyInitial_identityDGPoint Y y hT,
    isStronglyFinal_mapSquare_slice hq hsm hpres hst hmod hadj w.symm hsq.flip
      (pathReplacement.leftFibrations_dgPoints f) hu' hY hYdual hP hPdual adjπ hπ adju
      (hG Gu adju).1 (hG Gu adju).2 adjv hv adj' hQ⟩

end DerivedGeometry.Prestack
