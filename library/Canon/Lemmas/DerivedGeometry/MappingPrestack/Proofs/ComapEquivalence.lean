import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Proofs.MapOverEquivalence
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence

/-!
# Mapping objects along an equivalence of bases

An equivalence `s : S' ⟶ S` of quasicategories carries the arrows out of `b` to those out of its
image by an equivalence, as both have strongly initial identities.  Hence so does the map of
triples over a pullback of a left fibration, and the mapping object of left fibrations restricts
along `s` to the mapping object of their pullbacks.

## Main results

* `InfinityCat.LeftLocalization.isEquivalence_sliceMap_of_equivalence`
* `InfinityCat.mappingFibration.isEquivalence_alongTriples`
* `InfinityCat.mappingFibration.isEquivalenceOver_comap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

variable {S S' : SSet.{u}}

namespace LeftLocalization

/-- The image of the identity arrow is the identity arrow. -/
theorem sliceMap_identityArrow (p : S' ⟶ S) (b : S' _⦋0⦌) :
    (sliceMap p b).app _ (identityArrow b) = identityArrow (p.app _ b) := by
  rw [identityArrow, identityArrow, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv (slice_hom_ext ?_)
  rw [MonoidalCategory.whiskerLeft_comp_assoc, sliceMap_sliceEval,
    reassoc_of% (whiskerLeft_sliceLift_sliceEval _ _), whiskerLeft_sliceLift_sliceEval,
    SSet.const_comp]

/-- **Slices along an equivalence.** An equivalence of quasicategories carries the arrows out of
a point to those out of its image by an equivalence. -/
theorem isEquivalence_sliceMap_of_equivalence {s : S' ⟶ S} (hs : IsEquivalence s) (b : S' _⦋0⦌) :
    IsEquivalence (sliceMap s b) := by
  obtain ⟨_, _, G, -, hG⟩ := id hs
  have hb := leftFibrations_sliceEnd b
  have hsb := leftFibrations_sliceEnd (s.app _ b)
  have sq := IsPullback.of_hasPullback (sliceEnd (s.app _ b)) s
  have hfst := ((isCoCartesianFibration_of_leftFibrations hsb)
    |>.exists_isEquivalence_lift_of_isPullback sq hs hG.symm).1
  let k : slice b ⟶ pullback (sliceEnd (s.app _ b)) s :=
    pullback.lift (sliceMap s b) (sliceEnd b) (sliceMap_sliceEnd s b)
  have hkf : k ≫ pullback.fst _ _ = sliceMap s b := pullback.lift_fst _ _ _
  have hk : IsEquivalence k :=
    SSet.leftFibrations.isEquivalence_of_isStronglyInitial hb
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hsb) k
      (pullback.lift_snd _ _ _) (isStronglyInitial_identityArrow b) (hfst.isStronglyInitial_of_app (by
        change IsStronglyInitial ((k ≫ pullback.fst _ _).app _ (identityArrow b))
        rw [hkf, sliceMap_identityArrow]
        exact isStronglyInitial_identityArrow _))
  exact hkf ▸ hk.comp hfst

end LeftLocalization

namespace mappingFibration

open LeftLocalization

variable {s : S' ⟶ S} {N W : Over S} {N₁ : Over S'} {g : (Over.map s).obj N₁ ⟶ N}

/-- **Triples along an equivalence.** Over the pullback of a left fibration the map of the
triples of a point along an equivalence of quasicategories is an equivalence. -/
theorem isEquivalence_alongTriples (hs : IsEquivalence s) (hN : SSet.leftFibrations N.hom)
    (hg : IsPullback g.left N₁.hom N.hom s) (b : S' _⦋0⦌) {τ : (Δ[0] : SSet.{u}) ⟶ S}
    (h : SSet.const b ≫ s = τ) : IsEquivalence (alongTriples s g (SSet.const b) τ h) := by
  obtain rfl : τ = SSet.const (s.app _ b) := h.symm.trans (SSet.const_comp b s)
  have ht := isEquivalence_sliceMap_of_equivalence hs b
  obtain ⟨_, _, G, -, hG⟩ := id ht
  have hJ : SSet.leftFibrations (pullback.fst (sliceEnd (s.app _ b)) N.hom) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _).flip hN
  let j : pullback (sliceEnd b) N₁.hom ⟶ pullback (sliceEnd (s.app _ b)) N.hom :=
    alongTriples s g (SSet.const b) (SSet.const (s.app _ b)) h
  have hj₂ : j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g.left := pullback.lift_snd _ _ _
  have sq : IsPullback j (pullback.fst (sliceEnd b) N₁.hom)
      (pullback.fst (sliceEnd (s.app _ b)) N.hom) (sliceMap s b) := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback _ _).flip
    rw [sliceMap_sliceEnd, hj₂]
    exact (IsPullback.of_hasPullback (sliceEnd b) N₁.hom).flip.paste_horiz hg
  exact ((isCoCartesianFibration_of_leftFibrations hJ).exists_isEquivalence_lift_of_isPullback sq
    ht hG.symm).1

/-- **Mapping objects along an equivalence.** Restriction along an equivalence of quasicategories
is an equivalence from the pulled back mapping object of left fibrations to the mapping object
of their pullbacks. -/
theorem isEquivalenceOver_comap (hs : IsEquivalence s) (hN : SSet.leftFibrations N.hom)
    (hW : SSet.leftFibrations W.hom) (hg : IsPullback g.left N₁.hom N.hom s) :
    IsEquivalenceOver ((Over.pullback s).obj (mappingFibration N W)).hom
      (mappingFibration N₁ ((Over.pullback s).obj W)).hom (comap s g W).left := by
  obtain ⟨_, _, -⟩ := id hs
  refine SSet.leftFibrations.isEquivalenceOver_of_fibrewise
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_left s _)
      (leftFibrations_hom hW))
    (leftFibrations_hom (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_left s W) hW)) _ (Over.w (comap s g W)) fun b ↦ ?_
  let D : Over S' := Over.mk (SSet.const b : Δ[0] ⟶ S')
  have hpre : HigherCat.IsWeakEquivalence (mapOver.precomp
      (alongTriples s g D.hom (D.hom ≫ s) rfl) (alongTriples_hom s g D.hom) W.hom) :=
    mapOver.isWeakEquivalence_precomp_of_isEquivalence hW
      (isEquivalence_alongTriples hs hN hg b rfl) _
  have hmaps : HigherCat.IsWeakEquivalence
      (mapOver.postcomp D.hom (comap s g W).left (Over.w (comap s g W))) := by
    refine (HigherCat.isWeakEquivalence_of_isIso
      (curriedMap D N₁ ((Over.pullback s).obj W) ≫
        (mapOverIsoOfIsPullback (isPullback_left s W)
          (arrowTriples.hom D.hom N₁.hom)).hom)).of_comp_right ?_
    rw [postcomp_comap_curriedMap]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp hpre)
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOver.pointIso ((Over.pullback s).obj (mappingFibration N W)).hom b).hom).of_comp_left ?_
  rw [← mapOver.pointIso_hom_naturality]
  exact hmaps.comp (HigherCat.isWeakEquivalence_of_isIso _)

end mappingFibration

end InfinityCat
