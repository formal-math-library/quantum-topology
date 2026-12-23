import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange

/-!
# Descent for mapping objects in a slice

Let `W` be a left fibration over `C`, `Q` one over `W` and `V` one over `C`.  Maps over `W` from
`Q` to `V` descend from a left fibration `T` over `W` to a part `R` of it as soon as maps into `V`
descend, at every point of `T ×_W Q`, along a part of the arrows out of its image in `C` whose
preimage is `R`.  So descent for `V` along sieves that are stable under base change passes to the
maps out of any `Q`, with no condition on the diagonal of `W`.

## Main results

* `InfinityCat.LeftLocalization.restricts_mappingFibration_over`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.LeftLocalization

variable {C : SSet.{u}} {W V : Over C}

/-- The product of a simplicial subset with `Q` is its part in the product. -/
theorem isPullback_pairsMap_ι {X : SSet.{u}} {T Q : Over X} (R : T.left.Subcomplex) :
    IsPullback (pairsMap R.ι (rfl : R.ι ≫ T.hom = _) Q.hom) (pullback.fst (R.ι ≫ T.hom) Q.hom)
      (pullback.fst T.hom Q.hom) R.ι := by
  refine IsPullback.of_right (h₁₂ := pullback.snd T.hom Q.hom) (v₁₃ := Q.hom) (h₂₂ := T.hom)
    ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback T.hom Q.hom).flip
  rw [pairsMap, pullback.lift_snd]
  exact (IsPullback.of_hasPullback (R.ι ≫ T.hom) Q.hom).flip

/-- **Relative descent.** Restriction from a left fibration `T` over `W` to a simplicial subset
`R`, itself a left fibration, is a trivial fibration on maps into the mapping object over `W` of
`Q` and the base change of `V` when, at every point `e` of `T ×_W Q`, the arrows out of `e` into
`R` are the preimage of a part of the arrows out of the image of `e` to which restriction is one on
maps into `V`. -/
theorem restricts_mappingFibration_over [SSet.Quasicategory C] (hW : SSet.leftFibrations W.hom)
    (hV : SSet.leftFibrations V.hom) {T Q : Over W.left} (hT : SSet.leftFibrations T.hom)
    (hQ : SSet.leftFibrations Q.hom) (R : T.left.Subcomplex)
    (hR : SSet.leftFibrations (R.ι ≫ T.hom))
    (h : ∀ e : (pullback T.hom Q.hom) _⦋0⦌,
      ∃ R₀ : (slice (((pullback.snd T.hom Q.hom ≫ Q.hom) ≫ W.hom).app _ e)).Subcomplex,
        R₀.preimage (sliceMap ((pullback.snd T.hom Q.hom ≫ Q.hom) ≫ W.hom) e) =
          (R.preimage (pullback.fst T.hom Q.hom)).preimage (sliceEnd e) ∧
        Restricts (subι (sliceEnd _) R₀) V) :
    Restricts (subι T.hom R) (mappingFibration Q ((Over.pullback W.hom).obj V)) := by
  have := hW.innerFibration
  have : SSet.Quasicategory W.left := SSet.quasicategory_of_innerFibration W.hom
  let V' : Over W.left := (Over.pullback W.hom).obj V
  have hV' : SSet.leftFibrations V'.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback V.hom W.hom) hV
  have hM : SSet.leftFibrations (mappingFibration Q V').hom :=
    mappingFibration.leftFibrations_hom hV'
  let p : pullback T.hom Q.hom ⟶ C := (pullback.snd T.hom Q.hom ≫ Q.hom) ≫ W.hom
  have hp : SSet.leftFibrations p :=
    MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
      (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
        (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
          (IsPullback.of_hasPullback T.hom Q.hom) hT) hQ) hW
  let RE := R.preimage (pullback.fst T.hom Q.hom)
  have hslices : Restricts (subι p RE) V := restricts_of_slices hp RE hV h
  let sq := IsPullback.of_hasPullback V.hom W.hom
  have hX : Restricts (subι (pullback.snd T.hom Q.hom ≫ Q.hom) RE) V' := by
    refine (restricts_over_pullback_iff (W := V) (p := W.hom) _).2 ?_
    exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _)
      ((Category.id_comp _).trans (Category.assoc _ _ _))) (Over.isoMk (Iso.refl _) (Category.id_comp _))
      (by ext1; exact (Category.id_comp _).trans (Category.comp_id _).symm)) hslices
  have sqR := isPullback_pairsMap_ι (T := T) (Q := Q) R
  have sqR' := isPullback_fromPreimage (pullback.fst T.hom Q.hom) R
  let φ : pullback (R.ι ≫ T.hom) Q.hom ≅ (RE : SSet.{u}) := sqR.isoIsPullback _ _ sqR'
  have hφ : φ.hom ≫ RE.ι = pairsMap R.ι (rfl : R.ι ≫ T.hom = _) Q.hom :=
    sqR.isoIsPullback_hom_fst _ _ sqR'
  have hpairs : Restricts (Over.homMk (pairsMap R.ι (rfl : R.ι ≫ T.hom = _) Q.hom)
      (pairsMap_hom R.ι rfl Q.hom) :
        Over.mk (pullback.snd (R.ι ≫ T.hom) Q.hom ≫ Q.hom) ⟶
          Over.mk (pullback.snd T.hom Q.hom ≫ Q.hom)) V' := by
    refine Restricts.of_arrowIso ?_ hX
    refine Arrow.isoMk (Over.isoMk φ.symm ?_) (Iso.refl _) ?_
    · change φ.inv ≫ pullback.snd _ _ ≫ Q.hom = RE.ι ≫ pullback.snd T.hom Q.hom ≫ Q.hom
      rw [Iso.inv_comp_eq, reassoc_of% hφ]
      exact (pairsMap_hom R.ι rfl Q.hom).symm
    · ext1
      change φ.inv ≫ pairsMap R.ι (rfl : R.ι ≫ T.hom = _) Q.hom = RE.ι ≫ 𝟙 _
      rw [Category.comp_id, Iso.inv_comp_eq, hφ]
  have hw : HigherCat.IsWeakEquivalence (mapOver.precomp (pairsMap R.ι (rfl : R.ι ≫ T.hom = _) Q.hom)
      (pairsMap_hom R.ι rfl Q.hom) V'.hom) :=
    CobordismLow.isWeakEquivalence_of_rlp fun i _ ↦
      hpairs i (MorphismProperty.monomorphisms.infer_property i)
  have hw' := (isWeakEquivalence_precomp_arrowTriplesMap_iff R.ι (rfl : R.ι ≫ T.hom = _) hT hR
    Q.hom V'.hom).2 hw
  have : Fibration (restr (subι T.hom R) (mappingFibration Q V')) :=
    hM.fibration_precomp R.ι rfl
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := restr (subι T.hom R) (mappingFibration Q V')) ?_
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mappingFibration.curriedMap (sub T.hom R) Q V')).of_comp_right ?_
  refine (mappingFibration.curriedMap_precomp (subι T.hom R) Q V').symm ▸ ?_
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp hw'

end InfinityCat.LeftLocalization
