import Canon.Bridge.Proofs.StableHomotopy.BulkComparisonColimit
import Canon.Bridge.Proofs.StableHomotopy.PositiveComparisonColimit
import Canon.Bridge.Proofs.StableHomotopy.SpanHomotopy
import Canon.Bridge.Proofs.StableHomotopy.SpanReplacement

/-!
# The spans of the two parts of the library compared, given the homotopy of the lines

The comparisons of the bulks, the boundaries and the positive spectra commute with the legs to the
bulks; with the legs to the twists they commute up to homotopy. From homotopies of the stages that
are natural in the stage, restriction along the map from the span in dimension `n` to the stable
span is bijective.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.bijective_restrict_toStableSpan_of_homotopies`.
-/

noncomputable section

open CategoryTheory
open SequentialSpectrum (ofOther shiftOneMap pathMap)
open Canon.StableHomotopy (StableSymmetryType borelColimitInclusion)
open Canon.StableHomotopy.StableSymmetryType (stageCoords)

namespace SequentialSpectrum

/-- Moving up one level respects composition. -/
theorem shiftOneMap_comp {X Y Z : SequentialSpectrum.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    shiftOneMap (f ≫ g) = shiftOneMap f ≫ shiftOneMap g :=
  rfl

/-- Evaluation of paths is natural. -/
theorem pathMap_comp_pathEval {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y) (t : unitInterval) :
    pathMap f ≫ Y.pathEval t = X.pathEval t ≫ f :=
  hom_ext fun _ _ => rfl

/-- A weak equivalence moved up one level is a weak equivalence. -/
theorem weakEquivalences_shiftOneMap {X Y : SequentialSpectrum.{0}} (f : X ⟶ Y)
    (hf : weakEquivalences f) : weakEquivalences (shiftOneMap f) :=
  (weakEquivalences_shiftOneMap_ofOther_iff (toOther.map f)).2
    ((stableEquivalences_toOther_iff f).2 hf)

end SequentialSpectrum

open SequentialSpectrum (shiftOneMap_comp pathMap_comp_pathEval)

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The span of a stage in the other part of the library, read here. -/
abbrev otherStageSpan (k : ℕ) : PositivitySpan GSpectrum.signLoopFunctor :=
  PositivitySpan.ofOtherSpan.obj (L.toSplitting.span
    (StableSymmetryType.disjoint_stageCoords (m + 1) k)
    (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k))

/-- The map of positive spectra of the stages in the other part of the library. -/
abbrev otherPositiveMap (k : ℕ) :
    (L.otherStageSpan k).positive ⟶ (L.otherStageSpan (k + 1)).positive :=
  shiftOneMap (ofOther.map (T.toStableSymmetryType.bordismMap (Finset.erase_subset_erase m
    (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k)))))

/-- The map of the positive spectrum of a stage to the stable one. -/
abbrev otherPositiveToStable (k : ℕ) : (L.otherStageSpan k).positive ⟶
    (PositivitySpan.ofOtherSpan.obj (L.toSplitting.stableSpan (Nat.succ_pos m))).positive :=
  shiftOneMap (ofOther.map (T.toStableSymmetryType.toStable ((stageCoords (m + 1) k).erase m)))

/-- The comparison of the positive spectrum of a stage. -/
abbrev positiveStageMap (k : ℕ) : (L.span k).positive ⟶ (L.otherStageSpan k).positive :=
  shiftOneMap (T.positiveComparison k).spectrumMap

variable (h : ∀ k, L.splitSpectrum k ⟶
    GSpectrum.signLoopFunctor.obj (L.otherStageSpan k).positive.pathSpectrum)
  (h₀ : ∀ k, h k ≫ GSpectrum.signLoopFunctor.map ((L.otherStageSpan k).positive.pathEval 0) =
    (L.span k).proj ≫ GSpectrum.signLoopFunctor.map (L.positiveStageMap k))
  (h₁ : ∀ k, h k ≫ GSpectrum.signLoopFunctor.map ((L.otherStageSpan k).positive.pathEval 1) =
    L.boundaryMap k ≫ (L.otherStageSpan k).proj)
  (hnat : ∀ k, L.splitMap k ≫ h (k + 1) =
    h k ≫ GSpectrum.signLoopFunctor.map (pathMap (L.otherPositiveMap k)))

/-- The homotopy of a stage, carried to the stable positive spectrum. -/
abbrev pushedHomotopy (k : ℕ) : (L.span k).boundary ⟶ GSpectrum.signLoopFunctor.obj
    (PositivitySpan.ofOtherSpan.obj
      (L.toSplitting.stableSpan (Nat.succ_pos m))).positive.pathSpectrum :=
  h k ≫ GSpectrum.signLoopFunctor.map (pathMap (L.otherPositiveToStable k))

include hnat in
theorem splitMap_pushedHomotopy (k : ℕ) :
    L.splitMap k ≫ L.pushedHomotopy h (k + 1) = L.pushedHomotopy h k := by
  have e : L.otherPositiveMap k ≫ L.otherPositiveToStable (k + 1) = L.otherPositiveToStable k :=
    (shiftOneMap_comp _ _).symm.trans (congrArg shiftOneMap ((ofOther.map_comp _ _).symm.trans
      (congrArg ofOther.map (T.toStableSymmetryType.bordismMap_toStable _))))
  refine (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ GSpectrum.signLoopFunctor.map (pathMap (L.otherPositiveToStable (k + 1))))
    (hnat k)).trans
      ((Category.assoc _ _ _).trans (congrArg (h k ≫ ·) ?_)))
  refine (GSpectrum.signLoopFunctor.map_comp _ _).symm.trans
    (congrArg GSpectrum.signLoopFunctor.map ?_)
  rw [← e]
  rfl

/-- The homotopy of the stable spans. -/
def stableHomotopy : L.stableSpan.boundary ⟶ GSpectrum.signLoopFunctor.obj
    (PositivitySpan.ofOtherSpan.obj
      (L.toSplitting.stableSpan (Nat.succ_pos m))).positive.pathSpectrum :=
  GSpectrum.colimitDesc _ _ (L.pushedHomotopy h) (L.splitMap_pushedHomotopy h hnat)

/-- The comparison of the spans without added coordinates. -/
def stageSoftMap : PositivitySpan.SoftMap (L.joinSpan 0) (L.otherStageSpan 0) where
  bulk := L.bulkMap 0
  boundary := L.boundaryMap 0
  positive := L.positiveStageMap 0
  homotopy := h 0
  incl_comm := L.splitToJoin_bulkMap 0
  homotopy_zero := h₀ 0
  homotopy_one := h₁ 0

/-- The comparison of the stable spans. -/
def stableSoftMap : PositivitySpan.SoftMap L.joinStableSpan
    (PositivitySpan.ofOtherSpan.obj (L.toSplitting.stableSpan (Nat.succ_pos m))) where
  bulk := T.joinColimitIso.hom ≫ L.stableBulkMap
  boundary := L.stableBoundaryMap
  positive := shiftOneMap T.stableToBordism
  homotopy := L.stableHomotopy h hnat
  incl_comm := (Category.assoc _ _ _).trans ((congrArg (L.stableSpan.incl ≫ ·)
    (T.joinColimitIso.inv_hom_id_assoc L.stableBulkMap)).trans L.stableSpan_incl_stableBulkMap)
  homotopy_zero := by
    refine GSpectrum.colimit_hom_ext _ _ fun k => ?_
    show (h k ≫ GSpectrum.signLoopFunctor.map (pathMap (L.otherPositiveToStable k))) ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.pathEval _ 0) =
      ((L.span k).proj ≫ GSpectrum.signLoopFunctor.map (shiftOneMap (T.lowerToStable k))) ≫
        GSpectrum.signLoopFunctor.map (shiftOneMap T.stableToBordism)
    refine (Category.assoc _ _ _).trans ((congrArg (h k ≫ ·) ((GSpectrum.signLoopFunctor.map_comp
      _ _).symm.trans ((congrArg GSpectrum.signLoopFunctor.map (pathMap_comp_pathEval _ 0)).trans
        (GSpectrum.signLoopFunctor.map_comp _ _)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₀ k)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg ((L.span k).proj ≫ ·) ?_
    exact (GSpectrum.signLoopFunctor.map_comp _ _).symm.trans ((congrArg
      (fun f => GSpectrum.signLoopFunctor.map (shiftOneMap f))
      (T.lowerToStable_comp_stableToBordism k).symm).trans
        (GSpectrum.signLoopFunctor.map_comp (shiftOneMap (T.lowerToStable k))
          (shiftOneMap T.stableToBordism)))
  homotopy_one := by
    refine GSpectrum.colimit_hom_ext _ _ fun k => ?_
    show (h k ≫ GSpectrum.signLoopFunctor.map (pathMap (L.otherPositiveToStable k))) ≫
        GSpectrum.signLoopFunctor.map (SequentialSpectrum.pathEval _ 1) =
      (L.boundaryMap k ≫ GSpectrum.ofTwoBorel.map
          (borelColimitInclusion (L.toSplitting.boundarySequence (Nat.succ_pos m)) k)) ≫
        (PositivitySpan.ofOtherSpan.obj (L.toSplitting.stableSpan (Nat.succ_pos m))).proj
    refine (Category.assoc _ _ _).trans ((congrArg (h k ≫ ·) ((GSpectrum.signLoopFunctor.map_comp
      _ _).symm.trans ((congrArg GSpectrum.signLoopFunctor.map (pathMap_comp_pathEval _ 1)).trans
        (GSpectrum.signLoopFunctor.map_comp _ _)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁ k)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (L.boundaryMap k ≫ ·) ?_
    have e : borelColimitInclusion (L.toSplitting.boundarySequence (Nat.succ_pos m)) k ≫
        (L.toSplitting.stableSpan (Nat.succ_pos m)).proj =
        L.toSplitting.toPositive (StableSymmetryType.disjoint_stageCoords (m + 1) k)
            (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) ≫
          Canon.StableHomotopy.gammaTwistFunctor.map (T.toStableSymmetryType.toStable _) :=
      Action.Hom.ext (Canon.StableHomotopy.Spectrum.Hom.ext
        (funext fun _ => ContinuousMap.ext fun _ => rfl))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ (PositivitySpan.twistIso _).hom)
      ((congrArg GSpectrum.ofTwoBorel.map e.symm).trans (GSpectrum.ofTwoBorel.map_comp _ _)))
    rw [GSpectrum.ofTwoBorel.map_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg
      (GSpectrum.ofTwoBorel.map (L.toSplitting.toPositive
      (StableSymmetryType.disjoint_stageCoords (m + 1) k)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) ≫ ·) ?_)
    exact (PositivitySpan.twistIso_hom_naturality _).symm

theorem isWeakEquivalence_stageSoftMap : (L.stageSoftMap h h₀ h₁).IsWeakEquivalence where
  bulk := L.borelWeakEquivalences_bulkMap 0
  boundary := L.borelWeakEquivalences_boundaryMap 0
  positive := SequentialSpectrum.weakEquivalences_shiftOneMap _
    ((T.positiveComparison 0).weakEquivalences_spectrumMap (T.positiveSection 0))

theorem isWeakEquivalence_stableSoftMap : (L.stableSoftMap h h₀ h₁ hnat).IsWeakEquivalence where
  bulk := (GSpectrum.borelWeakEquivalences ℤˣ).comp_mem _ _
    (MorphismProperty.of_isIso _ T.joinColimitIso.hom) L.borelWeakEquivalences_stableBulkMap
  boundary := L.borelWeakEquivalences_stableBoundaryMap
  positive := SequentialSpectrum.weakEquivalences_shiftOneMap _ T.weakEquivalences_stableToBordism

include h₀ h₁ hnat in
/-- Restriction along the map to the stable span is bijective, given natural homotopies of the
lines. -/
theorem bijective_restrict_toStableSpan_of_homotopies (hS : m = 0 → Function.Surjective S.ρ)
    {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0) :
    Function.Bijective (PositivitySpan.restrict L.stageToStableSpan :
      PositivitySpan.Classes (GSpectrum.borelWeakEquivalences ℤˣ)
        SequentialSpectrum.weakEquivalences L.stableSpan
        (targetSpan (SequentialSpectrum.suspension^[m + 1 + 1] J)) → _) := by
  refine L.bijective_restrict_toStableSpan_of_join
    (PositivitySpan.SoftMap.bijective_restrict (f := L.stageSoftMap h h₀ h₁)
      (f' := L.stableSoftMap h h₀ h₁ hnat) L.joinToStableSpan
      (PositivitySpan.ofOtherSpan.map (L.toSplitting.stageZeroInclusion (Nat.succ_pos m)))
      ?_ ?_ ?_ ?_ (Iso.refl _) (L.isWeakEquivalence_stageSoftMap h h₀ h₁)
      (L.isWeakEquivalence_stableSoftMap h h₀ h₁ hnat)
      (L.bijective_restrict_stageZeroInclusion hS hJ))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ L.stableBulkMap)
      (T.colimitIncl_joinColimitIso_hom 0)).trans ((Category.assoc _ _ _).trans
        (L.universalBundleComparison_comp_stableBulkMap 0)))
  · exact L.colimitIncl_stableBoundaryMap 0
  · exact (shiftOneMap_comp _ _).symm.trans ((congrArg shiftOneMap
      (T.lowerToStable_comp_stableToBordism 0)).trans (shiftOneMap_comp _ _))
  · rfl

end SymmetryType.Stabilization.ReflectionLift
