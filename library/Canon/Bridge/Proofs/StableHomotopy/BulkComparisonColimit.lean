import Canon.Bridge.Proofs.StableHomotopy.ColimitOther
import Canon.Bridge.Proofs.StableHomotopy.StableInclusion
import Canon.Bridge.Proofs.StableHomotopy.StageBorelMaps
import Canon.Other.Proofs.Lemmas.StableHomotopy.StableSplitting

/-!
# The comparison of the colimits of the bulk and of the boundary

The equivariant comparisons of the stages give comparisons of the colimits: of `MTH^β`, read in
the tower over the joins of the groups themselves, with that of the stable symmetry type, and of
the boundaries of the stable spans. They commute with the legs to the bulks and are Borel weak
equivalences.

## Main definitions

* `SymmetryType.Stabilization.ReflectionLift.stableBulkMap L`,
  `SymmetryType.Stabilization.ReflectionLift.stableBoundaryMap L`: the comparisons of the colimits.

## Main statements

* `stableSpan_incl_stableBulkMap`: they commute with the legs.
* `borelWeakEquivalences_stableBulkMap`, `borelWeakEquivalences_stableBoundaryMap`: they are weak
  equivalences.
-/

noncomputable section

open CategoryTheory Matrix StiefelThom Topology
open Canon.StableHomotopy (Spectrum BorelSpectrum TwoGroup StableSymmetryType borelColimit
  borelColimitInclusion)
open Canon.StableHomotopy.StableSymmetryType (stageCoords)

namespace GSpectrum

variable {F : ℕ → GSpectrum.{0} ℤˣ} {f : ∀ k, F k ⟶ F (k + 1)} {E : ℕ ⥤ BorelSpectrum TwoGroup}
  (φ : ∀ k, F k ⟶ ofTwoBorel.obj (E.obj k))
  (hcomm : ∀ k, f k ≫ φ (k + 1) = φ k ≫ ofTwoBorel.map (E.map (homOfLE (Nat.le_succ k))))

/-- The map of colimits given by equivariant maps of the stages to a sequence of the other
part of the library. -/
def colimitToTwoBorel : colimit F f ⟶ ofTwoBorel.obj (borelColimit E) :=
  colimitDesc F f (fun k => φ k ≫ ofTwoBorel.map (borelColimitInclusion E k)) fun k => by
    rw [← Category.assoc, hcomm, Category.assoc, ← Functor.map_comp]
    refine congrArg (fun g => φ k ≫ ofTwoBorel.map g) (Action.Hom.ext ?_)
    exact Spectrum.map_comp_colimitInclusion (E := E ⋙ Action.forget Spectrum TwoGroup) _

/-- It is a Borel weak equivalence when the maps of the stages are. -/
theorem borelWeakEquivalences_colimitToTwoBorel
    [∀ i q, T1Space (((E ⋙ Action.forget Spectrum TwoGroup).obj i).space q)]
    (hf : ∀ k q, IsClosedEmbedding (SequentialSpectrum.Hom.app (f k).hom q))
    (hT : ∀ k q, T1Space ((F k).space q))
    (hE : ∀ i q, IsClosedEmbedding
      (Spectrum.transition (E ⋙ Action.forget Spectrum TwoGroup) (Nat.le_succ i) q))
    (hφ : ∀ k, borelWeakEquivalences ℤˣ (φ k)) :
    borelWeakEquivalences ℤˣ (colimitToTwoBorel φ hcomm) :=
  SequentialSpectrum.weakEquivalences_colimitToOther (E := E ⋙ Action.forget Spectrum TwoGroup)
    (fun k => (φ k).hom) (fun k => congrArg Hom.hom (hcomm k)) hf hT hE hφ

end GSpectrum

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The comparison of the colimit of the tower over the joins with the bulk of the stable span of
the stable symmetry type. -/
def joinColimitMap :
    GSpectrum.colimit (fun k => GSpectrum.madsenTillmannSuspension (T.extendedRep k))
        T.joinStabilization ⟶
      GSpectrum.ofTwoBorel.obj
        (borelColimit (T.toStableSymmetryType.bulkSequence (Nat.succ_pos m))) :=
  GSpectrum.colimitToTwoBorel L.bulkMap L.joinStabilization_bulkMap

/-- The comparison of `MTH^β` with that of the stable symmetry type. -/
def stableBulkMap :
    T.equivariantMadsenTillmann ⟶
      GSpectrum.ofTwoBorel.obj
        (borelColimit (T.toStableSymmetryType.bulkSequence (Nat.succ_pos m))) :=
  T.joinColimitIso.inv ≫ L.joinColimitMap

/-- The comparison of the boundaries of the stable spans. -/
def stableBoundaryMap :
    L.stableSpan.boundary ⟶
      GSpectrum.ofTwoBorel.obj
        (borelColimit (L.toSplitting.boundarySequence (Nat.succ_pos m))) :=
  GSpectrum.colimitToTwoBorel (E := L.toSplitting.boundarySequence (Nat.succ_pos m))
    L.boundaryMap L.splitMap_boundaryMap

/-- On the stage of the tower over the join of `Ĥ_{n+k}` the comparison of the bulks is that of
the stage. -/
theorem universalBundleComparison_comp_stableBulkMap (k : ℕ) :
    T.universalBundleComparison k ≫ T.toEquivariantMadsenTillmann k ≫ L.stableBulkMap =
      L.bulkMap k ≫ GSpectrum.ofTwoBorel.map
        (borelColimitInclusion (T.toStableSymmetryType.bulkSequence (Nat.succ_pos m)) k) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (T.colimitIncl_joinColimitIso_hom k).symm).trans ((Category.assoc _ _ _).trans ?_))
  exact congrArg (GSpectrum.colimitIncl _ _ k ≫ ·)
    (T.joinColimitIso.hom_inv_id_assoc L.joinColimitMap)

/-- On a stage the comparison of the boundaries is that of the stage. -/
theorem colimitIncl_stableBoundaryMap (k : ℕ) :
    GSpectrum.colimitIncl (fun l => (L.span l).boundary) (fun l => (L.spanMap l).boundary) k ≫
        L.stableBoundaryMap =
      L.boundaryMap k ≫ GSpectrum.ofTwoBorel.map
        (borelColimitInclusion (L.toSplitting.boundarySequence (Nat.succ_pos m)) k) :=
  rfl

/-- The comparisons commute with the legs of the stable spans to the bulks. -/
theorem stableSpan_incl_stableBulkMap :
    L.stableSpan.incl ≫ L.stableBulkMap =
      L.stableBoundaryMap ≫
        GSpectrum.ofTwoBorel.map (L.toSplitting.stableSpan (Nat.succ_pos m)).incl := by
  refine GSpectrum.colimit_hom_ext _ _ fun k => ?_
  have h : borelColimitInclusion (L.toSplitting.boundarySequence (Nat.succ_pos m)) k ≫
      (L.toSplitting.stableSpan (Nat.succ_pos m)).incl =
      L.toSplitting.toBulk (StableSymmetryType.disjoint_stageCoords (m + 1) k)
          (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k) ≫
        borelColimitInclusion (T.toStableSymmetryType.bulkSequence (Nat.succ_pos m)) k :=
    Action.Hom.ext (Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl))
  have h₁ :
      GSpectrum.colimitIncl (fun l => (L.span l).boundary) (fun l => (L.spanMap l).boundary) k ≫
      (L.stableSpan.incl ≫ T.joinColimitIso.inv ≫ L.joinColimitMap) =
      L.splitToJoin k ≫ L.bulkMap k ≫ GSpectrum.ofTwoBorel.map
        (borelColimitInclusion (T.toStableSymmetryType.bulkSequence (Nat.succ_pos m)) k) := by
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (L.colimitIncl_incl_joinColimitIso_inv k)).trans
        (Category.assoc _ _ _)))
  refine h₁.trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.splitToJoin_bulkMap k)).trans
    ((Category.assoc _ _ _).trans ?_))
  refine Eq.trans (congrArg (_ ≫ ·) ((GSpectrum.ofTwoBorel.map_comp _ _).symm.trans
    ((congrArg GSpectrum.ofTwoBorel.map h.symm).trans (GSpectrum.ofTwoBorel.map_comp _ _)))) ?_
  exact (Category.assoc _ _ _).symm

/-- The comparison of the boundaries is a Borel weak equivalence. -/
theorem borelWeakEquivalences_stableBoundaryMap :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableBoundaryMap := by
  have : ∀ i q, T1Space (((L.toSplitting.boundarySequence (Nat.succ_pos m) ⋙
      Action.forget Spectrum TwoGroup).obj i).space q) := fun i q =>
    inferInstanceAs (T1Space ((L.toSplitting.boundaryDatum
      (StableSymmetryType.disjoint_stageCoords (m + 1) i)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) i)).ThomSpace q))
  exact GSpectrum.borelWeakEquivalences_colimitToTwoBorel _ _ L.isClosedEmbedding_splitMap_app
    L.t1Space_splitSpectrum_space
    (fun i q => L.toSplitting.isClosedEmbedding_boundaryMap_app _ _ _ _ _ q)
    L.borelWeakEquivalences_boundaryMap

/-- The comparison of the bulks is a Borel weak equivalence. -/
theorem borelWeakEquivalences_stableBulkMap :
    GSpectrum.borelWeakEquivalences ℤˣ L.stableBulkMap := by
  have : ∀ i q, T1Space (((T.toStableSymmetryType.bulkSequence (Nat.succ_pos m) ⋙
      Action.forget Spectrum TwoGroup).obj i).space q) := fun i q =>
    inferInstanceAs (T1Space ((T.toStableSymmetryType.extendedDatum _ (m + 1)
      (StableSymmetryType.disjoint_stageCoords (m + 1) i)).ThomSpace q))
  refine (GSpectrum.borelWeakEquivalences ℤˣ).comp_mem _ _
    (MorphismProperty.of_isIso (GSpectrum.borelWeakEquivalences ℤˣ) T.joinColimitIso.inv) ?_
  exact GSpectrum.borelWeakEquivalences_colimitToTwoBorel _ _
    T.isClosedEmbedding_joinStabilization_app T.t1Space_joinSuspension_space
    (fun i q => T.toStableSymmetryType.isClosedEmbedding_reflectionMap_app _ _
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) i)
      (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (i + 1)) _ q)
    L.borelWeakEquivalences_bulkMap

end SymmetryType.Stabilization.ReflectionLift

end
