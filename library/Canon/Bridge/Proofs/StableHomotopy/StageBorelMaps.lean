/-
The comparisons of the stages as maps of spectra with an action of the signs.
-/
import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Bridge.Proofs.StableHomotopy.StageSquares

/-!
# The comparisons of the stages are equivariant

The strict comparisons of the bulk and of the boundary spectra of the stages carry a sign to the
translation by its lift, so they are maps of spectra with an action of the signs, and Borel weak
equivalences.  The squares between the stages are squares of such maps.

## Main definitions

* `SymmetryType.Stabilization.ReflectionLift.bulkMap L k`,
  `SymmetryType.Stabilization.ReflectionLift.boundaryMap L k`: the equivariant comparisons.

## Main statements

* `borelWeakEquivalences_bulkMap`, `borelWeakEquivalences_boundaryMap`: they are weak equivalences.
* `joinStabilization_bulkMap`, `splitMap_boundaryMap`, `splitToJoin_bulkMap`: the squares.
-/

noncomputable section

open CategoryTheory Matrix StiefelThom
open Canon.StableHomotopy (Spectrum ThomDatum StableSymmetryType signToTwo TwoGroup)
open Canon.StableHomotopy.StableSymmetryType (stageCoords)

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The equivariant comparison of `Σ^{n+k} MTH_{n+k}^β` over the join of its group with the
reflection spectrum of the stage. -/
def bulkMap (k : ℕ) :
    GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
      GSpectrum.ofTwoBorel.obj (T.toStableSymmetryType.reflectionSpectrum
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) where
  hom := (L.bulkComparison k).spectrumMap
  hom_act q g x := by
    refine (L.classFun_bulkComparison_act k q 0 g x).trans ?_
    refine congrArg (fun φ => Spectrum.Hom.app φ q ((L.bulkComparison k).classFun 0 x))
      ((T.toStableSymmetryType.extendedDatum _ _ _).smulHom_congr rfl ?_)
    exact (congrArg signToTwo (L.sign_signHom_toSplitting k g)).trans
      (Function.surjInv_eq _ _).symm

/-- The equivariant comparison of the spectrum of the splitting with the boundary spectrum of the
stage. -/
def boundaryMap (k : ℕ) :
    L.splitSpectrum k ⟶
      GSpectrum.ofTwoBorel.obj (L.toSplitting.boundarySpectrum
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) where
  hom := (L.boundaryComparison k).spectrumMap
  hom_act q g x := by
    refine (L.classFun_boundaryComparison_act k q 0 g x).trans ?_
    refine congrArg (fun φ => Spectrum.Hom.app φ q ((L.boundaryComparison k).classFun 0 x))
      ((L.toSplitting.boundaryDatum _ _).smulHom_congr rfl ?_)
    exact (Function.surjInv_eq _ _).symm

/-- The comparison of the bulk is a Borel weak equivalence. -/
theorem borelWeakEquivalences_bulkMap (k : ℕ) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.bulkMap k) :=
  (L.bulkComparison k).weakEquivalences_spectrumMap (L.bulkSection k)

/-- The comparison of the boundary is a Borel weak equivalence. -/
theorem borelWeakEquivalences_boundaryMap (k : ℕ) :
    GSpectrum.borelWeakEquivalences ℤˣ (L.boundaryMap k) :=
  (L.boundaryComparison k).weakEquivalences_spectrumMap (L.boundarySection k)

/-- The comparisons of the bulk commute with stabilization. -/
theorem joinStabilization_bulkMap (k : ℕ) :
    T.joinStabilization k ≫ L.bulkMap (k + 1) =
      L.bulkMap k ≫ GSpectrum.ofTwoBorel.map (T.toStableSymmetryType.reflectionMap
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1))
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (k + 1))
        (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))) :=
  GSpectrum.hom_ext (L.joinStabilization_bulkComparison k)

/-- The comparisons of the boundary commute with stabilization. -/
theorem splitMap_boundaryMap (k : ℕ) :
    L.splitMap k ≫ L.boundaryMap (k + 1) =
      L.boundaryMap k ≫ GSpectrum.ofTwoBorel.map (L.toSplitting.boundaryMap
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.disjoint_stageCoords (m + 1) (k + 1))
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) (k + 1))
        (StableSymmetryType.stageCoords_mono (m + 1) (Nat.le_succ k))) :=
  GSpectrum.hom_ext (L.splitMap_boundaryComparison k)

/-- The comparisons commute with the splitting. -/
theorem splitToJoin_bulkMap (k : ℕ) :
    L.splitToJoin k ≫ L.bulkMap k =
      L.boundaryMap k ≫ GSpectrum.ofTwoBorel.map (L.toSplitting.toBulk
        (StableSymmetryType.disjoint_stageCoords (m + 1) k)
        (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) k)) :=
  GSpectrum.hom_ext (L.splitToJoin_bulkComparison k)

end SymmetryType.Stabilization.ReflectionLift

end
