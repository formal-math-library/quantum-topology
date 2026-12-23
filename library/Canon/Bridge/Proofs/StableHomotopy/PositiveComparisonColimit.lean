import Canon.Bridge.Proofs.StableHomotopy.BordismFiniteness
import Canon.Bridge.Proofs.StableHomotopy.ColimitOther
import Canon.Bridge.Proofs.StableHomotopy.StageSquares
import Canon.Other.Proofs.Lemmas.StableHomotopy.PositiveStageConnectivity

/-!
# `MTH` in the two parts of the library

The comparisons of the stages from `n + 3` coordinates on give a map of `MTH` to the stable bordism
spectrum of the stable symmetry type. It is a weak equivalence, and the maps of the spectra without
the last original coordinate commute with it.

## Main definition

* `SymmetryType.Stabilization.stableToBordism`: the comparison map.

## Main statements

* `SymmetryType.Stabilization.weakEquivalences_stableToBordism`: it is a weak equivalence.
* `SymmetryType.Stabilization.lowerToStable_comp_stableToBordism`: it commutes with the maps from
  the spectra without the last original coordinate.
-/

noncomputable section

open CategoryTheory
open SequentialSpectrum (ofOther)
open Canon.StableHomotopy (StableSymmetryType)
open Canon.StableHomotopy.Spectrum (stableHomotopyMap)

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The map of the stage of `n + j + 3` coordinates to the stable bordism spectrum. -/
abbrev stageToStableBordism (j : ℕ) : T.madsenTillmannSuspension (j + 3) ⟶
    ofOther.obj T.toStableSymmetryType.stableBordismSpectrum :=
  T.stageToBordism j ≫
    ofOther.map (T.toStableSymmetryType.toStable (Finset.range (m + 1 + 3 + j)))

/-- The maps of the stages to the stable bordism spectrum commute with stabilisation. -/
theorem suspensionMap_comp_stageToStableBordism (j : ℕ) :
    T.suspensionMap (j + 3) ≫ T.stageToStableBordism (j + 1) = T.stageToStableBordism j := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ofOther.map (T.toStableSymmetryType.toStable
    (Finset.range (m + 1 + 3 + (j + 1))))) (T.suspensionMap_stableModelComparison j)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (T.stageToBordism j ≫ ·) ?_)
  exact (ofOther.map_comp _ _).symm.trans
    (congrArg ofOther.map (T.toStableSymmetryType.bordismMap_toStable _))

/-- The map of a stage to the stable bordism spectrum, three stabilisations on. -/
abbrev pushToStableBordism (k : ℕ) : T.madsenTillmannSuspension k ⟶
    ofOther.obj T.toStableSymmetryType.stableBordismSpectrum :=
  T.suspensionMap k ≫ T.suspensionMap (k + 1) ≫ T.suspensionMap (k + 2) ≫ T.stageToStableBordism k

/-- The map `MTH → MTH` to the stable bordism spectrum of the stable symmetry type. -/
def stableToBordism : T.madsenTillmann ⟶
    ofOther.obj T.toStableSymmetryType.stableBordismSpectrum :=
  SequentialSpectrum.colimitDesc T.madsenTillmannSuspension T.suspensionMap T.pushToStableBordism
    fun k => by
      refine congrArg (T.suspensionMap k ≫ ·) ?_
      refine congrArg (T.suspensionMap (k + 1) ≫ ·) ?_
      exact congrArg (T.suspensionMap (k + 2) ≫ ·) (T.suspensionMap_comp_stageToStableBordism k)

/-- On the stage of `n + j + 3` coordinates the map is the comparison of the stage. -/
theorem stabilization_comp_stableToBordism (j : ℕ) :
    T.stabilization (j + 3) ≫ T.stableToBordism = T.stageToStableBordism j := by
  refine Eq.trans (show T.stabilization (j + 3) ≫ T.stableToBordism =
    T.suspensionMap (j + 3) ≫ T.suspensionMap (j + 1 + 3) ≫ T.suspensionMap (j + 2 + 3) ≫
      T.stageToStableBordism (j + 3) from rfl) ?_
  exact (congrArg (T.suspensionMap (j + 3) ≫ ·) ((congrArg (T.suspensionMap (j + 1 + 3) ≫ ·)
    (T.suspensionMap_comp_stageToStableBordism (j + 2))).trans
      (T.suspensionMap_comp_stageToStableBordism (j + 1)))).trans
        (T.suspensionMap_comp_stageToStableBordism j)

/-- The comparison commutes with the maps from the spectra without the last original
coordinate. -/
theorem lowerToStable_comp_stableToBordism (k : ℕ) :
    T.lowerToStable k ≫ T.stableToBordism = (T.positiveComparison k).spectrumMap ≫
      ofOther.map (T.toStableSymmetryType.toStable
        ((StableSymmetryType.stageCoords (m + 1) k).erase m)) := by
  rw [← T.lowerToStage_stabilization, Category.assoc, T.stabilization_comp_stableToBordism]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ ofOther.map (T.toStableSymmetryType.toStable
    (Finset.range (m + 1 + 3 + k)))) (T.lowerToStage_stableModelComparison k)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg ((T.positiveComparison k).spectrumMap ≫ ·) ?_)
  exact (ofOther.map_comp _ _).symm.trans
    (congrArg ofOther.map (T.toStableSymmetryType.bordismMap_toStable _))

/-- Every class of `MTH` comes from a stage of at least `n + 3` coordinates. -/
theorem exists_homotopyGroupMap_stabilization_add_three (p : ℤ)
    (z : T.madsenTillmann.homotopyGroup p) :
    ∃ j x, (T.stabilization (j + 3)).homotopyGroupMap p x = z := by
  have push : ∀ i, (∃ x, (T.stabilization i).homotopyGroupMap p x = z) →
      ∃ x, (T.stabilization (i + 1)).homotopyGroupMap p x = z := fun i ⟨x, hx⟩ =>
    ⟨_, (SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
      ((congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ p x)
        (T.suspensionMap_stabilization_succ i)).trans hx)⟩
  obtain ⟨d, x, hx⟩ := SequentialSpectrum.exists_homotopyGroupMap_colimitIncl_eq
    T.madsenTillmannSuspension T.suspensionMap T.isClosedEmbedding_suspensionMap_app
    T.t1Space_madsenTillmannSuspension_space 0 p z
  exact ⟨0 + d, push _ (push _ (push _ ⟨x, hx⟩))⟩

/-- A class of a stage moves to any later one, and its image among the bordism spectra with it. -/
theorem exists_pushed_class (p : ℤ) (j : ℕ)
    (x : (T.madsenTillmannSuspension (j + 3)).homotopyGroup p) (c : ℕ) :
    ∃ x' : (T.madsenTillmannSuspension (j + c + 3)).homotopyGroup p,
      (T.stabilization (j + c + 3)).homotopyGroupMap p x' =
          (T.stabilization (j + 3)).homotopyGroupMap p x ∧
        Multiplicative.toAdd ((ofOther.obj (T.toStableSymmetryType.bordismSpectrum
            (Finset.range (m + 1 + 3 + (j + c))))).homotopyGroupEquivOther p
          ((T.stageToBordism (j + c)).homotopyGroupMap p x')) =
          stableHomotopyMap (T.toStableSymmetryType.bordismMap
              (Finset.range_mono (by omega : m + 1 + 3 + j ≤ m + 1 + 3 + (j + c)))) p
            (Multiplicative.toAdd ((ofOther.obj (T.toStableSymmetryType.bordismSpectrum
              (Finset.range (m + 1 + 3 + j)))).homotopyGroupEquivOther p
                ((T.stageToBordism j).homotopyGroupMap p x))) := by
  induction c with
  | zero =>
    refine ⟨x, rfl, Eq.symm ?_⟩
    rw [StableSymmetryType.bordismMap_refl]
    exact congrFun (Canon.StableHomotopy.Spectrum.stableHomotopyMap_id _ _) _
  | succ c ih =>
    obtain ⟨x', h, h'⟩ := ih
    refine ⟨(T.suspensionMap (j + c + 3)).homotopyGroupMap p x', ?_, ?_⟩
    · exact ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
        (congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ p x')
          (T.suspensionMap_stabilization_succ (j + c + 3)))).trans h
    · refine Eq.trans (congrArg (fun z => Multiplicative.toAdd ((ofOther.obj
        (T.toStableSymmetryType.bordismSpectrum
          (Finset.range (m + 1 + 3 + (j + c + 1))))).homotopyGroupEquivOther p z))
        ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
          (congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ p x')
            (T.suspensionMap_stableModelComparison (j + c))))) ?_
      refine (SequentialSpectrum.toAdd_homotopyGroupEquivOther_comp _ _ p x').trans ?_
      refine (congrArg _ h').trans ?_
      refine (congrFun (Canon.StableHomotopy.Spectrum.stableHomotopyMap_comp _ _ _) _).symm.trans ?_
      exact congrArg (fun φ => stableHomotopyMap φ p _)
        (T.toStableSymmetryType.bordismMap_comp _ _)

/-- The comparison of a stage on homotopy groups. -/
theorem toAdd_homotopyGroupMap_stabilization_stableToBordism (p : ℤ) (j : ℕ)
    (x : (T.madsenTillmannSuspension (j + 3)).homotopyGroup p) :
    Multiplicative.toAdd ((ofOther.obj
        T.toStableSymmetryType.stableBordismSpectrum).homotopyGroupEquivOther p
      (T.stableToBordism.homotopyGroupMap p ((T.stabilization (j + 3)).homotopyGroupMap p x))) =
      stableHomotopyMap (T.toStableSymmetryType.toStable (Finset.range (m + 1 + 3 + j))) p
        (Multiplicative.toAdd ((ofOther.obj (T.toStableSymmetryType.bordismSpectrum
          (Finset.range (m + 1 + 3 + j)))).homotopyGroupEquivOther p
            ((T.stageToBordism j).homotopyGroupMap p x))) :=
  (congrArg (fun z => Multiplicative.toAdd ((ofOther.obj
      T.toStableSymmetryType.stableBordismSpectrum).homotopyGroupEquivOther p z))
    ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
      (congrArg (fun φ => SequentialSpectrum.Hom.homotopyGroupMap φ p x)
        (T.stabilization_comp_stableToBordism j)))).trans
    (SequentialSpectrum.toAdd_homotopyGroupEquivOther_comp _ _ p x)

/-- The comparison of `MTH` with the stable bordism spectrum is a weak equivalence. -/
theorem weakEquivalences_stableToBordism :
    SequentialSpectrum.weakEquivalences T.stableToBordism := by
  intro p
  let P := T.toStableSymmetryType
  refine ⟨(injective_iff_map_eq_one _).2 fun z hz => ?_, fun w => ?_⟩
  · obtain ⟨j, x, rfl⟩ := T.exists_homotopyGroupMap_stabilization_add_three p z
    have h1 := (T.toAdd_homotopyGroupMap_stabilization_stableToBordism p j x).symm.trans
      ((congrArg (fun v => Multiplicative.toAdd
          ((ofOther.obj P.stableBordismSpectrum).homotopyGroupEquivOther p v))
          (hz.trans ((congrArg (T.stableToBordism.homotopyGroupMap p) (map_one
            ((T.stabilization (j + 3)).homotopyGroupMap p))).trans (map_one _)).symm)).trans
        (T.toAdd_homotopyGroupMap_stabilization_stableToBordism p j 1))
    rw [StableSymmetryType.toStable_range] at h1
    obtain ⟨l, h, _, hl⟩ := (Canon.StableHomotopy.Spectrum.stableHomotopyMap_colimitInclusion_eq_iff
      P.isClosedEmbedding_bordismSequence _ _).1 h1
    obtain ⟨c, rfl⟩ : ∃ c, l = m + 1 + 3 + (j + c) := ⟨l - (m + 1 + 3 + j), by omega⟩
    obtain ⟨a, ha, ha'⟩ := T.exists_pushed_class p j x c
    obtain ⟨b, hb, hb'⟩ := T.exists_pushed_class p j 1 c
    have heq : a = b := (T.weakEquivalences_stageToBordism (j + c) p).1
      (((ofOther.obj (P.bordismSpectrum (Finset.range (m + 1 + 3 + (j +
          c))))).homotopyGroupEquivOther
        p).injective (Multiplicative.toAdd.injective
          (ha'.trans (Eq.trans hl hb'.symm))))
    rw [← ha, heq, hb, map_one]
  · let v := Multiplicative.toAdd ((ofOther.obj P.stableBordismSpectrum).homotopyGroupEquivOther p
      w)
    obtain ⟨i, a, ha⟩ := Canon.StableHomotopy.Spectrum.exists_stableHomotopyMap_colimitInclusion
      P.isClosedEmbedding_bordismSequence v
    obtain ⟨b, hb⟩ := ((ofOther.obj (P.bordismSpectrum
      (Finset.range (m + 1 + 3 + i)))).homotopyGroupEquivOther p).surjective
        (Multiplicative.ofAdd (stableHomotopyMap
          (P.bordismMap (Finset.range_mono (by omega : i ≤ m + 1 + 3 + i))) p a))
    obtain ⟨x, rfl⟩ := (T.weakEquivalences_stageToBordism i p).2 b
    refine ⟨(T.stabilization (i + 3)).homotopyGroupMap p x,
      ((ofOther.obj P.stableBordismSpectrum).homotopyGroupEquivOther p).injective
        (Multiplicative.toAdd.injective ?_)⟩
    refine (T.toAdd_homotopyGroupMap_stabilization_stableToBordism p i x).trans ?_
    refine (congrArg _ (congrArg Multiplicative.toAdd hb)).trans (Eq.trans ?_ ha)
    refine (congrFun (Canon.StableHomotopy.Spectrum.stableHomotopyMap_comp _ _ _) a).symm.trans ?_
    exact congrArg (fun φ => stableHomotopyMap φ p a)
      ((P.bordismMap_toStable _).trans P.toStable_range)

end SymmetryType.Stabilization

end
