import Canon.Bridge.Proofs.StableHomotopy.HomotopyCategory
import Canon.Lemmas.StableHomotopy.LoopSuspensionEquivalence
import Canon.Lemmas.StableHomotopy.ShiftOne
import Canon.Other.Proofs.Lemmas.StableHomotopy.AndersonDetection
import Canon.Other.Proofs.Lemmas.StableHomotopy.SphereRepresents
import Canon.Other.Proofs.Lemmas.StableHomotopy.TwistEquiv

/-!
# Suspensions as shifts of the levels

In the stable homotopy category the suspension of a spectrum is the spectrum of its spaces one
level up, and an iterated suspension corresponds to the shift of the other part of the library.

## Main statements

* `SequentialSpectrum.nonempty_iso_loop_shiftOne`: `X ≅ Ω(X[1])` in the homotopy category.
* `SequentialSpectrum.nonempty_iso_shiftOne_suspension`: `X[1] ≅ ΣX` in the homotopy category.
* `SequentialSpectrum.nonempty_iso_hoToOther_iterate_suspension`: the `j`-fold suspension is the
  shift by `j` of the other part of the library.
-/

noncomputable section

open CategoryTheory
open scoped unitInterval

namespace Canon.StableHomotopy.Spectrum

variable (E : Spectrum)

/-- The loop spectrum of the shift by one is the spectrum in the homotopy category. -/
def loopShiftClassesIso :
    stableEquivalences.Q.obj (E.shift ((1 : ℕ) : ℤ)).loop ≅ stableEquivalences.Q.obj E :=
  (Localization.Construction.wIso E.adjointPathsEnd E.adjointPathsEnd_mem).symm ≪≫
    Localization.Construction.wIso E.adjointPathsPoint E.adjointPathsPoint_mem

end Canon.StableHomotopy.Spectrum

namespace SequentialSpectrum

open Canon.StableHomotopy (stableEquivalences)
open Canon.StableHomotopy.Spectrum (loopShiftClassesIso shiftShiftIso shiftZeroIso)

variable (X : SequentialSpectrum.{0})

/-- The spectrum of the spaces one level up is the shift by one of the other part of the library. -/
def toOtherShiftOneIso :
    toOther.obj X.shiftOne ≅ (toOther.obj X).shift ((1 : ℕ) : ℤ) where
  hom :=
    { app := fun n => (toOther.obj X).levelCast (Nat.add_comm n 1)
      map_base := fun n => (toOther.obj X).levelCast_base (Nat.add_comm n 1)
      comm := fun n => (toOther.obj X).levelCast_structureMap (Nat.add_comm n 1) _ }
  inv :=
    { app := fun n => (toOther.obj X).levelCast (Nat.add_comm n 1).symm
      map_base := fun n => (toOther.obj X).levelCast_base (Nat.add_comm n 1).symm
      comm := fun n => (toOther.obj X).levelCast_structureMap (Nat.add_comm n 1).symm _ }
  hom_inv_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    (toOther.obj X).levelCast_levelCast (Nat.add_comm n 1) _ x)
  inv_hom_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun x =>
    (toOther.obj X).levelCast_levelCast (Nat.add_comm n 1).symm _ x)

/-- In the homotopy category a spectrum is the loop spectrum of the spaces one level up. -/
theorem nonempty_iso_loop_shiftOne :
    Nonempty (toHomotopyCategory.obj X ≅ toHomotopyCategory.obj X.shiftOne.loop) :=
  ⟨hoOtherEquivalence.fullyFaithfulFunctor.preimageIso
    ((loopShiftClassesIso (toOther.obj X)).symm ≪≫
      stableEquivalences.Q.mapIso
        { hom := Canon.StableHomotopy.Spectrum.loopMap (toOtherShiftOneIso X).inv
          inv := Canon.StableHomotopy.Spectrum.loopMap (toOtherShiftOneIso X).hom
          hom_inv_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n =>
            ContinuousMap.ext fun (p : Path _ _) => Path.ext (funext fun s =>
              (toOther.obj X).levelCast_levelCast (Nat.add_comm n 1).symm _ (p s)))
          inv_hom_id := Canon.StableHomotopy.Spectrum.Hom.ext (funext fun n =>
            ContinuousMap.ext fun (p : Path _ _) => Path.ext (funext fun s =>
              (toOther.obj X).levelCast_levelCast (Nat.add_comm n 1) _ (p s))) })⟩

/-- In the homotopy category the spectrum of the spaces one level up is the suspension. -/
theorem nonempty_iso_shiftOne_suspension :
    Nonempty (toHomotopyCategory.obj X.shiftOne ≅ toHomotopyCategory.obj X.suspension) := by
  obtain ⟨e⟩ := nonempty_iso_loop_shiftOne X
  exact ⟨(Localization.Construction.wIso X.shiftOne.loopCounit
    (weakEquivalences_loopCounit _)).symm ≪≫ (hoSuspension.mapIso e).symm⟩

/-- The iterated suspension is the shift of the other part of the library, in its homotopy category. -/
theorem nonempty_iso_hoToOther_iterate_suspension (j : ℕ) :
    Nonempty (hoToOther.obj (toHomotopyCategory.obj (suspension^[j] X)) ≅
      stableEquivalences.Q.obj ((toOther.obj X).shift (j : ℤ))) := by
  induction j with
  | zero => exact ⟨stableEquivalences.Q.mapIso (shiftZeroIso (toOther.obj X)).symm⟩
  | succ j ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨f⟩ := nonempty_iso_shiftOne_suspension (suspension^[j] X)
    rw [Function.iterate_succ_apply']
    exact ⟨hoToOther.mapIso f.symm ≪≫
      stableEquivalences.Q.mapIso (toOtherShiftOneIso (suspension^[j] X)) ≪≫
      Canon.StableHomotopy.suspensionClasses.mapIso e ≪≫
      stableEquivalences.Q.mapIso (shiftShiftIso (toOther.obj X) j)⟩

end SequentialSpectrum
