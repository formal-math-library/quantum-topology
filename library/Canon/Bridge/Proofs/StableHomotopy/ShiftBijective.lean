import Canon.Bridge.Proofs.StableHomotopy.SpanEquivalence
import Canon.Lemmas.StableHomotopy.LoopShift

/-!
# Maps of the spectra one level up

A map that is bijective on `π_p` gives one bijective on `π_{p+1}` of the spectra of the spaces one
level up.

## Main statements

* `SequentialSpectrum.bijective_homotopyGroupMap_shiftOneMap`
-/

noncomputable section

open CategoryTheory
open SequentialSpectrum (ofOther toOther)
open Canon.StableHomotopy.Spectrum (stableHomotopyMap)

namespace SequentialSpectrum

/-- A map between maps that correspond under bijections is bijective with the other. -/
theorem bijective_of_comp_eq {A A' B B' : Type*} {f : A → B} {g : A' → B'} {u : A → A'}
    {v : B → B'} (hu : Function.Bijective u) (hv : Function.Bijective v) (e : v ∘ f = g ∘ u) :
    Function.Bijective f ↔ Function.Bijective g := by
  rw [← hv.of_comp_iff' f, e, Function.Bijective.of_comp_iff g hu]

/-- A map is bijective on `π_p` exactly when its image in the other part of the library is. -/
theorem bijective_stableHomotopyMap_toOther_iff {X Y : SequentialSpectrum.{0}} (φ : X ⟶ Y)
    (p : ℤ) : Function.Bijective (φ.homotopyGroupMap p) ↔
      Function.Bijective (stableHomotopyMap (toOther.map φ) p) :=
  bijective_of_comp_eq ((X.homotopyGroupEquivOther p).toEquiv.trans Multiplicative.toAdd).bijective
    ((Y.homotopyGroupEquivOther p).toEquiv.trans Multiplicative.toAdd).bijective
    (funext (homotopyGroupEquivOther_map p φ))

/-- The spectrum of the spaces one level up has the same maps on the homotopy groups, one degree
up. -/
theorem bijective_homotopyGroupMap_shiftOneMap {X Y : SequentialSpectrum.{0}} (φ : X ⟶ Y) {p : ℤ}
    (h : Function.Bijective (φ.homotopyGroupMap p)) :
    Function.Bijective ((shiftOneMap φ).homotopyGroupMap (p + 1)) := by
  let s := Canon.StableHomotopy.Spectrum.shiftMap (toOther.map φ) 1
  let uX := (toOther.obj X).shiftHomotopyEquiv 1 (p + 1)
  let uY := (toOther.obj Y).shiftHomotopyEquiv 1 (p + 1)
  have hp : p + 1 - ((1 : ℕ) : ℤ) = p := by simp
  have hs : Function.Bijective (stableHomotopyMap s (p + 1)) := by
    refine (bijective_of_comp_eq uX.bijective uY.bijective
      (g := stableHomotopyMap (toOther.map φ) (p + 1 - ((1 : ℕ) : ℤ))) (funext ?_)).2 ?_
    · rintro ⟨a⟩
      rfl
    · rw [hp]
      exact (bijective_stableHomotopyMap_toOther_iff φ p).1 h
  have hm := (bijective_stableHomotopyMap_toOther_iff (ofOther.map s) (p + 1)).2 hs
  let iX := shiftOfOtherIso (toOther.obj X)
  let iY := shiftOfOtherIso (toOther.obj Y)
  have hiso : ofOther.map s ≫ iY.hom = iX.hom ≫ shiftOneMap φ :=
    hom_ext fun q x => app_levelCast (toOther.map φ) (Nat.add_comm 1 q) x
  exact (bijective_of_comp_eq (weakEquivalences.of_isIso iX.hom (p + 1))
    (weakEquivalences.of_isIso iY.hom (p + 1)) (funext fun x =>
      (Hom.homotopyGroupMap_comp _ _ _ _).symm.trans
        ((congrArg (fun χ => Hom.homotopyGroupMap χ (p + 1) x) hiso).trans
          (Hom.homotopyGroupMap_comp _ _ _ _)))).1 hm

end SequentialSpectrum
