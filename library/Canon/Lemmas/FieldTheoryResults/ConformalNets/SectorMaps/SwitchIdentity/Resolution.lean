/-
Maps that commute with a longer lower half.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Interchange

/-!
# Resolutions that respect a longer lower half

Turned, a vacuum sector is a vacuum sector, so it is faithful also on lower intervals that reach
beyond the black point into the upper half. So a sector is resolved into the vacuum sector of its
lower defect by maps that commute with the lower half and with the black intervals that keep a
given distance from the upper defect point.

## Main results

* `FieldTheoryResults.ConformalNets.exists_resolution_longLower`: the resolution.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D E : BicolouredNet A B}

/-- **A sector is resolved into the vacuum sector below it by maps that commute with the lower
half and with the black intervals at a distance from the upper point.** -/
theorem exists_resolution_longLower (K : Sector D E) {H₀ : Sector E E} (hH₀ : H₀.IsVacuum)
    (hB : B.IsConformal) (hE : E.IsDefect) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (ι : Type) (T : ι → (K.space →L[ℂ] H₀.space)), IsResolution T ∧
      (∀ i z, T i ∘L K.lower _ isLower_standard_reverse z =
        H₀.lower _ isLower_standard_reverse z ∘L T i) ∧
      ∀ i (J : Interval) (hJ : J.IsBlack), δ ≤ J.lo → ∀ x,
        T i ∘L K.black J hJ x = H₀.black J hJ x ∘L T i := by
  let I : BiInterval :=
    ⟨⟨-1, 2 - δ, by linarith⟩, by norm_num, show (0 : ℝ) < 2 - δ by linarith, true⟩
  have hI : I.IsUpper := ⟨rfl, show (-2 : ℝ) < -1 by norm_num, show 2 - δ < 2 by linarith⟩
  have hL : I.reverse.IsLower := hI.isLower_reverse
  obtain ⟨j, hj⟩ := exists_conjugation (H := H₀.space)
  have hv : (H₀.turned hj).IsVacuum := Sector.IsVacuum.turned hH₀ hj
  have hinj : Function.Injective (H₀.lower I.reverse hL) := fun y y' h => by
    obtain ⟨x, rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y
    obtain ⟨x', rfl⟩ := BicolouredNet.map_flip_surjective (D := E) I y'
    exact congrArg (E.map I.flip) (injective_upper_of_lo hv hB hE hI le_rfl
      ((Sector.turned_upper _ hj I hI x).trans
        ((congrArg (transpose j) h).trans (Sector.turned_upper _ hj I hI x').symm)))
  obtain ⟨ι, T, hT, hTl⟩ := exists_resolution (K.lower _ hL) (K.lower_normal _ hL)
    (H₀.lower _ hL) (H₀.lower_normal _ hL) hinj
  refine ⟨ι, T, hT, fun i z => ?_, fun i J hJ hlo x => ?_⟩
  · have hle : standard.reverse.hi ≤ I.reverse.hi := show (1 : ℝ) ≤ 2 - δ by linarith
    rw [← K.lower_incl isLower_standard_reverse hL (le_refl (-1 : ℝ)) hle,
      ← H₀.lower_incl isLower_standard_reverse hL (le_refl (-1 : ℝ)) hle]
    exact hTl i _
  · have hle : 2 - J.lo ≤ I.reverse.hi := show 2 - J.lo ≤ 2 - δ by linarith
    rw [← K.lower_black hJ hL hle, ← H₀.lower_black hJ hL hle]
    exact hTl i _

end FieldTheoryResults.ConformalNets

end
