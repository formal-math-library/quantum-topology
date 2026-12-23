/-
Resolutions in `C↑` of all blocks in finite type.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.SlopeOne
import Canon.FoamCategories.Webster.Proofs.UpperResolutionRows

/-!
# Resolutions in `C↑` in finite type

In finite type every block of every row of red strands has resolutions in `C↑`.

## Main statements

* `FloerLinks.Webster.hasUpperResolutions_of_isFiniteType`
-/

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

universe u v

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]

/-- **Resolutions in `C↑` in finite type.** -/
theorem hasUpperResolutions_of_isFiniteType (hC : C.IsFiniteType) {n : ℕ}
    (ls : Fin n → I → ℕ) (ν : Multiset I) : HasUpperResolutions C Q D ls ν :=
  hasUpperResolutions_of_oneRed C Q D (OneRed.hasUpperResolutions_oneRed hC) ls ν

end FloerLinks.Webster

end
