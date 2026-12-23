/-
R-matrix braidings and ribbon twists under the comparison functor of the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.Bridge.Proofs.QuantumGroup.TiltingEquivalence

/-!
# R-matrix braidings and twists under the comparison functor

The functor from representations of the restricted quantum group to modules of the other part of the library
does not change the spaces. A commutor of the R-matrix of two images is the braiding of the two
representations, and an inverse ribbon action of an image is the twist of the representation.

## Main statements

* `QuantumGroup.RestrictedUq.eq_braiding_of_isRMatrixCommutor`
* `QuantumGroup.RestrictedUq.eq_twist_of_isInverseRibbonAction`
-/

noncomputable section

universe u

namespace QuantumGroup.RestrictedUq

open CategoryTheory TensorProduct
open scoped TensorProduct
open Canon.LusztigSpecialisation (IsRMatrixCommutor IsInverseRibbonAction)

variable {I : Type} {C : CartanDatum I} {k : Type u} [Field k] [CharZero k] [Algebra ℚ k]

/-- The representation of the image of a representation is the representation. -/
theorem otherRep_otherFunctor {ζ : kˣ}
    (M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)) :
    otherRep C ζ ((otherFunctor C ζ).obj M) = M.ρ :=
  AlgHom.ext fun u => otherFunctor_obj_action C ζ M u

variable [Fintype I] [DecidableEq I] {s : kˣ} {w : List I}
  {M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}

/-- A commutor of the R-matrix of two images is the braiding of the representations. -/
theorem eq_braiding_of_isRMatrixCommutor (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    {c : (otherFunctor C (s ^ C.index)).obj M ⊗[k] (otherFunctor C (s ^ C.index)).obj N →ₗ[k]
      (otherFunctor C (s ^ C.index)).obj N ⊗[k] (otherFunctor C (s ^ C.index)).obj M}
    (hc : IsRMatrixCommutor C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator))
      w ((otherFunctor C (s ^ C.index)).obj M) ((otherFunctor C (s ^ C.index)).obj N) c) :
    c = braiding C s M.ρ N.ρ w := by
  obtain ⟨R, hR, hcR⟩ := id hc
  obtain ⟨-, -, hX, hY, -⟩ := hR
  refine ((isRMatrixCommutor_iff_eq_braiding hd hw _ _ hX hY).1 hc).trans ?_
  exact congrArg₂ (fun ρ σ => braiding C s ρ σ w) (otherRep_otherFunctor M)
    (otherRep_otherFunctor N)

/-- An inverse ribbon action of an image is the twist of the representation. -/
theorem eq_twist_of_isInverseRibbonAction (hd : ∃ i, C.d i = 1) (hw : C.IsLongestWord w)
    {θ : (otherFunctor C (s ^ C.index)).obj M →ₗ[k] (otherFunctor C (s ^ C.index)).obj M}
    (hθ : IsInverseRibbonAction C.toOther (s ^ C.index)
      (s ^ (C.index / C.toOther.weightDenominator)) w ((otherFunctor C (s ^ C.index)).obj M) θ) :
    θ = twist C s M.ρ w := by
  obtain ⟨-, -, -, hX, -⟩ := id hθ
  refine ((isInverseRibbonAction_iff_eq_twist hd hw _ hX).1 hθ).trans ?_
  exact congrArg (fun ρ => twist C s ρ w) (otherRep_otherFunctor M)

end QuantumGroup.RestrictedUq

end
