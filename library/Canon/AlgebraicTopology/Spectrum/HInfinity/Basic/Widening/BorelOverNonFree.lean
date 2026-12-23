import Canon.AlgebraicTopology.Spectrum.HInfinity.Basic

noncomputable section

namespace BorelOverNonFree

open Representation

/-- The declaration at the instance: over the one-point `Σ₂`-space, `Σ₂` permutes the
coordinates of `V_std`, `[*, e₀] = [*, e₁]` in `* ×_{Σ₂} ℂ²`. -/
theorem standardBundle_point_swap :
    (Quotient.mk _ ((), MonoidAlgebra.single 0 1) : standardBundle 2 Unit) =
      Quotient.mk _ ((), MonoidAlgebra.single 1 1) :=
  Quotient.sound ⟨Equiv.swap 0 1, by
    simp only [ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left]⟩

/-- The assumption dropped, negated at the instance: the action of `Σ₂` on the one-point space
is not free (the transposition fixes the point). -/
theorem not_isCancelSMul_perm_two_point : ¬ IsCancelSMul (Equiv.Perm (Fin 2)) Unit := by
  intro h
  have h1 : Equiv.swap (0 : Fin 2) 1 = 1 :=
    IsCancelSMul.eq_one_of_smul (g := Equiv.swap (0 : Fin 2) 1) (x := ()) rfl
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h1) (by decide)

end BorelOverNonFree
