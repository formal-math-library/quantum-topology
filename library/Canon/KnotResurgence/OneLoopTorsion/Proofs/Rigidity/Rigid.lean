/-
General infinitesimal rigidity of a holonomy of finite volume.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Rigidity.CuspElements
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.CuspEnergy
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Principal

/-!
# Infinitesimal rigidity

Let a space deform into a subspace with a complete hyperbolic structure whose group has a cusp
system.  A crossed homomorphism of the adjoint of the holonomy that is orthogonal, at one
non-trivial element of each cusp, to a fixed vector of that element is principal.

## Main results

* `SpineCalculus.InfinitesimalRigidity.exists_eq_sub_of_cuspSystem`: infinitesimal rigidity.
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped unitInterval MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- **Infinitesimal rigidity**: a crossed homomorphism orthogonal to the fixed vector of one
non-trivial element at each cusp is principal. -/
theorem exists_eq_sub_of_cuspSystem (S : CompleteStructure U) (a : U)
    {ρ : FundamentalGroup X a →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy
      (ρ.comp (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a)))
    (hsurj : Function.Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) a))
    {κ : Type*} [Finite κ] [Nonempty κ] {H : κ → SL(2, ℂ)} {ht : κ → ℝ}
    (hcusp : IsCuspSystem S.Γ H ht)
    (C : FundamentalGroup X a → Fin 3 → ℂ)
    (hC : ∀ g h, C (g * h) = C g + adjointAct (ρ g) (C h))
    (horth : ∀ i, ∃ (g : FundamentalGroup X a) (P : Fin 3 → ℂ), ρ g ≠ 1 ∧
      (∃ k ∈ S.Γ, ∃ l, pslIsometry (ρ g) = k * cuspTranslation (H i) l * k⁻¹) ∧
        adjointAct (ρ g) P = P ∧ P ≠ 0 ∧ traceForm (C g) P = 0) :
    ∃ v, ∀ g, C g = adjointAct (ρ g) v - v := by
  refine exists_eq_sub_of_holonomy S a hρ hsurj C hC fun e L F c he hc hL hF hcoc =>
    exists_isEquivariant_energy_ne_top hL hF hcusp hcoc fun i => ?_
  obtain ⟨g, P, hne, ⟨k, hk, l, hconj⟩, hP, hP0, htr⟩ := horth i
  exact exists_apply_two_eq_zero S a hsurj C hC e hL he hc hk hconj hne hP hP0 htr

end SpineCalculus.InfinitesimalRigidity

end
