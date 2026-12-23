/-
The Lagrangian subgroups that split along the components of a surface.
-/
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.LinearAlgebra.LagrangianSummand

/-!
# Lagrangian subgroups that split along the components

For a surface with several components, the word *Lagrangian* is in use for the maximal isotropic
subgroups of the first homology of the whole surface and, by Andersen and Ueno, for the direct
sums of Lagrangian subgroups of the components.  The second are those of the first that are the
sum of their parts in the summands of the components.

## Main result

* `BordismB.ClosedOrientedManifold.isCupLagrangian_iff_isLagrangianB`: a subgroup is Lagrangian
  component by component exactly when it is Lagrangian for the cup product pairing of the whole
  surface and the sum of its parts.
-/

open AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

/-- **Lagrangian subgroups component by component.**  Let `β` be the cup product pairing of the
closed oriented surface `S`.  A subgroup `L` of `H¹(S; ℤ)` is Lagrangian component by component
exactly when it is Lagrangian for `β` and the sum of its parts in the summands of the connected
components of `S`. -/
theorem isCupLagrangian_iff_isLagrangianB {S : ClosedOrientedManifold 2}
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β)
    (L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)) :
    S.IsCupLagrangian L ↔ β.IsLagrangianB L ∧ L = ⨆ p, L ⊓ S.componentClasses p := by
  constructor
  · intro h
    refine ⟨LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun a =>
      ⟨h.apply_eq_zero hβ a, h.mem_of_forall_apply_eq_zero hβ⟩, ?_⟩
    obtain ⟨-, -, hsplit, -⟩ := h
    exact hsplit
  · rintro ⟨hL, hsplit⟩
    refine ⟨β, hβ, hsplit, fun p => (β.isLagrangianB_restrict_comap_iff _ L).2
      ⟨fun a ha b hb => hL.1 a ha.1 b hb.1, fun L' hp hL' hiso a ha => ?_⟩⟩
    refine hL.mem_of_forall_apply_eq_zero (IsCupPairing.isAlt (S := S) hβ) fun b hb => ?_
    rw [hsplit] at hb
    refine Submodule.iSup_induction _ (motive := fun b => β a b = 0) hb (fun q b' hb' => ?_)
      (map_zero _) fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
    by_cases hpq : connectedComponent p = connectedComponent q
    · have hc : S.componentClasses q = S.componentClasses p := by
        have e : ∀ U V : Set S.carrier, U = V →
            LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
              (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Uᶜ, S.carrier))) =
            LinearMap.ker (singularCohomologyB.map ℤ ℤ 1
              (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Vᶜ, S.carrier))) := by
          rintro U V rfl
          rfl
        exact e _ _ hpq.symm
      exact hiso a ha b' (hL' ⟨hb'.1, hc ▸ hb'.2⟩)
    · exact hβ.apply_eq_zero_of_connectedComponent_ne hpq (LinearMap.mem_ker.1 (hp ha))
        (LinearMap.mem_ker.1 hb'.2)

end BordismB.ClosedOrientedManifold
