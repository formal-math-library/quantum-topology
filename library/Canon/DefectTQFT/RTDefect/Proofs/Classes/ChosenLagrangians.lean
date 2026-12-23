/-
Lagrangian subspaces on the parts that have the given subspace as their sum when possible.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.LagrangianChoice

/-!
# Subspaces on the parts close to the given one

On a surface with one class the given Lagrangian subspace is a choice on the parts.  Elsewhere
any choice will do.

## Main definitions and results

* `FieldTheoryResults.RTDefect.chosenLagrangians`: the choice.
* `FieldTheoryResults.RTDefect.total_chosenLagrangians`: with one class its sum is the given subspace.
-/

open BordismB AlgebraicTopology

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {K : Type*}

/-- With one class a Lagrangian subspace of the surface is the sum of a choice on the parts. -/
theorem exists_partLagrangians_total_eq {S : ClosedOrientedManifold 2}
    {L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)} (hL : S.IsLagrangianB L)
    {c : LocallyConstant S.carrier K} {r₀ : K} (hc : ∀ x, c x = r₀) :
    ∃ a : PartLagrangians S c, a.total = L := by
  classical
  have hJ : ∀ x, c x ∈ ({r₀} : Finset K) := fun x => Finset.mem_singleton.2 (hc x)
  obtain ⟨β, hβ, hLL⟩ := hL
  choose β' hβ' using fun r => exists_isCupPairing (manifoldPart S c r)
  have hsum : ∀ a b, β a b = β' r₀ (partRestrict S c r₀ a) (partRestrict S c r₀ b) := fun a b =>
    (isCupPairing_apply_eq_sum hJ hβ hβ' a b).trans
      (Fintype.sum_unique fun r : ({r₀} : Finset K) => β' r.1 (partRestrict S c r.1 a)
        (partRestrict S c r.1 b))
  have hbij : Function.Bijective (partRestrict S c r₀) := by
    refine ⟨fun a b h => (bijective_pi_partRestrict hJ).1 (funext fun r => ?_), fun z => ?_⟩
    · obtain ⟨r, hr⟩ := r
      obtain rfl := Finset.mem_singleton.1 hr
      exact h
    · obtain ⟨y, hy⟩ := surjective_partRestrict hJ
        fun r : ({r₀} : Finset K) => (Finset.mem_singleton.1 r.2).symm ▸ z
      exact ⟨y, congrFun hy ⟨r₀, Finset.mem_singleton_self r₀⟩⟩
  have hlag : ∀ r, (manifoldPart S c r).IsLagrangianB (L.map (partRestrict S c r)) := fun r => by
    by_cases hr : r = r₀
    · subst hr
      refine ⟨β' r, hβ' r, LinearMap.BilinForm.isLagrangian_of_forall_mem_iff fun y => ?_⟩
      obtain ⟨x, rfl⟩ := hbij.2 y
      rw [show partRestrict S c r x ∈ L.map (partRestrict S c r) ↔ x ∈ L from
        ⟨fun ⟨x', hx', e⟩ => hbij.1 e ▸ hx', fun h => ⟨x, h, rfl⟩⟩]
      refine ⟨fun hx z hz => ?_, fun h => (hLL.mem_iff hβ.isAlt _).2 fun b hb => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := hz
        rw [← hsum]
        exact hLL.apply_eq_zero hx hb
      · rw [hsum]
        exact h _ ⟨b, hb, rfl⟩
    · have : IsEmpty (manifoldPart S c r).carrier :=
        isEmpty_fiberOpens c hJ fun h => hr (Finset.mem_singleton.1 h)
      exact ClosedOrientedManifold.isLagrangian_of_isEmpty _ _
  refine ⟨⟨fun r => L.map (partRestrict S c r), hlag⟩, Submodule.ext fun x => ?_⟩
  refine (mem_splitLagrangian_iff hJ).trans ⟨fun h => ?_, fun hx r => ⟨x, hx, rfl⟩⟩
  obtain ⟨x', hx', e⟩ := h ⟨r₀, Finset.mem_singleton_self r₀⟩
  exact hbij.1 e ▸ hx'

open Classical in
/-- Subspaces on the parts of an extended surface whose sum is its own when this is possible. -/
def chosenLagrangians (S : ExtendedSurface) (c : LocallyConstant S.surface.carrier K) :
    PartLagrangians S.surface c :=
  if h : ∃ a : PartLagrangians S.surface c, a.total = S.lagrangian then h.choose
  else (nonempty_partLagrangians S.surface c).some

/-- With one class the sum of the chosen subspaces is that of the surface. -/
theorem total_chosenLagrangians {S : ExtendedSurface} {c : LocallyConstant S.surface.carrier K}
    {r₀ : K} (hc : ∀ x, c x = r₀) : (chosenLagrangians S c).total = S.lagrangian := by
  have h := exists_partLagrangians_total_eq S.isLagrangian hc
  rw [chosenLagrangians, dif_pos h]
  exact h.choose_spec

end FieldTheoryResults.RTDefect

end
