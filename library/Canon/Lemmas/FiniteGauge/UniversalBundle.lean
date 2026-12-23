/-
Every discrete group has a universal principal bundle: Milnor's infinite join.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.Equivariant
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# A universal bundle for every discrete group

Milnor's infinite join of a group `Γ`, taken with the discrete topology, is contractible, and
`Γ` acts on it freely with a principal bundle as quotient map.  With the right action
`x · g = g⁻¹ • x` it is a principal `Γ`-bundle in the sense of `FiniteGauge.PrincipalBundleB`
with contractible total space: a universal bundle.

## Main results

* `FiniteGauge.PrincipalBundleB.exists_contractibleSpace_totalSpace`: every group has a
  principal bundle with contractible total space.
* `FiniteGauge.PrincipalBundleB.contractibleSpace_totalSpace_of_subsingleton`: for the trivial
  group, a principal bundle over a one-point space has contractible total space.
-/

universe u v

namespace FiniteGauge

namespace PrincipalBundleB

/-- **Every group has a universal bundle**: a principal bundle, for the group taken with the
discrete topology, whose total space is contractible.  It is Milnor's infinite join over its
orbit space. -/
theorem exists_contractibleSpace_totalSpace (Γ : Type) [Group Γ] :
    ∃ (B : Type) (_ : TopologicalSpace B) (E : PrincipalBundleB Γ B),
      ContractibleSpace E.TotalSpace := by
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have : IsTopologicalGroup Γ :=
    { continuous_mul := continuous_of_discreteTopology
      continuous_inv := continuous_of_discreteTopology }
  let ψ : Γᵐᵒᵖ ≃* Γ := (MulEquiv.inv' Γ).symm
  let _ : MulAction Γᵐᵒᵖ (MilnorJoin.Point Γ) := MulAction.compHom _ ψ.toMonoidHom
  exact ⟨MilnorJoin.Base Γ, inferInstance,
    ⟨MilnorJoin.Point Γ, MilnorJoin.proj Γ,
      MilnorJoin.isPrincipalBundle_proj.isQuotientCoveringMap.comp_mulEquiv ψ⟩,
    inferInstanceAs (ContractibleSpace (MilnorJoin.Point Γ))⟩

/-- **For the trivial group, a principal bundle over a one-point space is a universal bundle**:
its total space is a point, hence contractible. -/
theorem contractibleSpace_totalSpace_of_subsingleton {Γ : Type v} [Group Γ] [Subsingleton Γ]
    {X : Type u} [TopologicalSpace X] [Nonempty X] [Subsingleton X] (E : PrincipalBundleB Γ X) :
    ContractibleSpace E.TotalSpace := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨e, -⟩ := E.isQuotientCoveringMap.surjective x
  have hne : Nonempty E.TotalSpace := ⟨e⟩
  have hss : Subsingleton E.TotalSpace := ⟨fun e₁ e₂ => by
    obtain ⟨g, hg⟩ := E.isQuotientCoveringMap.apply_eq_iff_mem_orbit.mp
      (Subsingleton.elim (E.proj e₁) (E.proj e₂))
    have hg' : g • e₂ = e₁ := hg
    rw [← hg', Subsingleton.elim g 1, one_smul]⟩
  infer_instance

end PrincipalBundleB

end FiniteGauge
