/-
The complement of the target of a chart.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# The complement of the target of a chart

A partial homeomorphism from a compact space, defined away from one point, sends the points near
that point near the complement of its target.
-/

open Set

namespace FloerAnalysis.Stab

/-- An open neighbourhood of the omitted point gives an open set about what the target omits,
whose points of the target come from the neighbourhood. -/
theorem exists_isOpen_compl_target {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] (f : OpenPartialHomeomorph X Y) {p : X}
    (hsrc : f.source = {p}ᶜ) {N : Set X} (hN : IsOpen N) (hpN : p ∈ N) :
    ∃ U : Set Y, IsOpen U ∧ f.targetᶜ ⊆ U ∧ ∀ y ∈ U ∩ f.target, f.symm y ∈ N := by
  have hsub : Nᶜ ⊆ f.source := fun x hx => hsrc ▸ fun h => hx (h ▸ hpN)
  refine ⟨(f '' Nᶜ)ᶜ, (hN.isClosed_compl.isCompact.image_of_continuousOn
    (f.continuousOn.mono hsub)).isClosed.isOpen_compl, ?_, fun y hy => ?_⟩
  · rintro y hy ⟨x, hx, rfl⟩
    exact hy (f.map_source (hsub hx))
  · by_contra h
    exact hy.1 ⟨f.symm y, h, f.right_inv hy.2⟩

end FloerAnalysis.Stab
