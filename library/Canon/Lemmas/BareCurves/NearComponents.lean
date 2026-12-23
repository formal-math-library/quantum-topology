/-
Nearby bare maps meet the same components of the target.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Part
import Canon.Lemmas.BareCurves.Value.Parts
import Canon.Lemmas.FurtherProofs.SkeinCount.BareMap

/-!
# The components that a map meets

## Main result

* `BareCurves.eventually_iUnion_connectedComponent`: nearby bare maps meet the same components of
  the target.
-/

open Filter Manifold Set SkeinCount Topology

namespace BareCurves

/-- **Nearby bare maps** meet the same components of the target. -/
theorem eventually_iUnion_connectedComponent {X : Type} [TopologicalSpace X]
    [LocallyConnectedSpace X] {L : Set X} (u : BareMap L) (P : Finset u.carrier) :
    ∀ᶠ q in u.exactApproach P, ⋃ p, connectedComponent (q.1.toFun p) =
      ⋃ p, connectedComponent (u.toFun p) := by
  have ho (p : u.carrier) : IsOpen {p' | u.toFun p' ∈ connectedComponent (u.toFun p)} :=
    isOpen_connectedComponent.preimage u.continuous_toFun
  have h1 (p : u.carrier) : ∃ p' ∉ P, u.toFun p' ∈ connectedComponent (u.toFun p) := by
    have := u.neBot_punctured p
    obtain ⟨p', h, h'⟩ := (infinite_of_mem_nhds p
      ((ho p).mem_nhds mem_connectedComponent)).exists_notMem_finset P
    exact ⟨p', h', h⟩
  choose f hf hf' using h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ ho fun p _ =>
    mem_iUnion.2 ⟨p, mem_connectedComponent⟩
  have hU : IsOpen {z : u.carrier × X | z.2 ∈ connectedComponent (u.toFun z.1)} := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [prod_mem_nhds ((ho z.1).mem_nhds mem_connectedComponent)
      (isOpen_connectedComponent.mem_nhds hz)] with z' hz'
    exact connectedComponent_eq hz'.1 ▸ hz'.2
  have hW : ↑P ⊆ (f '' s)ᶜ := by
    rintro _ hp ⟨p, -, rfl⟩
    exact hf p hp
  filter_upwards [(hasBasis_approach u P).mem_of_mem (i := ((f '' s)ᶜ, _))
    ⟨⟨(s.finite_toSet.image f).isClosed.isOpen_compl, hW⟩, hU, fun _ => mem_connectedComponent⟩]
    with q ⟨_, h2, h3⟩
  refine subset_antisymm (iUnion_subset fun p => ?_) (iUnion_subset fun p => ?_)
  · obtain ⟨a, ha⟩ : ∃ a, q.1.toFun p ∈ connectedComponent (u.toFun a) := by
      by_cases hp : p ∈ q.2 '' ((f '' s)ᶜ)ᶜ
      · obtain ⟨a, ha, rfl⟩ := hp
        exact ⟨a, h2 a ha⟩
      · exact (h3 p hp).imp fun a ha => ha.2
    exact connectedComponent_eq ha ▸ subset_iUnion (fun a => connectedComponent (u.toFun a)) a
  · obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hs (mem_univ p))
    have h4 := h2 (f a) (not_not.2 (mem_image_of_mem f ha))
    rw [← connectedComponent_eq hpa, connectedComponent_eq (hf' a), connectedComponent_eq h4]
    exact subset_iUnion (fun p => connectedComponent (q.1.toFun p)) _

end BareCurves
