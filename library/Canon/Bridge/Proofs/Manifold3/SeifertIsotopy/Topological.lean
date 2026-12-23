/-
Level-preserving isotopies as isotopies through the group of all homeomorphisms.
-/
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Topology.IsotopyClasses

/-!
# Topological isotopies

An isotopy given by a level-preserving homeomorphism of the cylinder is an isotopy through all
homeomorphisms.

## Main results

* `Manifold3.SeifertIsotopy.isotopicThrough_of_areIsotopic`
-/

open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- Isotopic homeomorphisms are isotopic through the group of all homeomorphisms. -/
theorem isotopicThrough_of_areIsotopic {f g : X ≃ₜ X} (h : Canon.AreIsotopic f g) :
    Homeomorph.IsotopicThrough ⊤ f g := by
  obtain ⟨F, hfst, h0, h1⟩ := h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => (F p).2, by fun_prop⟩,
    fun x => by simp [h0], fun x => by simp [h1], fun t => ?_⟩
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by rw [← hfst (F.symm p), F.apply_symm_apply]
  refine ⟨⟨⟨fun x => (F (t, x)).2, fun x => (F.symm (t, x)).2, fun x => ?_, fun x => ?_⟩,
    by fun_prop, by fun_prop⟩, Subgroup.mem_top _, fun _ => rfl⟩
  · have : F (t, x) = (t, (F (t, x)).2) := Prod.ext (hfst _) rfl
    dsimp only
    rw [← this, F.symm_apply_apply]
  · have : F.symm (t, x) = (t, (F.symm (t, x)).2) := Prod.ext (hsymm _) rfl
    dsimp only
    rw [← this, F.apply_symm_apply]

end Manifold3.SeifertIsotopy
