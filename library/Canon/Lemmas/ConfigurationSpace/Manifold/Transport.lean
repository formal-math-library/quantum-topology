import Canon.Lemmas.TopManifold.FiniteHomogeneity

/-!
# Moving finite tuples

In a connected manifold without boundary of dimension at least two, a homeomorphism carries any
tuple of distinct points to any other, label by label.

* `ConfigurationSpace.exists_homeomorph_forall_apply_eq`.
-/

open Set

namespace ConfigurationSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [PreconnectedSpace X]

include E in
/-- A tuple of distinct points is carried to any other one, label by label. -/
theorem exists_homeomorph_forall_apply_eq (hE : 1 < Module.finrank ℝ E) {κ : Type*} [Finite κ]
    {a b : κ → X} (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ h : X ≃ₜ X, ∀ i, h (a i) = b i := by
  classical
  have : Fintype κ := Fintype.ofFinite κ
  suffices h : ∀ s : Finset κ, ∃ h : X ≃ₜ X, ∀ i ∈ s, h (a i) = b i by
    obtain ⟨h, hh⟩ := h Finset.univ
    exact ⟨h, fun i => hh i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨h, hh⟩ := ih
    obtain ⟨g, hg, hgs⟩ := TopManifold.exists_homeomorph_apply_eq_of_finite hE
      (F := b '' s) (s.finite_toSet.image b) (a := h (a i)) (b := b i)
      (fun ⟨j, hj, e⟩ => hi (ha (h.injective ((hh j hj).trans e)) ▸ hj))
      (fun ⟨j, hj, e⟩ => hi (hb e ▸ hj))
    refine ⟨h.trans g, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hg
    · rw [Homeomorph.trans_apply, hh j hj, hgs _ (mem_image_of_mem b hj)]

end ConfigurationSpace
