import Canon.Lemmas.FiniteTypeFoundations.Regluing.Basic

/-!
# The interiors of the pieces of a splitting

The interior of a piece of a two-sided splitting is the piece less the surface.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] {H₁ H₂ : Set M}

/-- An interior point of the first piece is not in the second. -/
theorem notMem_snd_of_mem_interior_fst (h : Manifold3.IsTwoSidedSplitting H₁ H₂) {x : M}
    (hx : x ∈ interior H₁) : x ∉ H₂ := by
  intro hx2
  obtain ⟨c, hc⟩ := exists_isBicollar h
  let z : ↥(H₁ ∩ H₂) := ⟨x, interior_subset hx, hx2⟩
  have hcont : Continuous fun t : ℝ => c (z, t) :=
    hc.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : Tendsto (fun t : ℝ => c (z, t)) (𝓝[>] 0) (𝓝 x) := by
    have := hcont.tendsto 0
    rw [hc.apply_zero z] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := ((h0.eventually (isOpen_interior.mem_nhds hx)).and
    self_mem_nhdsWithin).exists
  exact absurd ((hc.mem_fst_iff z t).1 (interior_subset ht)) (not_le.2 ht')

/-- The interior of the first piece is the piece less the surface. -/
theorem interior_fst_eq (h : Manifold3.IsTwoSidedSplitting H₁ H₂) : interior H₁ = H₁ \ H₂ := by
  refine Subset.antisymm
    (fun x hx => ⟨interior_subset hx, notMem_snd_of_mem_interior_fst h hx⟩) fun x hx => ?_
  refine mem_interior.2 ⟨H₂ᶜ, fun y hy => ?_, h.2.1.isOpen_compl, hx.2⟩
  have := h.2.2.1 ▸ mem_univ y
  exact this.resolve_right hy

end FiniteTypeFoundations.Regluing

end
