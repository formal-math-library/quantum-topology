/-
The representation loci of the two handlebodies and of the surface of a Heegaard splitting are
smooth manifolds in trace coordinates.
-/
import Canon.Lemmas.Casson.HandlebodyGroup
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.HandlebodyCrossing
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.SU2Rep.FreeTraceCharts
import Canon.Lemmas.SU2Rep.StandardGenerators
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.Surface.StandardGroup

/-!
# Trace charts for a Heegaard splitting

For a Heegaard splitting of genus `g` the fundamental groups of the two pieces are free of rank
`g` and that of the surface is the group of the closed surface of genus `g`, so the irreducible
loci of their `SU(2)`-representation spaces are smooth manifolds of dimensions `3 g - 3`,
`3 g - 3` and `6 g - 6` in trace coordinates.

## Main results

* `Manifold3.IsHeegaardSplitting.hasTraceCharts_fst`,
  `Manifold3.IsHeegaardSplitting.hasTraceCharts_snd`,
  `Manifold3.IsHeegaardSplitting.hasTraceCharts_inter`.
-/

namespace Manifold3

open Set

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The irreducible locus of the first handlebody is a smooth manifold of dimension `3 g - 3` in
trace coordinates. -/
theorem hasTraceCharts_fst (h : IsHeegaardSplitting g H₁ H₂) {x : M} (hx : x ∈ H₁) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x, hx⟩) (3 * g - 3) := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  obtain ⟨b⟩ := nonempty_freeGroupBasis_of_homeomorph_handlebody e ⟨x, hx⟩
  exact SU2Rep.hasTraceCharts_of_freeGroupBasis_fin b

/-- The irreducible locus of the second handlebody is a smooth manifold of dimension `3 g - 3` in
trace coordinates. -/
theorem hasTraceCharts_snd (h : IsHeegaardSplitting g H₁ H₂) {x : M} (hx : x ∈ H₂) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x, hx⟩) (3 * g - 3) :=
  h.symm.hasTraceCharts_fst hx

/-- The irreducible locus of the Heegaard surface is a smooth manifold of dimension `6 g - 6` in
trace coordinates. -/
theorem hasTraceCharts_inter (h : IsHeegaardSplitting g H₁ H₂) {x : M} (hx : x ∈ H₁ ∩ H₂) :
    SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₁ ∩ H₂) ⟨x, hx⟩) (6 * g - 6) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨ψ⟩ := Surface.nonempty_fundamentalGroup_standard_mulEquiv g (e ⟨x, hx⟩)
  have hr : Surface.surfaceRelator g = SU2Rep.commutatorProd
      (fun j : Fin g => FreeGroup.of (Sum.inl j : Fin g ⊕ Fin g))
      (fun j : Fin g => FreeGroup.of (Sum.inr j)) g := by
    simp [Surface.surfaceRelator, SU2Rep.commutatorProd, List.take_of_length_le]
  rw [hr] at ψ
  exact ((SU2Rep.isStandardGenerators_presentedGroup g).map_mulEquiv
    ((MulEquiv.ofBijective (FundamentalGroup.map (e : C(_, _)) ⟨x, hx⟩)
      (FundamentalGroup.map_homeomorph_bijective e _)).trans ψ).symm).hasTraceCharts

end IsHeegaardSplitting

end Manifold3
