/-
Equivalence of links without arcs is isotopy.
-/
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Knot.IsotopyExtensionManifold

/-!
# Equivalent links without arcs are isotopic links

In a manifold without boundary a smooth isotopy of links extends to an isotopy of the manifold, so
for links without arcs equivalence is smooth isotopy.

## Main results

* `Clasper.Link.equivalent_iff_isotopicB`
-/

open scoped Manifold ContDiff

namespace Clasper.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [SigmaCompactSpace M] {c : ℕ}

/-- **Equivalence is isotopy** for links without arcs in a manifold without boundary. -/
theorem equivalent_iff_isotopicB {P : Fin 0 × Bool → M} (γ γ' : Link I M P c) :
    γ.Equivalent γ' ↔ γ.toLink.IsotopicB γ'.toLink := by
  refine ⟨Equivalent.isotopic_toLink, fun h => ?_⟩
  obtain ⟨ψ, hψ, h1⟩ := h.exists_compactIsotopy
  exact ⟨ψ, hψ.1, hψ.2.1, fun _ e => e.1.elim0, fun i => i.elim0,
    fun j => ⟨Diffeomorph.refl _ _ _, fun _ => rfl, fun s => (h1 j s).symm⟩⟩

end Clasper.Link
