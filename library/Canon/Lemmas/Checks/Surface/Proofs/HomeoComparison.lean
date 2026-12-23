/-
Smooth and topological mapping classes of compact surfaces with boundary and marked points.
-/
import Canon.Lemmas.Checks.Surface.Proofs.BorderedSmoothing
import Canon.Lemmas.Checks.Surface.Proofs.MarkedIsotopy

/-!
# Mapping classes of diffeomorphisms and of homeomorphisms

On a compact connected oriented surface, with or without boundary and marked points, the mapping
classes of diffeomorphisms are those of homeomorphisms: every homeomorphism is isotopic to a
diffeomorphism, and isotopic diffeomorphisms are smoothly isotopic.

## Main results

* `Checks.HomeoComparison.bijective_toHomeoMod`.
-/

open Set Function Topology Surface Published.Links.PseudoAnosov
open scoped Manifold ContDiff

noncomputable section

namespace Checks.HomeoComparison

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {P : Set S} {g b : ℕ}

/-- **Smooth and topological mapping classes are the same** on every compact connected oriented
surface with finitely many marked points inside. -/
theorem bijective_toHomeoMod (hS : IsOfType S g b 0) (hP : P.Finite)
    (hPi : P ⊆ (𝓡∂ 2).interior S) : Bijective (Mod.toHomeoMod o P) := by
  have := hS.t2Space
  have := hS.compactSpace
  refine ⟨(injective_iff_map_eq_one _).2 fun c hc => ?_,
    BorderedSmoothing.surjective_toHomeoMod hP fun p hp => hPi hp⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective c
  exact (Mod.mk_eq_mk_iff (g := 1)).2 (MarkedIsotopy.smoothIsotopicThrough_one_of_isotopic hS hP hPi
    f.2 (((HomeoMod.mk_eq_mk_iff (g := 1)).1 hc).of_le fun _ hm => hm.2))

end Checks.HomeoComparison

end
