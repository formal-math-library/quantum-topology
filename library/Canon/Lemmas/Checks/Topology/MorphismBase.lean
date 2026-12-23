/-
The map of bases of a morphism of principal bundles.
-/
import Canon.Lemmas.Topology.ClassifyingMap

/-!
# Classifying maps and morphisms of bundles

A morphism from a principal bundle into a universal one has exactly one map of bases, and this map
is a classifying map.

## Main results

* `Checks.ClassifyingMap.existsUnique_apply_proj`: the map of bases exists and is unique.
* `Checks.ClassifyingMap.isClassifyingMap_of_apply_proj`: it is a classifying map.
-/

namespace Checks.ClassifyingMap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG} {E M : Type*}
  [TopologicalSpace E] [TopologicalSpace M] [MulAction G E] {p : E → M}

/-- **A morphism of bundles determines its map of bases.** -/
theorem existsUnique_apply_proj (h : IsUniversalPrincipalBundle G π) (hp : IsPrincipalBundle G p)
    (f : C(E, EG)) (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) :
    ∃! γ : C(M, BG), ∀ e : E, π (f e) = γ (p e) := by
  obtain ⟨γ, hγ⟩ := hp.exists_continuousMap_apply_proj (.of_isUniversalPrincipalBundle h) f hf
  refine ⟨γ, fun e => (hγ e).symm, fun γ' hγ' => ContinuousMap.ext fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hp.surjective x
  rw [← hγ' e, hγ e]

/-- The map of bases of a morphism into a universal bundle is a classifying map. -/
theorem isClassifyingMap_of_apply_proj (h : IsUniversalPrincipalBundle G π)
    (hp : IsPrincipalBundle G p) {f : C(E, EG)} (hf : ∀ (g : G) (e : E), f (g • e) = g • f e)
    {γ : C(M, BG)} (hγ : ∀ e : E, π (f e) = γ (p e)) :
    IsPrincipalBundle.IsClassifyingMap G π p γ :=
  ⟨h, hp, f, hf, hγ⟩

end Checks.ClassifyingMap
