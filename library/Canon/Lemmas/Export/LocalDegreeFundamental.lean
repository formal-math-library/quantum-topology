/-
Classes along a whole compact oriented manifold and the effect of homeomorphisms on them.
-/
import Canon.Lemmas.Export.LocalDegreeSign
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.SingularHomology.ChartBall
import Canon.Lemmas.TopManifold.Basic

/-!
# Classes along a whole compact manifold

On a compact manifold without boundary a family of generators of local homology is the family of
restrictions of exactly one class along the whole manifold, its fundamental class; a map carries
one family to the other exactly when it carries one class to the other.

## Main results

* `Export.exists_class_univ`, `Export.class_univ_unique`: existence and uniqueness of the class.
* `Export.map_class_univ_iff`: a bijective map matches the families exactly when it maps the
  classes to each other.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold

universe u

namespace Export

variable {n : ℕ} [NeZero n] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
  [T2Space N]

/-- Compact subsets of a manifold without boundary have detected top classes. -/
theorem isDetectedAlong_of_charts
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {A : Set M} (hA : IsCompact A) : IsDetectedAlong ℤ n A := by
  refine (vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts ℤ (fun y => ?_) hA).2
  obtain ⟨e, he⟩ := hM y
  let Φ := e.trans (EuclideanHalfSpace.expChart n)
  exact ⟨Φ.source, fun z => Φ z, Φ.open_source, ⟨he, mem_univ _⟩, Φ.isOpenEmbedding_restrict⟩

/-- Classes along a compact manifold with the same restrictions to points are equal. -/
theorem class_univ_unique [CompactSpace M]
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    {z z' : homologyAlong ℤ (univ : Set M) n}
    (h : ∀ x, (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z =
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z') : z = z' :=
  sub_eq_zero.1 (isDetectedAlong_of_charts hM isCompact_univ _ fun x _ => by
    rw [map_sub, sub_eq_zero]
    exact h x)

/-- **Existence of the fundamental class.** A locally consistent family on a compact manifold
without boundary is the family of restrictions of a class along the whole manifold. -/
theorem exists_class_univ [CompactSpace M] {m : ℕ}
    (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (m + 1))), x ∈ e.source)
    {μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) (m + 1)} (hμ : IsLocallyConsistent ℤ (m + 1) μ) :
    ∃ z : homologyAlong ℤ (univ : Set M) (m + 1), ∀ x,
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) (m + 1)).hom z = μ x := by
  obtain ⟨z, hz⟩ := homologyAlong.exists_restrict_eq_of_isCompact
    (fun A hA => isDetectedAlong_of_charts hM hA) isCompact_univ (fun x _ => μ x) (fun x _ => by
      obtain ⟨U, hU, hxU, w, hw⟩ := hμ x
      have := regularSpace_of_charts hM
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      exact ⟨A, hA, hAc, (homologyAlong.restrict ℤ hAU (m + 1)).hom w, fun y hy _ =>
        (homologyAlong.restrict_restrict ℤ _ _ _ _).trans (hw y (hAU hy))⟩)
  exact ⟨z, fun x => hz x (mem_univ x)⟩

omit [NeZero n] [T2Space M] [T2Space N] in
/-- An injective map carries the restriction at `x` of a class along `M` to
the restriction at `f x` of its image along `N`. -/
theorem map_restrict_univ (f : C(M, N)) (hi : Function.Injective f)
    (hm : MapsTo f (univ : Set M)ᶜ (univ : Set N)ᶜ) (z : homologyAlong ℤ (univ : Set M) n) (x : M) :
    (homologyAlong.map ℤ f f.continuous hi x n).hom
        ((homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z) =
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ (f x))) n).hom
        ((relativeHomology.map ℤ f (subset_univ (univ : Set M)ᶜ) (subset_univ (univ : Set N)ᶜ)
          (mapsTo_univ f univ) hm n).hom z) :=
  congrArg (fun φ => φ.hom z) (homologyAlong.restrict_comp_map ℤ f
    (singleton_subset_iff.2 (mem_univ x)) (singleton_subset_iff.2 (mem_univ (f x))) hm
    (fun _ hy h => hy (hi h)) n)

omit [T2Space M] in
/-- **A bijective map matches the orientations exactly when it carries one fundamental class to
the other.** -/
theorem map_class_univ_iff [CompactSpace N]
    (hN : ∀ x : N, ∃ e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), x ∈ e.source)
    (f : C(M, N)) (hi : Function.Injective f) (hs : Function.Surjective f)
    (hm : MapsTo f (univ : Set M)ᶜ (univ : Set N)ᶜ)
    {μ : ∀ x : M, homologyAlong ℤ ({x} : Set M) n}
    {μ' : ∀ x : N, homologyAlong ℤ ({x} : Set N) n} {z : homologyAlong ℤ (univ : Set M) n}
    {z' : homologyAlong ℤ (univ : Set N) n}
    (hz : ∀ x, (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z = μ x)
    (hz' : ∀ x, (homologyAlong.restrict ℤ (singleton_subset_iff.2 (mem_univ x)) n).hom z' = μ' x) :
    (∀ x, (homologyAlong.map ℤ f f.continuous hi x n).hom (μ x) = μ' (f x)) ↔
      (relativeHomology.map ℤ f (subset_univ (univ : Set M)ᶜ) (subset_univ (univ : Set N)ᶜ)
        (mapsTo_univ f univ) hm n).hom z = z' := by
  refine ⟨fun h => class_univ_unique hN fun y => ?_, fun h x => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    rw [hz' (f x), ← h x, ← hz x]
    exact (map_restrict_univ f hi hm z x).symm
  · rw [← hz x, map_restrict_univ f hi hm z x, h, hz']

end Export
