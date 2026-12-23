/-
The sign of two maps glued along a common part of their domains.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing

/-!
# Orientations of glued maps

Two maps on closed parts of a connected open set that agree where the parts meet, with values
apart elsewhere, fit together to a continuous injective map.  So one preserves the orientation
inside its part exactly when the other does inside the other part.  Two charts of a boundary on
the two sides of a common face are compared in this way, after a homeomorphism of the target that
puts their values on opposite sides.

## Main results

* `Canon.isTopologicallyOrientationPreservingAt_iff_of_glue`: the two signs agree.
-/

open Set Filter Topology
open scoped Manifold

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M] {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]
  {o : ManifoldOrientation (𝓡 n) M} {o' : ManifoldOrientation (𝓡 n) N}

/-- Maps on two closed parts of a connected open set that fit together injectively preserve the
orientation inside their parts together. -/
theorem isTopologicallyOrientationPreservingAt_iff_of_glue {U A B : Set M} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hA : IsClosed A) (hB : IsClosed B) (hUAB : U ⊆ A ∪ B) {f g : M → N}
    (hf : ContinuousOn f (A ∩ U)) (hg : ContinuousOn g (B ∩ U)) (hfi : InjOn f (A ∩ U))
    (hgi : InjOn g (B ∩ U)) (heq : EqOn f g (A ∩ B ∩ U))
    (hne : ∀ x ∈ A ∩ U, ∀ y ∈ B ∩ U, f x = g y → x = y) {a b : M} (ha : a ∈ interior A ∩ U)
    (hb : b ∈ interior B ∩ U) :
    IsTopologicallyOrientationPreservingAt o o' f a ↔
      IsTopologicallyOrientationPreservingAt o o' g b := by
  classical
  set F := A.piecewise f g
  have hFA : EqOn F f A := piecewise_eqOn A f g
  have hFB : ∀ x ∈ B ∩ U, F x = g x := fun x hx => by
    by_cases h : x ∈ A
    · rw [hFA h, heq ⟨⟨h, hx.1⟩, hx.2⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hside : ∀ x ∈ U, x ∉ A → x ∈ B := fun x hx h => (hUAB hx).resolve_left h
  have hFc : ContinuousOn F U := fun x hx => by
    have h1 : ContinuousWithinAt F (A ∩ U) x := if h : x ∈ A
      then (hf x ⟨h, hx⟩).congr (fun y hy => hFA hy.1) (hFA h)
      else continuousWithinAt_of_notMem_closure fun hc =>
        h (hA.closure_subset (closure_mono inter_subset_left hc))
    have h2 : ContinuousWithinAt F (B ∩ U) x := if h : x ∈ B
      then (hg x ⟨h, hx⟩).congr (fun y hy => hFB y hy) (hFB x ⟨h, hx⟩)
      else continuousWithinAt_of_notMem_closure fun hc =>
        h (hB.closure_subset (closure_mono inter_subset_left hc))
    exact (h1.union h2).mono fun y hy => (hUAB hy).imp (⟨·, hy⟩) (⟨·, hy⟩)
  have hFi : InjOn F U := fun x hx y hy h => by
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · exact hfi ⟨hxA, hx⟩ ⟨hyA, hy⟩ (by rwa [hFA hxA, hFA hyA] at h)
    · exact hne x ⟨hxA, hx⟩ y ⟨hside y hy hyA, hy⟩
        (by rwa [hFA hxA, hFB y ⟨hside y hy hyA, hy⟩] at h)
    · exact (hne y ⟨hyA, hy⟩ x ⟨hside x hx hxA, hx⟩
        (by rwa [hFA hyA, hFB x ⟨hside x hx hxA, hx⟩, eq_comm] at h)).symm
    · exact hgi ⟨hside x hx hxA, hx⟩ ⟨hside y hy hyA, hy⟩
        (by rwa [hFB x ⟨hside x hx hxA, hx⟩, hFB y ⟨hside y hy hyA, hy⟩] at h)
  have hFa : F =ᶠ[𝓝 a] f :=
    eventually_of_mem (isOpen_interior.mem_nhds ha.1) fun y hy => hFA (interior_subset hy)
  have hFb : F =ᶠ[𝓝 b] g :=
    eventually_of_mem ((isOpen_interior.inter hU).mem_nhds hb)
      fun y hy => hFB y ⟨interior_subset hy.1, hy.2⟩
  exact ⟨fun h => ((h.congr hFa.symm).of_isPreconnected hU hUc hFc hFi ha.2 hb.2).congr hFb,
    fun h => ((h.congr hFb.symm).of_isPreconnected hU hUc hFc hFi hb.2 ha.2).congr hFa⟩

end Canon
