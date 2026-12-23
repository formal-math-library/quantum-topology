/-
Finitely many ends: the complement of a finite set in a compact surface, and a criterion for
infinitely many ends.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finitely many ends

A space has at most `n` ends, in the sense used here, when outside every compact subset `K`
there are `n` preconnected subsets whose union has a compact complement.

* `FactorizationHomology.Surface.exists_preconnected_of_range_eq_compl_finset`: a space that is
  embedded in a compact surface without boundary as the complement of a finite set `F` has at
  most as many ends as `F` has points: outside a compact subset, take a small disc around each
  point of `F`, without its centre.
* `Metric.not_forall_isCompact_exists_preconnected`: a space `X` with a continuous map `φ` to a
  metric space has not finitely many ends as soon as there are points `c 0, c 1, …` outside the
  image of `φ`, each a limit of points of the image, and a radius `r` such that the balls of
  radius `r` around them are disjoint and the spheres of radius `r` around them have compact
  preimages: among `n + 1` of these balls, one contains no point of any of `n` preconnected
  sets that avoid the spheres.
-/

open Set Metric Topology

universe u

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- Let `e` be an open embedding of a space `X` in a compact surface `N` without boundary,
whose image is the complement of a finite set `F`.  Outside every compact subset `K` of `X`
there are preconnected subsets of `X`, one for each point of `F`, whose union has a compact
complement. -/
theorem exists_preconnected_of_range_eq_compl_finset {X : Type*} [TopologicalSpace X]
    (N : Surface.{u} s) [CompactSpace N] [BoundarylessManifold N.corners N] (F : Finset N)
    {e : X → N} (he : IsOpenEmbedding e) (hrange : range e = (↑F : Set N)ᶜ)
    {K : Set X} (hK : IsCompact K) :
    ∃ C : F → Set X, (∀ p, IsPreconnected (C p)) ∧ (∀ p, Disjoint (C p) K) ∧
      IsCompact (⋃ p, C p)ᶜ := by
  classical
  have hKc : IsClosed (e '' K) := (hK.image he.continuous).isClosed
  have hO : ∀ p : F, IsOpen ((e '' K ∪ ((↑F : Set N) \ {(p : N)}))ᶜ) := fun p =>
    (hKc.union (F.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl
  have hpO : ∀ p : F, (p : N) ∈ (e '' K ∪ ((↑F : Set N) \ {(p : N)}))ᶜ := by
    rintro p (⟨x, -, hx⟩ | ⟨-, hp⟩)
    · have h1 : (p : N) ∈ range e := ⟨x, hx⟩
      rw [hrange] at h1
      exact h1 p.2
    · exact hp rfl
  choose W hW hpW hWO hW' using fun p : F =>
    exists_isOpen_isPreconnected_diff_singleton N (p : N) (hO p) (hpO p)
  have hsub : ∀ p : F, W p \ {(p : N)} ⊆ range e := by
    intro p y hy
    rw [hrange]
    exact fun hyF => hWO p hy.1 (Or.inr ⟨hyF, hy.2⟩)
  refine ⟨fun p => e ⁻¹' (W p \ {(p : N)}), fun p => ?_, fun p => ?_, ?_⟩
  · rw [← he.isInducing.isPreconnected_image, image_preimage_eq_of_subset (hsub p)]
    exact hW' p
  · rw [disjoint_left]
    exact fun x hx hxK => hWO p hx.1 (Or.inl ⟨x, hxK, rfl⟩)
  · have h1 : (⋃ p : F, e ⁻¹' (W p \ {(p : N)}))ᶜ = e ⁻¹' (⋃ p : F, W p)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_sdiff, mem_singleton_iff]
      refine ⟨fun h ⟨p, hp⟩ => h ⟨p, hp, fun hxp => ?_⟩, fun h ⟨p, hp, _⟩ => h ⟨p, hp⟩⟩
      have h2 : e x ∈ range e := mem_range_self x
      rw [hrange, hxp] at h2
      exact h2 p.2
    rw [h1, he.isInducing.isCompact_preimage_iff]
    · exact (isOpen_iUnion hW).isClosed_compl.isCompact
    · rw [hrange]
      exact fun y hy hyF => hy (mem_iUnion.2 ⟨⟨y, hyF⟩, hpW ⟨y, hyF⟩⟩)

end Surface

end FactorizationHomology

/-- Let `φ` be a continuous map from a space `X` to a metric space, and `c 0, c 1, …` points
outside its image, each in the closure of the part of the image in the ball of radius `r`
around it; let these balls be disjoint and the spheres of radius `r` around the points have
compact preimages.  Then for no `n` are there, outside every compact subset of `X`, `n`
preconnected subsets whose union has a compact complement. -/
theorem Metric.not_forall_isCompact_exists_preconnected {X E : Type*} [TopologicalSpace X]
    [MetricSpace E] {φ : X → E} (hφ : Continuous φ) {c : ℕ → E} {r : ℝ}
    (hc : ∀ k, c k ∉ range φ) (hsphere : ∀ k, IsCompact (φ ⁻¹' sphere (c k) r))
    (hdisj : ∀ j k, j ≠ k → Disjoint (ball (c j) r) (ball (c k) r))
    (hacc : ∀ k, c k ∈ closure (ball (c k) r ∩ range φ)) (n : ℕ) :
    ¬ ∀ K : Set X, IsCompact K → ∃ C : Fin n → Set X, (∀ i, IsPreconnected (C i)) ∧
      (∀ i, Disjoint (C i) K) ∧ IsCompact (⋃ i, C i)ᶜ := by
  intro H
  obtain ⟨C, hC, hCK, hcomp⟩ := H (⋃ k : Fin (n + 1), φ ⁻¹' sphere (c k) r)
    (isCompact_iUnion fun k => hsphere k)
  -- a preconnected set off the spheres with a point in a ball lies in that ball
  have key : ∀ (i : Fin n) (k : Fin (n + 1)) (x : X), x ∈ C i → dist (φ x) (c k) < r →
      ∀ y ∈ C i, dist (φ y) (c k) < r := by
    intro i k x hx hxr y hy
    by_contra hyr
    obtain ⟨z, hz, hzr⟩ := (hC i).intermediate_value hx hy
      (hφ.dist continuous_const).continuousOn ⟨hxr.le, not_lt.1 hyr⟩
    exact disjoint_left.1 (hCK i) hz (mem_iUnion.2 ⟨k, hzr⟩)
  -- one of the `n + 1` balls meets none of the `n` sets
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (n + 1), ∀ i, ∀ x ∈ C i, r ≤ dist (φ x) (c k₀) := by
    by_contra hno
    push Not at hno
    choose f x hx hxr using hno
    have hf : Function.Injective f := by
      intro k k' hkk'
      by_contra hne
      have h1 : dist (φ (x k')) (c k) < r :=
        key (f k) k (x k) (hx k) (hxr k) (x k') (hkk' ▸ hx k')
      exact disjoint_left.1 (hdisj k k' fun h => hne (Fin.ext h)) h1 (hxr k')
    have h2 := Fintype.card_le_of_injective f hf
    simp at h2
  -- the part of the image in that ball lies in the image of a compact set
  have h3 : ball (c k₀) r ∩ range φ ⊆ φ '' (⋃ i, C i)ᶜ := by
    rintro _ ⟨hy, x, rfl⟩
    refine ⟨x, fun hx => ?_, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact not_lt.2 (hk₀ i x hi) hy
  obtain ⟨x, -, hx⟩ := closure_minimal h3 (hcomp.image hφ).isClosed (hacc k₀)
  exact hc k₀ ⟨x, hx⟩
