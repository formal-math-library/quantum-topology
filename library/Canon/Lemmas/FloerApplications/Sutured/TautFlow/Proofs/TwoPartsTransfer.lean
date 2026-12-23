/-
Two odd parts pulled back along embeddings of neighbourhoods of the side.
-/
import Canon.KnotFloer.Proofs.Fibred.TwoParts
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Transfer

/-!
# Two parts pulled back along embeddings

The states of a flow pulled back along an orientation preserving embedding of a neighbourhood of
the side correspond to those of the flow, and links go to links.  So two disjoint odd parts pull
back to two.

## Main results

* `FarFloer.Sutured.TautFlow.hasTwoParts_of_embedding`
-/

noncomputable section

open Set Filter Topology
open Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) M}
  {h s : N → ℝ} {h' s' : M → ℝ}

/-- Two odd parts pull back along an orientation preserving embedding of a neighbourhood of the
side. -/
theorem hasTwoParts_of_embedding [T2Space N] [SigmaCompactSpace N] [Nonempty N]
    (hh : Continuous h) {U : Set N} (hU : IsOpen U) {f : N → M} (hi : InjOn f U)
    (hd : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (ho : ∀ x ∈ U, o.PreservesAt o' f x) (hsub : {x | 0 ≤ h x} ⊆ U)
    (himage : {y | 0 ≤ h' y} = f '' {x | 0 ≤ h x})
    (heq : ∀ᶠ x in 𝓝ˢ {x | 0 ≤ h x}, h' (f x) = h x ∧ s' (f x) = s x)
    (H : HasTwoParts o' h' s') : HasTwoParts o h s := by
  obtain ⟨F, C₁, C₂, ⟨x', hx'⟩, h₁, h₂, hdisj⟩ := H
  obtain ⟨F₀, hst, hsurj, hdom⟩ := exists_sideFlow_of_embedding hh hU hi hd ho hsub himage heq F
  have hlink : ∀ x y, F₀.IsState x → F₀.IsState y → IsLinked F₀ x y →
      IsLinked F (f '' x) (f '' y) := by
    rintro x y hx hy ⟨D, hD, hnn, hne⟩
    rcases hD with hD | hD
    · obtain ⟨D', hD', hnn', hne'⟩ := hdom x y D hx hy hD hnn hne
      exact ⟨D', .inl hD', hnn', hne'⟩
    · obtain ⟨D', hD', hnn', hne'⟩ := hdom y x D hy hx hD hnn hne
      exact ⟨D', .inr hD', hnn', hne'⟩
  have hpull : ∀ C, IsOddPart F C → IsOddPart F₀ {x | F₀.IsState x ∧ f '' x ∈ C} := by
    intro C hC
    refine ⟨fun x hx => hx.1,
      fun x hx y hy hl => ⟨hy, hC.closed _ hx.2 _ (hst y hy).2 (hlink x y hx.1 hy hl)⟩, ?_⟩
    have himg : (f '' ·) '' {x | F₀.IsState x ∧ f '' x ∈ C} = C := by
      refine Subset.antisymm (image_subset_iff.2 fun x hx => hx.2) fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := hsurj y (hC.state y hy)
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hinj : InjOn (f '' ·) {x | F₀.IsState x ∧ f '' x ∈ C} := fun x hx y hy he =>
      (hi.image_eq_image_iff (hst x hx.1).1 (hst y hy.1).1).1 he
    rw [← hinj.ncard_image, himg]
    exact hC.odd
  obtain ⟨x, hx, rfl⟩ := hsurj x' hx'.1
  refine ⟨F₀, _, _, ⟨x, hx, fun y D hy hD hnn q hq => by_contra fun hne => ?_⟩, hpull C₁ h₁,
    hpull C₂ h₂, disjoint_left.2 fun y hy hy' => disjoint_left.1 hdisj hy.2 hy'.2⟩
  exact not_isLinked_of_isIsolated hx' (hst y hy).2 (hlink x y hx hy ⟨D, hD, hnn, q, hq, hne⟩)

end FarFloer.Sutured.TautFlow

end
