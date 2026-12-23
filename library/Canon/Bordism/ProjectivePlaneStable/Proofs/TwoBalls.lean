/-
Two disjoint balls in the unit ball of Euclidean space are moved to two others.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.Schoenflies.BallSeparates

/-!
# The disc theorem for one and for two balls in Euclidean space

Positively oriented balls in an open connected set of `ℝⁿ` correspond under a diffeomorphism with
compact support in that set.  For two disjoint balls in the unit ball the second is moved in the
shell outside the round image of the first.

## Main results

* `Manifold.exists_diffeomorph_eqOn_ball`: one ball.
* `Manifold.exists_diffeomorph_eqOn_two_balls`: two balls.
-/

open Set Function Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ}

/-- Two positively oriented balls in an open connected set `W` of `ℝⁿ` correspond on their closed
unit balls under an orientation-preserving diffeomorphism with compact support in `W`. -/
theorem exists_diffeomorph_eqOn_ball {W : Set (EuclideanSpace ℝ (Fin n))} (hWo : IsOpen W)
    (hW : IsPreconnected W) {b b' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b) (hbi : Injective b)
    (hbo : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b) (hbW : range b ⊆ W)
    (hb' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b') (hbi' : Injective b')
    (hbo' : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b')
    (hbW' : range b' ⊆ W) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      (∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ x ∉ K, h x = x) ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) h ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h (b v) = b' v := by
  obtain ⟨h, hho, hK, hbb'⟩ := exists_diffeomorph_eqOn_ball_of_isPreconnected
    (Orientation.euclidean n) hWo hW (fun x _ => BoundarylessManifold.isInteriorPoint)
    hb hbi hbo (fun v => hbW (mem_range_self v)) hb' hbi' hbo' fun v => hbW' (mem_range_self v)
  exact ⟨h, hK, hho _, hbb'⟩

/-- Two disjoint positively oriented balls in the unit ball of `ℝⁿ`, `n ≥ 2`, go to two others,
parameters kept on the closed unit balls, under an orientation-preserving diffeomorphism with
compact support in the unit ball, if the first target ball is round about the origin. -/
theorem exists_diffeomorph_eqOn_two_balls (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {b₁ b₂ b₁' b₂' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hb₁ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b₁) (hi₁ : Injective b₁)
    (ho₁ : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b₁)
    (hb₂ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b₂) (hi₂ : Injective b₂)
    (ho₂ : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b₂)
    (hd : Disjoint (range b₁) (range b₂)) (hr₁ : range b₁ ⊆ ball 0 1) (hr₂ : range b₂ ⊆ ball 0 1)
    (hb₁' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b₁') (hi₁' : Injective b₁')
    (ho₁' : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b₁')
    (hb₂' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b₂') (hi₂' : Injective b₂')
    (ho₂' : (Orientation.euclidean n).Preserves (Orientation.euclidean n) b₂')
    (hd' : Disjoint (range b₁') (range b₂')) (hr₁' : range b₁' ⊆ ball 0 1)
    (hr₂' : range b₂' ⊆ ball 0 1) (him : b₁' '' closedBall 0 1 = closedBall 0 r) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n),
      (∃ K, IsCompact K ∧ K ⊆ ball 0 1 ∧ ∀ x ∉ K, h x = x) ∧
      (Orientation.euclidean n).Preserves (Orientation.euclidean n) h ∧
      (∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h (b₁ v) = b₁' v) ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h (b₂ v) = b₂' v := by
  obtain ⟨g, ⟨K, hK, hKB, hgK⟩, hgo, hg⟩ := exists_diffeomorph_eqOn_ball isOpen_ball
    (convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected hb₁ hi₁ ho₁ hr₁ hb₁' hi₁' ho₁'
    hr₁'
  have hgB : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, g x ∈ ball (0 : EuclideanSpace ℝ _) 1 :=
    fun x hx => by
      by_contra h
      rw [g.injective (hgK (g x) fun h' => h (hKB h'))] at h
      exact h hx
  have hout : ∀ v, g (b₂ v) ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := fun v hv => by
    obtain ⟨u, hu, hue⟩ := him ▸ hv
    exact disjoint_left.1 hd (mem_range_self u) ⟨v, (g.injective ((hg u hu).trans hue)).symm⟩
  have hshell : IsPreconnected
      (ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 r) := by
    have hrk : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    have e : ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ closedBall 0 r =
        {x | r < ‖x‖ ∧ ‖x‖ < 1} := Set.ext fun x => by
      rw [Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
      exact and_comm
    exact e ▸ Schoenflies.isPreconnected_shell hrk hr.le
  obtain ⟨k, ⟨L, hL, hLW, hkL⟩, hko, hk⟩ := exists_diffeomorph_eqOn_ball
    (isOpen_ball.sdiff isClosed_closedBall) hshell (b := g ∘ b₂)
    (fun v => IsLocalDiffeomorphAt.comp (𝓡 n) (EuclideanSpace ℝ (Fin n)) (hb₂ v) (g := g)
      (g.isLocalDiffeomorph (b₂ v))) (g.injective.comp hi₂)
    (hgo.comp ho₂ (g.contMDiff.mdifferentiable (by simp))
      (hb₂.contMDiff.mdifferentiable (by simp)))
    (range_subset_iff.2 fun v => ⟨hgB _ (hr₂ (mem_range_self v)), hout v⟩) hb₂' hi₂' ho₂'
    (range_subset_iff.2 fun v => ⟨hr₂' (mem_range_self v), fun hv => by
      obtain ⟨u, -, hue⟩ := him ▸ hv
      exact disjoint_left.1 hd' (mem_range_self u) ⟨v, hue.symm⟩⟩)
  refine ⟨g.trans k, ⟨K ∪ L, hK.union hL, union_subset hKB fun x hx => (hLW hx).1,
    fun x hx => ?_⟩, hko.comp hgo (k.contMDiff.mdifferentiable (by simp))
      (g.contMDiff.mdifferentiable (by simp)), fun v hv => ?_, hk⟩
  · exact (congrArg k (hgK x fun h => hx (Or.inl h))).trans (hkL x fun h => hx (Or.inr h))
  · refine (congrArg k (hg v hv)).trans (hkL _ fun h => (hLW h).2 ?_)
    exact him ▸ mem_image_of_mem b₁' hv

end Manifold

end
