import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Limit groups along ultrafilters

For an ultrafilter on `ℕ`, a sequence of isometries of `H³` of bounded displacement has a limit
isometry. A group is a limit of a sequence of groups along the ultrafilter when it consists of
these limits and the groups have no small elements at any point.

## Main definitions

* `Hyperbolic.IsLimitGroup`: the limit of a sequence of groups along an ultrafilter.

## Main results

* `Hyperbolic.exists_tendsto_isometry`: limits of isometries of bounded displacement.
* `Hyperbolic.IsLimitGroup.eventually_eq`: two sequences with the same limit eventually agree.
* `Hyperbolic.IsLimitGroup.eventually_commute`: commuting limits come from commuting elements.
-/

noncomputable section

open Filter Topology Metric Set

namespace Hyperbolic

variable {𝒰 : Ultrafilter ℕ}

/-- An isometry near a point, applied near another point, tends to the value of the limit. -/
theorem tendsto_apply_of_tendsto {α : Type*} {l : Filter α}
    {δ : α → UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : UpperHalfSpace → UpperHalfSpace}
    (h : ∀ p, Tendsto (fun n => δ n p) l (𝓝 (g p))) (p : UpperHalfSpace) :
    Tendsto (fun x : α × UpperHalfSpace => δ x.1 x.2) (l ×ˢ 𝓝 p) (𝓝 (g p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun x => dist_nonneg)
    (fun x => (dist_triangle _ (δ x.1 p) _).trans_eq (by rw [IsometryEquiv.dist_eq])) ?_
  have h₁ : Tendsto (fun x : α × UpperHalfSpace => dist x.2 p) (l ×ˢ 𝓝 p) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 tendsto_id).comp tendsto_snd
  have h₂ : Tendsto (fun x : α × UpperHalfSpace => dist (δ x.1 p) (g p)) (l ×ˢ 𝓝 p) (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero.1 (h p)).comp tendsto_fst
  simpa using h₁.add h₂

/-- Composites of converging isometries converge to the composite. -/
theorem tendsto_mul_apply {α : Type*} {l : Filter α}
    {δ ε : α → UpperHalfSpace ≃ᵢ UpperHalfSpace} {g h : UpperHalfSpace → UpperHalfSpace}
    (hδ : ∀ p, Tendsto (fun n => δ n p) l (𝓝 (g p)))
    (hε : ∀ p, Tendsto (fun n => ε n p) l (𝓝 (h p))) (p : UpperHalfSpace) :
    Tendsto (fun n => (δ n * ε n) p) l (𝓝 (g (h p))) :=
  (tendsto_apply_of_tendsto hδ (h p)).comp (tendsto_id.prodMk (hε p))

/-- Inverses of converging isometries converge to the inverse. -/
theorem tendsto_inv_apply {α : Type*} {l : Filter α}
    {δ : α → UpperHalfSpace ≃ᵢ UpperHalfSpace} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, Tendsto (fun n => δ n p) l (𝓝 (g p))) (p : UpperHalfSpace) :
    Tendsto (fun n => (δ n)⁻¹ p) l (𝓝 (g⁻¹ p)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine (tendsto_congr fun n => ?_).2 (tendsto_iff_dist_tendsto_zero.1 (h (g⁻¹ p)))
  rw [← (δ n).dist_eq, IsometryEquiv.apply_inv_self, IsometryEquiv.apply_inv_self, dist_comm]

/-- A sequence of isometries of bounded displacement has a limit isometry along an ultrafilter. -/
theorem exists_tendsto_isometry {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace} {o : UpperHalfSpace}
    {C : ℝ} (hC : ∀ᶠ n in 𝒰, dist (δ n o) o ≤ C) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p)) := by
  have key : ∀ (ε : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace), (∀ᶠ n in 𝒰, dist (ε n o) o ≤ C) →
      ∀ p, ∃ q, Tendsto (fun n => ε n p) 𝒰 (𝓝 q) := fun ε hε p => by
    have hmem : ∀ᶠ n in 𝒰, ε n p ∈ closedBall o (dist p o + C) := hε.mono fun n hn =>
      mem_closedBall.2 ((dist_triangle _ (ε n o) _).trans
        (add_le_add (IsometryEquiv.dist_eq _ _ _).le hn))
    obtain ⟨q, -, hq⟩ := (isCompact_closedBall o (dist p o + C)).ultrafilter_le_nhds
      (𝒰.map fun n => ε n p) (le_principal_iff.2 hmem)
    exact ⟨q, hq⟩
  choose f hf using key δ hC
  choose f' hf' using key (fun n => (δ n)⁻¹) (hC.mono fun n hn => by
    rwa [← (δ n).dist_eq, IsometryEquiv.apply_inv_self, dist_comm])
  have hd : ∀ p q, dist (f p) (f q) = dist p q := fun p q =>
    tendsto_nhds_unique ((hf p).dist (hf q))
      ((tendsto_congr fun n => ((δ n).dist_eq p q)).2 tendsto_const_nhds)
  have hr : ∀ p, f (f' p) = p := fun p => by
    refine tendsto_nhds_unique (tendsto_mul_apply (g := f) (h := f') hf hf' p) ?_
    simp
  exact ⟨IsometryEquiv.mk' f f' hr (Isometry.of_dist_eq hd), hf⟩

/-- The group `G` is the limit of the groups `Γ n` along the ultrafilter: it consists of the
limits of their elements, and at every point they have no small elements. -/
def IsLimitGroup (𝒰 : Ultrafilter ℕ) (Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  (∀ g ∈ G, ∃ δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ᶠ n in 𝒰, δ n ∈ Γ n) ∧
      ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p))) ∧
    (∀ (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ᶠ n in 𝒰, δ n ∈ Γ n) → (∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p))) → g ∈ G) ∧
    ∀ p, ∃ c > 0, ∀ᶠ n in 𝒰, ∀ δ ∈ Γ n, δ ≠ 1 → c ≤ dist (δ p) p

namespace IsLimitGroup

variable {Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : IsLimitGroup 𝒰 Γ G)

include h

/-- Elements of bounded displacement have a limit in the limit group. -/
theorem exists_mem_tendsto {δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace} {o : UpperHalfSpace} {C : ℝ}
    (hδ : ∀ᶠ n in 𝒰, δ n ∈ Γ n) (hC : ∀ᶠ n in 𝒰, dist (δ n o) o ≤ C) :
    ∃ g ∈ G, ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p)) := by
  obtain ⟨g, hg⟩ := exists_tendsto_isometry hC
  exact ⟨g, h.2.1 δ g hδ hg, hg⟩

/-- Two sequences of elements with the same limit eventually agree. -/
theorem eventually_eq {δ ε : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : ∀ᶠ n in 𝒰, δ n ∈ Γ n)
    (hε : ∀ᶠ n in 𝒰, ε n ∈ Γ n) (hδg : ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p)))
    (hεg : ∀ p, Tendsto (fun n => ε n p) 𝒰 (𝓝 (g p))) : ∀ᶠ n in 𝒰, δ n = ε n := by
  obtain ⟨c, hc, hcn⟩ := h.2.2 (UpperHalfSpace.mk 0 1 one_pos)
  have hq := tendsto_mul_apply (g := ⇑g⁻¹) (h := g) (tendsto_inv_apply hδg) hεg
    (UpperHalfSpace.mk 0 1 one_pos)
  rw [IsometryEquiv.inv_apply_self] at hq
  filter_upwards [hδ, hε, hcn, hq (ball_mem_nhds _ hc)] with n h₁ h₂ h₃ h₄
  by_contra hne
  exact (h₃ _ ((Γ n).mul_mem ((Γ n).inv_mem h₁) h₂) fun he => hne (inv_mul_eq_one.1 he)).not_gt
    (mem_ball.1 h₄)

/-- Sequences with commuting limits eventually commute. -/
theorem eventually_commute {δ ε : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g k : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : ∀ᶠ n in 𝒰, δ n ∈ Γ n)
    (hε : ∀ᶠ n in 𝒰, ε n ∈ Γ n) (hδg : ∀ p, Tendsto (fun n => δ n p) 𝒰 (𝓝 (g p)))
    (hεk : ∀ p, Tendsto (fun n => ε n p) 𝒰 (𝓝 (k p))) (hgk : Commute g k) :
    ∀ᶠ n in 𝒰, Commute (δ n) (ε n) :=
  h.eventually_eq (δ := fun n => δ n * ε n) (ε := fun n => ε n * δ n) (g := g * k)
    (hδ.and hε |>.mono fun n hn => (Γ n).mul_mem hn.1 hn.2)
    (hδ.and hε |>.mono fun n hn => (Γ n).mul_mem hn.2 hn.1)
    (fun p => tendsto_mul_apply hδg hεk p)
    fun p => by rw [hgk.eq]; exact tendsto_mul_apply hεk hδg p

end IsLimitGroup

end Hyperbolic

end
