/-
The zeros in the discs of nearby fibres.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreSum

/-!
# Zeros in nearby fibres

Near each point of a disc in a fibre let thick curves tend to the zeros of a holomorphic function of
two variables, and let there be no zeros on the boundary of the disc. Then the integrals of the
thick curves over the discs in nearby fibres are in the end the number of zeros in the disc.

## Main result

* `EmbeddedContact.exists_eventually_prod_setIntegral_eq_sum`
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {x w : ℂ} {r : ℝ} {N : ℂ → ℕ∞}

/-- **The integrals over the discs in nearby fibres** count the zeros in the disc, if there are none
on its boundary. -/
theorem exists_eventually_prod_setIntegral_eq_sum (hW : IsOpen W)
    (hτ : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0)
    (hf : ∀ z ∈ closedBall w r, ∃ V ⊆ W, ∃ f, IsOpen V ∧ (x, z) ∈ V ∧ TendstoZeros V Z τ f ∧
      ∀ v, (x, v) ∈ V → N v = analyticOrderAt (fun v => f (x, v)) v)
    (hS : ∀ z ∈ sphere w r, N z = 0) :
    (∀ z ∈ closedBall w r, N z ≠ ⊤) ∧ ∃ A : Finset ℂ, (∀ z, z ∈ A ↔ z ∈ ball w r ∧ N z ≠ 0) ∧
      ∀ᶠ p in atTop ×ˢ 𝓝 x, ∫ z in ball w r, τ p.1 (p.2, z) ![(0, 1), (0, I)] =
        ∑ z ∈ A, ((N z).toNat : ℝ) := by
  obtain ⟨hN, A, hA, hAn⟩ := exists_eventually_setIntegral_eq_sum
    (hτ.mono fun n hn => ⟨hn.1.continuousOn, hn.2.2⟩) hf hS
  refine ⟨hN, A, hA, ?_⟩
  -- near the boundary the thick curves vanish
  have h1 : ∀ᶠ q : (ℕ × ℂ) × ℂ in (atTop ×ˢ 𝓝 x) ×ˢ 𝓝ˢ (sphere w r),
      τ q.1.1 (q.1.2, q.2) = 0 := by
    refine (isCompact_sphere w r).mem_prod_nhdsSet_of_forall fun z hz => ?_
    obtain ⟨V, hVW, f, hV, hzV, hfV, hfN⟩ := hf z (sphere_subset_closedBall hz)
    have h2 : f (x, z) ≠ 0 := ((hfV.analyticOnNhd _ hzV).comp₂ (f := fun _ : ℂ => x)
      analyticAt_const analyticAt_id).analyticOrderAt_eq_zero.1 ((hfN z hzV).symm.trans (hS z hz))
    obtain ⟨δ, hδ, h3⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (hV.mem_nhds hzV)
      ((hfV.analyticOnNhd _ hzV).continuousAt.eventually_ne h2))
    have h4 := (hfV.eventually_notMem _ (isCompact_closedBall (x, z) δ) (fun p hp => (h3 hp).1)
      fun p hp => (h3 hp).2).and hτ
    filter_upwards [(h4.prod_mk (ball_mem_nhds x hδ)).prod_mk (ball_mem_nhds z hδ)] with q hq
    have h5 : (q.1.2, q.2) ∈ closedBall (x, z) δ := by
      rw [← closedBall_prod_same]
      exact ⟨ball_subset_closedBall hq.1.2, ball_subset_closedBall hq.2⟩
    exact hq.1.1.2.2.2 _ ⟨hVW (h3 h5).1, hq.1.1.1 _ h5⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, h1⟩ := eventually_prod_iff.1 h1
  obtain ⟨U, hU, hSU, hUp⟩ := eventually_nhdsSet_iff_exists.1 hp₂
  obtain ⟨r', hr', h2⟩ := ((isCompact_closedBall w r).diff hU).exists_forall_le' (a := -r)
    (f := fun z => -dist z w) (by fun_prop) fun z hz => neg_lt_neg (lt_of_le_of_ne hz.1 fun h =>
      hz.2 (hSU h))
  -- the integrals do not change
  have h3 : ∀ᶠ y in 𝓝 x, ∀ z ∈ closedBall w r, (y, z) ∈ W :=
    (isCompact_closedBall w r).eventually_forall_of_forall_eventually fun z hz => by
      obtain ⟨V, hVW, f, hV, hzV, -⟩ := hf z hz
      exact hW.mem_nhds (hVW hzV)
  obtain ⟨q₁, hq₁, q₂, hq₂, h4⟩ := eventually_prod_iff.1 hp₁
  obtain ⟨δ, hδ, h5⟩ := nhds_basis_ball.eventually_iff.1 (h3.and hq₂)
  filter_upwards [((hτ.and (hAn.and hq₁))).prod_mk (ball_mem_nhds x hδ)] with p hp
  obtain ⟨⟨hpτ, hpA, hpq⟩, hpx⟩ := hp
  rw [← hpA]
  have hsub {q : ℂ × ℂ} (hq : q ∈ ball x δ ×ˢ ball w r) : q ∈ W :=
    (h5 hq.1).1 _ (ball_subset_closedBall hq.2)
  refine setIntegral_ball_fibre_eq (r' := (r - r') / 2) (by linarith) (hpτ.1.mono fun q => hsub)
    (fun q hq => hpτ.2.1 q (hsub hq)) (fun q hq hqr => ?_) hpx (mem_ball_self hδ)
  have h6 : q.2 ∈ U := by_contra fun h6 => by
    linarith [h2 q.2 ⟨ball_subset_closedBall hq.2, h6⟩]
  exact h1 (h4 hpq (h5 hq.1).2) (hUp _ h6)

end EmbeddedContact
