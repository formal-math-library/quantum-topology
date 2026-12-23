/-
The zeros in a disc in a fibre, for thick curves that tend near each point to the zeros of some
holomorphic function.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FibreZeros

/-!
# Zeros in the fibres of local functions

Near each point of a disc in a fibre let thick curves tend to the zeros of a holomorphic function of
two variables. If there are no zeros on the boundary of the disc, there are finitely many in it, and
in the end the integral of the thick curves over the disc is their number, with multiplicities.

## Main result

* `EmbeddedContact.exists_eventually_setIntegral_eq_sum`
-/

open Complex Filter MeasureTheory Metric Set Topology

noncomputable section

namespace EmbeddedContact

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {x w : ℂ} {r : ℝ} {N : ℂ → ℕ∞}

/-- Subsequences tend to the same zeros. -/
theorem TendstoZeros.comp_tendsto {f : ℂ × ℂ → ℂ} (h : TendstoZeros W Z τ f) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) :
    TendstoZeros W (fun n => Z (φ n)) (fun n => τ (φ n)) f where
  analyticOnNhd := h.analyticOnNhd
  frequently_ne := h.frequently_ne
  eventually_notMem K hK hKW hf := hφ.eventually (h.eventually_notMem K hK hKW hf)
  eventually_eq D m hD hDW hm := hφ.eventually (h.eventually_eq D m hD hDW hm)

/-- The integrals over a disc in a fibre count the zeros in the disc, if there are none on its
boundary. -/
theorem exists_eventually_setIntegral_eq_sum
    (hτ : ∀ᶠ n in atTop, ContinuousOn (τ n) W ∧ ∀ p ∈ W \ Z n, τ n p = 0)
    (hf : ∀ z ∈ closedBall w r, ∃ V ⊆ W, ∃ f, IsOpen V ∧ (x, z) ∈ V ∧ TendstoZeros V Z τ f ∧
      ∀ v, (x, v) ∈ V → N v = analyticOrderAt (fun v => f (x, v)) v)
    (hS : ∀ z ∈ sphere w r, N z = 0) :
    (∀ z ∈ closedBall w r, N z ≠ ⊤) ∧ ∃ A : Finset ℂ, (∀ z, z ∈ A ↔ z ∈ ball w r ∧ N z ≠ 0) ∧
      ∀ᶠ n in atTop, ∫ z in ball w r, τ n (x, z) ![(0, 1), (0, I)] =
        ∑ z ∈ A, ((N z).toNat : ℝ) := by
  classical
  choose! V hVW f hV hxV hfV hfN using hf
  have hfa (z : ℂ) (hz : z ∈ closedBall w r) (v : ℂ) (hv : (x, v) ∈ V z) :
      AnalyticAt ℂ (fun v => f z (x, v)) v :=
    ((hfV z hz).analyticOnNhd _ hv).comp₂ analyticAt_const analyticAt_id
  have hVe (z : ℂ) (hz : z ∈ closedBall w r) : ∀ᶠ v in 𝓝 z, (x, v) ∈ V z :=
    ((hV z hz).preimage (Continuous.prodMk_right x)).eventually_mem (hxV z hz)
  have hNz (z : ℂ) (hz : z ∈ closedBall w r) : N z = analyticOrderAt (fun v => f z (x, v)) z :=
    hfN z hz z (hxV z hz)
  -- the zeros are isolated
  have hiso' (z : ℂ) (hz : z ∈ closedBall w r) (h0 : N z ≠ ⊤) :
      ∀ᶠ v in 𝓝[≠] z, f z (x, v) ≠ 0 ∧ N v = 0 := by
    have h1 := (hfa z hz z (hxV z hz)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      fun h1 => h0 ((hNz z hz).trans (analyticOrderAt_eq_top.2 h1))
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hVe z hz)] with v h2 h3
    exact ⟨h2, (hfN z hz v h3).trans ((hfa z hz v h3).analyticOrderAt_eq_zero.2 h2)⟩
  have hN (z : ℂ) (hz : z ∈ closedBall w r) : N z ≠ ⊤ := by
    have h1 : ContinuousOn (fun z => decide (N z = ⊤)) (closedBall w r) := fun z hz => by
      refine (ContinuousAt.congr (f := fun _ => decide (N z = ⊤)) continuousAt_const
        ?_).continuousWithinAt
      by_cases h0 : N z = ⊤
      · filter_upwards [hVe z hz, (analyticOrderAt_eq_top.1
          ((hNz z hz).symm.trans h0)).eventually_nhds] with v h2 h3
        rw [h0, hfN z hz v h2, analyticOrderAt_eq_top.2 h3]
      · filter_upwards [eventually_nhdsWithin_iff.1 (hiso' z hz h0)] with v h2
        rcases eq_or_ne v z with rfl | h3
        · rfl
        · simp [(h2 h3).2, h0]
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := w)).2
      (dist_nonneg.trans (mem_closedBall.1 hz))
    have h2 := (convex_closedBall w r).isPreconnected.constant h1 hz (sphere_subset_closedBall hv)
    simpa [hS v hv] using h2
  refine ⟨hN, ?_⟩
  have hiso (z : ℂ) (hz : z ∈ closedBall w r) := hiso' z hz (hN z hz)
  obtain ⟨A, hA⟩ : ∃ A : Finset ℂ, ∀ z, z ∈ A ↔ z ∈ closedBall w r ∧ N z ≠ 0 := by
    have h1 : {z ∈ closedBall w r | N z ≠ 0}.Finite := by
      by_contra hinf
      obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
        (isCompact_closedBall w r) (sep_subset _ _)
      exact accPt_iff_frequently_nhdsNE.1 hacc ((hiso z hz).mono fun v hv hv' => hv'.2 hv.2)
    exact ⟨h1.toFinset, fun z => h1.mem_toFinset⟩
  have hAB {a : ℂ} (ha : a ∈ A) : a ∈ ball w r :=
    mem_ball.2 (lt_of_le_of_ne ((hA a).1 ha).1 fun h1 => ((hA a).1 ha).2 (hS a h1))
  refine ⟨A, fun z => ⟨fun hz => ⟨hAB hz, ((hA z).1 hz).2⟩, fun hz =>
    (hA z).2 ⟨ball_subset_closedBall hz.1, hz.2⟩⟩, ?_⟩
  -- small discs about the zeros
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hsub {a : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 a) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, closedBall a ρ ⊆ U :=
    (eventually_closedBall_subset hU).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℝ, (∀ a ∈ A, closedBall a ρ ⊆ ball w r ∧
      (∀ v ∈ closedBall a ρ, (x, v) ∈ V a ∧ (v ≠ a → f a (x, v) ≠ 0)) ∧
        ∀ b ∈ A, a ≠ b → Disjoint (ball a ρ) (ball b ρ)) ∧ 0 < ρ := by
    refine (((eventually_all_finset A).2 fun a ha => ?_).and hpos).exists
    have haw := ((hA a).1 ha).1
    refine (hsub (isOpen_ball.mem_nhds (hAB ha))).and (.and ?_ ?_)
    · exact hsub ((hVe a haw).and ((eventually_nhdsWithin_iff.1 (hiso a haw)).mono
        fun v hv h => (hv h).1))
    · refine (eventually_all_finset A).2 fun b hb => ?_
      rcases eq_or_ne a b with hab | hab
      · exact .of_forall fun ρ hρ => absurd hab hρ
      · filter_upwards [(gt_mem_nhds (half_pos (dist_pos.2 hab))).filter_mono nhdsWithin_le_nhds]
          with ρ hρ _
        exact ball_disjoint_ball (by linarith)
  have hD (a : ℂ) (ha : a ∈ A) : ∀ᶠ n in atTop,
      ∫ z in ball a ρ, τ n (x, z) ![(0, 1), (0, I)] = (N a).toNat := by
    obtain ⟨haw, haN⟩ := (hA a).1 ha
    obtain ⟨-, h1, -⟩ := hρ a ha
    obtain ⟨m, hm⟩ := eventually_atTop.1 hτ
    obtain ⟨B, hB, hBn⟩ :=
      ((hfV a haw).comp_tendsto (tendsto_add_atTop_nat m)).eventually_setIntegral_fibre_eq
        (fun n => ⟨(hm (n + m) le_add_self).1.mono (hVW a haw), fun p hp =>
          (hm (n + m) le_add_self).2 p ⟨hVW a haw hp.1, hp.2⟩⟩) hρ0 (fun v hv => (h1 v hv).1)
            fun v hv => (h1 v (sphere_subset_closedBall hv)).2 (ne_of_mem_sphere hv hρ0.ne')
    have h2 : f a (x, a) = 0 := by
      by_contra h2
      exact haN ((hfN a haw a (hxV a haw)).trans
        ((hfa a haw a (hxV a haw)).analyticOrderAt_eq_zero.2 h2))
    have h3 : B = {a} := by
      ext v
      rw [hB, Finset.mem_singleton]
      refine ⟨fun hv => not_not.1 fun h4 => (h1 v (ball_subset_closedBall hv.1)).2 h4 hv.2, ?_⟩
      rintro rfl
      exact ⟨mem_ball_self hρ0, h2⟩
    rw [← map_add_atTop_eq_nat m, eventually_map]
    simpa only [h3, Finset.sum_singleton, ← hfN a haw a (hxV a haw)] using hBn
  have hK : ∀ᶠ n in atTop, ∀ z ∈ closedBall w r \ ⋃ a ∈ A, ball a ρ, (x, z) ∉ Z n := by
    have h1 : IsCompact (closedBall w r \ ⋃ a ∈ A, ball a ρ) :=
      (isCompact_closedBall w r).diff (isOpen_biUnion fun _ _ => isOpen_ball)
    have h2 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝ˢ (closedBall w r \ ⋃ a ∈ A, ball a ρ),
        (x, p.2) ∉ Z p.1 := by
      refine h1.mem_prod_nhdsSet_of_forall fun z hz => ?_
      have h2 : f z (x, z) ≠ 0 := by
        rw [← (hfa z hz.1 z (hxV z hz.1)).analyticOrderAt_eq_zero, ← hfN z hz.1 z (hxV z hz.1)]
        exact by_contra fun h3 => hz.2 (mem_biUnion ((hA z).2 ⟨hz.1, h3⟩) (mem_ball_self hρ0))
      obtain ⟨ε, hε, h3⟩ := nhds_basis_closedBall.eventually_iff.1 ((hVe z hz.1).and
        ((hfa z hz.1 z (hxV z hz.1)).continuousAt.eventually_ne h2))
      have h4 := (hfV z hz.1).eventually_notMem _
        ((isCompact_closedBall z ε).image (Continuous.prodMk_right x))
        (image_subset_iff.2 fun v hv => (h3 hv).1) (forall_mem_image.2 fun v hv => (h3 hv).2)
      filter_upwards [h4.prod_mk (closedBall_mem_nhds z hε)] with p hp
      exact hp.1 _ ⟨p.2, hp.2, rfl⟩
    exact h2.curry.mono fun n hn z hz => (subset_of_mem_nhdsSet hn) hz
  filter_upwards [hK, (eventually_all_finset A).2 hD, hτ] with n hn hn' hτ
  have hB (z : ℂ) (hz : z ∈ closedBall w r) : (x, z) ∈ W := hVW z hz (hxV z hz)
  have hc : ContinuousOn (fun z => τ n (x, z) ![(0, 1), (0, I)]) (closedBall w r) :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
      (hτ.1.comp (f := fun z => (x, z)) (by fun_prop) hB)
  rw [← Finset.sum_congr rfl hn', ← integral_biUnion_finset A (fun _ _ => measurableSet_ball)
    (fun a ha b hb hab => (hρ a ha).2.2 b hb hab) fun a ha =>
      (hc.integrableOn_compact (isCompact_closedBall w r)).mono_set
        (ball_subset_closedBall.trans ((hρ a ha).1.trans ball_subset_closedBall))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (iUnion₂_subset fun a ha => ball_subset_closedBall.trans (hρ a ha).1) fun z hz => ?_
  have h1 : z ∈ closedBall w r := ball_subset_closedBall hz.1
  rw [hτ.2 (x, z) ⟨hB z h1, hn z ⟨h1, hz.2⟩⟩]
  rfl

end EmbeddedContact
