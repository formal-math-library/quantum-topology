/-
Zeros in the fibres and converging thick curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Canon.Lemmas.EmbeddedContact.ThickCurve.FlatDiscs
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Zeros in the fibres

Let thick curves tend to the zeros of a holomorphic function `f` of two variables.  In the end their
integral over a disc in a fibre `x = c` is the number of zeros of `f` in the disc, with
multiplicities.  It does not change with `c` as long as `f` has no zeros near the boundary.

## Main results

* `EmbeddedContact.setIntegral_ball_fibre_eq`: integrals of closed two-forms over the fibres.
* `EmbeddedContact.TendstoZeros.eventually_setIntegral_fibre_eq`: the number of zeros in one disc.
* `EmbeddedContact.TendstoZeros.exists_forall_setIntegral_fibre_eq`: the discs in nearby fibres.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

/-- A holomorphic function that is not zero near any point has finitely many zeros in a compact
set. -/
theorem finite_zeros {F : ℂ → ℂ} {C : Set ℂ} (hC : IsCompact C) (hF : AnalyticOnNhd ℂ F C)
    (h0 : ∀ z ∈ C, ∃ᶠ w in 𝓝 z, F w ≠ 0) : {z ∈ C | F z = 0}.Finite := by
  by_contra hinf
  obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hC (sep_subset _ _)
  rcases (hF z hz).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h0 z hz (h.mono fun w hw => not_not.2 hw)
  · exact (accPt_iff_frequently_nhdsNE.1 hacc) (h.mono fun w hw hw' => hw hw'.2)

/-- The integrals of a closed two-form over discs in the fibres agree if it vanishes near their
boundaries. -/
theorem setIntegral_ball_fibre_eq {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {x₁ w : ℂ} {δ r r' : ℝ}
    (hr : r' < r) (hτ : ContDiffOn ℝ ∞ τ (ball x₁ δ ×ˢ ball w r))
    (hd : ∀ p ∈ ball x₁ δ ×ˢ ball w r, extDeriv τ p = 0)
    (h0 : ∀ p ∈ ball x₁ δ ×ˢ ball w r, r' ≤ dist p.2 w → τ p = 0) {x y : ℂ} (hx : x ∈ ball x₁ δ)
    (hy : y ∈ ball x₁ δ) :
    ∫ z in ball w r, τ (x, z) ![(0, 1), (0, I)] = ∫ z in ball w r, τ (y, z) ![(0, 1), (0, I)] := by
  let τ' (p : ℂ × ℂ) := τ (p + (0, w))
  have hm {p : ℂ × ℂ} (hp : p ∈ ball x₁ δ ×ˢ ball 0 r) : p + (0, w) ∈ ball x₁ δ ×ˢ ball w r := by
    simpa [mem_ball_iff_norm] using hp
  have hD (v : ℂ) (hv : v ∈ ball x₁ δ) :
      HasFDerivAt (fun v => ∫ z in ball 0 r, (τ' (v, z) ![(0, 1), (0, I)] : ℂ) * 1)
        (0 : ℂ →L[ℝ] ℂ) v := by
    have hsub : ball v (δ - dist v x₁) ×ˢ ball (0 : ℂ) r ⊆ ball x₁ δ ×ˢ ball 0 r :=
      prod_mono_left (ball_subset_ball' (by linarith))
    obtain ⟨D, hD, hDb⟩ := hasFDerivAt_integral_fibre (τ := τ') (w₀ := v) (R := r) (R' := r')
      (h := fun _ => 1) (sub_pos.2 (mem_ball.1 hv))
      (hτ.comp (by fun_prop) fun p hp => hm (hsub hp))
      (fun p hp => by
        have h1 := hd _ (hm (hsub hp))
        simpa only [τ', extDeriv, fderiv_comp_add_right] using h1) hr
      (fun p hp hpr => h0 _ (hm (hsub hp)) (by simpa [dist_eq_norm] using hpr)) contDiff_const
    rwa [show D = 0 from ContinuousLinearMap.ext fun b => by simp [hDb]] at hD
  have h1 (v : ℂ) : ∫ z in ball 0 r, (τ' (v, z) ![(0, 1), (0, I)] : ℂ) * 1 =
      (∫ z in ball w r, τ (v, z) ![(0, 1), (0, I)] : ℝ) := by
    have h2 := (measurePreserving_add_right volume w).setIntegral_preimage_emb
      (measurableEmbedding_addRight w) (fun z => τ (v, z) ![(0, 1), (0, I)]) (ball w r)
    rw [preimage_add_right_ball, sub_self] at h2
    rw [← h2]
    refine Eq.trans ?_ integral_ofReal
    simp [τ']
  have h2 := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x₁ δ).isPreconnected
    (fun v hv => (hD v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hD v hv).fderiv)
      hx hy
  rw [h1, h1] at h2
  exact_mod_cast h2

variable {W : Set (ℂ × ℂ)} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {f : ℂ × ℂ → ℂ}

/-- The integrals over a disc in a fibre count the zeros of the function in the disc. -/
theorem TendstoZeros.eventually_setIntegral_fibre_eq (h : TendstoZeros W Z τ f)
    (hτ : ∀ n, ContinuousOn (τ n) W ∧ ∀ p ∈ W \ Z n, τ n p = 0) {x w : ℂ} {r : ℝ} (hr : 0 < r)
    (hB : ∀ z ∈ closedBall w r, (x, z) ∈ W) (hS : ∀ z ∈ sphere w r, f (x, z) ≠ 0) :
    ∃ A : Finset ℂ, (∀ z, z ∈ A ↔ z ∈ ball w r ∧ f (x, z) = 0) ∧
      ∀ᶠ n in atTop, ∫ z in ball w r, τ n (x, z) ![(0, 1), (0, I)] =
        ∑ z ∈ A, ((analyticOrderAt (fun z => f (x, z)) z).toNat : ℝ) := by
  have hF : AnalyticOnNhd ℂ (fun z => f (x, z)) (closedBall w r) := fun z hz =>
    (h.analyticOnNhd (x, z) (hB z hz)).comp₂ analyticAt_const analyticAt_id
  have h0 : ∀ z ∈ closedBall w r, ∃ᶠ v in 𝓝 z, f (x, v) ≠ 0 := by
    intro z hz hz0
    have h1 : w + r ∈ sphere w r := by simp [abs_of_pos hr]
    exact hS _ h1 (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_closedBall w r).isPreconnected hz (hz0.mono fun v hv => not_not.1 hv)
        (sphere_subset_closedBall h1))
  obtain ⟨A, hA⟩ : ∃ A : Finset ℂ, ∀ z, z ∈ A ↔ z ∈ closedBall w r ∧ f (x, z) = 0 :=
    ⟨_, fun z => (finite_zeros (isCompact_closedBall w r) hF h0).mem_toFinset⟩
  have hAB {a : ℂ} (ha : a ∈ A) : a ∈ ball w r :=
    mem_ball.2 (lt_of_le_of_ne ((hA a).1 ha).1 fun h1 => hS a h1 ((hA a).1 ha).2)
  refine ⟨A, fun z => ⟨fun hz => ⟨hAB hz, ((hA z).1 hz).2⟩, fun hz =>
    (hA z).2 ⟨ball_subset_closedBall hz.1, hz.2⟩⟩, ?_⟩
  set m := fun a : ℂ => (analyticOrderAt (fun z => f (x, z)) a).toNat
  have hpos : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hlt {c : ℝ} (hc : 0 < c) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < c :=
    (gt_mem_nhds hc).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℝ, (∀ a ∈ A,
      Ends.HasWinding (fun t => f (x, a + ρ * exp (2 * π * t * I))) 1 (m a) ∧
        closedBall a ρ ⊆ ball w r ∧ ∀ b ∈ A, a ≠ b → Disjoint (ball a ρ) (ball b ρ)) ∧ 0 < ρ := by
    refine (((eventually_all_finset A).2 fun a ha => ?_).and hpos).exists
    refine (eventually_hasWinding_of_analyticOrderAt (hF a ((hA a).1 ha).1) ?_).and (.and ?_ ?_)
    · refine (ENat.natCast_toNat fun htop => ?_).symm
      exact h0 a ((hA a).1 ha).1 ((analyticOrderAt_eq_top.1 htop).mono fun v hv => not_not.2 hv)
    · filter_upwards [hlt (sub_pos.2 (mem_ball.1 (hAB ha)))] with ρ hρ
      exact closedBall_subset_ball' (by linarith)
    · refine (eventually_all_finset A).2 fun b hb => ?_
      rcases eq_or_ne a b with hab | hab
      · exact .of_forall fun ρ hρ => absurd hab hρ
      · filter_upwards [hlt (half_pos (dist_pos.2 hab))] with ρ hρ _
        exact ball_disjoint_ball (by linarith)
  have hK : IsCompact (Prod.mk x '' (closedBall w r \ ⋃ a ∈ A, ball a ρ)) :=
    ((isCompact_closedBall w r).diff (isOpen_biUnion fun _ _ => isOpen_ball)).image (by fun_prop)
  have hD (a : ℂ) (ha : a ∈ A) : ∀ᶠ n in atTop,
      ∫ z in ball a ρ, τ n (x, z) ![(0, 1), (0, I)] = m a := by
    have h1 := h.eventually_setIntegral_eq (c := (x, 0)) (L := .inr ℝ ℂ ℂ) (m := m a) hρ0
      (fun z hz => by simpa using hB z (ball_subset_closedBall ((hρ a ha).2.1 hz)))
      (by simpa using (hρ a ha).1)
    simpa using h1
  filter_upwards [h.eventually_notMem _ hK
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact hB z hz.1)
    (by
      rintro _ ⟨z, hz, rfl⟩ h1
      exact hz.2 (mem_biUnion ((hA z).2 ⟨hz.1, h1⟩) (mem_ball_self hρ0))),
    (eventually_all_finset A).2 hD] with n hn hn'
  have hc : ContinuousOn (fun z => τ n (x, z) ![(0, 1), (0, I)]) (closedBall w r) :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![(0, 1), (0, I)]).continuous.comp_continuousOn
      ((hτ n).1.comp (f := fun z => (x, z)) (by fun_prop) hB)
  rw [← Finset.sum_congr rfl hn', ← integral_biUnion_finset A (fun _ _ => measurableSet_ball)
    (fun a ha b hb hab => (hρ a ha).2.2 b hb hab) fun a ha =>
      (hc.integrableOn_compact (isCompact_closedBall w r)).mono_set
        (ball_subset_closedBall.trans ((hρ a ha).2.1.trans ball_subset_closedBall))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball
    (iUnion₂_subset fun a ha => ball_subset_closedBall.trans (hρ a ha).2.1) fun z hz => ?_
  have h1 : z ∈ closedBall w r := ball_subset_closedBall hz.1
  rw [(hτ n).2 (x, z) ⟨hB z h1, hn _ ⟨z, ⟨h1, hz.2⟩, rfl⟩⟩]
  rfl

/-- **The number of zeros** in a disc in a fibre does not depend on the fibre if the function has no
zeros near the boundary, and it is the integral over the disc. -/
theorem TendstoZeros.exists_forall_setIntegral_fibre_eq (h : TendstoZeros W Z τ f)
    (hτ : ∀ n, ContDiffOn ℝ ∞ (τ n) W ∧ (∀ p ∈ W, extDeriv (τ n) p = 0) ∧
      ∀ p ∈ W \ Z n, τ n p = 0) {x₁ w : ℂ} {δ r r' : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hr' : r' < r)
    (hB : ∀ x ∈ closedBall x₁ δ, ∀ z ∈ closedBall w r,
      (x, z) ∈ W ∧ (r' ≤ dist z w → f (x, z) ≠ 0)) :
    ∃ (m : ℕ) (A : ℂ → Finset ℂ), (∀ x ∈ ball x₁ δ, (∀ z, z ∈ A x ↔ z ∈ ball w r ∧ f (x, z) = 0) ∧
      ∑ z ∈ A x, (analyticOrderAt (fun z => f (x, z)) z).toNat = m) ∧
        ∀ᶠ n in atTop, ∀ x ∈ ball x₁ δ, ∫ z in ball w r, τ n (x, z) ![(0, 1), (0, I)] = m := by
  have h1 (x : ℂ) (hx : x ∈ ball x₁ δ) := h.eventually_setIntegral_fibre_eq
    (fun n => ⟨(hτ n).1.continuousOn, (hτ n).2.2⟩) hr
      (fun z hz => (hB x (ball_subset_closedBall hx) z hz).1) fun z hz => (hB x
        (ball_subset_closedBall hx) z (sphere_subset_closedBall hz)).2 (hr'.le.trans_eq hz.symm)
  choose! A hA hAn using h1
  have hx₁ : x₁ ∈ ball x₁ δ := mem_ball_self hδ
  have hK : IsCompact (closedBall x₁ δ ×ˢ (closedBall w r \ ball w r')) :=
    (isCompact_closedBall x₁ δ).prod ((isCompact_closedBall w r).diff isOpen_ball)
  have h2 : ∀ᶠ n in atTop, ∀ x ∈ ball x₁ δ, ∫ z in ball w r, τ n (x, z) ![(0, 1), (0, I)] =
      ∫ z in ball w r, τ n (x₁, z) ![(0, 1), (0, I)] := by
    filter_upwards [h.eventually_notMem _ hK (fun p hp => (hB _ hp.1 _ hp.2.1).1)
      fun p hp => (hB _ hp.1 _ hp.2.1).2 (not_lt.1 hp.2.2)] with n hn x hx
    have hsub {p : ℂ × ℂ} (hp : p ∈ ball x₁ δ ×ˢ ball w r) : p ∈ W :=
      (hB _ (ball_subset_closedBall hp.1) _ (ball_subset_closedBall hp.2)).1
    exact setIntegral_ball_fibre_eq hr' ((hτ n).1.mono fun p hp => hsub hp)
      (fun p hp => (hτ n).2.1 p (hsub hp)) (fun p hp hpr => (hτ n).2.2 p ⟨hsub hp, hn p
        ⟨ball_subset_closedBall hp.1, ball_subset_closedBall hp.2, not_lt.2 hpr⟩⟩) hx hx₁
  refine ⟨∑ z ∈ A x₁, (analyticOrderAt (fun z => f (x₁, z)) z).toNat, A, fun x hx => ⟨hA x hx, ?_⟩,
    ?_⟩
  · obtain ⟨n, hn, hn', hn''⟩ := (h2.and ((hAn x hx).and (hAn x₁ hx₁))).exists
    have h3 := hn'.symm.trans ((hn x hx).trans hn'')
    exact_mod_cast h3
  · filter_upwards [h2, hAn x₁ hx₁] with n hn hn' x hx
    rw [hn x hx, hn']
    push_cast
    rfl

end EmbeddedContact
