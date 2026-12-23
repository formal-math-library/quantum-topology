/-
Equations on a punctured surface that are nearly linear at the ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.FloerApplications.Taubes.Surface.Height

/-!
# Nearly linear ends

If the equation `df(Y) + i df(i Y) = R (z, f, df)` is nearly linear at the punctures, so are the
equations that converge to it off small sets.

## Main results

* `EmbeddedContact.IsThinLimit.exists_isNearlyLinear`: nearly linear ends persist.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory Metric FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {Y : v.Domain → ℂ}

/-- At a point of the surface the term is a smooth function of the small vectors. -/
theorem IsTameTerm.contDiffOn {K ε r : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ}
    (h : IsTameTerm v Y K ε r R) {z : v.Domain} (hz : z ∈ v.interior) :
    ContDiffOn ℝ ∞ (R z) (ball 0 r) := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact h.contMDiffOn.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun q hq => ⟨hz, hq⟩

/-- The term depends only a little on the last variables. -/
theorem IsTameTerm.norm_sub_le_mul {K ε r : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ}
    (h : IsTameTerm v Y K ε r R) {z : v.Domain} (hz : z ∈ v.interior) {q : ℂ × ℂ × ℂ}
    (hq : ‖q‖ < r) : ‖R z q - R z (q.1, 0)‖ ≤ ε * ‖q.2‖ := by
  have h0 (P : ℂ × ℂ) (hP : P ∈ ball (0 : ℂ × ℂ) r) : ‖(q.1, P)‖ < r :=
    max_lt ((norm_fst_le q).trans_lt hq) (mem_ball_zero_iff.1 hP)
  have h1 : 0 ≤ ε := by
    have h1 := h.norm_fderiv_snd_le z q (1, 0) hz hq
    rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one] at h1
    exact (norm_nonneg _).trans h1
  have h2 (P : ℂ × ℂ) (hP : P ∈ ball (0 : ℂ × ℂ) r) : HasFDerivWithinAt (fun P => R z (q.1, P))
      ((fderiv ℝ (R z) (q.1, P)).comp (.inr ℝ ℂ (ℂ × ℂ))) (ball 0 r) P :=
    ((((h.contDiffOn hz).contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (h0 P hP)))).differentiableAt (by simp)).hasFDerivAt.comp P
        (hasFDerivAt_prodMk_right q.1 P)).hasFDerivWithinAt
  have h3 := (convex_ball (0 : ℂ × ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le h2
    (fun P hP => ContinuousLinearMap.opNorm_le_bound _ h1 fun P' =>
      h.norm_fderiv_snd_le z (q.1, P) P' hz (h0 P hP))
    (mem_ball_self ((norm_nonneg _).trans_lt hq))
    (mem_ball_zero_iff.2 ((norm_snd_le q).trans_lt hq))
  rwa [sub_zero] at h3

variable [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {hY : IsSurfaceField v σ l Y} {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}

/-- **Nearly linear ends persist.** -/
theorem IsThinLimit.exists_isNearlyLinear {K ε η η₀ r₁ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ}
    {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ} {s : v.Domain → ℝ}
    (hs : ∀ p ∈ v.punctures, s p ∈ Icc (0 : ℝ) 1) (hη : η < η₀)
    (h : IsThinLimit hY (fun p => S p (s p)) K ε r₁ η R R' f)
    (hR : ∃ η' < η₀, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
      IsNearlyLinear v σ l (S p) p N r₁ η' ε κ R) : ∃ η' < η₀, ∃ n₀ : ℕ, ∀ p ∈ v.punctures, ∀ κ > 0,
        ∃ N ∈ 𝓝[≠] p, ∀ n ≥ n₀, IsNearlyLinear v σ l (S p) p N r₁ η' ε κ (R' n) := by
  obtain ⟨η', hη', hR⟩ := hR
  obtain ⟨δ, g, hδ, -, hg, hb⟩ := h.exists_bound
  obtain ⟨μ, hμ, hμ'⟩ : ∃ μ > 0, η' + μ < η₀ := ⟨(η₀ - η') / 2, by linarith, by linarith⟩
  obtain ⟨ε', hε', hε⟩ : ∃ ε' > 0, η + ε' < η₀ := ⟨(η₀ - η) / 2, by linarith, by linarith⟩
  -- a size for which the linearised equations are near those at the function zero
  obtain ⟨a₁, ha₁, n₁, h1⟩ : ∃ a₁ > 0, ∃ n₁ : ℕ, ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p,
      ∀ n ≥ n₁, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < a₁ → ∀ q' : ℂ × ℂ × ℂ,
        ‖endTurn v p (σ p) (l p) z * fderiv ℝ (R' n z) q q' +
          S p (s p) (endCoordinate v p (σ p) z).im q'.1‖ ≤ η * ‖q'.1‖ + ε' * ‖q'‖ := by
    choose! κ hκ n₁ h1 using fun p hp => h.exists_end_bound p ε' hp hε'
    obtain ⟨a₁, ha, ha₁⟩ := (((Finset.eventually_all v.punctures).2 fun p hp =>
      nhdsWithin_le_nhds (eventually_lt_nhds (hκ p hp))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    obtain ⟨n, hn⟩ := ((Finset.eventually_all v.punctures).2 fun p hp =>
      eventually_ge_atTop (n₁ p)).exists
    refine ⟨a₁, ha₁, n, fun p hp => ?_⟩
    filter_upwards [h1 p hp] with z hz n' hn' q hq q'
    exact hz q (hq.trans (ha p hp)) _ (mem_insert_of_mem _
      (mem_image_of_mem (fun n => R' n z) ((hn p hp).trans hn'))) q'
  obtain ⟨n₂, h2⟩ := eventually_atTop.1 (hδ.eventually_le_const (mul_pos hμ ha₁))
  refine ⟨max (η' + μ) (η + ε'), max_lt hμ' hε, max n₁ n₂, fun p hp κ hκ => ?_⟩
  obtain ⟨N, hN, h3⟩ := hR p hp κ hκ
  have h4 : ∀ᶠ z in 𝓝[≠] p, g z ≤ κ / 2 := (hg p hp).eventually_le_const (half_pos hκ)
  refine ⟨_, inter_mem hN ((h1 p hp).and (h4.and (eventually_mem_interior p))),
    fun n hn a ha => ?_⟩
  obtain ⟨hn₁, hn₂⟩ := max_le_iff.1 hn
  obtain h6 | h6 := le_or_gt a₁ a
  · obtain ⟨t, ht, h7⟩ := h3 a ha
    refine ⟨t, ht, fun z hzN q hq hqa => ?_⟩
    obtain ⟨hzN, -, -, hz⟩ := hzN
    have h8 := ((hb z hz).2 n q hq).1.trans ((min_le_left _ _).trans (h2 n hn₂))
    have h9 := h7 z hzN q hq hqa
    have h10 := mul_le_mul_of_nonneg_left h6 hμ.le
    have h11 := mul_le_mul_of_nonneg_right (le_max_left (η' + μ) (η + ε')) ha.1.le
    have h12 : endTurn v p (σ p) (l p) z * R' n z q + S p t (endCoordinate v p (σ p) z).im q.1 =
        endTurn v p (σ p) (l p) z * R z q + S p t (endCoordinate v p (σ p) z).im q.1 +
          endTurn v p (σ p) (l p) z * (R' n z q - R z q) := by ring
    rw [h12]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul _ (_ - _), norm_endTurn, one_mul]
    linarith
  · refine ⟨s p, hs p hp, fun z hzN q hq hqa => ?_⟩
    obtain ⟨-, h1, h4, hz⟩ := hzN
    have hqa' := hqa.trans_lt h6
    set e := endTurn v p (σ p) (l p) z with he
    set L := S p (s p) (endCoordinate v p (σ p) z).im with hL
    have h0 (w : ℂ) (hw : w ∈ ball (0 : ℂ) (min a₁ r₁)) :
        ‖(w, (0 : ℂ × ℂ))‖ < a₁ ∧ ‖(w, (0 : ℂ × ℂ))‖ < r₁ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg w)]
      exact lt_min_iff.1 (mem_ball_zero_iff.1 hw)
    have h5 : 0 ≤ η + ε' := by
      have h5 := h1 n hn₁ 0 (by simpa using ha₁) (1, 0)
      rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one, mul_one] at h5
      exact (norm_nonneg _).trans h5
    have h7 (w : ℂ) (hw : w ∈ ball (0 : ℂ) (min a₁ r₁)) :
        HasFDerivWithinAt (fun w => e * R' n z (w, 0) + L w)
          (e • (fderiv ℝ (R' n z) (w, 0)).comp (.inl ℝ ℂ (ℂ × ℂ)) + L) (ball 0 (min a₁ r₁)) w :=
      (((((((h.isTameTerm_of_nat n).contDiffOn hz).contDiffAt (isOpen_ball.mem_nhds
        (mem_ball_zero_iff.2 (h0 w hw).2))).differentiableAt (by simp)).hasFDerivAt.comp w
          (hasFDerivAt_prodMk_left w (0 : ℂ × ℂ))).const_mul e).fun_add
            L.hasFDerivAt).hasFDerivWithinAt
    have h8 := (convex_ball (0 : ℂ) (min a₁ r₁)).norm_image_sub_le_of_norm_hasFDerivWithin_le h7
      (fun w hw => ContinuousLinearMap.opNorm_le_bound _ h5 fun w' => by
        have h8 := h1 n hn₁ (w, 0) (h0 w hw).1 (w', 0)
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg w'), ← add_mul] at h8
        exact h8)
      (mem_ball_self (lt_min ha₁ ((norm_nonneg _).trans_lt hq)))
      (mem_ball_zero_iff.2 (lt_min hqa' ((norm_fst_le q).trans_lt hq)))
    have h9 := (h.isTameTerm_of_nat n).norm_sub_le_mul hz hq
    have h10 := ((hb z hz).2 n 0 (by simpa using (norm_nonneg _).trans_lt hq)).1.trans
      (min_le_right _ _)
    rw [norm_zero, mul_zero, zero_add] at h10
    have h11 := norm_le_norm_add_norm_sub' (R' n z 0) (R z 0)
    have h12 := mul_le_mul (le_max_right (η' + μ) (η + ε')) hqa (norm_nonneg _)
      (h5.trans (le_max_right (η' + μ) (η + ε')))
    have h13 : e * R' n z q + L q.1 = (e * R' n z (q.1, 0) + L q.1 - (e * R' n z (0, 0) + L 0)) +
        e * R' n z 0 + e * (R' n z q - R' n z (q.1, 0)) := by
      rw [map_zero, Prod.mk_zero_zero]
      ring
    have h14 : ‖e‖ = 1 := norm_endTurn _ _
    rw [h13]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul e, norm_mul e, h14, one_mul, one_mul]
    rw [sub_zero] at h8
    linarith [(hb z hz).1]

end EmbeddedContact
