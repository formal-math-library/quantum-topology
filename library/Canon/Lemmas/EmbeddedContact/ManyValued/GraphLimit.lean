/-
Thick curves converge to the graphs of their weak limits.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Continuity
import Canon.Lemmas.EmbeddedContact.ManyValued.VerticalDisc
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakLimit
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakManyValued

/-!
# Limits of thick curves

A weak limit of thick curves over a disc of radius two is continuous after a change on a null set.
Over the unit disc it is a many-valued function, and the thick curves converge to its graph, with
the right intersection numbers.

## Main results

* `EmbeddedContact.IsThickSequence.tendstoGraph`: convergence to the graph.
* `EmbeddedContact.IsThickSequence.exists_isManyValued`: the limit is a many-valued function.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

namespace EmbeddedContact

variable {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {N : ℕ} {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)}
  {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- **Convergence to the graph** of a continuous weak limit. -/
theorem IsThickSequence.tendstoGraph (h : IsThickSequence J K R N ε Z τ)
    (hy1 : ∀ x i, ‖y x i‖ ≤ 1)
    (hy : ∀ f : ℂ → ℂ, Continuous f → ContinuousOn (fun x => ∑ i, f (y x i)) (ball 0 2))
    (he : ∀ᵐ x, x ∈ ball 0 2 → ∀ i j, y x i = y x j → y' x i = y' x j)
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))))
    (hm : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      ∀ v w, Tendsto (fun n => ∫ p, f p * τ n p ![(v, 0), (0, w)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * (conj w * y' x i v).im))) :
    TendstoGraph R Z τ y y' := by
  have h12 : ball (0 : ℂ) 1 ⊆ ball 0 2 := ball_subset_ball one_le_two
  have h0 {f : ℂ × ℂ → ℝ} (hf : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) (x z : ℂ)
      (hx : x ∈ ball 0 2 \ ball 0 1) : f (x, z) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx.2 (hf h).1
  have hZ (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ p ∈ Z n, ‖p.1‖ < 1 → ‖p.2‖ < R →
      ∃ i, ‖p.2 - y p.1 i‖ < δ :=
    (h.eventually_exists_norm_sub_lt hy hv hm one_lt_two hδ).mono fun n hn p hp h1 => hn p hp h1.le
  refine ⟨hy1, he.mono fun x hx h1 => hx (h12 h1), hZ, fun δ hδ => ?_,
    fun x w s hx hs hR hne => h.eventually_setIntegral_eq hy hv hZ hx hs hR hne,
    fun f hf hc h1 => ?_, fun f hf hc h1 v w => ?_⟩
  · have key : ∀ᶠ n in atTop, ∀ x ∈ closedBall (0 : ℂ) 1, ∀ i, ∃ p ∈ Z n,
        ‖p - (x, y x i)‖ < δ := by
      refine (isCompact_closedBall (0 : ℂ) 1).induction_on (p := fun S => ∀ᶠ n in atTop, ∀ x ∈ S,
        ∀ i, ∃ p ∈ Z n, ‖p - (x, y x i)‖ < δ) (by simp) ?_ ?_ fun x₀ hx₀ => ?_
      · exact fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx)
      · intro s t hs ht
        filter_upwards [hs, ht] with n hns hnt x hx
        exact hx.elim (hns x) (hnt x)
      · have hx₀2 : x₀ ∈ ball (0 : ℂ) 2 := closedBall_subset_ball one_lt_two hx₀
        obtain ⟨r, hr, -, hry⟩ := exists_forall_exists_norm_sub_lt isOpen_ball hy hx₀2 (half_pos hδ)
        refine ⟨ball x₀ (min r (δ / 2)), mem_nhdsWithin_of_mem_nhds
          (ball_mem_nhds _ (by positivity)), ?_⟩
        filter_upwards [eventually_all.2 fun i => h.eventually_exists_mem hy hv hx₀2 (hy1 x₀ i)
          (half_pos hδ)] with n hn x hx i
        rw [mem_ball, lt_min_iff] at hx
        obtain ⟨j, hj⟩ := hry x (mem_closedBall.2 hx.1.le) i
        obtain ⟨p, hp, hpj⟩ := hn j
        refine ⟨p, hp, ?_⟩
        have h1 := norm_sub_le_norm_sub_add_norm_sub p (x₀, y x₀ j) (x, y x i)
        have h2 : ‖(x₀, y x₀ j) - (x, y x i)‖ < δ / 2 := by
          rw [norm_sub_rev, Prod.mk_sub_mk, Prod.norm_mk, max_lt_iff, ← dist_eq_norm]
          exact ⟨hx.2, hj⟩
        linarith
    exact key.mono fun n hn x i hx => hn x (mem_closedBall_zero_iff.2 hx.le) i
  · have h2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => ∑ i, f (x, y x i)) measurableSet_ball h12
      fun x hx => Finset.sum_eq_zero fun i _ => h0 h1 x _ hx
    rw [← h2]
    exact hv f hf hc (h1.trans (prod_mono h12 subset_rfl))
  · have h2 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x => ∑ i, f (x, y x i) * (conj w * y' x i v).im) measurableSet_ball h12
      fun x hx => Finset.sum_eq_zero fun i _ => by rw [h0 h1 x _ hx, zero_mul]
    rw [← h2]
    exact hm f hf hc (h1.trans (prod_mono h12 subset_rfl)) v w

/-- **Limits of thick curves** with a given weak limit are many-valued functions. -/
theorem IsThickSequence.exists_isManyValued_of_isWeakCurve (h : IsThickSequence J K R N ε Z τ)
    (hw : IsWeakCurve J R y y')
    (he : ∀ᵐ x, x ∈ ball 0 2 → ∀ i j, y x i = y x j → y' x i = y' x j)
    (hv : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      Tendsto (fun n => ∫ p, f p * τ n p ![(0, 1), (0, I)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i))))
    (hm : ∀ f : ℂ × ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball 0 2 ×ˢ ball 0 R →
      ∀ v w, Tendsto (fun n => ∫ p, f p * τ n p ![(v, 0), (0, w)]) atTop
        (𝓝 (∫ x in ball 0 2, ∑ i, f (x, y x i) * (conj w * y' x i v).im))) :
    ∃ (K' : ℝ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ) (y₁ : ℂ → Fin N → ℂ)
      (y₁' : ℂ → Fin N → ℂ →L[ℝ] ℂ), IsManyValued K' (ball 0 1) g a c y₁ y₁' ∧
      (∀ x z v, ‖x‖ < 1 → ‖z‖ ≤ 1 → J (x, z) (v, 0) = (a x z v, c x z v)) ∧
      TendstoGraph R Z τ y₁ y₁' := by
  obtain ⟨y₁, y₁', hw₁, hc, hσ⟩ :=
    hw.exists_continuousOn h.one_lt h.isNearlyStandard h.apply_vertical
  obtain ⟨K', g, a, c, hmv, hac⟩ :=
    hw₁.exists_isManyValued h.one_lt h.isNearlyStandard h.apply_vertical hc
  refine ⟨K', g, a, c, y₁, y₁', hmv, hac, h.tendstoGraph hw₁.norm_le_one hc ?_
    (fun f hf hfc h2 => ?_) fun f hf hfc h2 v w => ?_⟩
  · filter_upwards [he, hσ] with x hx hxσ hx2 i j hij
    obtain ⟨σ, hσ⟩ := hxσ hx2
    rw [(hσ i).2, (hσ j).2]
    exact hx hx2 _ _ (by rw [← (hσ i).1, ← (hσ j).1, hij])
  · rw [setIntegral_congr_ae (g := fun x => ∑ i, f (x, y x i)) measurableSet_ball]
    · exact hv f hf hfc h2
    · filter_upwards [hσ] with x hxσ hx2
      obtain ⟨σ, hσ⟩ := hxσ hx2
      simp only [(hσ _).1]
      exact Equiv.sum_comp σ fun i => f (x, y x i)
  · rw [setIntegral_congr_ae (g := fun x => ∑ i, f (x, y x i) * (conj w * y' x i v).im)
      measurableSet_ball]
    · exact hm f hf hfc h2 v w
    · filter_upwards [hσ] with x hxσ hx2
      obtain ⟨σ, hσ⟩ := hxσ hx2
      simp only [(hσ _).1, (hσ _).2]
      exact Equiv.sum_comp σ fun i => f (x, y x i) * (conj w * y' x i v).im

/-- **Limits of thick curves** are many-valued functions. -/
theorem IsThickSequence.exists_isManyValued (h : IsThickSequence J K R N ε Z τ) :
    ∃ (φ : ℕ → ℕ) (K' : ℝ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ) (y : ℂ → Fin N → ℂ)
      (y' : ℂ → Fin N → ℂ →L[ℝ] ℂ), StrictMono φ ∧ IsManyValued K' (ball 0 1) g a c y y' ∧
      (∀ x z v, ‖x‖ < 1 → ‖z‖ ≤ 1 → J (x, z) (v, 0) = (a x z v, c x z v)) ∧
      TendstoGraph R (fun n => Z (φ n)) (fun n => τ (φ n)) y y' := by
  obtain ⟨φ, y, y', hφ, hw, he, hlim⟩ := h.exists_isWeakCurve
  obtain ⟨K', g, a, c, y₁, y₁', h1, h2, h3⟩ := (h.comp hφ).exists_isManyValued_of_isWeakCurve hw
    (.of_forall fun x _ => he x) (fun f hf hc hs => (hlim f hf hc hs).1)
    fun f hf hc hs => (hlim f hf hc hs).2
  exact ⟨φ, K', g, a, c, y₁, y₁', hφ, h1, h2, h3⟩

end EmbeddedContact
