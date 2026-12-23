/-
The singular points of many-valued holomorphic functions are isolated.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Asymptotics
import Canon.Lemmas.EmbeddedContact.ManyValued.MeanCoordinates
import Canon.Lemmas.EmbeddedContact.ManyValued.Parts
import Canon.Lemmas.EmbeddedContact.ManyValued.Power

/-!
# Singular points are isolated

The number of values of a many-valued function is constant near each point, except at that point
itself.

## Main results

* `EmbeddedContact.IsManyValued.exists_forall_ncard_eq`: this fact.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- The members of a family of numbers that lie in a set, counted with multiplicities. -/
private theorem exists_injective {N₁ : ℕ} {u : Fin N → ℂ} {u₁ : Fin N₁ → ℂ} {S : Set ℂ}
    (h : ∀ z, Nat.card {i // u₁ i = z} = Nat.card {i // u i = z ∧ z ∈ S}) :
    (∃ Φ : Fin N₁ → Fin N, Function.Injective Φ ∧ ∀ i, u (Φ i) ∈ S) ∧ range u₁ = range u ∩ S := by
  classical
  have e : ∀ z, {i // u₁ i = z} ≃ {i // u i = z ∧ z ∈ S} := fun z =>
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h z)
  have hΦ : ∀ i, u (e (u₁ i) ⟨i, rfl⟩) = u₁ i ∧ u₁ i ∈ S := fun i => (e (u₁ i) ⟨i, rfl⟩).2
  refine ⟨⟨fun i => e (u₁ i) ⟨i, rfl⟩, fun i j hij => ?_, fun i => ?_⟩, Subset.antisymm ?_ ?_⟩
  · have h1 : u₁ i = u₁ j := by rw [← (hΦ i).1, ← (hΦ j).1]; exact congrArg u hij
    have h2 : ∀ i z (hi : u₁ i = z), (e z ⟨i, hi⟩ : Fin N) = e (u₁ i) ⟨i, rfl⟩ := by
      rintro i _ rfl
      rfl
    have h3 : e (u₁ j) ⟨i, h1⟩ = e (u₁ j) ⟨j, rfl⟩ := Subtype.ext ((h2 i _ h1).trans hij)
    exact congrArg Subtype.val ((e (u₁ j)).injective h3)
  · rw [(hΦ i).1]
    exact (hΦ i).2
  · rintro - ⟨i, rfl⟩
    exact ⟨⟨_, (hΦ i).1⟩, (hΦ i).2⟩
  · rintro - ⟨⟨i, rfl⟩, hi⟩
    exact ⟨_, ((e (u i)).symm ⟨i, rfl, hi⟩).2⟩

/-- Two parts of a function with fewer values. -/
private theorem IsManyValued.exists_two_parts (h : IsManyValued K D g a c y y') (hD : IsOpen D)
    (hc : IsPreconnected D) {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hy : ∀ x ∈ D, ∀ i, (x, y x i) ∈ U ∪ V) {x₁ : ℂ} (hx₁ : x₁ ∈ D)
    {i j : Fin N} (hi : (x₁, y x₁ i) ∈ U) (hj : (x₁, y x₁ j) ∈ V) :
    ∃ (N₁ N₂ : ℕ) (y₁ : ℂ → Fin N₁ → ℂ) (y₁' : ℂ → Fin N₁ → ℂ →L[ℝ] ℂ)
      (y₂ : ℂ → Fin N₂ → ℂ) (y₂' : ℂ → Fin N₂ → ℂ →L[ℝ] ℂ), N₁ < N ∧ N₂ < N ∧
      IsManyValued K D g a c y₁ y₁' ∧ IsManyValued K D g a c y₂ y₂' ∧ ∀ x ∈ D,
        range (y₁ x) ⊆ range (y x) ∧ range (y₂ x) ⊆ range (y x) ∧
          (range (y x)).ncard = (range (y₁ x)).ncard + (range (y₂ x)).ncard := by
  obtain ⟨N₁, y₁, y₁', h₁, he₁⟩ := h.exists_part hD subset_rfl hc hU hV hUV hy
  obtain ⟨N₂, y₂, y₂', h₂, he₂⟩ := h.exists_part hD subset_rfl hc hV hU hUV.symm
    fun x hx i => (hy x hx i).symm
  have hlt : ∀ {M : ℕ} {Φ : Fin M → Fin N} {i : Fin N}, Function.Injective Φ → (∀ k, Φ k ≠ i) →
      M < N := fun {M Φ i} hΦ hi => by
    simpa using Fintype.card_lt_of_injective_of_notMem Φ hΦ (b := i) (by simpa using hi)
  refine ⟨N₁, N₂, y₁, y₁', y₂, y₂', ?_, ?_, h₁, h₂, fun x hx => ?_⟩
  · obtain ⟨⟨Φ, hΦ, hΦU⟩, -⟩ := exists_injective (S := {z | (x₁, z) ∈ U}) (he₁ x₁ hx₁)
    exact hlt hΦ (i := j) fun k hk => disjoint_left.1 hUV (hk ▸ hΦU k) hj
  · obtain ⟨⟨Φ, hΦ, hΦV⟩, -⟩ := exists_injective (S := {z | (x₁, z) ∈ V}) (he₂ x₁ hx₁)
    exact hlt hΦ (i := i) fun k hk => disjoint_left.1 hUV hi (hk ▸ hΦV k)
  · obtain ⟨-, e1⟩ := exists_injective (S := {z | (x, z) ∈ U}) (he₁ x hx)
    obtain ⟨-, e2⟩ := exists_injective (S := {z | (x, z) ∈ V}) (he₂ x hx)
    refine ⟨e1 ▸ inter_subset_left, e2 ▸ inter_subset_left, ?_⟩
    rw [← ncard_union_eq, e1, e2, ← inter_union_distrib_left, inter_eq_left.2]
    · rintro - ⟨k, rfl⟩
      exact hy x hx k
    · rw [e1, e2]
      exact disjoint_left.2 fun z h1 h2 => disjoint_left.1 hUV h1.2 h2.2

/-- A part off the origin of a function all of whose values at the origin are equal. -/
private theorem IsManyValued.exists_extension (h : IsManyValued K (ball 0 r) g a c y y')
    (hr : 0 < r) (h0 : ∀ i j, y 0 i = y 0 j) {N₁ : ℕ} {y₁ : ℂ → Fin N₁ → ℂ}
    {y₁' : ℂ → Fin N₁ → ℂ →L[ℝ] ℂ} (h₁ : IsManyValued K (ball 0 r \ {0}) g a c y₁ y₁')
    (hy : ∀ x ∈ ball 0 r \ {0}, range (y₁ x) ⊆ range (y x)) :
    ∃ u : ℂ → Fin N₁ → ℂ, IsManyValued K (ball 0 r) g a c u y₁' ∧ ∀ x ≠ 0, u x = y₁ x := by
  classical
  have hD : MeasurableSet (ball (0 : ℂ) r \ {0}) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, ∀ i, y 0 i = z₀ := by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, fun i => i.elim0⟩
    · exact ⟨y 0 ⟨0, hN⟩, fun i => h0 i _⟩
  set u : ℂ → Fin N₁ → ℂ := Function.update y₁ 0 fun _ => z₀
  have hu : ∀ x ≠ 0, u x = y₁ x := fun x hx => Function.update_of_ne hx _ _
  have hu' : ∀ x ∈ ball (0 : ℂ) r \ {0}, u x = y₁ x := fun x hx => hu x hx.2
  refine ⟨u, of_diff_singleton ⟨h₁.isFibred, fun φ hφ => ?_, fun φ hφ => ?_,
    fun f hf hc hs v => ?_, ?_, h₁.norm_le, h₁.measurable_bound, h₁.exists_integral_le⟩
      fun φ hφ => ?_, hu⟩
  · exact (h₁.continuousOn φ hφ).congr fun x hx => by simp only [hu' x hx]
  · exact (h₁.measurable φ hφ).congr ((ae_restrict_mem hD).mono fun x hx => by simp only [hu' x hx])
  · exact (setIntegral_congr_fun hD fun x hx => by simp only [hu' x hx]).trans
      (h₁.integral_eq_zero f hf hc hs v)
  · exact h₁.apply_eq.mono fun x hx hxr => hu' x hxr ▸ hx hxr
  · have h1 : ∀ i, ContinuousAt (fun x => u x i) 0 := fun i => by
      have h2 : u 0 i = z₀ := by simp [u]
      rw [Metric.continuousAt_iff']
      intro ε hε
      filter_upwards [h.eventually_exists_norm_lt isOpen_ball (mem_ball_self hr) hε,
        isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx hxr
      rw [h2]
      rcases eq_or_ne x 0 with rfl | hx0
      · rwa [h2, dist_self]
      · obtain ⟨k, hk⟩ := hy x ⟨hxr, hx0⟩ (mem_range_self i)
        obtain ⟨j, hj⟩ := hx k
        rwa [hu x hx0, ← hk, dist_eq_norm, ← hz₀ j]
    exact (tendsto_finsetSum _ fun i _ =>
      (hφ.continuousAt.comp (h1 i) :)).mono_left nhdsWithin_le_nhds

/-- Finitely many numbers have a distance from one of them. -/
private theorem exists_forall_le_norm_sub (d : Fin N → ℂ) (i : Fin N) :
    ∃ δ : ℝ, (∀ k, d k ≠ d i → 2 * δ ≤ ‖d k - d i‖) ∧ 0 < δ := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, d k ≠ d i → 2 * δ ≤ ‖d k - d i‖ :=
    eventually_all.2 fun k => by
      by_cases hk : d k = d i
      · exact .of_forall fun δ h => absurd hk h
      · filter_upwards [Ioc_mem_nhdsGT (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hk)))] with δ hδ _
        linarith [hδ.2]
  exact (h.and self_mem_nhdsWithin).exists

/-- The step of the induction where all values at the origin are equal, in good coordinates. -/
private theorem IsManyValued.exists_forall_ncard_eq_of_mean
    (h : IsManyValued K (ball 0 r) g a c y y') (hr : 0 < r) (hN : 0 < N) (h0 : ∀ i j, y 0 i = y 0 j)
    (h1 : ∀ᵐ x, x ∈ ball 0 r → ∀ v, a x ((N : ℂ)⁻¹ * ∑ i, y x i) v = I * v)
    (ih : ∀ M < N, ∀ (K r : ℝ) (g : ℂ → ℝ) (a c : ℂ → ℂ → ℂ →L[ℝ] ℂ) (y : ℂ → Fin M → ℂ)
      (y' : ℂ → Fin M → ℂ →L[ℝ] ℂ), 0 < r → IsManyValued K (ball 0 r) g a c y y' →
        ∃ n, ∀ᶠ x in 𝓝[≠] 0, (range (y x)).ncard = n) :
    ∃ n, ∀ᶠ x in 𝓝[≠] 0, (range (y x)).ncard = n := by
  have hfac := N.factorial_pos
  rcases h.exists_forall_norm_sub_le hr h1 with hall | ⟨n, d, ⟨i, j, hij⟩, hd⟩
  · refine ⟨1, (hall.filter_mono nhdsWithin_le_nhds).mono fun x hx =>
      ncard_eq_one.2 ⟨y x ⟨0, hN⟩, Subset.antisymm ?_ ?_⟩⟩
    · rintro - ⟨i, rfl⟩
      exact hx _ _
    · exact singleton_subset_iff.2 (mem_range_self _)
  obtain ⟨K₂, g₂, a₂, c₂, y₂', h₂⟩ := (h.mono measurableSet_ball (ball_subset_ball
    (min_le_left r 1))).exists_pow (lt_min hr one_pos) (min_le_right r 1) hfac
  set Y : ℂ → Fin N → ℂ := fun x => y (x ^ N.factorial)
  suffices hY : ∃ n, ∀ᶠ x in 𝓝[≠] 0, (range (Y x)).ncard = n by
    obtain ⟨m, hm⟩ := hY
    obtain ⟨ε, hε, hεm⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hm)
    refine ⟨m, eventually_nhdsWithin_iff.2 (Metric.eventually_nhds_iff.2
      ⟨ε ^ N.factorial, pow_pos hε _, fun w hw hw0 => ?_⟩)⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w hfac
    rw [dist_zero_right, norm_pow] at hw
    exact hεm (by simpa using lt_of_pow_lt_pow_left₀ _ hε.le hw)
      fun h => hw0 (by rw [mem_singleton_iff.1 h, zero_pow hfac.ne']; rfl)
  obtain ⟨δ, hδd, hδ⟩ := exists_forall_le_norm_sub d i
  obtain ⟨s, hs, hsd⟩ : ∃ s > 0, s ≤ min r 1 ∧ ∀ x ∈ ball (0 : ℂ) s \ {0},
      ∃ σ : Equiv.Perm (Fin N), ∀ k,
        ‖Y x (σ k) - (N : ℂ)⁻¹ * ∑ j, Y x j - d k * x ^ n‖ ≤ δ / 2 * ‖x‖ ^ n := by
    obtain ⟨s, hs, hsd⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (hd (δ / 2) (half_pos hδ)))
    exact ⟨min s (min r 1), lt_min hs (lt_min hr one_pos), min_le_right _ _, fun x hx =>
      hsd (lt_of_lt_of_le hx.1 (min_le_left _ _)) hx.2⟩
  have h₃ := h₂.mono measurableSet_ball (ball_subset_ball hsd.1)
  set B : Set ℂ := ball 0 s \ {0}
  have hB : IsOpen B := isOpen_ball.sdiff isClosed_singleton
  have hm : ContinuousOn (fun x => (N : ℂ)⁻¹ * ∑ j, Y x j) (ball 0 s) :=
    continuousOn_const.mul (h₃.continuousOn id continuous_id)
  set q : ℂ × ℂ → ℝ := fun p =>
    ‖p.2 - (N : ℂ)⁻¹ * ∑ j, Y p.1 j - d i * p.1 ^ n‖ - δ * ‖p.1‖ ^ n
  have hq : ContinuousOn q (B ×ˢ univ) := by
    have h3 : ContinuousOn (fun p : ℂ × ℂ => (N : ℂ)⁻¹ * ∑ j, Y p.1 j) (B ×ˢ univ) :=
      hm.comp continuousOn_fst fun p hp => hp.1.1
    fun_prop
  have hpos : ∀ x ∈ B, 0 < δ * ‖x‖ ^ n := fun x hx =>
    mul_pos hδ (pow_pos (norm_pos_iff.2 hx.2) n)
  have hU : ∀ x ∈ B, ∀ σ : Equiv.Perm (Fin N), (∀ k,
      ‖Y x (σ k) - (N : ℂ)⁻¹ * ∑ j, Y x j - d k * x ^ n‖ ≤ δ / 2 * ‖x‖ ^ n) → ∀ k,
        (d k = d i → q (x, Y x (σ k)) < 0) ∧ (d k ≠ d i → 0 < q (x, Y x (σ k))) := by
    refine fun x hx σ hσ k => ⟨fun hk => ?_, fun hk => ?_⟩
    · have h3 := hσ k
      rw [hk] at h3
      exact sub_neg.2 (h3.trans_lt (by linarith [hpos x hx]))
    · have h3 := norm_sub_le (Y x (σ k) - (N : ℂ)⁻¹ * ∑ j, Y x j - d i * x ^ n)
        (Y x (σ k) - (N : ℂ)⁻¹ * ∑ j, Y x j - d k * x ^ n)
      rw [sub_sub_sub_cancel_left, ← sub_mul, norm_mul, norm_pow] at h3
      have h4 := mul_le_mul_of_nonneg_right (hδd k hk) (pow_nonneg (norm_nonneg x) n)
      exact sub_pos.2 (by linarith [hσ k, hpos x hx])
  have hx₁ : ((s / 2 : ℝ) : ℂ) ∈ B := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (half_pos hs).le]
      exact half_lt_self hs
    · exact ofReal_ne_zero.2 (half_pos hs).ne'
  have hcov : ∀ x ∈ B, ∀ k, (x, Y x k) ∈ (B ×ˢ univ ∩ q ⁻¹' Iio 0) ∪ (B ×ˢ univ ∩ q ⁻¹' Ioi 0) :=
    fun x hx k => by
      obtain ⟨σ, hσ⟩ := hsd.2 x hx
      obtain ⟨k, rfl⟩ := σ.surjective k
      by_cases hk : d k = d i
      · exact .inl ⟨⟨hx, trivial⟩, (hU x hx σ hσ k).1 hk⟩
      · exact .inr ⟨⟨hx, trivial⟩, (hU x hx σ hσ k).2 hk⟩
  obtain ⟨σ, hσ⟩ := hsd.2 _ hx₁
  obtain ⟨N₁, N₂, y₁, y₁', y₃, y₃', hN₁, hN₂, p₁, p₂, hp⟩ :=
    (h₃.mono hB.measurableSet sdiff_subset).exists_two_parts hB
      (CauchyTransform.isPreconnected_ball_diff_center 0 hs)
      (hq.isOpen_inter_preimage (hB.prod isOpen_univ) isOpen_Iio)
      (hq.isOpen_inter_preimage (hB.prod isOpen_univ) isOpen_Ioi)
      (disjoint_left.2 fun p h3 h4 => lt_asymm (show q p < 0 from h3.2) h4.2) hcov hx₁
      ⟨⟨hx₁, trivial⟩, (hU _ hx₁ σ hσ i).1 rfl⟩ ⟨⟨hx₁, trivial⟩, (hU _ hx₁ σ hσ j).2 hij.symm⟩
  have hY0 : ∀ i j, Y 0 i = Y 0 j := fun i j => by
    simp only [Y, zero_pow hfac.ne']
    exact h0 i j
  obtain ⟨u₁, hu₁, e₁⟩ := h₃.exists_extension hs hY0 p₁ fun x hx => (hp x hx).1
  obtain ⟨u₂, hu₂, e₂⟩ := h₃.exists_extension hs hY0 p₂ fun x hx => (hp x hx).2.1
  obtain ⟨n₁, hn₁⟩ := ih N₁ hN₁ _ _ _ _ _ _ _ hs hu₁
  obtain ⟨n₂, hn₂⟩ := ih N₂ hN₂ _ _ _ _ _ _ _ hs hu₂
  refine ⟨n₁ + n₂, ?_⟩
  filter_upwards [hn₁, hn₂, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hs))] with x h3 h4 hx0 hx
  rw [(hp x ⟨hx, hx0⟩).2.2, ← h3, ← h4, e₁ x hx0, e₂ x hx0]

/-- **Singular points are isolated**: near each point the number of values is constant off it. -/
theorem IsManyValued.exists_forall_ncard_eq (h : IsManyValued K D g a c y y') (hD : IsOpen D)
    {x₀ : ℂ} (hx : x₀ ∈ D) : ∃ n, ∀ᶠ x in 𝓝[≠] x₀, (range (y x)).ncard = n := by
  induction N using Nat.strong_induction_on generalizing K D g a c x₀ with
  | _ N ih =>
  by_cases heq : ∀ i j, y x₀ i = y x₀ j
  · rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨0, .of_forall fun x => by simp⟩
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD x₀ hx
    have h₁ := (h.mono measurableSet_ball hrD).comp_add measurableSet_ball x₀
    rw [show (x₀ + ·) ⁻¹' ball x₀ r = ball 0 r by ext; simp] at h₁
    obtain ⟨χ, K₁, r₁, g₁, a₁, c₁, y₁', hχ0, hr₁, -, h₂, hstd⟩ := h₁.exists_homeomorph hr
    obtain ⟨n, hn⟩ := h₂.exists_forall_ncard_eq_of_mean hr₁ hN (by simpa [hχ0] using heq) hstd
      fun M hM K r g a c y y' hr h => ih M hM h isOpen_ball (mem_ball_self hr)
    have h0 : χ.symm 0 = 0 := by rw [χ.symm_apply_eq, hχ0]
    have ht : Tendsto (fun x => χ.symm (x - x₀)) (𝓝[≠] x₀) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h3 : ContinuousAt (fun x => χ.symm (x - x₀)) x₀ := by fun_prop
        simpa [ContinuousAt, h0] using h3.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx0 h3
        exact hx0 (sub_eq_zero.1 (χ.symm.injective (h3.trans h0.symm)))
    exact ⟨n, (ht.eventually hn).mono fun x hx => by simpa using hx⟩
  · push Not at heq
    obtain ⟨i, j, hij⟩ := heq
    obtain ⟨δ, hδd, hδ⟩ := exists_forall_le_norm_sub (y x₀) i
    obtain ⟨s, hs, hsD⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hD.mem_nhds hx) (h.eventually_exists_norm_lt hD hx hδ))
    have hfar : ∀ k, y x₀ k ≠ y x₀ i → ∀ z, ‖z - y x₀ k‖ < δ → z ∉ closedBall (y x₀ i) δ :=
      fun k hk z hz h1 => by
        rw [mem_closedBall, dist_eq_norm] at h1
        have h2 := norm_sub_le (z - y x₀ i) (z - y x₀ k)
        rw [sub_sub_sub_cancel_left] at h2
        linarith [hδd k hk]
    obtain ⟨N₁, N₂, y₁, y₁', y₂, y₂', hN₁, hN₂, p₁, p₂, hp⟩ :=
      (h.mono measurableSet_ball (hsD.trans inter_subset_left)).exists_two_parts isOpen_ball
        (convex_ball x₀ s).isPreconnected (U := univ ×ˢ ball (y x₀ i) δ)
        (V := univ ×ˢ (closedBall (y x₀ i) δ)ᶜ) (isOpen_univ.prod isOpen_ball)
        (isOpen_univ.prod isClosed_closedBall.isOpen_compl)
        (disjoint_left.2 fun p h1 h2 => h2.2 (ball_subset_closedBall h1.2)) (fun x hx k => by
          obtain ⟨l, hl⟩ := (hsD hx).2 k
          by_cases h1 : y x₀ l = y x₀ i
          · exact .inl ⟨trivial, by rwa [mem_ball, dist_eq_norm, ← h1]⟩
          · exact .inr ⟨trivial, hfar l h1 _ hl⟩) (mem_ball_self hs) (i := i) (j := j)
        ⟨trivial, mem_ball_self hδ⟩ ⟨trivial, hfar j hij.symm _ (by simpa using hδ)⟩
    obtain ⟨n₁, hn₁⟩ := ih N₁ hN₁ p₁ isOpen_ball (mem_ball_self hs)
    obtain ⟨n₂, hn₂⟩ := ih N₂ hN₂ p₂ isOpen_ball (mem_ball_self hs)
    refine ⟨n₁ + n₂, ?_⟩
    filter_upwards [hn₁, hn₂, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hs))]
      with x h1 h2 hx
    rw [(hp x hx).2.2, h1, h2]

end EmbeddedContact
