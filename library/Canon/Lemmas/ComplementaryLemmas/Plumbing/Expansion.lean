import Canon.Lemmas.ComplementaryLemmas.Plumbing.Region

/-!
# Functions that expand as the blocks of a diagram

A function on a connected region whose `n`-th power is a power of the modulus, times the `n`-th
power of a function that is holomorphic where the modulus vanishes, expands as a block of the
diagram.
-/

open CFT CFT.Phi3Diagram Set Filter
open scoped Manifold Topology

noncomputable section

namespace ComplementaryLemmas.Plumbing

/-- Two continuous functions on a connected set with proportional powers are proportional. -/
theorem exists_eq_mul_of_pow_eq {X : Type*} [TopologicalSpace X] {W : Set X}
    (hW : IsPreconnected W) {f g : X → ℂ} (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (h0 : ∀ x ∈ W, g x ≠ 0) {n : ℕ} (hn : 0 < n) {c : ℂ} (h : ∀ x ∈ W, f x ^ n = c * g x ^ n) :
    ∃ C, ∀ x ∈ W, f x = C * g x := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  let T : Set ℂ := {z | z ∈ Polynomial.nthRoots n c}
  have hT : T.Finite := Multiset.finite_toSet _
  have hm : MapsTo (fun x => f x / g x) W T := fun x hx => (Polynomial.mem_nthRoots hn).2 (by
    rw [div_pow, h x hx, mul_div_cancel_right₀ _ (pow_ne_zero n (h0 x hx))])
  obtain ⟨C, -, hC⟩ := hW.eqOn_const_of_mapsTo hT.isDiscrete (hf.div hg h0) hm ⟨_, hm hx₀⟩
  exact ⟨C, fun x hx => (div_eq_iff (h0 x hx)).1 (hC hx)⟩

variable {Γ : Phi3Diagram 0 4} {a : Fin Γ.vertices × Fin 3} {k : Fin 3} {d : Fin 2}

/-- The dual cycles of a plumbed surface give its ratio. -/
theorem IsChannel.ratio_eq (h : IsChannel Γ a k d) {W : Set fourPoints.base}
    {t : fourPoints.base → Fin Γ.vertices × Fin 3 → ℂ} (hW : Γ.IsPlumbedOver fourPoints W t)
    {b : fourPoints.base} (hb : b ∈ W) :
    ratio k d b = Complex.exp (t b a) / propagatorFactor a := by
  obtain ⟨q, hq, ht, hP⟩ := hW.2.2.2 b hb
  rw [(ht.1 a h.1.pair_ne).2]
  exact (ratio_eq_iff k d (h.1.plumbedRatio_ne hq).2).1 ((h.isPlumbed_iff hq b).1 hP)

/-- **The expansion as blocks**, in terms of the modulus of the propagator. -/
theorem IsPropagator.exists_eq_exp_mul (ha : IsPropagator Γ a) {ι I : Type*} {N : ι → ι → ι → ℕ}
    {c : ι → ι} {ext : Fin 4 → ι} {h : ι → ℂ} {e : I → Γ.Labelling N c ext}
    {F : I → fourPoints.base → ℂ} (hF : Γ.HasExpansion h e (region k d)
      (fun b => onPropagator Γ (Complex.log (modulus a k d b))) F) :
    ∃ (α : ℂ) (g : I → ℂ → ℂ), ∃ r > 0, ∀ i, AnalyticAt ℂ (g i) 0 ∧
      ∀ b, ‖modulus a k d b‖ < r → F i b =
        Complex.exp ((α + (h ((e i).label a) + h ((e i).label (Γ.pair a))) / 2) *
          Complex.log (modulus a k d b)) * g i (modulus a k d b) := by
  obtain ⟨α, G, r, hr, hF⟩ := hF
  have h0 : onPropagator Γ 0 = 0 := funext fun x => ite_self 0
  refine ⟨α a + α (Γ.pair a), fun i w => G i (onPropagator Γ w), min r 1, lt_min hr one_pos,
    fun i => ⟨AnalyticAt.fun_comp (h0 ▸ (hF i).1) (AnalyticAt.pi fun x => ?_), fun b hb => ?_⟩⟩
  · by_cases hx : Γ.pair x = x
    · simp only [onPropagator, if_pos hx]
      exact analyticAt_const
    · simp only [onPropagator, if_neg hx]
      exact analyticAt_id
  · have hb' : b ∈ region k d := by
      have h2 := hb.trans_le (min_le_right r 1)
      rw [norm_modulus] at h2
      rw [region, mem_ofPred_eq]
      linarith
    obtain ⟨hq, ht⟩ := onPropagator_modulus_mem (a := a) k d hb'
    rw [(hF i).2 b hb' _ hq ht ((pi_norm_lt_iff hr).2 fun x => ?_), ha.sum_mul_onPropagator]
    · ring_nf
    · by_cases hx : Γ.pair x = x
      · rwa [onPropagator, if_pos hx, norm_zero]
      · rw [onPropagator, if_neg hx]
        exact hb.trans_le (min_le_left r 1)

/-- **A criterion for the expansion as blocks.** -/
theorem IsChannel.hasExpansion (hΓ : IsChannel Γ a k d) {W : Set fourPoints.base}
    {t : fourPoints.base → Fin Γ.vertices × Fin 3 → ℂ} (hW : Γ.IsPlumbedOver fourPoints W t)
    {ι I : Type*} {N : ι → ι → ι → ℕ} {c : ι → ι} {ext : Fin 4 → ι} {h : ι → ℂ}
    {e : I → Γ.Labelling N c ext} {F : I → fourPoints.base → ℂ} (hF : ∀ i, Continuous (F i))
    {S : I → ℂ → ℂ} (hS : ∀ i, AnalyticAt ℂ (S i) 0)
    (hS' : ∀ i x, x.im ≠ 0 → ContinuousAt (S i) x ∧ S i x ≠ 0) {n : ℕ} (hn : 0 < n) {M : I → ℤ}
    {C : I → ℂ} (hFS : ∀ i b, F i b ^ n = C i * ratio k d b ^ M i * S i (ratio k d b) ^ n) {α : ℂ}
    (hM : ∀ i, α + (h ((e i).label a) + h ((e i).label (Γ.pair a))) / 2 = M i / n) :
    Γ.HasExpansion h e W t F := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hF9 : propagatorFactor a ≠ 0 := mul_ne_zero (slotFactor_ne_zero _) (slotFactor_ne_zero _)
  have key (i : I) : ∃ D, ∀ b ∈ W, F i b =
      D * (Complex.exp (M i / n * t b a) * S i (ratio k d b)) := by
    refine exists_eq_mul_of_pow_eq hW.2.1 (hF i).continuousOn ?_ (fun b _ =>
      mul_ne_zero (Complex.exp_ne_zero _) (hS' i _ (im_ratio_ne_zero k d b)).2) hn
      (c := C i / propagatorFactor a ^ M i) fun b hb => ?_
    · have ht : ContinuousOn (fun b => t b a) W := (continuous_apply a).comp_continuousOn hW.2.2.1
      exact (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ht)).mul
        fun b _ => ((hS' i _ (im_ratio_ne_zero k d b)).1.comp
          (continuous_ratio k d).continuousAt).continuousWithinAt
    · rw [hFS, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc (n : ℂ), mul_div_cancel₀ _ hn',
        Complex.exp_int_mul, hΓ.ratio_eq hW hb, div_zpow]
      ring
  choose D hD using key
  refine ⟨fun _ => α / 2, fun i q => D i * S i (plumbedRatio a q), 1, one_pos, fun i => ⟨?_,
    fun b hb q hq ht _ => ?_⟩⟩
  · have h0 : plumbedRatio a (0 : Fin Γ.vertices × Fin 3 → ℂ) = 0 := zero_div _
    refine analyticAt_const.mul (AnalyticAt.fun_comp (h0 ▸ hS i) ?_)
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) a).analyticAt 0).div_const
  · have h1 : ratio k d b = plumbedRatio a q := by
      rw [hΓ.ratio_eq hW hb, (ht.1 a hΓ.1.pair_ne).2]
      rfl
    have h2 : M i / n * t b a = ∑ x, (α / 2 + h ((e i).label x) / 2) * t b x := by
      conv_rhs => rw [hΓ.1.eq_onPropagator (ht.1 a hΓ.1.pair_ne).1 ht.2]
      rw [hΓ.1.sum_mul_onPropagator, ← hM]
      ring
    rw [hD i b hb, h1, h2]
    ring

end ComplementaryLemmas.Plumbing
