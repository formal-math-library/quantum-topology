/-
Windows and non-degeneracy persist under relatively small changes of the operator.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedWindow
import Canon.Lemmas.Analysis.LongNeck.PersistentZeros
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# Persistence of windows

A window of an operator on a piece is a window, with the same space and a smaller margin, of
every operator whose difference is small relative to the operator and the inclusion
(`SpectralFlow.HasWindow.of_near`).  So windows
along a partition of a path of operators are windows along every nearby path, and the changes of
their dimensions, which give the sign of the piece, are the same.  Operators near an invertible
one are invertible.

## Main results

* `LongNeck.eventually_forall_hasWindow`: the windows persist along converging families.
* `LongNeck.eventually_bijective_deriv`: the derivative stays invertible near the zero.
* `LongNeck.eventually_exists_unique_nondegenerate_zero`: the zero persists.
* `LongNeck.exists_forall_norm_le`: one bound along a compact family.
* `LongNeck.exists_norm_le_of_closed_range`: the bound by an operator and an inclusion.
-/

open Module Set Filter Topology

noncomputable section

namespace LongNeck

open SpectralFlow (HasWindow)

variable {η η' : ℝ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] {α : Type*} {l : Filter α}

/-- **Windows persist along converging families**: if operators converge uniformly on a set of
parameters and the norm is bounded by the limits and the inclusion, the windows of the limits are
windows of the nearby families, with any smaller margin. -/
theorem eventually_forall_hasWindow {σ : Type*} {s : Set σ} {j : X →L[ℝ] Y} {T : σ → X →L[ℝ] Y}
    {T' : α → σ → X →L[ℝ] Y} {c r : σ → ℝ} {B C : ℝ} {W : σ → Submodule ℝ X}
    (h : ∀ p ∈ s, HasWindow (j : X →ₗ[ℝ] Y) (T p : X →ₗ[ℝ] Y) (c p) (r p) η (W p))
    (hB : ∀ p ∈ s, |r p| + |c p| ≤ B) (hη : η' < η)
    (hT : ∀ ε > 0, ∀ᶠ n in l, ∀ p ∈ s, ‖T' n p - T p‖ ≤ ε)
    (hC : ∀ p ∈ s, ∀ x, ‖x‖ ≤ C * (‖T p x‖ + ‖j x‖)) :
    ∀ᶠ n in l, ∀ p ∈ s, HasWindow (j : X →ₗ[ℝ] Y) (T' n p : X →ₗ[ℝ] Y) (c p) (r p) η' (W p) := by
  set A := max B 0 + |η| + 1 with hA
  have hA1 : 1 ≤ A := by linarith [le_max_right B 0, abs_nonneg η]
  set κ := min 1 ((η - η') / A) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (div_pos (sub_pos.2 hη) (by linarith))
  have hC0 : 0 < max C 1 := lt_max_of_lt_right one_pos
  filter_upwards [hT (κ / max C 1) (div_pos hκ0 hC0)] with n hn p hp
  refine (h p hp).of_near hκ0.le (min_le_left _ _) ?_ fun x => ?_
  · have h1 : |r p| + |η| + |c p| + 1 ≤ A := by linarith [hB p hp, le_max_left B 0]
    calc κ * (|r p| + |η| + |c p| + 1) ≤ (η - η') / A * A :=
          mul_le_mul (min_le_right _ _) h1 (by positivity)
            (div_nonneg (sub_nonneg.2 hη.le) (by linarith))
      _ = η - η' := div_mul_cancel₀ _ (by linarith)
  · show ‖T' n p x - T p x‖ ≤ κ * (‖T p x‖ + ‖j x‖)
    have hs : 0 ≤ ‖T p x‖ + ‖j x‖ := by positivity
    calc ‖T' n p x - T p x‖ = ‖(T' n p - T p) x‖ := rfl
      _ ≤ ‖T' n p - T p‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ κ / max C 1 * (max C 1 * (‖T p x‖ + ‖j x‖)) := mul_le_mul (hn p hp)
          ((hC p hp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) (norm_nonneg _)
          (div_pos hκ0 hC0).le
      _ = κ * (‖T p x‖ + ‖j x‖) := by rw [← mul_assoc, div_mul_cancel₀ _ hC0.ne']

/-- The bound by an operator and the inclusion holds nearby, with twice the constant. -/
theorem norm_le_of_norm_sub_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {T T' : X →L[ℝ] F} {j : X →L[ℝ] G} {C : ℝ}
    (hC : ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖j x‖)) (hC0 : 0 ≤ C) (h : 2 * C * ‖T' - T‖ ≤ 1) (x : X) :
    ‖x‖ ≤ 2 * C * (‖T' x‖ + ‖j x‖) := by
  have h1 : ‖T x‖ ≤ ‖T' x‖ + ‖T' - T‖ * ‖x‖ :=
    (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl ((T' - T).le_opNorm x))
  have h2 := mul_le_mul_of_nonneg_left h1 hC0
  nlinarith [hC x, mul_le_mul_of_nonneg_right h (norm_nonneg x)]

/-- **A uniform bound along a compact family**: a bound by each operator of a continuous compact
family and the inclusion gives one bound for all. -/
theorem exists_forall_norm_le {F G σ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace σ] {s : Set σ} (hs : IsCompact s)
    {T : σ → X →L[ℝ] F} (hT : ContinuousOn T s) {j : X →L[ℝ] G}
    (h : ∀ p ∈ s, ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖T p x‖ + ‖j x‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ s, ∀ x, ‖x‖ ≤ C * (‖T p x‖ + ‖j x‖) := by
  refine hs.induction_on (p := fun U => ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ U, ∀ x,
      ‖x‖ ≤ C * (‖T p x‖ + ‖j x‖)) ⟨0, le_rfl, fun p hp => hp.elim⟩ ?_ ?_ fun p hp => ?_
  · rintro U V hUV ⟨C, hC0, hC⟩
    exact ⟨C, hC0, fun p hp => hC p (hUV hp)⟩
  · rintro U V ⟨C, hC0, hC⟩ ⟨D, hD0, hD⟩
    refine ⟨max C D, hC0.trans (le_max_left _ _), fun p hp x => ?_⟩
    rcases hp with hp | hp
    · exact (hC p hp x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · exact (hD p hp x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  · obtain ⟨C, hC⟩ := h p hp
    have hC' : ∀ x, ‖x‖ ≤ max C 0 * (‖T p x‖ + ‖j x‖) := fun x =>
      (hC x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hlim : Tendsto (fun q => 2 * max C 0 * ‖T q - T p‖) (𝓝[s] p) (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (hT p hp)).const_mul (2 * max C 0))
    exact ⟨{q | 2 * max C 0 * ‖T q - T p‖ ≤ 1}, hlim.eventually (ge_mem_nhds zero_lt_one),
      2 * max C 0, by positivity,
      fun q hq x => norm_le_of_norm_sub_le hC' (le_max_right _ _) hq x⟩

/-- **The derivative stays invertible**: for data converging to an equation whose derivative at
`0` is invertible, the derivatives at all small points are eventually bijective. -/
theorem eventually_bijective_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace X] {L : α → X →L[ℝ] F} {B : α → X →L[ℝ] X →L[ℝ] F} {L₀ : X ≃L[ℝ] F} {b : ℝ}
    (hL : Tendsto L l (𝓝 (L₀ : X →L[ℝ] F))) (hB : ∀ᶠ n in l, ‖B n‖ ≤ b) :
    ∃ r > 0, ∀ᶠ n in l, ∀ y, ‖y‖ ≤ r →
      Function.Bijective (L n + B n y + (B n).flip y : X →L[ℝ] F) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (ContinuousLinearEquiv.nhds L₀)
  refine ⟨δ / (4 * (|b| + 1)), by positivity, ?_⟩
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.1 hL).eventually (gt_mem_nhds (half_pos hδ)),
    hB] with n hn hBn y hy
  have hb : ‖B n‖ * ‖y‖ < δ / 4 := by
    calc ‖B n‖ * ‖y‖ ≤ |b| * (δ / (4 * (|b| + 1))) :=
          mul_le_mul (hBn.trans (le_abs_self b)) hy (norm_nonneg _) (abs_nonneg _)
      _ < (|b| + 1) * (δ / (4 * (|b| + 1))) := by
          gcongr
          linarith
      _ = δ / 4 := by field_simp
  have hflip : ‖(B n).flip y‖ ≤ ‖B n‖ * ‖y‖ :=
    ((B n).flip.le_opNorm y).trans (le_of_eq (by rw [ContinuousLinearMap.opNorm_flip]))
  have hmem : L n + B n y + (B n).flip y ∈ Metric.ball (L₀ : X →L[ℝ] F) δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_assoc, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 := (norm_add_le (B n y) ((B n).flip y)).trans (add_le_add ((B n).le_opNorm y) hflip)
    linarith
  obtain ⟨e, he⟩ := hball hmem
  rw [← he]
  exact e.bijective

/-- **A non-degenerate zero persists and stays non-degenerate**: there is eventually exactly
one small zero and the derivative at it is bijective. -/
theorem eventually_exists_unique_nondegenerate_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace X] [CompleteSpace F] {a : α → F} {L : α → X →L[ℝ] F}
    {B : α → X →L[ℝ] X →L[ℝ] F} {L₀ : X →L[ℝ] F} {b : ℝ} (ha : Tendsto a l (𝓝 0))
    (hL : Tendsto L l (𝓝 L₀)) (hbij : Function.Bijective L₀) (hB : ∀ᶠ n in l, ‖B n‖ ≤ b) :
    ∃ r > 0, ∀ r' > 0, r' ≤ r → ∀ᶠ n in l, ∃ y, ‖y‖ ≤ r' ∧ a n + L n y + B n y y = 0 ∧
      Function.Bijective (L n + B n y + (B n).flip y : X →L[ℝ] F) ∧
        ∀ z, ‖z‖ ≤ r → a n + L n z + B n z z = 0 → z = y := by
  let T₀ := ContinuousLinearEquiv.ofBijective L₀ (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hL' : Tendsto L l (𝓝 (T₀ : X →L[ℝ] F)) := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hL
  obtain ⟨r₁, hr₁, hzero⟩ := eventually_exists_unique_zero_near ha hL' hB
  obtain ⟨r₂, hr₂, hder⟩ := eventually_bijective_deriv hL' hB
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r' hr' hle => ?_⟩
  filter_upwards [hzero r' hr' (hle.trans (min_le_left _ _)), hder] with n ⟨y, hy, hy0, huniq⟩ hn
  exact ⟨y, hy, hy0, hn y (hy.trans (hle.trans (min_le_right _ _))),
    fun z hz => huniq z (hz.trans (min_le_left _ _))⟩

/-- **The bound by the operator and the inclusion**: finite kernel, closed range and an inclusion
injective on the kernel bound the norm. -/
theorem exists_norm_le_of_closed_range {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace X]
    {T : X →L[ℝ] F} {j : X →L[ℝ] G} (hker : FiniteDimensional ℝ T.ker)
    (hrange : IsClosed (T.range : Set F)) (hj : ∀ x, T x = 0 → j x = 0 → x = 0) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖T x‖ + ‖j x‖) := by
  obtain ⟨q, hq, hpq⟩ := FloerAnalysis.exists_isClosed_isCompl (p := T.ker)
  have : CompleteSpace q := hq.completeSpace_coe
  have : CompleteSpace (T.range : Submodule ℝ F) := hrange.completeSpace_coe
  -- the operator on the complement
  let S : q →L[ℝ] (T.range : Submodule ℝ F) :=
    (T.comp q.subtypeL).codRestrict _ fun x => LinearMap.mem_range_self _ _
  have hSker : S.ker = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx => by
    refine Subtype.ext (Submodule.disjoint_def.1 hpq.disjoint x.1 ?_ x.2)
    exact congrArg Subtype.val (LinearMap.mem_ker.1 hx)
  have hSrange : S.range = ⊤ := (Submodule.eq_top_iff').2 fun y => by
    obtain ⟨x, hx⟩ := y.2
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      (show x ∈ T.ker ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    show T b = _
    rw [← hx, map_add, LinearMap.mem_ker.1 ha]
    simp
  let Se : q ≃L[ℝ] (T.range : Submodule ℝ F) := ContinuousLinearEquiv.ofBijective S hSker hSrange
  -- the inclusion on the kernel
  obtain ⟨K, hK0, hK⟩ := (j.comp T.ker.subtypeL).exists_antilipschitzWith
    ((Submodule.eq_bot_iff _).2 fun x hx =>
      Subtype.ext (hj x.1 (LinearMap.mem_ker.1 x.2) (LinearMap.mem_ker.1 hx)))
  set B := ‖(Se.symm : (T.range : Submodule ℝ F) →L[ℝ] q)‖
  refine ⟨B + K * (1 + ‖j‖ * B), fun x => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (show x ∈ T.ker ⊔ q by rw [hpq.sup_eq_top]; exact Submodule.mem_top)
  have hTa : T a = 0 := LinearMap.mem_ker.1 ha
  have hbn : ‖b‖ ≤ B * ‖T (a + b)‖ := by
    have h1 := (Se.symm : (T.range : Submodule ℝ F) →L[ℝ] q).le_opNorm (S ⟨b, hb⟩)
    have h2 : (Se.symm : (T.range : Submodule ℝ F) →L[ℝ] q) (S ⟨b, hb⟩) = ⟨b, hb⟩ := Se.symm_apply_apply _
    have h3 : ‖S ⟨b, hb⟩‖ = ‖T b‖ := rfl
    rw [h2, h3] at h1
    rwa [map_add, hTa, zero_add]
  have han : ‖a‖ ≤ K * ‖j a‖ := by
    simpa using hK.le_mul_norm (map_zero _) ⟨a, ha⟩
  have hja : ‖j a‖ ≤ ‖j (a + b)‖ + ‖j‖ * ‖b‖ := by
    refine le_trans ?_ (add_le_add le_rfl (j.le_opNorm b))
    rw [map_add]
    exact norm_le_add_norm_add _ _
  have hK' : (0 : ℝ) ≤ K := K.coe_nonneg
  have hB : 0 ≤ B := ContinuousLinearMap.opNorm_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hja hK'
  have h2 := mul_le_mul_of_nonneg_left hbn (mul_nonneg hK' (norm_nonneg j))
  nlinarith [norm_add_le a b, norm_nonneg (T (a + b)), norm_nonneg (j (a + b)),
    mul_nonneg hK' (norm_nonneg (T (a + b))), mul_nonneg hB (norm_nonneg (j (a + b))),
    mul_nonneg (mul_nonneg hK' (mul_nonneg (norm_nonneg j) hB)) (norm_nonneg (j (a + b)))]

end LongNeck

end
