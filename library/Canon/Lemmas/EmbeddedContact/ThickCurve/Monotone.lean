/-
Monotonicity for thick holomorphic curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Affine
import Canon.Lemmas.EmbeddedContact.ThickCurve.Radial
import Canon.Lemmas.EmbeddedContact.ThickCurve.Volume

/-!
# Monotonicity for thick curves

The mass of a thick holomorphic curve in a ball grows at least like the square of the radius, for
all radii that are large against its width. So a ball about a point of the curve has at least a
fixed part of the mass that a complex line through its centre would have.

We compare all balls with the largest one; the errors are integrals with a weight that decays like
the square of the distance to the centre, and are bounded by the masses in larger balls.

## Main results

* `EmbeddedContact.exists_integral_norm_le`: monotonicity.
* `EmbeddedContact.exists_sq_le_integral_norm`: the mass about a point of the curve.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

namespace EmbeddedContact

/-- **Dyadic annuli**: an integral with a weight that decays like the square of the distance. -/
theorem integral_div_sq_le {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {f : E → ℝ} {s B : ℝ} (hs : 0 < s) (k : ℕ)
    (hf : IntegrableOn f (ball 0 (2 ^ k * s)) μ) (h₀ : ∀ x ∈ ball 0 (2 ^ k * s), 0 ≤ f x)
    (h : ∀ j ≤ k, ∫ x in ball 0 (2 ^ j * s), f x ∂μ ≤ B * (2 ^ j * s) ^ 3) :
    ∫ x in ball 0 (2 ^ k * s), f x / max ‖x‖ s ^ 2 ∂μ ≤ 8 * B * (2 ^ k * s) := by
  have key {R r : ℝ} (hr : 0 < r) (hf : IntegrableOn f (ball 0 R) μ) (h₀ : ∀ x ∈ ball 0 R, 0 ≤ f x)
      {A : Set E} (hA : A ⊆ ball 0 R) (hAm : MeasurableSet A) (hAr : ∀ x ∈ A, r ≤ max ‖x‖ s) :
      ∫ x in A, f x / max ‖x‖ s ^ 2 ∂μ ≤ (∫ x in ball 0 R, f x ∂μ) / r ^ 2 := by
    refine (setIntegral_mono_on (integrableOn_div_max hs (hf.mono_set hA))
      ((hf.mono_set hA).div_const (r ^ 2)) hAm fun x hx => ?_).trans ?_
    · have := h₀ x (hA hx)
      have := hAr x hx
      gcongr
    · rw [integral_div]
      exact div_le_div_of_nonneg_right (setIntegral_mono_set hf
        (ae_restrict_of_forall_mem measurableSet_ball h₀) hA.eventuallyLE) (sq_nonneg r)
  induction k with
  | zero =>
    have h₁ := key hs hf h₀ subset_rfl measurableSet_ball fun x _ => le_max_right _ _
    have h₂ := h 0 le_rfl
    have h₃ := setIntegral_nonneg measurableSet_ball h₀ (μ := μ)
    rw [pow_zero, one_mul] at *
    have h₄ : 0 ≤ B := by
      by_contra hB
      nlinarith [pow_pos hs 3]
    refine h₁.trans ((div_le_iff₀ (by positivity)).2 (h₂.trans ?_))
    nlinarith [mul_nonneg h₄ (pow_pos hs 3).le]
  | succ k ih =>
    have hk : (2 : ℝ) ^ k * s ≤ 2 ^ (k + 1) * s := by
      gcongr
      · norm_num
      · omega
    have hsub : ball (0 : E) (2 ^ k * s) ⊆ ball 0 (2 ^ (k + 1) * s) := ball_subset_ball hk
    have h₁ := ih (hf.mono_set hsub) (fun x hx => h₀ x (hsub hx)) fun j hj => h j (by omega)
    have h₂ := key (r := 2 ^ k * s) (by positivity) hf h₀ (sdiff_subset (t := ball 0 (2 ^ k * s)))
      (measurableSet_ball.diff measurableSet_ball) fun x hx => le_max_of_le_left (by
        simpa using hx.2)
    rw [setIntegral_sdiff measurableSet_ball (integrableOn_div_max hs hf) hsub] at h₂
    have h₃ := div_le_div_of_nonneg_right (h (k + 1) le_rfl) (sq_nonneg (2 ^ k * s))
    have h₄ : B * (2 ^ (k + 1) * s) ^ 3 / (2 ^ k * s) ^ 2 = 8 * B * (2 ^ k * s) := by
      field_simp
      ring
    rw [h₄] at h₃
    calc _ ≤ 8 * B * (2 ^ k * s) + 8 * B * (2 ^ k * s) := by linarith
      _ = _ := by ring

/-- The errors for a thick curve. -/
theorem exists_error (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε U Z τ, 0 < ε → IsNearlyStandard J K U →
    (∀ x, J 0 x = I • x) → IsThickCurve J K ε U Z τ → ∀ t, 0 < t → closedBall 0 (2 * t) ⊆ U →
      ∃ E : ℂ × ℂ → ℝ, IntegrableOn E (ball 0 t) ∧ (∀ x ∈ ball 0 t, 0 ≤ E x) ∧
        (∀ r, C * ε ≤ r → r ≤ t →
          ∫ x in ball 0 r, E x ≤ C * r * ∫ x in ball 0 (2 * r), ‖τ x‖) ∧
        ∀ s, 0 < s → 2 * s ≤ t → (∫ x in ball 0 s, ‖τ x‖) / s ^ 2 ≤
          C * ((∫ x in ball 0 t, ‖τ x‖) / t ^ 2 + ∫ x in ball 0 t, E x / max ‖x‖ s ^ 2) := by
  obtain ⟨C₁, hC₁, hn⟩ := exists_norm_le_trace K
  obtain ⟨C₂, hv⟩ := exists_volume_le K
  obtain ⟨c, hc, hm⟩ := exists_integral_norm_div_le hC₁
  set b := |K| + C₁ with hb
  refine ⟨1 + c + |C₂| + |K| + b * |C₂|, by positivity, fun J ε U Z τ hε hJ hJ₀ h t ht hU => ?_⟩
  set C := 1 + c + |C₂| + |K| + b * |C₂| with hC
  have hτ : ContinuousOn τ (closedBall 0 (2 * t)) := h.contDiffOn.continuousOn.mono hU
  have htt : closedBall (0 : ℂ × ℂ) t ⊆ ball 0 (2 * t) := closedBall_subset_ball (by linarith)
  have htU : ball (0 : ℂ × ℂ) t ⊆ U :=
    (ball_subset_closedBall.trans htt).trans (ball_subset_closedBall.trans hU)
  have hi {r : ℝ} (hr : r ≤ 2 * t) : IntegrableOn (fun x => ‖τ x‖) (ball 0 r) :=
    (hτ.norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))
  -- the set where the form does not vanish
  set O := ball (0 : ℂ × ℂ) (2 * t) ∩ τ ⁻¹' {0}ᶜ with hO
  have hOo : IsOpen O := (hτ.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball
    isOpen_compl_singleton
  have hOZ : O ⊆ Z := fun x hx => by
    by_contra hxZ
    exact hx.2 (h.eq_zero x (hU (ball_subset_closedBall hx.1)) hxZ)
  let E : ℂ × ℂ → ℝ := fun x => |K| * (‖x‖ * ‖τ x‖) + O.indicator (fun _ => b / ε) x
  have hE₁ {r : ℝ} (hr : r ≤ 2 * t) : IntegrableOn (fun x => |K| * (‖x‖ * ‖τ x‖)) (ball 0 r) :=
    ((hi hr).bdd_mul (c := r) continuous_norm.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
        simpa using (mem_ball_zero_iff.1 hx).le)).const_mul _
  have hE₂ {r : ℝ} : IntegrableOn (O.indicator fun _ => b / ε) (ball 0 r) :=
    (integrableOn_const (by finiteness)).indicator hOo.measurableSet
  have hE₀ (x) : 0 ≤ E x := add_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => by positivity) x)
  refine ⟨E, (hE₁ (by linarith)).add hE₂, fun x _ => hE₀ x, fun r hr hrt => ?_,
    fun s hs hst => ?_⟩
  · have hCp : 1 ≤ C := by
      have : 0 ≤ c + |C₂| + |K| + b * |C₂| := by positivity
      linarith
    have hεr : ε ≤ r := (le_mul_of_one_le_left hε.le hCp).trans hr
    have hr₀ : 0 < r := hε.trans_le hεr
    have hC₂ : C₂ * ε ≤ r := by
      refine le_trans ?_ hr
      gcongr
      have : 0 ≤ 1 + c + |K| + b * |C₂| := by positivity
      linarith [le_abs_self C₂]
    set N := ∫ x in ball 0 (2 * r), ‖τ x‖ with hN
    have hN₀ : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
    have hmono {r' : ℝ} (hr' : r' ≤ 2 * r) : ∫ x in ball 0 r', ‖τ x‖ ≤ N :=
      setIntegral_mono_set (hi (by linarith)) (.of_forall fun _ => norm_nonneg _)
        (ball_subset_ball hr').eventuallyLE
    have h₁ : ∫ x in ball 0 r, |K| * (‖x‖ * ‖τ x‖) ≤ |K| * (r * N) := by
      rw [integral_const_mul]
      gcongr
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmono (r' := r) (by linarith)) hr₀.le)
      rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ((hi (by linarith)).const_mul r) measurableSet_ball
        fun x hx => ?_
      · exact (hi (by linarith)).bdd_mul (c := r) continuous_norm.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_ball fun x hx => by
            simpa using (mem_ball_zero_iff.1 hx).le)
      · have := (mem_ball_zero_iff.1 hx).le
        gcongr
    have h₂ : ∫ x in ball 0 r, O.indicator (fun _ => b / ε) x ≤ b * |C₂| * r * N := by
      rw [setIntegral_indicator hOo.measurableSet, setIntegral_const, smul_eq_mul]
      have i₁ : volume.real (ball 0 r ∩ O) ≤ volume.real (Z ∩ ball 0 r) :=
        measureReal_mono (fun x hx => ⟨hOZ hx.2, hx.1⟩)
          ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
      have i₂ := hv J ε U Z τ hε h 0 r hr₀.le
        ((closedBall_subset_closedBall (by linarith)).trans hU)
      have i₃ : C₂ * ε ^ 2 * ∫ x in ball 0 (r + C₂ * ε), ‖τ x‖ ≤ |C₂| * ε ^ 2 * N :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
          (hmono (by linarith)) (integral_nonneg fun _ => norm_nonneg _) (by positivity)
      calc _ ≤ |C₂| * ε ^ 2 * N * (b / ε) := by
            gcongr
            exact i₁.trans (i₂.trans i₃)
        _ = b * |C₂| * ε * N := by field_simp
        _ ≤ _ := by gcongr
    calc ∫ x in ball 0 r, E x = _ := integral_add (hE₁ (by linarith)) hE₂
      _ ≤ (|K| + b * |C₂|) * r * N := by linarith
      _ ≤ _ := by
        gcongr
        have : 0 ≤ 1 + c + |C₂| := by positivity
        linarith
  · have hEx {x : ℂ × ℂ} (hx : x ∈ ball 0 t) (hx₀ : τ x ≠ 0) :
        E x = |K| * (‖x‖ * ‖τ x‖) + b / ε :=
      congrArg _ (indicator_of_mem (show x ∈ O from ⟨htt (ball_subset_closedBall hx), hx₀⟩) _)
    have h0 : (0 : ℂ × ℂ) ∈ U := htU (mem_ball_self ht)
    refine (hm (E := E) isOpen_ball ((h.contDiffOn.of_le (by norm_cast)).mono
      (ball_subset_closedBall.trans hU)) (fun x hx => h.extDeriv_eq_zero x
        (hU (ball_subset_closedBall hx))) hs hst htt ((hE₁ (by linarith)).add hE₂)
        (fun x _ => hE₀ x) (fun x hx => ?_) fun x hx => ?_).trans ?_
    · by_cases hx₀ : τ x = 0
      · have := hE₀ x
        simp only [hx₀, norm_zero, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add]
        positivity
      · refine (hn J ε U Z τ hε hJ h x (htU hx)).trans ?_
        have : C₁ / ε ≤ E x := by
          rw [hEx hx hx₀]
          have : C₁ / ε ≤ b / ε := by
            gcongr
            linarith [abs_nonneg K]
          have : 0 ≤ |K| * (‖x‖ * ‖τ x‖) := by positivity
          linarith
        gcongr
    · by_cases hx₀ : τ x = 0
      · have := hE₀ x
        simp only [hx₀, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, neg_nonpos]
        positivity
      · have h₁ := h.neg_le x (htU hx) x
        have h₂ : |τ x ![x, J x x - I • x]| ≤ |K| * (‖x‖ * ‖τ x‖) * ‖x‖ ^ 2 := by
          have i₁ : ‖J x x - I • x‖ ≤ |K| * ‖x‖ * ‖x‖ := by
            rw [← hJ₀, ← sub_apply]
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            refine (hJ.norm_sub_le x 0 (htU hx) h0).trans ?_
            rw [sub_zero]
            gcongr
            exact le_abs_self K
          refine ((τ x).le_opNorm _).trans ?_
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
          calc _ ≤ ‖τ x‖ * (‖x‖ * (|K| * ‖x‖ * ‖x‖)) := by gcongr
            _ = _ := by ring
        have h₃ : τ x ![x, I • x] = τ x ![x, J x x] - τ x ![x, J x x - I • x] := by
          simp only [← twoForm_apply, map_sub]
          ring
        have h₄ : K / ε * ‖x‖ ^ 2 ≤ b / ε * ‖x‖ ^ 2 := by
          gcongr
          linarith [le_abs_self K]
        rw [hEx hx hx₀, h₃]
        linarith [(abs_le.1 h₂).2, (by ring : ‖x‖ ^ 2 * (|K| * (‖x‖ * ‖τ x‖) + b / ε) =
          |K| * (‖x‖ * ‖τ x‖) * ‖x‖ ^ 2 + b / ε * ‖x‖ ^ 2)]
    · refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (div_nonneg (integral_nonneg fun _ =>
        norm_nonneg _) (sq_nonneg t)) (integral_nonneg fun x => div_nonneg (hE₀ x) (sq_nonneg _)))
      have : 0 ≤ 1 + |C₂| + |K| + b * |C₂| := by positivity
      linarith

/-- Monotonicity about the origin, where the structure is standard. -/
theorem exists_integral_norm_le_zero (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε U Z τ, 0 < ε →
    IsNearlyStandard J K U → (∀ x, J 0 x = I • x) → IsThickCurve J K ε U Z τ → ∀ s t, C * ε ≤ s →
      s ≤ t → t ≤ C⁻¹ → closedBall 0 (2 * t) ⊆ U →
        (∫ q in ball 0 s, ‖τ q‖) / s ^ 2 ≤ C * (∫ q in ball 0 (2 * t), ‖τ q‖) / t ^ 2 := by
  obtain ⟨C, hC, hE⟩ := exists_error K
  -- the constants
  set A := 2 * C + 1 with hA
  have hA₁ : 1 ≤ A := by linarith
  set D := 4 * A + C + 64 * C ^ 2 with hD
  have hD₀ : 0 < D := by positivity
  refine ⟨D, hD₀, fun J ε U Z τ hε hJ hJ₀ h s t hs hst htD hU => ?_⟩
  have hs₀ : 0 < s := (mul_pos hD₀ hε).trans_le hs
  -- balls of radius `t / 2 ^ k`
  have key {t : ℝ} (htD : t ≤ D⁻¹) (hU : closedBall 0 (2 * t) ⊆ U) (k : ℕ) :
      ∀ s, 0 < s → D * ε ≤ s → 2 ^ k * s = t →
        ∫ q in ball 0 s, ‖τ q‖ ≤ A * ((∫ q in ball 0 (2 * t), ‖τ q‖) / t ^ 2) * s ^ 2 := by
    set L := (∫ q in ball 0 (2 * t), ‖τ q‖) / t ^ 2 with hL
    have hL₀ : 0 ≤ L := div_nonneg (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg t)
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs₀ hs hst
      have ht₀ : 0 < t := by rw [← hst]; positivity
      have hi : IntegrableOn (fun x => ‖τ x‖) (ball 0 (2 * t)) :=
        ((h.contDiffOn.continuousOn.mono hU).norm.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
      have hLt : L * t ^ 2 = ∫ q in ball 0 (2 * t), ‖τ q‖ := div_mul_cancel₀ _ (by positivity)
      have hN : ∫ q in ball 0 t, ‖τ q‖ ≤ L * t ^ 2 := by
        rw [hLt]
        exact setIntegral_mono_set hi (.of_forall fun _ => norm_nonneg _)
          (ball_subset_ball (by linarith)).eventuallyLE
      rcases k with - | k
      · rw [pow_zero, one_mul] at hst
        rw [hst]
        exact hN.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL₀ hA₁) (sq_nonneg t))
      obtain ⟨E, hEi, hE₀, hEr, hEs⟩ := hE J ε U Z τ hε hJ hJ₀ h t ht₀ hU
      have hst' : 2 * s ≤ t := by
        rw [← hst, pow_succ]
        have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
        nlinarith
      have h₁ := integral_div_sq_le (B := 4 * C * A * L) hs₀ (k + 1) (by rwa [hst])
        (by rwa [hst]) fun j hj => by
          set r := 2 ^ j * s with hr
          have hsr : s ≤ r := le_mul_of_one_le_left hs₀.le (one_le_pow₀ one_le_two)
          have hrt : r ≤ t := by
            rw [← hst, hr]
            gcongr
            exact one_le_two
          have hN : ∫ q in ball 0 (2 * r), ‖τ q‖ ≤ A * L * (2 * r) ^ 2 := by
            rcases hj.eq_or_lt with rfl | hj
            · rw [hst] at hr
              rw [hr, ← hLt]
              have : L ≤ A * L := le_mul_of_one_le_left hL₀ hA₁
              nlinarith [sq_nonneg t]
            · refine ih (k + 1 - (j + 1)) (by omega) (2 * r) (by linarith) (by linarith) ?_
              rw [← hst, hr, ← mul_assoc, ← mul_assoc, mul_assoc _ 2, ← pow_succ', ← pow_add]
              congr 2
              omega
          refine (hEr r ?_ hrt).trans ?_
          · refine le_trans ?_ (hs.trans hsr)
            gcongr
            rw [hD]
            nlinarith
          · have : 0 < r := hs₀.trans_le hsr
            calc _ ≤ C * r * (A * L * (2 * r) ^ 2) := by gcongr
              _ = _ := by ring
      rw [hst] at h₁
      have h₂ := hEs s hs₀ hst'
      rw [div_le_iff₀ (by positivity)] at h₂
      refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
      have h₃ : (∫ q in ball 0 t, ‖τ q‖) / t ^ 2 ≤ L := (div_le_iff₀ (by positivity)).2 hN
      have h₄ : 64 * C ^ 2 * t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left htD hD₀.le
        rw [mul_inv_cancel₀ hD₀.ne'] at this
        refine le_trans ?_ this
        gcongr
        rw [hD]
        linarith
      calc _ ≤ C * (L + 8 * (4 * C * A * L) * t) := by gcongr
        _ = C * L + 64 * C ^ 2 * t * (A * L / 2) := by ring
        _ ≤ C * L + 1 * (A * L / 2) := by gcongr
        _ ≤ A * L := by rw [hA]; nlinarith
  -- all radii
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near ((one_le_div hs₀).2 hst) one_lt_two
  rw [le_div_iff₀ hs₀] at hn₁
  rw [div_lt_iff₀ hs₀, pow_succ] at hn₂
  have h₁ := key (hn₁.trans htD) ((closedBall_subset_closedBall (by linarith)).trans hU) n s hs₀
    hs rfl
  rw [div_le_iff₀ (by positivity)]
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg s))
  have h₂ : 0 < 2 ^ n * s := by positivity
  have h₃ : 0 < t := hs₀.trans_le hst
  have h₄ : ∫ q in ball 0 (2 * (2 ^ n * s)), ‖τ q‖ ≤ ∫ q in ball 0 (2 * t), ‖τ q‖ :=
    setIntegral_mono_set (((h.contDiffOn.continuousOn.mono hU).norm.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
      (.of_forall fun _ => norm_nonneg _) (ball_subset_ball (by linarith)).eventuallyLE
  have h₅ : 0 ≤ ∫ q in ball 0 (2 * t), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
  calc _ ≤ A * ((∫ q in ball 0 (2 * t), ‖τ q‖) / (t / 2) ^ 2) := by
        gcongr
        linarith
    _ = 4 * A * (∫ q in ball 0 (2 * t), ‖τ q‖) / t ^ 2 := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        rw [hD]
        nlinarith

/-- A thick curve in a smaller set. -/
theorem IsThickCurve.mono {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K ε : ℝ} {U V Z : Set (ℂ × ℂ)}
    {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (h : IsThickCurve J K ε U Z τ) (hV : V ⊆ U) :
    IsThickCurve J K ε V Z τ where
  contDiffOn := h.contDiffOn.mono hV
  extDeriv_eq_zero p hp := h.extDeriv_eq_zero p (hV hp)
  eq_zero p hp := h.eq_zero p (hV hp)
  norm_le p hp := h.norm_le p (hV hp)
  neg_le p hp := h.neg_le p (hV hp)
  abs_sub_le p hp := h.abs_sub_le p (hV hp)
  le_integral p hp hpU := h.le_integral p hp (hpU.trans hV)
  exists_integral_eq p L hU := h.exists_integral_eq p L fun z hz => hV (hU z hz)

/-- An almost complex structure on a smaller set. -/
theorem IsNearlyStandard.mono {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ} {U V : Set (ℂ × ℂ)}
    (h : IsNearlyStandard J K U) (hV : V ⊆ U) : IsNearlyStandard J K V where
  apply_apply p hp := h.apply_apply p (hV hp)
  norm_sub_smul_le p hp := h.norm_sub_smul_le p (hV hp)
  norm_sub_le p q hp hq := h.norm_sub_le p q (hV hp) (hV hq)

/-- **Monotonicity**: the mass in balls grows at least like the square of the radius. -/
theorem exists_integral_norm_le (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε U Z τ, 0 < ε → IsNearlyStandard J K U →
    IsThickCurve J K ε U Z τ → ∀ p s t, C * ε ≤ s → s ≤ t → t ≤ C⁻¹ → closedBall p (2 * t) ⊆ U →
      (∫ q in ball p s, ‖τ q‖) / s ^ 2 ≤ C * (∫ q in ball p (2 * t), ‖τ q‖) / t ^ 2 := by
  obtain ⟨C, hC, hm⟩ := exists_integral_norm_le_zero (64 * K)
  set m := max 1 (64 * K) with hm₀
  have hm₁ : 1 ≤ m := le_max_left _ _
  refine ⟨512 ^ 2 * (C + 1) * m, by positivity, fun J ε U Z τ hε hJ h p s t hs hst ht hU => ?_⟩
  have hs₀ : 0 < s := (mul_pos (by positivity) hε).trans_le hs
  have ht₀ : 0 < t := hs₀.trans_le hst
  have hp : p ∈ ball p (2 * t) := mem_ball_self (by positivity)
  have hU' : ball p (2 * t) ⊆ U := ball_subset_closedBall.trans hU
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (h.norm_le p (hU' hp))
    rwa [le_div_iff₀ (by positivity), zero_mul] at this
  have hi : IntegrableOn τ (ball p (2 * t)) :=
    ((h.contDiffOn.continuousOn.mono hU).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hD : 1 ≤ 512 ^ 2 * (C + 1) * m := by nlinarith
  have hN {A : Set (ℂ × ℂ)} (hA : A ⊆ ball p (2 * t)) :
      ∫ q in A, ‖τ q‖ ≤ ∫ q in ball p (2 * t), ‖τ q‖ :=
    setIntegral_mono_set hi.norm (.of_forall fun _ => norm_nonneg _) hA.eventuallyLE
  have hN₀ : 0 ≤ ∫ q in ball p (2 * t), ‖τ q‖ := integral_nonneg fun _ => norm_nonneg _
  rcases le_or_gt t (8 * s) with hts | hts
  · calc _ ≤ (∫ q in ball p (2 * t), ‖τ q‖) / (t / 8) ^ 2 := by
          have := hN (ball_subset_ball (x := p) (by linarith : s ≤ 2 * t))
          gcongr
          linarith
      _ = 64 * (∫ q in ball p (2 * t), ‖τ q‖) / t ^ 2 := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          nlinarith
  obtain ⟨T, hT₀, hT₁⟩ := exists_equiv_apply_smul (hJ.apply_apply p (hU' hp)) (θ := 1 / 16)
    (by norm_num) (fun x => (hJ.norm_sub_smul_le p (hU' hp) x).trans_eq (by ring))
    (zero_lt_one.trans_le hm₁)
  have hm₂ : 0 < m := one_pos.trans_le hm₁
  have hT (y : ℂ × ℂ) : ‖m • T y - y‖ ≤ ‖y‖ / 2 := (hT₁ y).trans (by linarith [norm_nonneg y])
  have hmt : m * t ≤ 1 ∧ m * t ≤ C⁻¹ := by
    have h₁ : 512 ^ 2 * (C + 1) * m * t ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 512 ^ 2 * (C + 1) * m)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    have h₂ : 0 < m * t := by positivity
    have h₃ : 0 < m * t * C := by positivity
    rw [inv_eq_one_div, le_div_iff₀ hC]
    constructor <;> linarith
  have hV : MapsTo (fun y => p + T y) (ball 0 (m * t)) (ball p (2 * t)) := fun y hy => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    refine (T.toContinuousLinearMap.le_of_opNorm_le (norm_le_div hm₂ hT) y).trans_lt ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hm₂]
    linarith [mem_ball_zero_iff.1 hy]
  have h' := (h.mono hU').affine hε isOpen_ball hm₁ hT hV le_rfl
  have hJ' := (hJ.mono hU').affine hK hm₁ (le_max_right _ _) hT hT₀ hmt.1 hV
    (by linarith : 8 * K ≤ 64 * K)
  have key := hm _ (m * ε) _ _ _ (by positivity) hJ' (fun x => by
    change T.symm (J (p + T 0) (T x)) = _
    rw [map_zero, add_zero, hT₀, T.symm_apply_apply]) h' (2 * m * s) (m * t / 4) (by
      have : C * (m * ε) ≤ 512 ^ 2 * (C + 1) * m * ε := by
        have h₁ : 0 < m * ε := by positivity
        have h₂ : 0 < C * (m * ε) := by positivity
        linarith
      nlinarith) (by nlinarith) (by linarith [hmt.2, mul_pos hm₂ ht₀])
    (closedBall_subset_ball (by linarith [mul_pos hm₂ ht₀]))
  -- the masses in both coordinates
  have hA {r : ℝ} (hr : r ≤ m * t) : (fun y => p + T y) '' ball 0 r ⊆ ball p (2 * t) :=
    (hV.mono_left (ball_subset_ball hr)).image_subset
  have h₁ := le_integral_norm_comp (τ := τ) (a := p) (s := ball 0 (2 * m * s)) hm₂ hT
    measurableSet_ball (((h'.contDiffOn.continuousOn.mono (closedBall_subset_ball
      (by nlinarith))).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall)
  have h₂ := integral_norm_comp_le (τ := τ) (a := p) (s := ball 0 (2 * (m * t / 4))) hm₂ hT
    measurableSet_ball (hi.mono_set (hA (by linarith [mul_pos hm₂ ht₀])))
  have h₃ : ∫ q in ball p s, ‖τ q‖ ≤ ∫ q in (fun y => p + T y) '' ball 0 (2 * m * s), ‖τ q‖ := by
    refine setIntegral_mono_set (hi.mono_set (hA (by nlinarith))).norm
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun q hq => ⟨T.symm (q - p), ?_, by simp⟩)
    refine mem_ball_zero_iff.2 ((T.symm.toContinuousLinearMap.le_of_opNorm_le
      (norm_symm_le hm₂ hT) (q - p)).trans_lt ?_)
    have := mem_ball_iff_norm.1 hq
    gcongr
  have h₄ := hN (hA (r := 2 * (m * t / 4)) (by linarith [mul_pos hm₂ ht₀]))
  set N := ∫ q in ball p (2 * t), ‖τ q‖
  set N₁ := ∫ y in ball 0 (2 * m * s), ‖(τ (p + T y)).compContinuousLinearMap
    T.toContinuousLinearMap‖
  set N₂ := ∫ y in ball 0 (2 * (m * t / 4)), ‖(τ (p + T y)).compContinuousLinearMap
    T.toContinuousLinearMap‖
  calc _ ≤ 64 / m ^ 2 * N₁ / s ^ 2 := by
        gcongr
        rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
        exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg m)).trans h₁
    _ = 256 * (N₁ / (2 * m * s) ^ 2) := by
        field_simp
        ring
    _ ≤ 256 * (C * N₂ / (m * t / 4) ^ 2) := by gcongr
    _ ≤ 256 * (C * (64 * m ^ 2 * N) / (m * t / 4) ^ 2) := by
        have := h₂.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
        gcongr
    _ = 512 ^ 2 * C * N / t ^ 2 := by
        field_simp
        ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith) hN₀)
        (sq_nonneg t)

/-- **No point without its share of the mass**, at all scales. -/
theorem exists_sq_le_integral_norm (K : ℝ) : ∃ C, 0 < C ∧ ∀ J ε U Z τ, 0 < ε →
    IsNearlyStandard J K U → IsThickCurve J K ε U Z τ → ∀ p ∈ Z, ∀ s, C * ε ≤ s → s ≤ C⁻¹ →
      closedBall p s ⊆ U → s ^ 2 ≤ C * ∫ q in ball p s, ‖τ q‖ := by
  obtain ⟨C, hC, hm⟩ := exists_integral_norm_le K
  set b := C + |K| with hb
  refine ⟨2 * b + 4 * |K| * C * b ^ 2, by positivity, fun J ε U Z τ hε hJ h p hp s hs hsC hU => ?_⟩
  have hb₀ : 0 < b := by positivity
  have h₀ : 0 ≤ 4 * |K| * C * b ^ 2 := by positivity
  have hbs : 2 * b * ε ≤ s := le_trans (by gcongr; linarith) hs
  have hs₀ : 0 < s := (by positivity : 0 < 2 * b * ε).trans_le hbs
  have hKb : K * ε ≤ b * ε := by
    gcongr
    linarith [le_abs_self K]
  have hsub : closedBall p (K * ε) ⊆ closedBall p s :=
    closedBall_subset_closedBall (by linarith [mul_pos hb₀ hε])
  have h₁ := h.le_integral p hp (hsub.trans hU)
  have hCD : C ≤ 2 * b + 4 * |K| * C * b ^ 2 := by linarith [abs_nonneg K]
  have h₂ := hm J ε U Z τ hε hJ h p (b * ε) (s / 2) (by gcongr; linarith [abs_nonneg K])
    (by linarith) (by linarith [inv_anti₀ hC hCD]) (by rwa [mul_div_cancel₀ s two_ne_zero])
  rw [mul_div_cancel₀ s two_ne_zero, div_le_iff₀ (by positivity)] at h₂
  set N := ∫ q in ball p s, ‖τ q‖
  have hN : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have h₃ : ∫ q in ball p (K * ε), ‖τ q‖ ≤ ∫ q in ball p (b * ε), ‖τ q‖ :=
    setIntegral_mono_set (((h.contDiffOn.continuousOn.mono ((closedBall_subset_closedBall
      (by linarith [mul_pos hb₀ hε])).trans hU)).norm.integrableOn_compact
        (isCompact_closedBall p (b * ε))).mono_set ball_subset_closedBall)
      (.of_forall fun _ => norm_nonneg _) (ball_subset_ball hKb).eventuallyLE
  have h₄ : ε ^ 2 * s ^ 2 ≤ ε ^ 2 * (4 * |K| * C * b ^ 2 * N) :=
    calc _ ≤ |K| * (C * N / (s / 2) ^ 2 * (b * ε) ^ 2) * s ^ 2 := by
          gcongr
          refine h₁.trans (mul_le_mul (le_abs_self K) (h₃.trans h₂)
            (integral_nonneg fun _ => norm_nonneg _) (abs_nonneg K))
      _ = _ := by
          field_simp
          ring
  refine (le_of_mul_le_mul_left h₄ (by positivity)).trans ?_
  gcongr
  linarith

end EmbeddedContact
