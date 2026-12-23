/-
Square integrable products of powers of the distance to an axis and of the normal coordinate.
-/
import Canon.Gauge.NahmPole.KernelElement.Witnesses.FlatForms
import Canon.Lemmas.StatementNotions.NahmPole.RadialIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Weights at a point of an axis

Near a point of the axis `x¹ = x² = y = 0` in the boundary of the half space the product of a power
of the distance to the axis and a power of `y` is square integrable for certain exponents only.

## Main results

* `KapustinWitten.AxisPower.memLp_axisDistance_mul_iff`: these exponents.
-/

open Set MeasureTheory Filter

noncomputable section

namespace KapustinWitten.AxisPower

/-- The open cone over a face of the cube: the `i`-th coordinate is the norm. -/
def faceCone (i : Fin 3) (r : ℝ) : Set (Fin 3 → ℝ) := {w | ‖w‖ < r ∧ 0 < w i ∧ w i = ‖w‖}

/-- A power of the norm is integrable on a ball if it is on the cone over one face. -/
theorem integrableOn_ball_of_faceCone {p r : ℝ}
    (h : IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) (faceCone 2 r)) :
    IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) {w | ‖w‖ < r} := by
  have hi : ∀ i, IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) (faceCone i r) := fun i => by
    set e := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap i 2)
    have he : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap i 2)
    have happ : ∀ w j, e w (Equiv.swap i 2 j) = w j := fun w j =>
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (Equiv.swap i 2) w j
    have hn : ∀ w, ‖e w‖ = ‖w‖ := fun w => by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
      · rw [← Equiv.swap_apply_self i 2 j, happ]
        exact norm_le_pi_norm w _
      · rw [← happ w j]
        exact norm_le_pi_norm (e w) _
    have h' := (he.integrableOn_comp_preimage e.measurableEmbedding).2 h
    have hs : e ⁻¹' faceCone 2 r = faceCone i r := by
      ext w
      have := happ w i
      rw [Equiv.swap_apply_left] at this
      simp [faceCone, hn, this]
    rw [hs] at h'
    simpa only [Function.comp_def, hn] using h'
  have hneg : ∀ i, IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ p) (Neg.neg ⁻¹' faceCone i r) :=
    fun i => by
      have h' :=
        ((Measure.measurePreserving_neg (volume : Measure (Fin 3 → ℝ))).integrableOn_comp_preimage
          (MeasurableEquiv.neg (Fin 3 → ℝ)).measurableEmbedding).2 (hi i)
      simpa [Function.comp_def] using h'
  refine ((integrableOn_finite_iUnion.2 fun i : Fin 3 => (hi i).union (hneg i)).union
    (integrableOn_singleton (x := (0 : Fin 3 → ℝ)) (hx := by simp))).mono_set fun w hw => ?_
  rcases eq_or_ne w 0 with rfl | h0
  · exact .inr rfl
  refine .inl ?_
  have h0 := norm_pos_iff.2 h0
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ‖w i‖
  have hi : ‖w i‖ = ‖w‖ := le_antisymm (norm_le_pi_norm w i)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      hi ▸ Finset.le_sup' (fun i => ‖w i‖) (Finset.mem_univ j))
  refine mem_iUnion.2 ⟨i, ?_⟩
  rcases abs_choice (w i) with h | h <;> rw [Real.norm_eq_abs, h] at hi
  · exact .inl ⟨hw, hi ▸ h0, hi⟩
  · exact .inr ⟨by simpa using hw, by simpa [hi] using h0, by simpa using hi⟩

/-- A function of the coordinates off the axis is integrable on a product with an interval of the
axis exactly when it is on the other factor. -/
theorem integrableOn_tail_iff (a : ℝ) {r : ℝ} (hr : 0 < r) {g : (Fin 3 → ℝ) → ℝ}
    (hg : Measurable g) (S : Set (Fin 3 → ℝ)) :
    IntegrableOn (fun z : Coord => g (Fin.tail z))
      {z | z 0 ∈ Ioo (a - r) (a + r) ∧ (Fin.tail z : Fin 3 → ℝ) ∈ S} ↔ IntegrableOn g S := by
  set e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e₀ volume volume := volume_preserving_piFinSuccAbove _ 0
  have hpre : {z : Coord | z 0 ∈ Ioo (a - r) (a + r) ∧ (Fin.tail z : Fin 3 → ℝ) ∈ S} =
      e₀ ⁻¹' (Ioo (a - r) (a + r) ×ˢ S) := by
    ext z
    simp [e₀, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  have hfun : (fun z : Coord => g (Fin.tail z)) = (g ∘ Prod.snd) ∘ e₀ := by
    funext z
    simp [e₀, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Function.comp_def]
  rw [hpre, hfun, hmp.integrableOn_comp_preimage e₀.measurableEmbedding, IntegrableOn,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← integrable_map_measure hg.aestronglyMeasurable measurable_snd.aemeasurable,
    Measure.map_snd_prod, integrable_smul_measure (by simp [Real.volume_Ioo, hr])
      (by simp [Real.volume_Ioo]), IntegrableOn]

/-- A product of powers of the coordinates is integrable on a cube for exponents above `-1`. -/
theorem integrableOn_prod_rpow {s u r : ℝ} (hs : -1 < s) (hu : -1 < u) (hr : 0 < r) :
    IntegrableOn (fun w : Fin 3 → ℝ => |w 0| ^ s * |w 1| ^ s * |w 2| ^ u)
      (univ.pi fun _ => Ioo (-r) r) := by
  have h1 : ∀ p : ℝ, -1 < p → IntegrableOn (fun x : ℝ => |x| ^ p) (Ioo (-r) r) := fun p hp => by
    have h0 : IntegrableOn (fun x : ℝ => |x| ^ p) (Ioo 0 r) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 hp).congr_fun
        (fun x hx => by simp only [abs_of_pos hx.1]) measurableSet_Ioo
    have h1 : IntegrableOn (fun x : ℝ => |x| ^ p) (Ioo (-r) 0) := by
      have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h0
      simpa [Function.comp_def] using h
    refine ((h0.union h1).union (integrableOn_singleton (x := (0 : ℝ)) (hx := by simp))).mono_set
      fun x hx => ?_
    rcases lt_trichotomy x 0 with h | h | h
    exacts [.inl (.inr ⟨hx.1, h⟩), .inr h, .inl (.inl ⟨h, hx.2⟩)]
  have h2 := Integrable.fintype_prod
    (μ := fun _ : Fin 3 => (volume : Measure ℝ).restrict (Ioo (-r) r))
    (f := ![fun x : ℝ => |x| ^ s, fun x : ℝ => |x| ^ s, fun x : ℝ => |x| ^ u]) fun i => by
      fin_cases i
      exacts [h1 s hs, h1 s hs, h1 u hu]
  rw [← Measure.restrict_pi_pi] at h2
  refine h2.congr (Eventually.of_forall fun w => ?_)
  simp [Fin.prod_univ_three]

/-- **A power of the distance to the axis times a power of `y` is square integrable near a point of
the axis exactly when the exponent of `y` is above `-1/2` and the sum of both above `-3/2`.** -/
theorem memLp_axisDistance_mul_iff (a₀ : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    MemLp (fun z : Coord => axisDistance z ^ a * z 3 ^ b) 2 (volume.restrict (halfBox a₀ r)) ↔
      -(1 / 2) < b ∧ -(3 / 2) < a + b := by
  set g : (Fin 3 → ℝ) → ℝ := fun w => ‖w‖ ^ (2 * a) * w 2 ^ (2 * b) with hgdef
  set S : Set (Fin 3 → ℝ) := {w | ‖w‖ < r ∧ 0 < w 2} with hS
  have hg : Measurable g :=
    (measurable_norm.pow_const _).mul ((measurable_pi_apply 2).pow_const _)
  have hsq : ∀ x p : ℝ, 0 ≤ x → (x ^ p) ^ 2 = x ^ (2 * p) := fun x p hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num [mul_comm]
  have hm : Measurable fun z : Coord => axisDistance z ^ a * z 3 ^ b :=
    (continuous_axisDistance.measurable.pow_const a).mul ((measurable_pi_apply 3).pow_const b)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have e : (fun z : Coord => (axisDistance z ^ a * z 3 ^ b) ^ 2) =ᵐ[volume.restrict (halfBox a₀ r)]
      fun z => g (Fin.tail z) := by
    filter_upwards [ae_restrict_mem (measurableSet_halfBox a₀ r)] with z hz
    rw [mul_pow, hsq _ _ (axisDistance_pos hz.2.2).le, hsq _ _ hz.2.2.le]
    rfl
  rw [integrable_congr e]
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · have hr4 : 0 < r / 4 := by positivity
    set B : Set Coord := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3 ⁻¹'
      (Ioo 0 (r / 4) ×ˢ Metric.ball ![a₀, r / 2, 0] (r / 4)) with hB
    have hBm : MeasurableSet B := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).measurable
      (measurableSet_Ioo.prod measurableSet_ball)
    have hmem : ∀ z ∈ B, (0 < z 3 ∧ z 3 < r / 4) ∧ |z 0 - a₀| < r / 4 ∧ |z 1 - r / 2| < r / 4 ∧
        |z 2| < r / 4 := fun z hz => by
      have h := (dist_pi_lt_iff hr4).1 (Metric.mem_ball.1 hz.2)
      exact ⟨hz.1, h 0, h 1, by simpa using (show |z 2 - 0| < r / 4 from h 2)⟩
    have hd : ∀ z ∈ B, r / 4 ≤ axisDistance z ∧ axisDistance z ≤ 3 * r / 4 := fun z hz => by
      obtain ⟨⟨h3, h3'⟩, -, h1, h2⟩ := hmem z hz
      rw [abs_lt] at h1 h2
      refine ⟨(show r / 4 ≤ |z 1| by linarith [le_abs_self (z 1)]).trans
        (norm_le_pi_norm (Fin.tail z : Fin 3 → ℝ) 0),
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      rw [Real.norm_eq_abs, abs_le]
      fin_cases i <;> simp [Fin.tail] <;> constructor <;> linarith
    have hsub : B ⊆ halfBox a₀ r := fun z hz => by
      obtain ⟨⟨h3, -⟩, h0, -⟩ := hmem z hz
      rw [abs_lt] at h0
      exact ⟨⟨by linarith, by linarith⟩, (hd z hz).2.trans_lt (by linarith), h3⟩
    set m := min ((r / 4) ^ (2 * a)) ((3 * r / 4) ^ (2 * a)) with hmdef
    have hm0 : 0 < m := lt_min (Real.rpow_pos_of_pos hr4 _) (Real.rpow_pos_of_pos (by positivity) _)
    have h3 : IntegrableOn (fun z : Coord => z 3 ^ (2 * b)) B := by
      refine Integrable.mono' ((h.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul m⁻¹)
        ((measurable_pi_apply 3).pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hBm] with z hz
      have hy : 0 < z 3 := (hmem z hz).1.1
      have hle : m ≤ axisDistance z ^ (2 * a) := by
        rcases le_total 0 a with ha | ha
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hr4.le (hd z hz).1 (by linarith))
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (axisDistance_pos hy)
            (hd z hz).2 (by linarith))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _)]
      change z 3 ^ (2 * b) ≤ m⁻¹ * (axisDistance z ^ (2 * a) * z 3 ^ (2 * b))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hy.le _) ((one_le_inv_mul₀ hm0).2 hle)
    have := (BallModel.integrableOn_rpow_box_iff _ _ hr4).1 h3
    linarith
  · have h1 : IntegrableOn g S := (integrableOn_tail_iff a₀ hr hg S).1 h
    have h2 : IntegrableOn (fun w : Fin 3 → ℝ => ‖w‖ ^ (2 * a + 2 * b)) (faceCone 2 r) := by
      refine (h1.mono_set fun w hw => ⟨hw.1, hw.2.1⟩).congr_fun (fun w hw => ?_)
        ((measurableSet_lt measurable_norm measurable_const).inter
          ((measurableSet_lt measurable_const (measurable_pi_apply 2)).inter
            (measurableSet_eq_fun (measurable_pi_apply 2) measurable_norm)))
      have h0 : 0 < ‖w‖ := hw.2.2 ▸ hw.2.1
      simp only [hgdef, hw.2.2, Real.rpow_add h0]
    have h3 := (integrableOn_halfBall_iff hr _).1
      ((integrableOn_ball_of_faceCone h2).mono_set fun w hw => hw.1)
    linarith
  · refine (integrableOn_tail_iff a₀ hr hg S).2 ?_
    obtain ⟨s, u, C, hs, hs0, hu, hC⟩ : ∃ s u C : ℝ, -1 < s ∧ s ≤ 0 ∧ -1 < u ∧
        ∀ w ∈ S, g w ≤ C * (‖w‖ ^ s * ‖w‖ ^ s * w 2 ^ u) := by
      rcases le_or_gt 0 a with ha | ha
      · refine ⟨0, 2 * b, r ^ (2 * a), by norm_num, le_rfl, by linarith, fun w hw => ?_⟩
        simp only [hgdef, Real.rpow_zero, one_mul]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hw.1.le (by linarith))
          (Real.rpow_nonneg hw.2.le _)
      · obtain ⟨t, ht, ht'⟩ := exists_between
          (show max 0 (-2 * a - 2) < min (-2 * a) (2 * b + 1) from
            max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
        obtain ⟨h1, h2⟩ := max_lt_iff.1 ht
        obtain ⟨h3, h4⟩ := lt_min_iff.1 ht'
        refine ⟨a + t / 2, 2 * b - t, 1, by linarith, by linarith, by linarith, fun w hw => ?_⟩
        have h2' : w 2 ≤ ‖w‖ := (le_abs_self _).trans (norm_le_pi_norm w 2)
        have h0 : 0 < ‖w‖ := hw.2.trans_le h2'
        rw [one_mul, ← Real.rpow_add h0]
        simp only [hgdef]
        rw [show 2 * a = (a + t / 2 + (a + t / 2)) + -t by ring, Real.rpow_add h0, mul_assoc,
          show 2 * b - t = -t + 2 * b by ring, Real.rpow_add hw.2 (-t)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hw.2 h2' (neg_nonpos.2 h1.le)) (Real.rpow_nonneg hw.2.le _))
            (Real.rpow_nonneg h0.le _)
    have hSm : MeasurableSet S := (measurableSet_lt measurable_norm measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 2))
    refine Integrable.mono' (((integrableOn_prod_rpow hs hu hr).mono_set
      fun w hw i _ => ?_).const_mul |C|) hg.aestronglyMeasurable ?_
    · exact abs_lt.1 ((norm_le_pi_norm w i).trans_lt hw.1)
    have hne : ∀ i : Fin 3, ∀ᵐ w : Fin 3 → ℝ ∂volume.restrict S, w i ≠ 0 := fun i =>
      ae_restrict_of_ae (Measure.ae_eval_ne (μ := fun _ => volume) i 0)
    filter_upwards [ae_restrict_mem hSm, hne 0, hne 1] with w hw h0 h1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg hw.2.le _)), abs_of_pos hw.2]
    have k : ∀ i, w i ≠ 0 → ‖w‖ ^ s ≤ |w i| ^ s := fun i hi =>
      Real.rpow_le_rpow_of_nonpos (abs_pos.2 hi) (norm_le_pi_norm w i) hs0
    refine (hC w hw).trans (mul_le_mul (le_abs_self C) ?_ ?_ (abs_nonneg _))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul (k 0 h0) (k 1 h1)
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg hw.2.le _)
    · exact mul_nonneg (mul_self_nonneg _) (Real.rpow_nonneg hw.2.le _)

end KapustinWitten.AxisPower

end
