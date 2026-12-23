/-
The closed-up level of a projection in flat space.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Detection.Inside

/-!
# The closed-up level of a projection in flat space

Let `p` be a map of `ℝ³ × ℝ²` to `ℝ²` that is the projection away from a ball of `ℝ³` and low down.
The level `p₂ = b` is closed up by the sides and the bottom of a box.  If the level is the product
of the line and a closed space less a point, then the closed-up level is the product of the line and
the closed space: the flat part of the level outside the box is folded down over its rim, and what
was far out comes close to the centre of the bottom.

## Main results

* `KirbySiebenmann.exists_homeomorph_prod`: the closed-up level is a product with the line.
-/

open Set Topology Filter

namespace KirbySiebenmann

/-- The flat part outside the box is folded down over its rim: the part up to `L` times the radius
`r` goes to the sides, the rest goes to the bottom. -/
private noncomputable def fold (r L : ℝ) (x : (Fin 3 → ℝ) × ℝ × ℝ) : (Fin 3 → ℝ) × ℝ × ℝ :=
  (min (r / max ‖x.1‖ r) (L * r ^ 2 / max ‖x.1‖ r ^ 2) • x.1,
    x.2.1, x.2.2 - min (max ‖x.1‖ r / r - 1) (L - 1))

private theorem continuous_fold {r L : ℝ} (hr : 0 < r) : Continuous (fold r L) := by
  have h (x : (Fin 3 → ℝ) × ℝ × ℝ) : max ‖x.1‖ r ≠ 0 := (lt_max_of_lt_right hr).ne'
  have h2 (x : (Fin 3 → ℝ) × ℝ × ℝ) : max ‖x.1‖ r ^ 2 ≠ 0 := pow_ne_zero 2 (h x)
  unfold fold
  fun_prop (disch := assumption)

private theorem fold_of_le {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) {x : (Fin 3 → ℝ) × ℝ × ℝ}
    (hx : ‖x.1‖ ≤ r) : fold r L x = x := by
  rw [fold, max_eq_right hx, div_self hr.ne', mul_div_cancel_right₀ _ (pow_ne_zero 2 hr.ne'),
    min_eq_left hL, sub_self, min_eq_left (sub_nonneg.2 hL), one_smul, sub_zero]

private theorem fold_of_le_of_le {r L : ℝ} (hr : 0 < r) {x : (Fin 3 → ℝ) × ℝ × ℝ}
    (hx : r ≤ ‖x.1‖) (hx' : ‖x.1‖ ≤ L * r) :
    fold r L x = ((r / ‖x.1‖) • x.1, x.2.1, x.2.2 - (‖x.1‖ / r - 1)) := by
  have h : 0 < ‖x.1‖ := hr.trans_le hx
  rw [fold, max_eq_left hx, min_eq_left, min_eq_left]
  · exact sub_le_sub_right ((div_le_iff₀ hr).2 hx') 1
  · rw [div_le_div_iff₀ h (pow_pos h 2)]
    nlinarith [mul_le_mul_of_nonneg_left hx' (mul_pos hr h).le]

private theorem fold_of_mul_le {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) {x : (Fin 3 → ℝ) × ℝ × ℝ}
    (hx : L * r ≤ ‖x.1‖) :
    fold r L x = ((L * r ^ 2 / ‖x.1‖ ^ 2) • x.1, x.2.1, x.2.2 - (L - 1)) := by
  have h1 : r ≤ ‖x.1‖ := (le_mul_of_one_le_left hr.le hL).trans hx
  have h : 0 < ‖x.1‖ := hr.trans_le h1
  rw [fold, max_eq_left h1, min_eq_right, min_eq_right]
  · exact sub_le_sub_right ((le_div_iff₀ hr).2 hx) 1
  · rw [div_le_div_iff₀ (pow_pos h 2) h]
    nlinarith [mul_le_mul_of_nonneg_left hx (mul_pos hr h).le]

private theorem eq_of_fold_eq {r L : ℝ} (hr : 0 < r) (hL : 1 ≤ L) {x y : (Fin 3 → ℝ) × ℝ × ℝ}
    (h : fold r L x = fold r L y) (hxy : ‖x.1‖ = ‖y.1‖) : x = y := by
  have h1 : 0 < max ‖y.1‖ r := lt_max_of_lt_right hr
  have h2 : 0 < L := by linarith
  have h3 : 0 < min (r / max ‖y.1‖ r) (L * r ^ 2 / max ‖y.1‖ r ^ 2) :=
    lt_min (by positivity) (by positivity)
  simp only [fold, hxy, Prod.mk.injEq, sub_left_inj] at h
  exact Prod.ext (smul_right_injective _ h3.ne' h.1) (Prod.ext h.2.1 h.2.2)

/-- The level `p₂ = b` is folded onto its closed-up form less the centres of the bottom. -/
private theorem exists_rimFold {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} {b C K : ℝ}
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C)
    (hK : 0 < K) (hb : C < b + K) :
    ∃ ρ : (Fin 3 → ℝ) × ℝ × ℝ → (Fin 3 → ℝ) × ℝ × ℝ, Continuous ρ ∧
      InjOn ρ {x | (p x).2 = b} ∧
      ρ '' {x | (p x).2 = b} = {x | inside p b K x = 0 ∧ ¬(x.1 = 0 ∧ x.2.2 = -(K + 1))} ∧
      (∀ x, (p x).2 = b → (p (ρ x)).1 = (p x).1) ∧
      ∀ ε > 0, ∃ B, ∀ x, (p x).2 = b → B ≤ ‖x.1‖ →
        (ρ x).2 = ((p x).1, -(K + 1)) ∧ ‖(ρ x).1‖ < ε := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  have hr : 0 < K + 1 := by linarith
  have hL : 1 ≤ b + K + 2 := by linarith
  have hflat {x : (Fin 3 → ℝ) × ℝ × ℝ} (hx : K + 1 ≤ ‖x.1‖) : p x = x.2 :=
    hout _ _ (Or.inl (by linarith))
  have hlow {x : (Fin 3 → ℝ) × ℝ × ℝ} (hx : (p x).2 = b) : -K < x.2.2 := by
    have h1 := (abs_le.1 ((norm_snd_le (p x - x.2)).trans (hC x.1 x.2))).2
    rw [Prod.snd_sub, hx] at h1
    linarith
  have hin {x : (Fin 3 → ℝ) × ℝ × ℝ} (h : ‖x.1‖ ≤ K + 1) : fold (K + 1) (b + K + 2) x = x :=
    fold_of_le hr hL h
  have hside {x : (Fin 3 → ℝ) × ℝ × ℝ} (hx : (p x).2 = b) (h : K + 1 ≤ ‖x.1‖)
      (h' : ‖x.1‖ ≤ (b + K + 2) * (K + 1)) :
      fold (K + 1) (b + K + 2) x =
        (((K + 1) / ‖x.1‖) • x.1, x.2.1, b + 1 - ‖x.1‖ / (K + 1)) := by
    rw [fold_of_le_of_le hr h h', ← hflat h, hx, sub_sub_eq_add_sub]
  have hbot {x : (Fin 3 → ℝ) × ℝ × ℝ} (hx : (p x).2 = b) (h : (b + K + 2) * (K + 1) ≤ ‖x.1‖) :
      fold (K + 1) (b + K + 2) x =
        (((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1, x.2.1, -(K + 1)) := by
    rw [fold_of_mul_le hr hL h, ← hflat ((le_mul_of_one_le_left hr.le hL).trans h), hx]
    congr 2
    ring
  have hnside {x : (Fin 3 → ℝ) × ℝ × ℝ} (h : K + 1 ≤ ‖x.1‖) :
      ‖((K + 1) / ‖x.1‖) • x.1‖ = K + 1 := by
    have h1 : 0 < ‖x.1‖ := hr.trans_le h
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h1.ne']
  have hnbot {x : (Fin 3 → ℝ) × ℝ × ℝ} (h : (b + K + 2) * (K + 1) ≤ ‖x.1‖) :
      ‖((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1‖ = (b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ := by
    have h1 : 0 < ‖x.1‖ := hr.trans_le ((le_mul_of_one_le_left hr.le hL).trans h)
    have h2 : 0 < b + K + 2 := by linarith
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨fold (K + 1) (b + K + 2), continuous_fold hr, ?_, ?_, fun x hx => ?_, fun ε hε => ?_⟩
  · intro x hx y hy hxy
    wlog h : ‖x.1‖ ≤ ‖y.1‖ generalizing x y
    · exact (this hy hx hxy.symm (le_of_not_ge h)).symm
    rcases le_or_gt ‖y.1‖ (K + 1) with h1 | h1
    · rwa [hin (h.trans h1), hin h1] at hxy
    rcases le_or_gt ‖x.1‖ (K + 1) with h2 | h2
    · rw [hin h2] at hxy
      rcases le_total ‖y.1‖ ((b + K + 2) * (K + 1)) with h3 | h3
      · rw [hside hy h1.le h3] at hxy
        have h4 : x.2.2 = b := by rw [← hflat (by rw [hxy, hnside h1.le]), hx]
        rw [hxy] at h4
        exact absurd ((div_eq_one_iff_eq hr.ne').1 (by linarith : ‖y.1‖ / (K + 1) = 1)) h1.ne'
      · rw [hbot hy h3] at hxy
        have := hlow hx
        rw [hxy] at this
        exact absurd this (by simp)
    refine eq_of_fold_eq hr hL hxy ?_
    have h0 : 0 < ‖x.1‖ := hr.trans h2
    have h0' : 0 < ‖y.1‖ := hr.trans h1
    have hL0 : 0 < b + K + 2 := by linarith
    rcases le_total ‖y.1‖ ((b + K + 2) * (K + 1)) with h3 | h3
    · rw [hside hx h2.le (h.trans h3), hside hy h1.le h3] at hxy
      simpa [hr.ne'] using congrArg (fun x => x.2.2) hxy
    rcases le_total ‖x.1‖ ((b + K + 2) * (K + 1)) with h4 | h4
    · rw [hside hx h2.le h4, hbot hy h3] at hxy
      have h5 := congrArg (fun x => ‖x.1‖) hxy
      have h6 := congrArg (fun x => x.2.2) hxy
      simp only [hnside h2.le, hnbot h3] at h5 h6
      have h7 : ‖x.1‖ = (b + K + 2) * (K + 1) := by
        rw [← div_eq_iff hr.ne']
        linarith
      rw [eq_div_iff h0'.ne'] at h5
      rw [h7]
      exact mul_left_cancel₀ hr.ne' (by rw [h5]; ring)
    · rw [hbot hx h4, hbot hy h3] at hxy
      have h5 := congrArg (fun x => ‖x.1‖) hxy
      simp only [hnbot h4, hnbot h3] at h5
      rw [div_eq_div_iff h0.ne' h0'.ne'] at h5
      exact (mul_left_cancel₀ (by positivity) h5).symm
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases le_total ‖x.1‖ (K + 1) with h | h
      · rw [hin h]
        have h1 := hlow hx
        refine ⟨?_, fun h2 => by linarith [h2.2]⟩
        rw [inside, hx, sub_self, max_eq_left (max_le (by linarith) (by linarith))]
      rcases le_total ‖x.1‖ ((b + K + 2) * (K + 1)) with h' | h'
      · rw [hside hx h h']
        have h1 := hnside h
        have h2 := (div_le_iff₀ hr).2 h'
        have h3 := (one_le_div hr).2 h
        refine ⟨?_, fun h2 => ?_⟩
        · rw [inside, hout _ _ (Or.inl (by rw [h1]; linarith)), h1, sub_self,
            max_eq_left (a := (0 : ℝ)) (by linarith), max_eq_right (by linarith)]
        · rw [show ((K + 1) / ‖x.1‖) • x.1 = 0 from h2.1, norm_zero] at h1
          exact hr.ne h1
      · rw [hbot hx h']
        have h1 := hnbot h'
        have h2 : 0 < ‖x.1‖ := hr.trans_le h
        have hL0 : 0 < b + K + 2 := by linarith
        refine ⟨?_, fun h3 => ?_⟩
        · rw [inside, hout _ _ (Or.inr (by simp)), h1, sub_self, max_eq_right (b := (0 : ℝ)),
            max_eq_right (by linarith)]
          rw [sub_nonpos, div_le_iff₀ h2]
          nlinarith [mul_le_mul_of_nonneg_left h' hr.le]
        · rw [show ((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1 = 0 from h3.1, norm_zero] at h1
          exact (by positivity : 0 < (b + K + 2) * (K + 1) ^ 2 / ‖x.1‖).ne h1
    · obtain ⟨hx, hc⟩ := hx
      have h1 : (p x).2 - b ≤ 0 := (le_max_left _ _).trans hx.le
      have h2 : ‖x.1‖ - (K + 1) ≤ 0 := (le_max_left _ _).trans ((le_max_right _ _).trans hx.le)
      have h3 : -(K + 1) - x.2.2 ≤ 0 := (le_max_right _ _).trans ((le_max_right _ _).trans hx.le)
      have hL0 : 0 < b + K + 2 := by linarith
      rcases h1.eq_or_lt with h4 | h4
      · exact ⟨x, sub_eq_zero.1 h4, hin (by linarith)⟩
      rcases h2.eq_or_lt with h5 | h5
      · rw [sub_eq_zero] at h5
        rw [hflat h5.ge] at h4
        have h6 : ‖(b + 1 - x.2.2) • x.1‖ = (b + 1 - x.2.2) * (K + 1) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), h5]
        have h7 : K + 1 ≤ ‖(b + 1 - x.2.2) • x.1‖ := by
          rw [h6]
          exact le_mul_of_one_le_left hr.le (by linarith)
        have h8 : (p ((b + 1 - x.2.2) • x.1, x.2.1, b)).2 = b := by rw [hflat h7]
        refine ⟨((b + 1 - x.2.2) • x.1, x.2.1, b), h8, ?_⟩
        rw [hside h8 h7]
        · have h9 : (K + 1) / ((b + 1 - x.2.2) * (K + 1)) * (b + 1 - x.2.2) = 1 := by
            field_simp [hr.ne', (by linarith : b + 1 - x.2.2 ≠ 0)]
          simp only [h6]
          rw [smul_smul, h9, one_smul, mul_div_cancel_right₀ _ hr.ne', sub_sub_cancel]
        · rw [h6]
          exact mul_le_mul_of_nonneg_right (by linarith) hr.le
      · have h6 : x.2.2 = -(K + 1) := by
          rcases h3.eq_or_lt with h | h
          · linarith
          · exact absurd hx (max_lt h4 (max_lt h5 h)).ne
        have h7 : 0 < ‖x.1‖ := norm_pos_iff.2 fun h => hc ⟨h, h6⟩
        have h8 : ‖((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1‖ =
            (b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          field_simp
        have h9 : (b + K + 2) * (K + 1) ≤ ‖((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1‖ := by
          rw [h8, le_div_iff₀ h7]
          nlinarith [mul_pos hL0 hr]
        have h10 : (p (((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1, x.2.1, b)).2 = b := by
          rw [hflat ((le_mul_of_one_le_left hr.le hL).trans h9)]
        refine ⟨(((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) • x.1, x.2.1, b), h10, ?_⟩
        rw [hbot h10 h9]
        have h11 : (b + K + 2) * (K + 1) ^ 2 / ((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖) ^ 2 *
            ((b + K + 2) * (K + 1) ^ 2 / ‖x.1‖ ^ 2) = 1 := by
          field_simp
        simp only [h8]
        rw [smul_smul, h11, one_smul, ← h6]
  · rcases le_total ‖x.1‖ (K + 1) with h | h
    · rw [hin h]
    rcases le_total ‖x.1‖ ((b + K + 2) * (K + 1)) with h' | h'
    · rw [hside hx h h', hflat h, hout _ _ (Or.inl (by rw [hnside h]; linarith))]
    · rw [hbot hx h', hflat h, hout _ _ (Or.inr (by simp))]
  · refine ⟨max ((b + K + 2) * (K + 1)) ((b + K + 2) * (K + 1) ^ 2 / ε + 1), fun x hx h => ?_⟩
    have h1 := (le_max_left _ _).trans h
    have h2 := (le_mul_of_one_le_left hr.le hL).trans h1
    rw [hbot hx h1, hnbot h1, hflat h2]
    refine ⟨rfl, ?_⟩
    rw [div_lt_comm₀ (hr.trans_le h2) hε]
    linarith [(le_max_right _ _).trans h]

/-- Over a neighbourhood of the missing point the level is far out. -/
private theorem eventually_le_norm {M : Type*} [TopologicalSpace M] [T2Space M]
    {m : M} {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} {b C : ℝ} (hp : Continuous p)
    (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C)
    (Φ : {y : M // y ≠ m} × ℝ ≃ₜ {x // (p x).2 = b}) (hΦ : ∀ y t, p (Φ (y, t)).1 = (t, b))
    (B t : ℝ) :
    ∀ᶠ q in 𝓝 (m, t), ∀ h : q.1 ≠ m, B ≤ ‖(Φ (⟨q.1, h⟩, q.2)).1.1‖ := by
  have hcpt : IsCompact {x : (Fin 3 → ℝ) × ℝ × ℝ |
      (p x).2 = b ∧ ‖x.1‖ ≤ B ∧ |(p x).1 - t| ≤ 1} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {x | (p x).2 = b} := isClosed_eq (by fun_prop) (by fun_prop)
      have h2 : IsClosed {x : (Fin 3 → ℝ) × ℝ × ℝ | ‖x.1‖ ≤ B} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have h3 : IsClosed {x | |(p x).1 - t| ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter h3)
    · refine (Metric.isBounded_closedBall (x := (0 : (Fin 3 → ℝ) × ℝ × ℝ))
        (r := max B (C + max (|t| + 1) |b|))).subset ?_
      rintro ⟨z, s⟩ ⟨h1, h2, h3⟩
      have h4 : ‖s‖ ≤ C + max (|t| + 1) |b| := by
        have h5 : ‖s‖ ≤ ‖p (z, s) - s‖ + ‖p (z, s)‖ := by
          simpa [sub_sub_cancel, add_comm, norm_sub_rev] using
            norm_sub_le (p (z, s)) (p (z, s) - s)
        refine h5.trans (add_le_add (hC z s) ?_)
        rw [Prod.norm_def]
        refine max_le_max ?_ (by rw [h1, Real.norm_eq_abs])
        rw [Real.norm_eq_abs]
        have := abs_sub_abs_le_abs_sub (p (z, s)).1 t
        linarith
      simp only [mem_closedBall_zero_iff, Prod.norm_def (x := (z, s))]
      exact max_le_max h2 h4
  have hN : IsCompact ((fun x : {y : M // y ≠ m} × ℝ => (x.1 : M)) ''
      (Φ ⁻¹' {x | ‖x.1.1‖ ≤ B ∧ |(p x.1).1 - t| ≤ 1})) := by
    refine IsCompact.image ?_ (by fun_prop)
    rw [← Homeomorph.isCompact_image Φ, image_preimage_eq _ Φ.surjective, Subtype.isCompact_iff]
    convert hcpt
    ext x
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_left, exists_prop,
      exists_eq_right_right]
    tauto
  have h1 : ∀ᶠ q : M × ℝ in 𝓝 (m, t), q.1 ∉ (fun x : {y : M // y ≠ m} × ℝ => (x.1 : M)) ''
      (Φ ⁻¹' {x | ‖x.1.1‖ ≤ B ∧ |(p x.1).1 - t| ≤ 1}) := by
    refine continuousAt_fst.eventually (hN.isClosed.isOpen_compl.mem_nhds ?_)
    rintro ⟨x, -, hx⟩
    exact x.1.2 hx
  have h2 : ∀ᶠ q : M × ℝ in 𝓝 (m, t), |q.2 - t| < 1 := by
    have : ContinuousAt (fun q : M × ℝ => |q.2 - t|) (m, t) := by fun_prop
    exact this.eventually (gt_mem_nhds (by simp))
  filter_upwards [h1, h2] with q h3 h4 h
  by_contra h5
  exact h3 ⟨(⟨q.1, h⟩, q.2), ⟨(not_le.1 h5).le, by rw [hΦ]; exact h4.le⟩, rfl⟩

/-- Let the level `p₂ = b` be the product of the line and of a compact space `M` less a point, over
the first coordinate of `p`.  Then the closed-up level is the product of `M` and the line. -/
theorem exists_homeomorph_prod {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {m : M} {p : (Fin 3 → ℝ) × ℝ × ℝ → ℝ × ℝ} {b C K : ℝ} (hp : Continuous p)
    (hout : ∀ z s, K ≤ ‖z‖ ∨ s.2 ≤ -K → p (z, s) = s) (hC : ∀ z s, ‖p (z, s) - s‖ ≤ C)
    (hK : 0 < K) (hb : C < b + K)
    (Φ : {y : M // y ≠ m} × ℝ ≃ₜ {x // (p x).2 = b}) (hΦ : ∀ y t, p (Φ (y, t)).1 = (t, b)) :
    ∃ e : {x // inside p b K x = 0} ≃ₜ M × ℝ, ∀ x, (e x).2 = (p x.1).1 := by
  classical
  obtain ⟨ρ, hρ, hinj, himg, hp1, hfar⟩ := exists_rimFold hout hC hK hb
  have hbot (z : Fin 3 → ℝ) (t : ℝ) : p (z, (t, -(K + 1))) = (t, -(K + 1)) :=
    hout _ _ (Or.inr (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 0)
  let G : M × ℝ → (Fin 3 → ℝ) × ℝ × ℝ := fun q =>
    if h : q.1 = m then (0, (q.2, -(K + 1))) else ρ (Φ (⟨q.1, h⟩, q.2)).1
  have hGm (t : ℝ) : G (m, t) = (0, (t, -(K + 1))) := dif_pos rfl
  have hGne (y : {y : M // y ≠ m}) (t : ℝ) : G (y, t) = ρ (Φ (y, t)).1 := dif_neg y.2
  have hG1 (q : M × ℝ) : (p (G q)).1 = q.2 := by
    obtain ⟨y, t⟩ := q
    by_cases h : y = m
    · subst h
      rw [hGm, hbot]
    · rw [hGne ⟨y, h⟩, hp1 _ (Φ _).2, hΦ]
  have hGc : Continuous G := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, t⟩
    by_cases h : y = m
    · subst h
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨B, hB⟩ := hfar ε hε
      have h1 : ∀ᶠ q : M × ℝ in 𝓝 (y, t), dist q.2 t < ε :=
        continuousAt_snd.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [eventually_le_norm hp hC Φ hΦ B t, h1] with q h2 h3
      have h4 : (G q).2 = (q.2, -(K + 1)) ∧ ‖(G q).1‖ < ε := by
        obtain ⟨y', t'⟩ := q
        by_cases h : y' = y
        · subst h
          rw [hGm]
          simpa using hε
        · rw [hGne ⟨y', h⟩]
          simpa only [hΦ] using hB _ (Φ (⟨y', h⟩, t')).2 (h2 h)
      rw [hGm, Prod.dist_eq, h4.1, Prod.dist_eq]
      simpa [hε] using ⟨h4.2, h3⟩
    · have ho : IsOpenEmbedding (Prod.map ((↑) : {y : M // y ≠ m} → M) (id : ℝ → ℝ)) :=
        (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).prodMap .id
      refine (ho.continuousAt_iff (x := (⟨y, h⟩, t))).1 (Continuous.continuousAt ?_)
      have h1 : G ∘ Prod.map ((↑) : {y : M // y ≠ m} → M) (id : ℝ → ℝ) =
          fun q => ρ (Φ q).1 := funext fun q => hGne q.1 q.2
      rw [h1]
      fun_prop
  have hmem (y : {y : M // y ≠ m}) (t : ℝ) : G (y, t) ∈
      {x | inside p b K x = 0 ∧ ¬(x.1 = 0 ∧ x.2.2 = -(K + 1))} := by
    rw [hGne, ← himg]
    exact mem_image_of_mem _ (Φ _).2
  have hGi : Function.Injective G := by
    rintro ⟨y, t⟩ ⟨y', t'⟩ h
    obtain rfl : t = t' := (hG1 (y, t)).symm.trans (h ▸ hG1 (y', t'))
    by_cases h1 : y = m <;> by_cases h2 : y' = m
    · rw [h1, h2]
    · subst h1
      exact absurd (by rw [← h, hGm]; simp) (hmem ⟨y', h2⟩ t).2
    · subst h2
      exact absurd (by rw [h, hGm]; simp) (hmem ⟨y, h1⟩ t).2
    · rw [hGne ⟨y, h1⟩, hGne ⟨y', h2⟩] at h
      simpa [Subtype.ext_iff] using Φ.injective (Subtype.ext (hinj (Φ _).2 (Φ _).2 h))
  have hGr : range G = {x | inside p b K x = 0} := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨⟨y, t⟩, rfl⟩
      by_cases h : y = m
      · subst h
        rw [hGm, mem_ofPred_eq, inside, hbot]
        simp only [norm_zero, sub_self]
        rw [max_eq_right (a := 0 - (K + 1)) (by linarith), max_eq_right (by linarith)]
      · exact (hmem ⟨y, h⟩ t).1
    · by_cases h : x.1 = 0 ∧ x.2.2 = -(K + 1)
      · exact ⟨(m, x.2.1), by rw [hGm, ← h.1, ← h.2]⟩
      · obtain ⟨y, hy, rfl⟩ : x ∈ ρ '' {x | (p x).2 = b} := by
          rw [himg]
          exact ⟨hx, h⟩
        exact ⟨((Φ.symm ⟨y, hy⟩).1, (Φ.symm ⟨y, hy⟩).2), by rw [hGne]; simp⟩
  have hGp : IsProperMap G := by
    refine isProperMap_of_comp_of_t2 hGc (g := fun x => (p x).1) (by fun_prop) ?_
    have h1 : (fun x => (p x).1) ∘ G = Prod.snd := funext hG1
    rw [h1]
    exact isProperMap_snd_of_compactSpace
  have hGe : IsClosedEmbedding G := .of_continuous_injective_isClosedMap hGc hGi hGp.isClosedMap
  let e := hGe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hGr)
  refine ⟨e.symm, fun x => ?_⟩
  obtain ⟨q, rfl⟩ := e.surjective x
  rw [e.symm_apply_apply]
  exact (hG1 q).symm

end KirbySiebenmann
