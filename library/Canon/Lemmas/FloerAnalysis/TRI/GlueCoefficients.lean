/-
Coefficients on a glued punctured strip that are those of the pieces on their sides.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GlueSections

/-!
# Glued coefficients

Functions `a` and `b` on a glued strip that on the side of each piece are the moved coefficients
of that piece, as they are when the chart and the structures of the glued polygon are exact
concatenations, are coefficients of a quasilinear expression with the bound of the pieces: where
both sides apply the derivatives in the value are the same, and the term of order zero at the
zero section is the sum of the moved ones over the partition of the identity.

## Main results

* `FloerAnalysis.Punctured.exists_gluedCoefficients_near`: glued coefficients near the pieces.
* `FloerAnalysis.Punctured.exists_gluedCoefficients`: the glued coefficients, exactly.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

open GLUB (Coefficients)

/-- A translation of the height preserves null sets, whatever the punctures. -/
theorem quasiMeasurePreserving_moveTime (C C' : Finset ℝ) (τ : ℝ) :
    Measure.QuasiMeasurePreserving (moveTime τ) (puncturedMeasure C') (puncturedMeasure C) := by
  have hm := (measurePreserving_moveTime τ).measurable
  refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs h₀ => ?_⟩
  rw [Measure.map_apply hm hs]
  exact measure_eq_zero_iff_ae_notMem.2
    (ae_moveTime (measure_eq_zero_iff_ae_notMem.1 h₀) C' τ)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {R : Submodule ℝ V} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  (P : ∀ k, PuncturedPiece R (hC k) p (G k)) {T : ℝ}

/-- **Glued coefficients near those of the pieces.**  Functions that on the side of each piece are
moved coefficients `Q k` within `δ` of those of the piece are glued coefficients within `δ`, with
the larger bound of the two `Q k`. -/
theorem exists_gluedCoefficients_near (hN : IsLongNeck C T) (R₀ δ : ℝ)
    (Q : ∀ k, Coefficients (puncturedMeasure (C k)) p V)
    (hQr : ∀ k, (Q k).radius = (P k).coeff.radius)
    (hr : (P true).coeff.radius = (P false).coeff.radius)
    (a : ℝ × ℝ → V → V →L[ℝ] V) (b : ℝ × ℝ → V → V)
    (hab : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), x.2 ∈ neckSide T k →
      ∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
        a x z = (Q k).a (moveTime (glueShift T k) x) z ∧
          b x z = scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
            (Q k).b (moveTime (glueShift T k) x) z)
    (hclose : ∀ k, ∀ᵐ x ∂puncturedMeasure (C k), ∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
      ‖(Q k).a x z - (P k).coeff.a x z‖ ≤ δ ∧ ‖(Q k).Da x z - (P k).coeff.Da x z‖ ≤ δ ∧
        ‖(Q k).Db x z - (P k).coeff.Db x z‖ ≤ δ ∧
        ‖(Q k).b x z - (P k).coeff.b x z‖ ≤ δ * (‖z‖ + (core (C k) R₀).indicator 1 x)) :
    ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V, c.a = a ∧ c.b = b ∧
      IsGluedCoefficients P c R₀ (max (Q false).bound (Q true).bound) δ := by
  set μ := puncturedMeasure (gluePunctures C T)
  set ρ : Bool → ℝ × ℝ → ℝ := fun k =>
    scaleRatio (C k) (gluePunctures C T) (glueShift T k) with hρdef
  set mv : Bool → ℝ × ℝ → ℝ × ℝ := fun k => moveTime (glueShift T k) with hmvdef
  set r := (Q false).radius
  set B := max (Q false).bound (Q true).bound
  have hrad : ∀ k, (Q k).radius = r := by
    rintro ⟨⟩ <;> [rfl; exact (hQr true).trans (hr.trans (hQr false).symm)]
  have hradP : ∀ k, (P k).coeff.radius = r := fun k => (hQr k).symm.trans (hrad k)
  have hB : ∀ k, (Q k).bound ≤ B := by
    rintro ⟨⟩ <;> [exact le_max_left _ _; exact le_max_right _ _]
  set σ : ℝ × ℝ → Bool := fun x => decide (T < x.2) with hσdef
  have hσ : ∀ x : ℝ × ℝ, x.2 ∈ neckSide T (σ x) := fun x => by
    have := hN.four_le
    by_cases h : T < x.2 <;> simp [hσdef, h, neckSide] <;> linarith
  have hside : ∀ᵐ x ∂μ, ∀ k, x.2 ∈ neckSide T k → ∀ z ∈ closedBall (0 : V) r,
      (a x z = (Q k).a (mv k x) z ∧ b x z = ρ k x • (Q k).b (mv k x) z) ∧
        HasFDerivWithinAt (a x) ((Q k).Da (mv k x) z) (closedBall 0 r) z ∧
          HasFDerivWithinAt (b x) (ρ k x • (Q k).Db (mv k x) z) (closedBall 0 r) z := by
    filter_upwards [ae_all_iff.2 hab, ae_all_iff.2 fun k =>
        ae_moveTime (Q k).ae_hasFDeriv_a (gluePunctures C T) (glueShift T k),
      ae_all_iff.2 fun k =>
        ae_moveTime (Q k).ae_hasFDeriv_b (gluePunctures C T) (glueShift T k)]
      with x h h₁ h₂ k hk z hz
    have hz' : z ∈ closedBall (0 : V) (Q k).radius := by rw [hrad]; exact hz
    have e := h k hk
    rw [hradP] at e
    have d₁ := h₁ k z hz'
    have d₂ := (h₂ k z hz').const_smul (ρ k x)
    rw [hrad] at d₁ d₂
    exact ⟨e z hz, d₁.congr (fun w hw => (e w hw).1) (e z hz).1,
      d₂.congr (fun w hw => (e w hw).2) (e z hz).2⟩
  have hbd : ∀ᵐ x ∂μ, ∀ k, ∀ z ∈ closedBall (0 : V) r,
      (‖(Q k).a (mv k x) z‖ ≤ B ∧ ‖(Q k).Da (mv k x) z‖ ≤ B ∧
        ‖ρ k x • (Q k).Db (mv k x) z‖ ≤ B) ∧ ∀ z' ∈ closedBall (0 : V) r,
      ‖(Q k).Da (mv k x) z - (Q k).Da (mv k x) z'‖ ≤ B * ‖z - z'‖ ∧
        ‖ρ k x • (Q k).Db (mv k x) z - ρ k x • (Q k).Db (mv k x) z'‖ ≤
          B * ‖z - z'‖ := by
    filter_upwards [ae_all_iff.2 fun k =>
        ae_moveTime (Q k).ae_bound (gluePunctures C T) (glueShift T k),
      ae_all_iff.2 fun k =>
        ae_moveTime (Q k).ae_lipschitz (gluePunctures C T) (glueShift T k)]
      with x h₁ h₂ k z hz
    have hz' : z ∈ closedBall (0 : V) (Q k).radius := by rw [hrad]; exact hz
    have hle : ∀ w : V →L[ℝ] V, ‖ρ k x • w‖ ≤ ‖w‖ := fun w => by
      rw [norm_smul, Real.norm_of_nonneg (scaleRatio_nonneg ..)]
      exact mul_le_of_le_one_left (norm_nonneg w) (scaleRatio_le_one C T k x)
    obtain ⟨b₁, b₂, b₃⟩ := h₁ k z hz'
    refine ⟨⟨b₁.trans (hB k), b₂.trans (hB k), (hle _).trans (b₃.trans (hB k))⟩, fun w hw => ?_⟩
    obtain ⟨l₁, l₂⟩ := h₂ k z hz' w (by rw [hrad]; exact hw)
    have hBw := mul_le_mul_of_nonneg_right (hB k) (norm_nonneg (z - w))
    rw [← smul_sub]
    exact ⟨l₁.trans hBw, (hle _).trans (l₂.trans hBw)⟩
  have hmeas : ∀ u : ℝ × ℝ → V, AEStronglyMeasurable u μ →
      (∀ᵐ x ∂μ, u x ∈ closedBall (0 : V) r) → ∀ k,
      AEStronglyMeasurable (fun x => (Q k).a (mv k x) (u x)) μ ∧
        AEStronglyMeasurable (fun x => ρ k x • (Q k).b (mv k x) (u x)) μ ∧
        AEStronglyMeasurable (fun x => (Q k).Da (mv k x) (u x)) μ ∧
        AEStronglyMeasurable (fun x => ρ k x • (Q k).Db (mv k x) (u x)) μ := by
    intro u hu hball k
    have hq := quasiMeasurePreserving_moveTime (C k) (gluePunctures C T) (glueShift T k)
    obtain ⟨m₁, m₂, m₃, m₄⟩ := (Q k).aestronglyMeasurable_comp
      (u ∘ moveTime (-glueShift T k))
      (hu.comp_quasiMeasurePreserving (quasiMeasurePreserving_moveTime _ _ _))
      (by rw [hrad]; exact ae_moveTime hball (C k) _)
    have hρ : AEStronglyMeasurable (ρ k) μ :=
      ((measurable_scale _).1.mul ((measurable_scale _).2.comp
        (measurePreserving_moveTime _).measurable)).aestronglyMeasurable
    have hinv : ∀ x, moveTime (-glueShift T k) (mv k x) = x := fun x => moveTime_neg_moveTime _ x
    refine ⟨?_, hρ.smul ?_, ?_, hρ.smul ?_⟩
    · simpa [Function.comp_def, hinv] using m₁.comp_quasiMeasurePreserving hq
    · simpa [Function.comp_def, hinv] using m₂.comp_quasiMeasurePreserving hq
    · simpa [Function.comp_def, hinv] using m₃.comp_quasiMeasurePreserving hq
    · simpa [Function.comp_def, hinv] using m₄.comp_quasiMeasurePreserving hq
  have hpw : ∀ {E : Type _} [TopologicalSpace E]
      (f : Bool → ℝ × ℝ → E), (∀ k, AEStronglyMeasurable (f k) μ) →
      AEStronglyMeasurable (fun x => f (σ x) x) μ := by
    intro E _ f hf
    have he : (fun x => f (σ x) x) = {x : ℝ × ℝ | T < x.2}.piecewise (f true) (f false) := by
      funext x
      by_cases h : T < x.2 <;> simp [hσdef, h]
    rw [he]
    exact AEStronglyMeasurable.piecewise (measurableSet_lt measurable_const measurable_snd)
      (hf true).restrict (hf false).restrict
  have hzero : MemLp (fun x => b x 0) p μ := by
    have hterm : ∀ k, MemLp (fun x => partCut T k x.2 • b x 0) p μ := fun k => by
      refine (Lp.memLp (shiftValue (hN.isShiftCut_part k) (Q k).memLp_b_zero.toLp)).ae_eq ?_
      filter_upwards [coeFn_shiftValue_smul (hN.isShiftCut_part k)
          (Q k).memLp_b_zero.toLp,
        ae_moveTime (Q k).memLp_b_zero.coeFn_toLp (gluePunctures C T) (glueShift T k),
        hside] with x hx he hs
      rw [hx, he]
      rcases eq_or_ne (partCut T k x.2) 0 with h0 | h0
      · simp [h0]
      have hins : insCut T k x.2 ≠ 0 := fun h => h0 (by rw [← insCut_mul_partCut, h, zero_mul])
      have hmem : x.2 ∈ neckSide T k := by
        have := le_of_insCut_ne_zero (by linarith [hN.four_le]) hins
        cases k <;> simp only [neckSide, cond_true, cond_false, mem_Ici, mem_Iic] at this ⊢ <;>
          linarith
      rw [(hs k hmem 0 (mem_closedBall_self (hrad k ▸ (Q k).radius_pos).le)).1.2]
    refine ((hterm true).add (hterm false)).ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, ← add_smul, partCut_add, one_smul]
  refine ⟨{
    a := a
    b := b
    Da := fun x z => (Q (σ x)).Da (mv (σ x) x) z
    Db := fun x z => ρ (σ x) x • (Q (σ x)).Db (mv (σ x) x) z
    radius := r
    bound := B
    radius_pos := (Q false).radius_pos
    bound_nonneg := (Q false).bound_nonneg.trans (le_max_left _ _)
    ae_hasFDeriv_a := hside.mono fun x h z hz => (h _ (hσ x) z hz).2.1
    ae_hasFDeriv_b := hside.mono fun x h z hz => (h _ (hσ x) z hz).2.2
    ae_bound := by
      filter_upwards [hside, hbd] with x h h' z hz
      rw [(h _ (hσ x) z hz).1.1]
      exact (h' _ z hz).1
    ae_lipschitz := hbd.mono fun x h z hz z' hz' => (h _ z hz).2 z' hz'
    aestronglyMeasurable_comp := fun u hu hball => by
      have hk := hmeas u hu hball
      refine ⟨(hpw _ fun k => (hk k).1).congr ?_, (hpw _ fun k => (hk k).2.1).congr ?_,
        hpw (fun k x => (Q k).Da (mv k x) (u x)) fun k => (hk k).2.2.1,
        hpw (fun k x => ρ k x • (Q k).Db (mv k x) (u x)) fun k => (hk k).2.2.2⟩
      · filter_upwards [hside, hball] with x h hx using ((h _ (hσ x) _ hx).1.1).symm
      · filter_upwards [hside, hball] with x h hx using ((h _ (hσ x) _ hx).1.2).symm
    memLp_b_zero := hzero }, rfl, rfl, fun k => (hradP k).symm, le_rfl, fun k => ?_⟩
  filter_upwards [hside, ae_moveTime (hclose k) (gluePunctures C T) (glueShift T k)]
    with x h hc hk z hz
  have hcz := hc z hz
  rw [hradP] at hz
  obtain ⟨⟨e₁, e₂⟩, d₁, d₂⟩ := h k hk z hz
  obtain ⟨-, d₁', d₂'⟩ := h _ (hσ x) z hz
  have hu : UniqueDiffWithinAt ℝ (closedBall (0 : V) r) z :=
    uniqueDiffOn_convex (convex_closedBall _ _)
      ((nonempty_ball.2 (Q false).radius_pos).mono ball_subset_interior_closedBall) z hz
  have hρ0 : 0 ≤ ρ k x := scaleRatio_nonneg ..
  have hρ1 : ρ k x ≤ 1 := scaleRatio_le_one C T k x
  simp only [hρdef, hmvdef] at e₁ e₂ d₁ d₂ d₁' d₂' hρ0 hρ1 ⊢
  rw [hu.eq d₁' d₁, hu.eq d₂' d₂, e₁, e₂]
  obtain ⟨c₁, c₂, c₃, c₄⟩ := hcz
  refine ⟨c₁, c₂, ?_, ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans c₃
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hρ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hρ1).trans c₄

/-- **The glued coefficients.**  Functions that on the side of each piece are its moved
coefficients are glued coefficients, exactly, with the larger bound of the two pieces. -/
theorem exists_gluedCoefficients (hN : IsLongNeck C T) (R₀ : ℝ)
    (hr : (P true).coeff.radius = (P false).coeff.radius)
    (a : ℝ × ℝ → V → V →L[ℝ] V) (b : ℝ × ℝ → V → V)
    (hab : ∀ k, ∀ᵐ x ∂puncturedMeasure (gluePunctures C T), x.2 ∈ neckSide T k →
      ∀ z ∈ closedBall (0 : V) (P k).coeff.radius,
        a x z = (P k).coeff.a (moveTime (glueShift T k) x) z ∧
          b x z = scaleRatio (C k) (gluePunctures C T) (glueShift T k) x •
            (P k).coeff.b (moveTime (glueShift T k) x) z) :
    ∃ c : Coefficients (puncturedMeasure (gluePunctures C T)) p V, c.a = a ∧ c.b = b ∧
      IsGluedCoefficients P c R₀ (max (P false).coeff.bound (P true).coeff.bound) 0 :=
  exists_gluedCoefficients_near P hN R₀ 0 (fun k => (P k).coeff) (fun _ => rfl) hr a b hab fun k =>
    Eventually.of_forall fun x z _ => by
      simp only [sub_self, zero_mul]
      exact ⟨norm_zero.le, (norm_zero (E := V →L[ℝ] V →L[ℝ] V)).le, norm_zero.le, norm_zero.le⟩

end FloerAnalysis.Punctured
