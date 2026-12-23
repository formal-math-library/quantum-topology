/-
Gauges of glued and moved representatives.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField

/-!
# Gauges of glued and moved representatives

Two gauges that are constant in time near the ends glue, the second one turned by the shift of
the first, to a gauge of the glued representative whose shift is the sum, and its potential is
glued from the potential of the first and the turned potential of the second.  A gauge moved in
time, and carried by a change of frame, is a gauge of the moved representative.

## Main results

* `FloerAnalysis.Orientation.gaugePotential_mul_turn`: the potential of a turned gauge.
* `FloerAnalysis.Orientation.IsGauge.exists_glue`: glued gauges.
* `FloerAnalysis.Orientation.IsGauge.exists_static_potential`: static gauges have static
  potentials.
* `FloerAnalysis.Orientation.IsGauge.reframe`: moved gauges.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

/-- A function that stands still near an end has there the value of its limit. -/
theorem eq_of_convergesAtEnd_static {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : ConvergesAtEnd f l σ) {R s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hf : ∀ t', R ≤ ((σ : ℤ) : ℝ) * t' → f (s, t') = f (s, t)) :
    f (s, t) = l s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨T, hT⟩ := exists_norm_sub_le_of_convergesAtEnd h hε
  have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R T) = max R T := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  rw [← hf (((σ : ℤ) : ℝ) * max R T) ((le_max_left R T).trans_eq e.symm), dist_eq_norm]
  exact hT (s, ((σ : ℤ) : ℝ) * max R T) ⟨hs, mem_univ _⟩ ((le_max_right R T).trans_eq e.symm)

variable {d : ℕ}

/-- A rotation follows a rotation with the speeds added. -/
theorem endRotation_mul_endRotation (φ ψ : Fin d → ℝ) (s : ℝ) :
    TR.endRotation φ s * TR.endRotation ψ s = TR.endRotation (φ + ψ) s :=
  ContinuousLinearMap.ext fun v => endRotation_comp φ ψ s v

/-- A shift followed by a turn is the sum of the shifts. -/
theorem shiftEnd_add_turn (k k' : ℤ) (a : Fin d → ℝ) :
    shiftEnd k' a + shiftEnd k (0 : Fin d → ℝ) = shiftEnd (k + k') a := by
  funext i
  simp only [Pi.add_apply, shiftEnd, Pi.zero_apply]
  split <;> push_cast <;> ring

/-- The inverse of a turned field. -/
theorem inverse_mul_turn {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A) (k : ℤ) (s : ℝ) :
    Ring.inverse (A * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s) =
      TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s * Ring.inverse A := by
  set T := TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) s
  set T' := TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) s
  have hu : IsUnit (A * T) := hA.mul (isUnit_endRotation _ _)
  have hT : T * T' = 1 := ContinuousLinearMap.ext fun v => by
    have := turn_inv (-k) s v
    rwa [neg_neg] at this
  refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ hu) ?_
  rw [mul_assoc, ← mul_assoc T, hT, one_mul, Ring.mul_inverse_cancel _ hA]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The potential in a gauge as a product of endomorphisms. -/
theorem gaugePotential_eq (r : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (p : ℝ × ℝ) : gaugePotential r G p = Ring.inverse (G p) *
      (fderivWithin ℝ G strip p (1, 0) + frameStructure r p * fderivWithin ℝ G strip p (0, 1) +
        r.potential p * G p) :=
  rfl

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- The potential of a turned gauge is the turned potential. -/
theorem gaugePotential_mul_turn (r : StripRep d X) {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G strip) (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ strip) (hu : IsUnit (G p)) :
    gaugePotential r (fun q => G q * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1) p =
      turnPotential k (gaugePotential r G) p := by
  set T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) q.1
  have hTd : ContDiff ℝ ∞ T := (TR.contDiff_endRotation _).comp contDiff_fst
  have hd : ∀ v, fderivWithin ℝ (fun q => G q * T q) strip p v =
      G p * fderivWithin ℝ T strip p v + fderivWithin ℝ G strip p v * T p := by
    intro v
    show fderivWithin ℝ (fun q => (G q).comp (T q)) strip p v = _
    rw [fderivWithin_clm_comp (uniqueDiffOn_strip p hp)
      ((hG p hp).differentiableWithinAt (by simp))
      ((hTd.differentiable (by simp) p).differentiableWithinAt)]
    rfl
  rw [gaugePotential_eq, hd, hd, show fderivWithin ℝ T strip p (1, 0) = _ from
    (fderivWithin_turn k hp).1, show fderivWithin ℝ T strip p (0, 1) = _ from
    (fderivWithin_turn k hp).2, inverse_mul_turn hu]
  show _ = TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1 *
      (gaugePotential r G p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) +
    diagI (shiftEnd k (0 : Fin d → ℝ))
  rw [gaugePotential_eq, mul_zero, zero_add]
  set Rk := TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1
  set Rm := TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) p.1
  set D := diagI (d := d) (shiftEnd k (0 : Fin d → ℝ))
  have hR : Rm * Rk = 1 := ContinuousLinearMap.ext fun v => turn_inv k p.1 v
  show Rm * Ring.inverse (G p) * (G p * (Rk * D) + fderivWithin ℝ G strip p (1, 0) * Rk +
      frameStructure r p * (fderivWithin ℝ G strip p (0, 1) * Rk) + r.potential p * (G p * Rk)) = _
  have h1 : Rm * Ring.inverse (G p) * (G p * (Rk * D)) = D := by
    rw [mul_assoc, Ring.inverse_mul_cancel_left _ _ hu, ← mul_assoc, hR, one_mul]
  simp only [mul_add, add_mul]
  rw [h1]
  simp only [mul_assoc]
  abel

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Locality of the potential in a gauge, and its behaviour in time. -/
theorem gaugePotential_eq_translate {r q : StripRep d X}
    {G H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ} {p : ℝ × ℝ} (hp : p ∈ strip)
    (hj : frameStructure q p = frameStructure r (p.1, p.2 - c))
    (hb : q.potential p = r.potential (p.1, p.2 - c))
    (hG : H =ᶠ[𝓝[strip] p] fun w => G (w.1, w.2 - c)) :
    gaugePotential q H p = gaugePotential r G (p.1, p.2 - c) := by
  have e : ∀ v, fderivWithin ℝ H strip p v = fderivWithin ℝ G strip (p.1, p.2 - c) v := by
    intro v
    rw [hG.fderivWithin_eq (hG.eq_of_nhdsWithin hp),
      show (fun w : ℝ × ℝ => G (w.1, w.2 - c)) = fun w => G (w + ((0 : ℝ), -c)) by
        funext w; simp [sub_eq_add_neg, Prod.add_def],
      fderivWithin_comp_add_right, vadd_strip]
    simp [sub_eq_add_neg, Prod.add_def]
  rw [gaugePotential_eq, gaugePotential_eq, e, e, hj, hb, hG.eq_of_nhdsWithin hp]

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Fields that agree where they overlap glue to a smooth field. -/
theorem contDiffOn_glueField {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} {T ε : ℝ} (hf : ContDiffOn ℝ ∞ f strip) (hg : ContDiffOn ℝ ∞ g strip)
    (hε : 0 < ε)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| < ε → f (s, t + T) = g (s, t - T)) :
    ContDiffOn ℝ ∞ (glueField f g T) strip := by
  intro p hp
  have hsh : ∀ {u : ℝ × ℝ → F}, ContDiffOn ℝ ∞ u strip → ∀ c,
      ContDiffWithinAt ℝ ∞ (fun q => u (q.1, q.2 + c)) strip p := fun hu c =>
    (hu.comp (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
      fun q hq => ⟨hq.1, mem_univ _⟩) p hp
  rcases le_or_gt p.2 0 with h | h
  · refine (hsh hf T).congr_of_eventuallyEq ?_ (if_pos h)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds (h.trans_lt hε)))] with q hqs hq
    rw [glueField]
    split_ifs with hq0
    · rfl
    · exact (he q.1 hqs.1 q.2 (abs_lt.2 ⟨by linarith, hq⟩)).symm
  · refine (hsh hg (-T)).congr_of_eventuallyEq ?_ (if_neg (not_le.2 h))
    filter_upwards [nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))] with q hq
    exact if_neg (not_le.2 hq)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X}
  {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {r r' : StripRep d X}
  {F : FramedTori (d := d) Tα Tβ} {k k' : ℤ} {G G' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The end of a field that is moved in time and carried to another frame along the moved map. -/
theorem convergesAtEnd_frameChange {q : StripRep d X} {c : ℝ} (hq : q.IsOver φ)
    (hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c)) {w : X} {σ : ℤˣ}
    {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (he : q.HasEnd w σ)
    (hG : ConvergesAtEnd (fun p => (r.frameInChart w p).comp (G p)) H σ) :
    ConvergesAtEnd (fun p => (q.frameInChart w p).comp (frameChange r q c p * G (p.1, p.2 - c)))
      H σ := by
  obtain ⟨-, -, -, -, ⟨R, hR⟩, -, -, -⟩ := he
  refine convergesAtEnd_congr_tail (R₀ := R) (convergesAtEnd_translate hG c) fun p hp hpR => ?_
  show q.frameInChart w p * (frameChange r q c p * G (p.1, p.2 - c)) =
    r.frameInChart w (p.1, p.2 - c) * G (p.1, p.2 - c)
  rw [frameChange_eq_chart hq hp (hm p hp) (hR p hp hpR.le), ← mul_assoc, ← mul_assoc,
    Ring.mul_inverse_cancel _ (frameInChart_inverse (hq.2.1 p hp) (hR p hp hpR.le)), one_mul]

/-- The potential in a moved field is the moved one, when the change of frame carries the one
operator to the other. -/
theorem gaugePotential_reframe {q : StripRep d X} {c : ℝ} (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c)) (hG : ContDiffOn ℝ ∞ G strip)
    (hu : ∀ p ∈ strip, IsUnit (G p)) {p : ℝ × ℝ} (hp : p ∈ strip)
    (hW : fderivWithin ℝ (frameChange r q c) strip p (1, 0) +
        frameStructure q p * fderivWithin ℝ (frameChange r q c) strip p (0, 1) +
        q.potential p * frameChange r q c p =
      frameChange r q c p * r.potential (p.1, p.2 - c)) :
    gaugePotential q (fun p => frameChange r q c p * G (p.1, p.2 - c)) p =
      gaugePotential r G (p.1, p.2 - c) := by
  have hsp : (p.1, p.2 - c) ∈ strip := ⟨hp.1, mem_univ _⟩
  obtain ⟨a1, a2⟩ := hq.2.1 p hp
  obtain ⟨b1, b2⟩ := hr.2.1 _ hsp
  set W := frameChange r q c p
  have hWu : IsUnit W :=
    (show IsUnit (q.coframe p) from ⟨⟨_, q.frame p, a2, a1⟩, rfl⟩).mul
      (show IsUnit (r.frame (p.1, p.2 - c)) from ⟨⟨_, r.coframe _, b1, b2⟩, rfl⟩)
  have hj : frameStructure q p * W = W * frameStructure r (p.1, p.2 - c) := by
    ext v : 1
    show q.coframe p (Complex.I • q.frame p (q.coframe p (r.frame (p.1, p.2 - c) v))) =
      q.coframe p (r.frame (p.1, p.2 - c) (r.coframe (p.1, p.2 - c)
        (Complex.I • r.frame (p.1, p.2 - c) v)))
    have e1 := DFunLike.congr_fun a1 (r.frame (p.1, p.2 - c) v)
    have e2 := DFunLike.congr_fun b1 (Complex.I • r.frame (p.1, p.2 - c) v)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
    rw [e1, e2]
  have hGc : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => G (w.1, w.2 - c)) strip :=
    hG.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      fun w hw => ⟨hw.1, mem_univ _⟩
  have hd : ∀ v, fderivWithin ℝ (fun w => frameChange r q c w * G (w.1, w.2 - c)) strip p v =
      W * fderivWithin ℝ G strip (p.1, p.2 - c) v +
        fderivWithin ℝ (frameChange r q c) strip p v * G (p.1, p.2 - c) := by
    intro v
    show fderivWithin ℝ (fun w => (frameChange r q c w).comp (G (w.1, w.2 - c))) strip p v = _
    rw [fderivWithin_clm_comp (uniqueDiffOn_strip p hp)
      ((contDiffOn_frameChange hr hq hm p hp).differentiableWithinAt (by simp))
      ((hGc p hp).differentiableWithinAt (by simp)),
      show (fun w : ℝ × ℝ => G (w.1, w.2 - c)) = fun w => G (w + ((0 : ℝ), -c)) by
        funext w; simp [sub_eq_add_neg, Prod.add_def],
      fderivWithin_comp_add_right, vadd_strip]
    simp [sub_eq_add_neg, Prod.add_def]
    rfl
  rw [gaugePotential_eq, gaugePotential_eq, hd, hd]
  set g := G (p.1, p.2 - c)
  have hgu : IsUnit g := hu _ hsp
  have hinv : Ring.inverse (W * g) = Ring.inverse g * Ring.inverse W := by
    refine left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (hWu.mul hgu)) ?_
    rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ hgu, Ring.mul_inverse_cancel _ hWu]
  rw [hinv, mul_assoc]
  refine congrArg _ ?_
  calc Ring.inverse W * (W * fderivWithin ℝ G strip (p.1, p.2 - c) (1, 0) +
        fderivWithin ℝ (frameChange r q c) strip p (1, 0) * g +
        frameStructure q p * (W * fderivWithin ℝ G strip (p.1, p.2 - c) (0, 1) +
          fderivWithin ℝ (frameChange r q c) strip p (0, 1) * g) + q.potential p * (W * g))
      = Ring.inverse W * (W * fderivWithin ℝ G strip (p.1, p.2 - c) (1, 0) +
          frameStructure q p * W * fderivWithin ℝ G strip (p.1, p.2 - c) (0, 1) +
          (fderivWithin ℝ (frameChange r q c) strip p (1, 0) +
            frameStructure q p * fderivWithin ℝ (frameChange r q c) strip p (0, 1) +
            q.potential p * W) * g) := by
        simp only [mul_add, add_mul, mul_assoc]
        abel
    _ = fderivWithin ℝ G strip (p.1, p.2 - c) (1, 0) +
          frameStructure r (p.1, p.2 - c) * fderivWithin ℝ G strip (p.1, p.2 - c) (0, 1) +
          r.potential (p.1, p.2 - c) * g := by
        rw [hW, hj]
        simp only [mul_add, mul_assoc, Ring.inverse_mul_cancel_left _ _ hWu]

namespace IsGauge

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where a representative and its gauge stand still, the gauge has the value of its limit. -/
theorem mul_eq_of_static {w : X} {σ : ℤˣ}
    (he : r.HasEnd w σ) {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart w p).comp (G p)) H σ) {R s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : R ≤ ((σ : ℤ) : ℝ) * t)
    (hst : ∀ t', R ≤ ((σ : ℤ) : ℝ) * t' → r.map (s, t') = r.map (s, t) ∧
      r.frame (s, t') = r.frame (s, t) ∧ G (s, t') = G (s, t)) :
    r.map (s, t) = w ∧ r.frameInChart w (s, t) * G (s, t) = H s := by
  obtain ⟨-, -, -, -, ⟨R₀, hR₀⟩, hmap, -, -⟩ := he
  have hb : (s, t) ∈ strip := ⟨hs, mem_univ _⟩
  have hsrc : r.map (s, t) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) w).source := by
    have e : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * max R R₀) = max R R₀ := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    rw [← (hst _ ((le_max_left R R₀).trans_eq e.symm)).1]
    exact hR₀ _ ⟨hs, mem_univ _⟩ ((le_max_right R R₀).trans_eq e.symm)
  refine ⟨(extChartAt 𝓘(ℝ, Fin d → ℂ) w).injOn hsrc (mem_extChartAt_source w)
    (eq_of_convergesAtEnd_static hmap hs fun t' ht' => by rw [(hst t' ht').1]), ?_⟩
  refine eq_of_convergesAtEnd_static (R := R) hlim hs fun t' ht' => ?_
  obtain ⟨e1, e2, e3⟩ := hst t' ht'
  rw [frameInChart_eq, frameInChart_eq, e1, e2, e3]

/-- **Glued gauges.**  For representatives that stand still beyond `R` with the same frame where
they meet, and gauges constant in time beyond `R'`, for all long gluing times the glued gauge is
one of the glued representative, and its potential is glued from the two potentials. -/
theorem exists_glue (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hG : IsGauge F r x y k G)
    (hG' : IsGauge F r' y z k' G') {R : ℝ} (hst : r.IsStaticBeyond R)
    (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {R' : ℝ}
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G (s, t) = G (s, t'))
    (hG'st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G' (s, t) = G' (s, t')) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsGauge F (r.glue r' T) x z (k + k')
        (glueField G (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T) ∧
      EqOn (gaugePotential (r.glue r' T)
          (glueField G (fun p => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1) T))
        (glueField (gaugePotential r G) (turnPotential k (gaugePotential r' G')) T) strip := by
  set M := max |R| |R'| with hM
  have hMR : |R| ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := (abs_nonneg R).trans hMR
  have hRa : R ≤ |R| := le_abs_self R
  have hR'M : R' ≤ M := (le_abs_self R').trans (le_max_right _ _)
  refine ⟨M + 1, fun T hT => ?_⟩
  set H := fun p : ℝ × ℝ => G' p * TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) p.1 with hH
  have hsh : ∀ {p : ℝ × ℝ} (c : ℝ), p ∈ strip → (p.1, p.2 + c) ∈ strip :=
    fun c hp => ⟨hp.1, mem_univ _⟩
  -- the two gauges agree where they meet
  have hagree : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t₁ ≥ M, ∀ t₂ ≤ -M,
      r.map (s, t₁) = r'.map (s, t₂) ∧ r.frame (s, t₁) = r'.frame (s, t₂) ∧
        G (s, t₁) = H (s, t₂) := by
    intro s hs t₁ ht₁ t₂ ht₂
    have a1 : R ≤ |t₁| := by linarith [le_abs_self t₁]
    have a2 : R ≤ |t₂| := by linarith [neg_le_abs t₂]
    have hlate := fun (t' : ℝ) (ht' : M ≤ t') => hst s t' t₁
      (mul_nonneg (hM0.trans ht') (hM0.trans ht₁)) (by linarith [le_abs_self t']) a1
    have hearly := fun (t' : ℝ) (ht' : t' ≤ -M) => hst' s t' t₂
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
      (by linarith [neg_le_abs t']) a2
    obtain ⟨m₁, g₁⟩ := mul_eq_of_static hr.2.2.2.2.2.2 hG.right (R := M) hs
      (t := t₁) (by simpa using ht₁) fun t' ht' => by
        replace ht' : M ≤ t' := by simpa using ht'
        exact ⟨(hlate t' ht').1, (hlate t' ht').2.1, hGst s hs t' t₁
          (mul_nonneg (hM0.trans ht') (hM0.trans ht₁)) (by linarith [le_abs_self t'])
          (by linarith [le_abs_self t₁])⟩
    obtain ⟨m₂, g₂⟩ := mul_eq_of_static hr'.2.2.2.2.2.1 hG'.left (R := M) hs
      (t := t₂) (by simp; linarith) fun t' ht' => by
        replace ht' : t' ≤ -M := by simp at ht'; linarith
        exact ⟨(hearly t' ht').1, (hearly t' ht').2.1, hG'st s hs t' t₂
          (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))
          (by linarith [neg_le_abs t']) (by linarith [neg_le_abs t₂])⟩
    have ef : r.frame (s, t₁) = r'.frame (s, t₂) := by
      have h1 : r.frame (s, |R|) = r.frame (s, t₁) := (hst s |R| t₁
        (mul_nonneg (abs_nonneg R) (hM0.trans ht₁)) (hRa.trans (le_abs_self _)) a1).2.1
      have h2 : r'.frame (s, -|R|) = r'.frame (s, t₂) := (hst' s (-|R|) t₂
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [abs_nonneg R]) (by linarith))
        (by rw [abs_neg, abs_abs]; exact hRa) a2).2.1
      rw [← h1, hseam s hs, h2]
    refine ⟨m₁.trans m₂.symm, ef, ?_⟩
    have hu : IsUnit (r.frameInChart y (s, t₁)) := frameInChart_inverse
      (hr.2.1 _ ⟨hs, mem_univ _⟩) (m₁.symm ▸ mem_extChartAt_source y)
    have efc : r'.frameInChart y (s, t₂) = r.frameInChart y (s, t₁) := by
      rw [frameInChart_eq, frameInChart_eq, m₁, m₂, ef]
    rw [efc] at g₂
    refine hu.mul_left_cancel (g₁.trans ?_)
    simp only [hH]
    rw [← mul_assoc, g₂]
    show _ * TR.endRotation (shiftEnd k (F.angle y)) s =
      _ * TR.endRotation (F.angle y) s * _
    rw [mul_assoc, endRotation_mul_endRotation]
    congr 3
    conv_rhs => rw [← shiftEnd_zero (F.angle y), shiftEnd_add_turn, add_zero]
  have hHs : ContDiffOn ℝ ∞ H strip :=
    hG'.contDiffOn.clm_comp ((TR.contDiff_endRotation _).comp contDiff_fst).contDiffOn
  have hHu : ∀ {p : ℝ × ℝ}, p ∈ strip → IsUnit (H p) := fun hp =>
    (hG'.isUnit hp).mul (isUnit_endRotation _ _)
  have hedge : ∀ {s : ℝ}, s = 0 ∨ s = 1 → ∀ t v, H (s, t) v = G' (s, t) v := fun he t v => by
    simp only [hH, mul_apply_eq_comp, endRotation_shiftEnd_edge k he]
  set Gl := glueField G H T with hGl
  have hframe : ∀ p : ℝ × ℝ, (r.glue r' T).frame p =
      if p.2 ≤ 0 then r.frame (p.1, p.2 + T) else r'.frame (p.1, p.2 - T) := fun p => rfl
  have hmap : ∀ p : ℝ × ℝ, (r.glue r' T).map p =
      if p.2 ≤ 0 then r.map (p.1, p.2 + T) else r'.map (p.1, p.2 - T) := fun p => rfl
  have hGlp : ∀ p : ℝ × ℝ, Gl p =
      if p.2 ≤ 0 then G (p.1, p.2 + T) else H (p.1, p.2 - T) := fun p => rfl
  refine ⟨⟨?_, fun p hp => ?_, fun p hp v => ?_, fun t v => ?_, fun t v => ?_, ?_, ?_⟩,
    fun p hp => ?_⟩
  · exact contDiffOn_glueField hG.contDiffOn hHs (ε := 1) one_pos fun s hs t ht => by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      exact (hagree s hs (t + T) (by linarith) (t - T) (by linarith)).2.2
  · rw [hGlp]
    split_ifs
    exacts [hG.bijective _ (hsh T hp),
      ContinuousLinearMap.isUnit_iff_bijective.1 (hHu ⟨hp.1, mem_univ _⟩)]
  · rw [hframe, hGlp]
    split_ifs
    · exact hG.map_smul_I _ (hsh T hp) v
    · simp only [hH, mul_apply_eq_comp, TR.endRotation_smul_I]
      exact hG'.map_smul_I (p.1, p.2 - T) ⟨hp.1, mem_univ _⟩ _
  · rw [hframe, hGlp]
    show _ = F.frameβ (if t ≤ 0 then r.map _ else r'.map _) v
    split_ifs
    · exact hG.edge_zero _ v
    · rw [hedge (Or.inl rfl)]
      exact hG'.edge_zero _ v
  · rw [hframe, hGlp]
    show _ = F.frameα (if t ≤ 0 then r.map _ else r'.map _) v
    split_ifs
    · exact hG.edge_one _ v
    · rw [hedge (Or.inr rfl)]
      exact hG'.edge_one _ v
  · refine convergesAtEnd_congr_tail (R₀ := 0) (convergesAtEnd_translate hG.left (-T))
      fun q _ hq => ?_
    replace hq : q.2 ≤ 0 := by simp at hq; linarith
    simp only [frameInChart_eq, hframe, hmap, hGlp, if_pos hq, sub_neg_eq_add]
  · have hz := (ContinuousLinearMap.isUnit_iff_bijective (f := (F.frameβ z).restrictScalars ℝ)).2
      (F.bijective_β z (mem_inter_of_isOver hr').2.2)
    have hl := (hG'.endLimit_frameInChart_mul hr' hr'.2.2.2.2.2.2
      (H := fun s => (F.frameβ z).restrictScalars ℝ * TR.endRotation (shiftEnd k' (F.angle z)) s)
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG'.right).mul
      (EndLimit.of_fst (TR.contDiff_endRotation (shiftEnd k (0 : Fin d → ℝ))).contDiffOn 1)
    have hl' := (hl.congr_limit (m := fun s => ((F.frameβ z).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd (k + k') (F.angle z)) s)) fun s _ => by
        show _ = _ * _ * _
        rw [mul_assoc, endRotation_mul_endRotation, shiftEnd_add_turn]
        rfl).convergesAtEnd
    refine convergesAtEnd_congr_tail (R₀ := 0) (convergesAtEnd_translate hl' T) fun q _ hq => ?_
    replace hq : ¬q.2 ≤ 0 := by simp at hq; linarith
    simp only [frameInChart_eq, hframe, hmap, hGlp, if_neg hq, hH]
    rw [mul_assoc]
    rfl
  · obtain ⟨s, t⟩ := p
    by_cases h : t ≤ 0
    · rw [glueField, if_pos h]
      have e := gaugePotential_eq_translate (r := r) (q := r.glue r' T) (G := G) (H := Gl)
        (c := -T) hp ?_ ?_ ?_
      · simpa using e
      · simp [frameStructure, StripRep.glue, StripRep.frame, StripRep.coframe, h]
      · simp [StripRep.glue, StripRep.potential, h]
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show ((s, t) : ℝ × ℝ).2 < 1 by simp; linarith)))] with w hw hw1
        replace hw1 : w.2 < 1 := hw1
        rw [hGlp]
        split_ifs with hw0
        · simp
        · exact ((hagree w.1 hw.1 (w.2 - -T) (by linarith [not_le.1 hw0]) (w.2 - T)
            (by linarith)).2.2).symm
    · rw [glueField, if_neg h,
        ← gaugePotential_mul_turn r' hG'.contDiffOn k (p := (s, t - T)) ⟨hp.1, mem_univ _⟩
          (hG'.isUnit ⟨hp.1, mem_univ _⟩)]
      refine gaugePotential_eq_translate (r := r') (q := r.glue r' T) (c := T) hp ?_ ?_ ?_
      · simp [frameStructure, StripRep.glue, StripRep.frame, StripRep.coframe, h]
      · simp [StripRep.glue, StripRep.potential, h]
      · filter_upwards [nhdsWithin_le_nhds (continuous_snd.continuousAt.preimage_mem_nhds
            (Ioi_mem_nhds (show 0 < ((s, t) : ℝ × ℝ).2 by simpa using h)))] with w hw
        exact if_neg (not_le.2 hw)

/-- **Moved gauges.**  A gauge moved in time and carried to another frame along the moved map is
a gauge there. -/
theorem reframe {q : StripRep d X} {c : ℝ} (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ strip, q.map p = r.map (p.1, p.2 - c)) (hG : IsGauge F r x y k G) :
    IsGauge F q x y k (fun p => frameChange r q c p * G (p.1, p.2 - c)) := by
  have hsh : ∀ {p : ℝ × ℝ}, p ∈ strip → (p.1, p.2 - c) ∈ strip := fun hp => ⟨hp.1, mem_univ _⟩
  have happ : ∀ {p : ℝ × ℝ}, p ∈ strip → ∀ v,
      q.frame p ((frameChange r q c p * G (p.1, p.2 - c)) v) =
        r.frame (p.1, p.2 - c) (G (p.1, p.2 - c) v) := fun hp v =>
    DFunLike.congr_fun (hq.2.1 _ hp).1 _
  have hu : ∀ {p : ℝ × ℝ}, p ∈ strip → IsUnit (frameChange r q c p) := fun {p} hp => by
    obtain ⟨a1, a2⟩ := hq.2.1 p hp
    obtain ⟨b1, b2⟩ := hr.2.1 _ (hsh hp)
    exact (show IsUnit (q.coframe p) from ⟨⟨_, q.frame p, a2, a1⟩, rfl⟩).mul
      (show IsUnit (r.frame (p.1, p.2 - c)) from ⟨⟨_, r.coframe _, b1, b2⟩, rfl⟩)
  have h0 : ∀ t, ((0 : ℝ), t) ∈ strip := fun t => ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have h1 : ∀ t, ((1 : ℝ), t) ∈ strip := fun t => ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  refine ⟨(contDiffOn_frameChange hr hq hm).clm_comp (hG.contDiffOn.comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun p hp => hsh hp),
    fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1 ((hu hp).mul (hG.isUnit (hsh hp))),
    fun p hp v => ?_, fun t v => ?_, fun t v => ?_,
    convergesAtEnd_frameChange hq hm hq.2.2.2.2.2.1 hG.left,
    convergesAtEnd_frameChange hq hm hq.2.2.2.2.2.2 hG.right⟩
  · rw [happ hp, happ hp]
    exact hG.map_smul_I _ (hsh hp) v
  · rw [happ (h0 t), hm _ (h0 t)]
    exact hG.edge_zero _ v
  · rw [happ (h1 t), hm _ (h1 t)]
    exact hG.edge_one _ v

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Static gauges have static potentials.**  A field static beyond some time, with the ends of
the potential, is on the strip the potential in a gauge constant in time near the ends of a
representative that stands still there. -/
theorem exists_static_potential (hr : r.IsOver φ) (hG : IsGauge F r x y k G) {R : ℝ}
    (hst : r.IsStaticBeyond R) {R' : ℝ}
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 ≤ t * t' → R' ≤ |t| → R' ≤ |t'| →
      G (s, t) = G (s, t')) :
    ∃ (R₁ : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      EqOn S (gaugePotential r G) strip ∧ IsPotential (F.angle x) (shiftEnd k (F.angle y)) S ∧
      IsStatic (F.angle x) (shiftEnd k (F.angle y)) R₁ S := by
  set M := max |R| |R'|
  have hM : 0 ≤ M := (abs_nonneg R).trans (le_max_left _ _)
  have hMR : R ≤ M := (le_abs_self R).trans (le_max_left _ _)
  have hMR' : R' ≤ M := (le_abs_self R').trans (le_max_right _ _)
  set cl : ℝ → ℝ := fun s => max 0 (min 1 s) with hcl
  have hclI : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have heq : EqOn (fun p : ℝ × ℝ => gaugePotential r G (cl p.1, p.2)) (gaugePotential r G) strip :=
    fun p hp => by simp [hcl, hp.1.1, hp.1.2]
  have hP := hG.isPotential hr
  have hstill : ∀ (σ : ℤˣ) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ t t' : ℝ,
      M + 1 ≤ ((σ : ℤ) : ℝ) * t → M + 1 ≤ ((σ : ℤ) : ℝ) * t' →
      gaugePotential r G (s, t) = gaugePotential r G (s, t') := by
    intro σ s hs t t' ht ht'
    have hsig : ∀ {u : ℝ}, M ≤ ((σ : ℤ) : ℝ) * u → M ≤ |u| := fun {u} h => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h
      exacts [h.trans (le_abs_self u), by linarith [neg_le_abs u]]
    have hpair : ∀ {u v : ℝ}, M ≤ ((σ : ℤ) : ℝ) * u → M ≤ ((σ : ℤ) : ℝ) * v → 0 ≤ u * v :=
      fun {u v} h h' => by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h h' <;> nlinarith
    have hs' : ∀ u : ℝ, (s, u) ∈ strip := fun u => ⟨hs, mem_univ _⟩
    obtain ⟨-, e2, e3⟩ := hst s t t' (hpair (by linarith) (by linarith))
      (hMR.trans (hsig (by linarith))) (hMR.trans (hsig (by linarith)))
    have hco : r.coframe (s, t) = r.coframe (s, t') := by
      obtain ⟨-, a⟩ := hr.2.1 (s, t) (hs' t)
      obtain ⟨b, -⟩ := hr.2.1 (s, t') (hs' t')
      rw [e2] at a
      exact left_inv_eq_right_inv (a := r.frame (s, t')) (b := r.coframe (s, t))
        (c := r.coframe (s, t')) a b
    have e := gaugePotential_eq_translate (r := r) (q := r) (G := G) (H := G) (c := t - t')
      (hs' t) (by simp [frameStructure, hco, e2]) (by simp [e3]) ?_
    · simpa using e
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((continuous_const.mul continuous_snd).continuousAt.preimage_mem_nhds
          (Ioi_mem_nhds (show M + 1 / 2 < ((σ : ℤ) : ℝ) * ((s, t) : ℝ × ℝ).2 by
            show M + 1 / 2 < ((σ : ℤ) : ℝ) * t
            linarith))),
        nhdsWithin_le_nhds
          ((continuous_const.mul (continuous_snd.sub continuous_const)).continuousAt
          |>.preimage_mem_nhds (Ioi_mem_nhds
            (show M + 1 / 2 < ((σ : ℤ) : ℝ) * (((s, t) : ℝ × ℝ).2 - (t - t')) by
              simp only [sub_sub_cancel]
              linarith)))] with w hw h1 h2
      have h1' : M ≤ ((σ : ℤ) : ℝ) * w.2 := by
        have : M + 1 / 2 < ((σ : ℤ) : ℝ) * w.2 := h1
        linarith
      have h2' : M ≤ ((σ : ℤ) : ℝ) * (w.2 - (t - t')) := by
        have : M + 1 / 2 < ((σ : ℤ) : ℝ) * (w.2 - (t - t')) := h2
        linarith
      exact hGst w.1 hw.1 w.2 _ (hpair h1' h2') (hMR'.trans (hsig h1')) (hMR'.trans (hsig h2'))
  refine ⟨M + 1, fun p => gaugePotential r G (cl p.1, p.2), heq, ⟨hP.contDiffOn.congr heq,
      convergesAtEnd_congr_tail hP.left (R₀ := 0) fun q hq _ => heq hq,
      convergesAtEnd_congr_tail hP.right (R₀ := 0) fun q hq _ => heq hq⟩,
    fun s t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · exact eq_of_convergesAtEnd_static hP.left (R := M + 1) (hclI s) fun t' ht' =>
      hstill (-1) _ (hclI s) t' t ht' (by simp; linarith)
  · exact eq_of_convergesAtEnd_static hP.right (R := M + 1) (hclI s) fun t' ht' =>
      hstill 1 _ (hclI s) t' t ht' (by simpa using ht)

end IsGauge

end FloerAnalysis.Orientation
