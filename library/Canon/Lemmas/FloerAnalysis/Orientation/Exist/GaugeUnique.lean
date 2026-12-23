/-
Two gauges along one representative are joined by gauges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy

/-!
# Uniqueness of gauges

Two gauges along a representative differ by a complex linear field that is one on the edges and
at the left end.  The winding of its determinant vanishes, so it is one at the right end too, and
it is joined to one; the gauges and their potentials are joined with it.

## Main results

* `FloerAnalysis.Orientation.eq_zero_of_winding`: a function without zeros on the strip has no
  winding.
* `FloerAnalysis.Orientation.IsGauge.shift_eq`: two gauges have the same shift.
* `FloerAnalysis.Orientation.IsGauge.exists_path`: two gauges are joined by gauges.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- A function without zeros on the strip, one on the edges, that winds `-n` times along some line
across it and not at all along another has `n = 0`. -/
theorem eq_zero_of_winding {f : ℝ × ℝ → ℂ} {n : ℤ} {T T' : ℝ} (hf : ContinuousOn f strip)
    (h0 : ∀ p ∈ strip, f p ≠ 0) (he : ∀ t, f (0, t) = 1 ∧ f (1, t) = 1)
    (hT : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f (s, T) * Complex.exp (2 * Real.pi * n * s * Complex.I) - 1‖ < 1)
    (hT' : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (s, T') - 1‖ < 1) : n = 0 := by
  set c : ℝ → ℝ := fun s => max 0 (min 1 s) with hc
  have hcI : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hce : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by simp [hc, hs.1, hs.2]
  have hF : Continuous fun p : ℝ × ℝ => f (c p.1, p.2) :=
    hf.comp_continuous (((continuous_const.max (continuous_const.min continuous_id)).comp
      continuous_fst).prodMk continuous_snd) fun p => ⟨hcI p.1, mem_univ _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun p : ℝ × ℝ => f (c p.1, p.2), hF⟩ (a₀ := (0, 0)) (e₀ := 0)
    (by simp [hce 0 (left_mem_Icc.2 zero_le_one), (he 0).1])
    fun p => h0 (c p.1, p.2) ⟨hcI p.1, mem_univ _⟩
  have hexp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Complex.exp (L (s, t)) = f (s, t) := fun s hs t => by
    have := congrFun hL (s, t)
    simpa [hce s hs] using this
  -- continuous values among the logarithms of one do not vary
  have hconst : ∀ {h : ℝ → ℂ} {K : Set ℝ}, IsPreconnected K → ContinuousOn h K →
      (∀ u ∈ K, Complex.exp (h u) = 1) → ∀ u ∈ K, ∀ v ∈ K, h u = h v := by
    intro h K hK hh h1 u hu v hv
    refine ((Set.countable_range
      fun m : ℤ => (m : ℂ) * (2 * Real.pi * Complex.I)).isTotallyDisconnected
      (h '' K) ?_ (hK.image _ hh)) (mem_image_of_mem h hu) (mem_image_of_mem h hv)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 (h1 w hw)
    exact ⟨m, hm.symm⟩
  have hline : ∀ (m : ℤ) (t : ℝ), (∀ s ∈ Icc (0 : ℝ) 1,
      ‖f (s, t) * Complex.exp (2 * Real.pi * m * s * Complex.I) - 1‖ < 1) →
      L (0, t) = L (1, t) + 2 * Real.pi * m * Complex.I := by
    intro m t ht
    set g : ℝ → ℂ := fun s => f (s, t) * Complex.exp (2 * Real.pi * m * s * Complex.I) with hg
    have hgs : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ Complex.slitPlane := fun s hs =>
      Complex.mem_slitPlane_of_norm_lt_one (show ‖g s - 1‖ < 1 from ht s hs) |> fun h => by
        simpa using h
    have hgc : ContinuousOn g (Icc 0 1) := (hf.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hs, mem_univ _⟩).mul (by fun_prop)
    set h : ℝ → ℂ := fun s => L (s, t) + 2 * Real.pi * m * s * Complex.I - Complex.log (g s)
    have hh : ContinuousOn h (Icc 0 1) :=
      ((L.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.add
        (by fun_prop)).sub (hgc.clog hgs)
    have h1 : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (h s) = 1 := fun s hs => by
      have hg0 : g s ≠ 0 := mul_ne_zero (h0 (s, t) ⟨hs, mem_univ _⟩) (Complex.exp_ne_zero _)
      rw [Complex.exp_sub, Complex.exp_add, hexp s hs, Complex.exp_log hg0]
      exact div_self hg0
    have hee := hconst isPreconnected_Icc hh h1 0 (left_mem_Icc.2 zero_le_one) 1
      (right_mem_Icc.2 zero_le_one)
    have e0 : g 0 = 1 := by simp [hg, (he t).1]
    have e1 : g 1 = 1 := by
      simp only [hg, (he t).2, one_mul, Complex.ofReal_one, mul_one]
      exact Complex.exp_eq_one_iff.2 ⟨m, by ring⟩
    simpa [h, e0, e1] using hee
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, s = 0 ∨ s = 1 → L (s, T) = L (s, T') := fun s hs hs' =>
    hconst isPreconnected_univ
      (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun t _ => by
        show Complex.exp (L (s, t)) = 1
        rw [hexp s hs t]
        rcases hs' with rfl | rfl
        · exact (he t).1
        · exact (he t).2) T (mem_univ _) T' (mem_univ _)
  have e := hline n T hT
  rw [hedge 0 (left_mem_Icc.2 zero_le_one) (Or.inl rfl),
    hedge 1 (right_mem_Icc.2 zero_le_one) (Or.inr rfl),
    hline 0 T' (fun s hs => by simpa using hT' s hs)] at e
  simpa [Real.pi_ne_zero] using e

/-- The matrix of the map of a matrix. -/
theorem toMatrixC_ofMatrix (A : Matrix (Fin d) (Fin d) ℂ) : toMatrixC (ofMatrix A) = A := by
  ext i j
  simp [toMatrixC]

/-- The matrix of a product of complex linear maps. -/
theorem toMatrixC_mul {V W : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hV : Commute V (Gauge.mulI d))
    (hW : Commute W (Gauge.mulI d)) : toMatrixC (V * W) = toMatrixC V * toMatrixC W := by
  conv_lhs => rw [← ofMatrix_toMatrixC hV, ← ofMatrix_toMatrixC hW, ← ofMatrix_mul]
  rw [toMatrixC_ofMatrix]

/-- The determinant of a rotation of the first coordinate. -/
theorem det_zeroRotation [NeZero d] (n : ℤ) (s : ℝ) :
    (toMatrixC (zeroRotation d n s)).det = Complex.exp (-2 * Real.pi * n * s * Complex.I) := by
  have e : toMatrixC (zeroRotation d n s) = Matrix.diagonal fun k : Fin d =>
      if k = 0 then Complex.exp (-2 * Real.pi * n * s * Complex.I) else 1 := by
    ext i j
    simp only [toMatrixC, Matrix.of_apply, zeroRotation_apply, Matrix.diagonal_apply,
      Pi.single_apply]
    rcases eq_or_ne i j with rfl | h
    · by_cases hi : i = 0 <;> simp [hi, Fin.val_eq_zero_iff]
    · simp [h]
  rw [e, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ (0 : Fin d)]
  simp

/-- A field of invertible complex linear maps of the strip, one on the edges and at the left end,
is one at the right end. -/
theorem eq_zero_of_endLimits (hd : 0 < d) {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {n : ℤ}
    (hM : ContinuousOn M strip) (hu : ∀ p ∈ strip, IsUnit (M p) ∧ Commute (M p) (Gauge.mulI d))
    (he : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → M p = 1) (hl : EndLimit M (fun _ => 1) (-1))
    (hr : EndLimit M (zeroRotation d n) 1) : n = 0 := by
  have : NeZero d := ⟨hd.ne'⟩
  set D : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → ℂ := fun A => (toMatrixC A).det with hD
  have hDc : Continuous D :=
    (CR.contDiff_matrix_det (A := fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => toMatrixC A)
      (contDiff_toMatrixC contDiff_id)).continuous
  have h1 : toMatrixC (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = 1 := by
    conv_lhs => rw [← ofMatrix_one, toMatrixC_ofMatrix]
  have hD1 : D 1 = 1 := by simp [hD, h1]
  obtain ⟨δ, hδ, hδD⟩ := Metric.continuous_iff.1 hDc 1 1 one_pos
  have hz : EndLimit (fun p : ℝ × ℝ => zeroRotation d (-n) p.1) (zeroRotation d (-n)) 1 :=
    EndLimit.of_fst (contDiffOn_rotation _) 1
  obtain ⟨T, hT⟩ := ((hr.mul hz).congr_limit (m := fun _ => 1) fun s _ => by
    simp [zeroRotation_mul, zeroRotation_zero]).exists_norm_sub_le (half_pos hδ)
  obtain ⟨T', hT'⟩ := hl.exists_norm_sub_le (half_pos hδ)
  refine eq_zero_of_winding (f := fun p => D (M p)) (T := T) (T' := -T')
    (hDc.comp_continuousOn hM) (fun p hp => det_toMatrixC_ne_zero (hu p hp).2 (hu p hp).1)
    (fun t => ⟨?_, ?_⟩) (fun s hs => ?_) fun s hs => ?_
  · simp [he (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inl rfl), hD1]
  · simp [he (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inr rfl), hD1]
  · have h := hδD _ ((dist_eq_norm _ _).trans_lt ((hT (s, T) ⟨hs, mem_univ _⟩ (by simp)).trans_lt
      (half_lt_self hδ)))
    rw [hD1, dist_eq_norm] at h
    simp only [hD, toMatrixC_mul (hu (s, T) ⟨hs, mem_univ _⟩).2 (commute_endRotation _ _),
      Matrix.det_mul] at h
    rw [show (toMatrixC (zeroRotation d (-n) s)).det = _ from det_zeroRotation (-n) s] at h
    convert h using 5
    all_goals first | rfl | (push_cast; ring)
  · have h := hδD _ ((dist_eq_norm _ _).trans_lt ((hT' (s, -T') ⟨hs, mem_univ _⟩ (by simp)).trans_lt
      (half_lt_self hδ)))
    rwa [hD1, dist_eq_norm] at h

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {r : StripRep d X} {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {k k' : ℤ}
  {G G' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The potentials in two fields that differ by a complex linear one are intertwined by it. -/
theorem intertwines_gaugePotential (hG' : ContDiffOn ℝ ∞ G' strip)
    (hu : ∀ p ∈ strip, IsUnit (G' p))
    (hj : ∀ p ∈ strip, frameStructure r p * G' p = G' p * Gauge.mulI d)
    (hM : ContDiffOn ℝ ∞ M strip) (hMu : ∀ p ∈ strip, IsUnit (M p))
    (hMc : ∀ p ∈ strip, Commute (M p) (Gauge.mulI d))
    (he : EqOn G (fun p => G' p * M p) strip) :
    Intertwines (gaugePotential r G) (gaugePotential r G') M := by
  refine ⟨hM, hMc, fun p hp => ?_⟩
  have hU := uniqueDiffOn_strip p hp
  have hd : ∀ v : ℝ × ℝ, fderivWithin ℝ G strip p v =
      G' p * fderivWithin ℝ M strip p v + fderivWithin ℝ G' strip p v * M p := fun v => by
    rw [fderivWithin_congr he (he hp),
      fderivWithin_fun_mul' hU ((hG' p hp).differentiableWithinAt (by simp))
        ((hM p hp).differentiableWithinAt (by simp))]
    rfl
  set a := fderivWithin ℝ G' strip p (1, 0)
  set b := fderivWithin ℝ G' strip p (0, 1)
  set j := frameStructure r p
  have e' : gaugePotential r G' p =
      Ring.inverse (G' p) * (a + j * b + r.potential p * G' p) := rfl
  have e : gaugePotential r G p = Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
      j * fderivWithin ℝ G strip p (0, 1) + r.potential p * G p) := rfl
  rw [e, e', he hp, hd, hd, dbarField]
  have hGM : IsUnit (G' p * M p) := (hu p hp).mul (hMu p hp)
  have hi : Ring.inverse (G' p * M p) = Ring.inverse (M p) * Ring.inverse (G' p) := by
    calc Ring.inverse (G' p * M p) = Ring.inverse (G' p * M p) *
          (G' p * M p * (Ring.inverse (M p) * Ring.inverse (G' p))) := by
          rw [mul_assoc (G' p) (M p), Ring.mul_inverse_cancel_left _ _ (hMu p hp),
            Ring.mul_inverse_cancel _ (hu p hp), mul_one]
      _ = _ := Ring.inverse_mul_cancel_left _ _ hGM
  rw [hi, ← mul_assoc (M p), Ring.mul_inverse_cancel_left _ _ (hMu p hp)]
  have hjG : ∀ w, j * (G' p * w) = G' p * (Gauge.mulI d * w) := fun w => by
    rw [← mul_assoc, hj p hp, mul_assoc]
  simp only [mul_add, add_mul, mul_assoc, hjG, Ring.inverse_mul_cancel_left _ _ (hu p hp)]
  abel

namespace IsGauge

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field by which two gauges differ commutes with `i`. -/
theorem commute_div (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hG' : IsGauge F r x y k' G')
    {p : ℝ × ℝ} (hp : p ∈ strip) : Commute (Ring.inverse (G' p) * G p) (Gauge.mulI d) := by
  have hu := hG'.isUnit hp
  have e : Ring.inverse (G' p) * frameStructure r p = Gauge.mulI d * Ring.inverse (G' p) := by
    calc Ring.inverse (G' p) * frameStructure r p
        = Ring.inverse (G' p) * (frameStructure r p * G' p) * Ring.inverse (G' p) := by
          rw [mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
      _ = Gauge.mulI d * Ring.inverse (G' p) := by
          rw [hG'.frameStructure_mul hr hp, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  show _ * _ = _ * _
  rw [mul_assoc, ← hG.frameStructure_mul hr hp, ← mul_assoc, e, mul_assoc]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Two gauges agree on the edges. -/
theorem edge_eq (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hG' : IsGauge F r x y k' G')
    {p : ℝ × ℝ} (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) : G p = G' p := by
  ext v : 1
  have h : r.frame p (G p v) = r.frame p (G' p v) := by
    obtain ⟨s, t⟩ := p
    rcases he with rfl | rfl
    · rw [hG.edge_zero, hG'.edge_zero]
    · rw [hG.edge_one, hG'.edge_one]
  have e : ∀ w, r.coframe p (r.frame p w) = w := fun w => DFunLike.congr_fun (hr.2.1 p hp).2 w
  rw [← e (G p v), h, e]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The limit at an end of the field by which two gauges differ. -/
theorem endLimit_div (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hG' : IsGauge F r x y k' G')
    {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsUnit B)
    {θ θ' : Fin d → ℝ}
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ)
    (hlim' : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G' p))
      (fun s => B.comp (TR.endRotation θ' s)) σ) :
    EndLimit (fun p => Ring.inverse (G' p) * G p) (fun s => TR.endRotation (θ - θ') s) σ := by
  have hs : ∀ φ : Fin d → ℝ, ContDiffOn ℝ ∞
      (fun s => B.comp (TR.endRotation φ s)) (Icc 0 1) := fun φ =>
    contDiffOn_const.clm_comp (contDiffOn_rotation φ)
  have h := endLimit_frameInChart_mul hr hG he (hs θ) hlim
  have h' := endLimit_frameInChart_mul hr hG' he (hs θ') hlim'
  obtain ⟨R, l, hR, -⟩ := exists_rep_end hr he
  refine (((h'.inverse fun s _ => ?_).mul h).congr (T₀ := R) fun p hp hT => ?_).congr_limit
    fun s _ => ?_
  · exact hB.mul (isUnit_endRotation θ' s)
  · have hf := frameInChart_inverse (hr.2.1 p hp) (hR p hp hT)
    have hfu := hf.mul (hG'.isUnit hp)
    rw [show Ring.inverse (r.frameInChart z p * G' p) * (r.frameInChart z p * G p) =
      Ring.inverse (r.frameInChart z p * G' p) *
        ((r.frameInChart z p * G' p) * (Ring.inverse (G' p) * G p)) by
      rw [mul_assoc _ (G' p), Ring.mul_inverse_cancel_left _ _ (hG'.isUnit hp)],
      Ring.inverse_mul_cancel_left _ _ hfu]
  · show TR.endRotation (θ - θ') s =
      Ring.inverse (B * TR.endRotation θ' s) * (B * TR.endRotation θ s)
    have e : B * TR.endRotation θ s = B * TR.endRotation θ' s * TR.endRotation (θ - θ') s := by
      rw [mul_assoc, ← endRotation_add, add_sub_cancel]
    rw [e, Ring.inverse_mul_cancel_left _ _ (hB.mul (isUnit_endRotation θ' s))]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field by which two gauges differ, at its two ends. -/
theorem endLimits_div (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    (hG' : IsGauge F r x y k' G') :
    EndLimit (fun p => Ring.inverse (G' p) * G p) (fun _ => 1) (-1) ∧
      EndLimit (fun p => Ring.inverse (G' p) * G p) (zeroRotation d (k' - k)) 1 := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  refine ⟨(hG.endLimit_div hr hG' hr.2.2.2.2.2.1
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hxI.2)) hG.left hG'.left
        ).congr_limit fun s _ => ?_,
    (hG.endLimit_div hr hG' hr.2.2.2.2.2.2
      (ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β y hyI.2)) hG.right hG'.right
        ).congr_limit fun s _ => ?_⟩
  · ext v j
    simp
  · show TR.endRotation _ s = TR.endRotation _ s
    congr 1
    rw [shiftEnd_eq_add k, shiftEnd_eq_add k']
    funext i
    simp only [shiftEnd, Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> push_cast <;> ring

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **Two gauges have the same shift.** -/
theorem shift_eq (hd : 0 < d) (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    (hG' : IsGauge F r x y k' G') : k = k' := by
  obtain ⟨hl, hR⟩ := hG.endLimits_div hr hG'
  have := eq_zero_of_endLimits hd (n := k' - k)
    ((contDiffOn_inverse hG'.contDiffOn fun p hp => hG'.isUnit hp).mul hG.contDiffOn).continuousOn
    (fun p hp => ⟨(hG'.isUnit hp).ringInverse.mul (hG.isUnit hp), hG.commute_div hr hG' hp⟩)
    (fun p hp he => by
      rw [hG.edge_eq hr hG' hp he, Ring.inverse_mul_cancel _ (hG'.isUnit hp)]) hl hR
  omega

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge followed by a change is a gauge. -/
theorem mul_change (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hM : IsChange M) :
    IsGauge F r x y k fun p => G p * M p where
  contDiffOn := hG.contDiffOn.clm_comp hM.contDiffOn
  bijective p hp :=
    ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (hM.isUnit p hp))
  map_smul_I p hp v := by
    show r.frame p (G p (M p (Complex.I • v))) = Complex.I • r.frame p (G p (M p v))
    rw [commute_mulI_iff.1 (hM.commute p hp), hG.map_smul_I p hp]
  edge_zero t v := by
    rw [hM.edge (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inl rfl), mul_one]
    exact hG.edge_zero t v
  edge_one t v := by
    rw [hM.edge (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (Or.inr rfl), mul_one]
    exact hG.edge_one t v
  left := by
    refine EndLimit.convergesAtEnd ((((endLimit_frameInChart_mul hr hG hr.2.2.2.2.2.1
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.left).mul (hM.endLimit (-1))).congr
        (T₀ := 0) fun p _ _ => ?_).congr_limit fun s _ => ?_)
    · exact (mul_assoc (r.frameInChart x p) (G p) (M p)).symm
    · exact (mul_one _).symm
  right := by
    refine EndLimit.convergesAtEnd ((((endLimit_frameInChart_mul hr hG hr.2.2.2.2.2.2
      (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.right).mul (hM.endLimit 1)).congr
        (T₀ := 0) fun p _ _ => ?_).congr_limit fun s _ => ?_)
    · exact (mul_assoc (r.frameInChart y p) (G p) (M p)).symm
    · exact (mul_one _).symm

/-- **Two gauges with the same shift are joined** by gauges, continuously with their potentials
uniformly on the strip. -/
theorem exists_path (hr : r.IsOver φ) (hG : IsGauge F r x y k G) (hG' : IsGauge F r x y k G') :
    ∃ Γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EqOn (Γ 0) G strip ∧ EqOn (Γ 1) G' strip ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, IsGauge F r x y k (Γ σ)) ∧ IsSupContinuous Γ (Icc 0 1) ∧
      IsSupContinuous (fun σ => gaugePotential r (Γ σ)) (Icc 0 1) := by
  obtain ⟨hl, hR⟩ := hG.endLimits_div hr hG'
  have hM : IsChange fun p => Ring.inverse (G' p) * G p :=
    ⟨(contDiffOn_inverse hG'.contDiffOn fun p hp => hG'.isUnit hp).clm_comp hG.contDiffOn,
      fun p hp => (hG'.isUnit hp).ringInverse.mul (hG.isUnit hp),
      fun p hp => hG.commute_div hr hG' hp,
      fun p hp he => by
        rw [hG.edge_eq hr hG' hp he, Ring.inverse_mul_cancel _ (hG'.isUnit hp)],
      fun σ => by
        rcases Int.units_eq_one_or σ with rfl | rfl
        · exact hR.congr_limit fun s _ => by simp [zeroRotation_zero]
        · exact hl⟩
  obtain ⟨Q, hQ0, hQ1, hQ, hQc⟩ := hM.joined_one
  have hinv : IsSupContinuous (fun σ p => Ring.inverse (Q σ p)) (Icc 0 1) :=
    hQc.1.inverse (fun σ hσ => (hQ σ hσ).isUnit) fun σ hσ => (hQ σ hσ).inverse.exists_bound
  have hΓ : ∀ σ ∈ Icc (0 : ℝ) 1, IsGauge F r x y k fun p => G p * Ring.inverse (Q σ p) :=
    fun σ hσ => hG.mul_change hr (hQ σ hσ).inverse
  refine ⟨fun σ p => G p * Ring.inverse (Q σ p), fun p hp => ?_, fun p hp => ?_, hΓ,
    (isSupContinuous_const G).mul hinv (fun _ _ => ?_) fun σ hσ => (hQ σ hσ).inverse.exists_bound,
    (isSupContinuous_changePotential hQ hQc (hG.isPotential hr)).congr fun σ hσ p hp => ?_⟩
  · simp only [hQ0 hp, Ring.inverse_one, mul_one]
  · have hu := (hG'.isUnit hp).ringInverse.mul (hG.isUnit hp)
    simp only [hQ1 hp]
    calc G p * Ring.inverse (Ring.inverse (G' p) * G p) = G' p * (Ring.inverse (G' p) * G p) *
          Ring.inverse (Ring.inverse (G' p) * G p) := by
          rw [← mul_assoc (G' p), Ring.mul_inverse_cancel _ (hG'.isUnit hp), one_mul]
      _ = G' p := by rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · obtain ⟨C, hC⟩ := (hG.hasBoundedDeriv hr).1.2 0
    exact ⟨C, fun p hp => by simpa using hC p hp⟩
  · exact ((intertwines_gaugePotential (hΓ σ hσ).contDiffOn (fun q hq => (hΓ σ hσ).isUnit hq)
      (fun q hq => (hΓ σ hσ).frameStructure_mul hr hq) (hQ σ hσ).contDiffOn (hQ σ hσ).isUnit
      (hQ σ hσ).commute fun q hq => by
        show G q = G q * Ring.inverse (Q σ q) * Q σ q
        rw [mul_assoc, Ring.inverse_mul_cancel _ ((hQ σ hσ).isUnit q hq), mul_one]
      ).eq_changePotential hp ((hQ σ hσ).isUnit p hp))

end IsGauge

end FloerAnalysis.Orientation
