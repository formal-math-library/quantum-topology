/-
Two operators in uniformly close fields are joined by a path of operators in gauges.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.GaugeSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Interpolating fields

Between two uniformly close fields of invertible maps, real on the edges, the segment consists of
such fields.  The terms of order zero are interpolated and corrected near the ends, so that the
potentials keep their ends.

## Main definition

* `FloerAnalysis.Orientation.IsGaugedField`: fields and terms of order zero with given ends.

## Main results

* `FloerAnalysis.Orientation.IsGaugedField.exists_gaugedPath`: the interpolation.
* `FloerAnalysis.Orientation.isGaugedField_of_isStripGauge`: the gauges of a strip.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {a b : Fin d → ℝ} {G₀ B₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field `G` is invertible and real on the edges and has limits, and the potential in `G` of
the operator with the term `B` of order zero has the ends `a` and `b`. -/
structure IsGaugedField (a b : Fin d → ℝ) (G B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  contDiffOn_term : ContDiffOn ℝ ∞ B strip
  isUnit : ∀ p ∈ strip, IsUnit (G p)
  mem_realVectors : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ realVectors d, G p v ∈ realVectors d
  exists_limit : ∀ ε : ℤˣ, ∃ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧ EndLimit G m ε ∧
      EndLimit (gaugedPotential G B) (fun _ => diagI (if ε = 1 then b else a)) ε

namespace IsGaugedField

variable (h₀ : IsGaugedField a b G₀ B₀)
include h₀

/-- All derivatives are bounded. -/
theorem hasBoundedDeriv : HasBoundedDeriv G₀ strip ∧
    HasBoundedDeriv (fun p => Ring.inverse (G₀ p)) strip ∧ HasBoundedDeriv B₀ strip := by
  obtain ⟨m, hm, hG, hS⟩ := h₀.exists_limit 1
  obtain ⟨m', hm', hG', hS'⟩ := h₀.exists_limit (-1)
  exact ⟨hasBoundedDeriv_of_endLimits h₀.contDiffOn hG hG',
    hasBoundedDeriv_of_endLimits (contDiffOn_inverse h₀.contDiffOn h₀.isUnit) (hG.inverse hm)
      (hG'.inverse hm'),
    hasBoundedDeriv_of_endLimits h₀.contDiffOn_term (endLimit_gaugedTerm hG hm h₀.isUnit hS)
      (endLimit_gaugedTerm hG' hm' h₀.isUnit hS')⟩

/-- **Interpolation.** A field and one uniformly close to it, with uniformly close terms of order
zero, are joined by a path of operators in gauges near the first one. -/
theorem exists_gaugedPath {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ G B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsGaugedField a b G B₁ →
      (∀ p ∈ strip, ‖G p - G₀ p‖ ≤ δ ∧ ‖B₁ p - B₀ p‖ ≤ δ) →
      ∃ Q B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsGaugedPath a b Q B ∧
        EqOn (Q 0) G₀ strip ∧ EqOn (B 0) B₀ strip ∧ EqOn (Q 1) G strip ∧ EqOn (B 1) B₁ strip ∧
        ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip,
          ‖gaugedLead (Q σ) p - gaugedLead G₀ p‖ ≤ η ∧ ‖B σ p - B₀ p‖ ≤ η := by
  obtain ⟨C₁, hC₁⟩ := h₀.hasBoundedDeriv.1.2 0
  obtain ⟨C₂, hC₂⟩ := h₀.hasBoundedDeriv.2.1.2 0
  set C := max 1 (max (max C₁ C₂) ‖Gauge.mulI d‖)
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hC0 : (0 : ℝ) < C := lt_of_lt_of_le one_pos hC1
  have hI : ‖Gauge.mulI d‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hG₀n : ∀ p ∈ strip, ‖G₀ p‖ ≤ C ∧ ‖Ring.inverse (G₀ p)‖ ≤ C := fun p hp => by
    have a1 := hC₁ p hp
    have a2 := hC₂ p hp
    rw [norm_iteratedFDerivWithin_zero] at a1 a2
    exact ⟨a1.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
      a2.trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))⟩
  set δ := min (1 / (2 * C)) (η / (20 * C ^ 4))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun G B₁ hG hclose => ?_⟩
  have hδC : C * δ ≤ 1 / 2 := by
    calc C * δ ≤ C * (1 / (2 * C)) := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  have hδη : 20 * C ^ 4 * δ ≤ η := by
    calc 20 * C ^ 4 * δ ≤ 20 * C ^ 4 * (η / (20 * C ^ 4)) := by
          gcongr; exact min_le_right _ _
      _ = η := by field_simp
  have hδ1 : δ ≤ C := by nlinarith
  set Q : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u p => (1 - u) • G₀ p + u • G p with hQ
  have hQn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip,
      ‖Q u p - G₀ p‖ ≤ δ ∧ IsUnit (Q u p) ∧ ‖Ring.inverse (Q u p)‖ ≤ 2 * C := by
    intro u hu p hp
    have e : Q u p - G₀ p = u • (G p - G₀ p) := by simp only [hQ]; module
    have h : ‖Q u p - G₀ p‖ ≤ δ := by
      rw [e, norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hclose p hp).1
    exact ⟨h, isUnit_and_norm_inverse_le (h₀.isUnit p hp) (hG₀n p hp).2
      ((mul_le_mul_of_nonneg_left h hC0.le).trans hδC)⟩
  have hGn : ∀ p ∈ strip, ‖G p‖ ≤ 2 * C := fun p hp => by
    have := norm_le_norm_add_norm_sub' (G p) (G₀ p)
    linarith [(hG₀n p hp).1, (hclose p hp).1]
  -- the corrections at the two ends
  have hend : ∀ ε : ℤˣ, ∃ (m₀ m₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (c : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      EndLimit G₀ m₀ ε ∧ EndLimit G m₁ ε ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s)) ∧
      ContinuousOn (Function.uncurry c) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (c u) (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, c 0 s = 0 ∧ c 1 s = 0) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖c u s‖ ≤ 5 * C ^ 4 * δ) ∧
      (∃ b₀ b₁, EndLimit B₀ b₀ ε ∧ EndLimit B₁ b₁ ε) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), EndLimit D (c u) ε →
        EndLimit (gaugedPotential (Q u)
            (fun p => (1 - u) • B₀ p + u • B₁ p + D p))
          (fun _ => diagI (if ε = 1 then b else a)) ε := by
    intro ε
    obtain ⟨m₀, hu₀, hl₀, hS₀⟩ := h₀.exists_limit ε
    obtain ⟨m₁, hu₁, hl₁, hS₁⟩ := hG.exists_limit ε
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s) ∧
        ‖Ring.inverse ((1 - u) • m₀ s + u • m₁ s)‖ ≤ 2 * C := by
      intro u hu s hs
      refine isUnit_and_norm_inverse_le (y := m₀ s) (hu₀ s hs)
        ((hl₀.inverse hu₀).norm_limit_le (fun p hp => (hG₀n p hp).2) hs) ?_
      refine (mul_le_mul_of_nonneg_left ?_ hC0.le).trans hδC
      exact ((hl₀.combination hl₁ (1 - u) u).sub hl₀).norm_limit_le
        (fun p hp => (hQn u hu p hp).1) hs
    obtain ⟨c, hcc, hcs, hc0, hcn, hcS⟩ := exists_endCorrection hl₀ hl₁ hu₀ hu₁
      (fun p hp => h₀.isUnit p hp) (fun p hp => hG.isUnit p hp) hS₀ hS₁ hm
      (fun s hs => hl₁.norm_limit_le hGn hs) (fun p hp => (hclose p hp).2)
    refine ⟨m₀, m₁, c, hl₀, hl₁, fun u hu s hs => (hm u hu s hs).1, hcc, hcs, hc0,
      fun u hu s hs => (hcn u hu s hs).trans ?_,
      ⟨_, _, endLimit_gaugedTerm hl₀ hu₀ (fun p hp => h₀.isUnit p hp) hS₀,
        endLimit_gaugedTerm hl₁ hu₁ (fun p hp => hG.isUnit p hp) hS₁⟩, hcS⟩
    have h2 : (1 : ℝ) ≤ C ^ 2 := one_le_pow₀ hC1
    have h4 : C ^ 2 ≤ C ^ 4 := pow_le_pow_right₀ hC1 (by norm_num)
    exact mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
  choose m₀ m₁ c hl₀ hl₁ hmu hcc hcs hc0 hcn hbl hcS using hend
  -- the terms of order zero
  set ρ : ℤˣ → ℝ → ℝ := fun ε t => Real.smoothTransition (((ε : ℤ) : ℝ) * t) with hρ
  set B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun u p =>
    (1 - u) • B₀ p + u • B₁ p +
      (ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) with hB
  have hρs : ∀ ε, ContDiff ℝ ∞ fun p : ℝ × ℝ => ρ ε p.2 := fun ε =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_snd)
  have hρn : ∀ ε t, 0 ≤ ρ ε t ∧ ρ ε t ≤ 1 := fun ε t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlate : ∀ (ε : ℤˣ) (p : ℝ × ℝ), 1 ≤ ((ε : ℤ) : ℝ) * p.2 →
      ρ ε p.2 = 1 ∧ ρ (-ε) p.2 = 0 := fun ε p hp => by
    refine ⟨Real.smoothTransition.one_of_one_le hp, Real.smoothTransition.zero_of_nonpos ?_⟩
    push_cast
    linarith
  have hD : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε : ℤˣ, EndLimit
      (fun p => ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) (c ε u) ε := by
    intro u hu ε
    refine (EndLimit.of_fst (hcs ε u hu) ε).congr (T₀ := 1) fun p _ hpT => ?_
    obtain ⟨e1, e2⟩ := hlate ε p hpT
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [e1, e2]; module
    · rw [neg_neg] at e2; rw [e1, e2]; module
  have hBs : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffOn ℝ ∞ (B u) strip := fun u hu =>
    ((h₀.contDiffOn_term.const_smul _).add (hG.contDiffOn_term.const_smul _)).add
      (((hρs 1).contDiffOn.smul ((hcs 1 u hu).comp contDiff_fst.contDiffOn fun p hp => hp.1)).add
        ((hρs (-1)).contDiffOn.smul
          ((hcs (-1) u hu).comp contDiff_fst.contDiffOn fun p hp => hp.1)))
  have hQs : ∀ u, ContDiffOn ℝ ∞ (Q u) strip := fun u =>
    (h₀.contDiffOn.const_smul _).add (hG.contDiffOn.const_smul _)
  have hQu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, IsUnit (Q u p) :=
    fun u hu p hp => (hQn u hu p hp).2.1
  have hQl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ ε, EndLimit (Q u)
      (fun s => (1 - u) • m₀ ε s + u • m₁ ε s) ε := fun u _ ε =>
    (hl₀ ε).combination (hl₁ ε) (1 - u) u
  have hBl : ∀ u ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (B u) strip := fun u hu => by
    obtain ⟨a₀, a₁, h₀, h₁⟩ := hbl 1
    obtain ⟨b₀, b₁, k₀, k₁⟩ := hbl (-1)
    exact hasBoundedDeriv_of_endLimits (hBs u hu)
      ((h₀.combination h₁ (1 - u) u).add (hD u hu 1))
      ((k₀.combination k₁ (1 - u) u).add (hD u hu (-1)))
  have hQb : ∀ u ∈ Icc (0 : ℝ) 1, HasBoundedDeriv (Q u) strip ∧
      HasBoundedDeriv (fun p => Ring.inverse (Q u p)) strip := fun u hu =>
    ⟨hasBoundedDeriv_of_endLimits (hQs u) (hQl u hu 1) (hQl u hu (-1)),
      hasBoundedDeriv_of_endLimits (contDiffOn_inverse (hQs u) (hQu u hu))
        ((hQl u hu 1).inverse (hmu 1 u hu)) ((hQl u hu (-1)).inverse (hmu (-1) u hu))⟩
  have hbdd : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      HasBoundedDeriv f strip → ∃ K, ∀ p ∈ strip, ‖f p‖ ≤ K :=
    fun hf => (hf.2 0).imp fun K hK p hp => by simpa using hK p hp
  have hbd1 : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (v : ℝ × ℝ),
      HasBoundedDeriv f strip →
      ∃ K, ∀ p ∈ strip, ‖fderivWithin ℝ f strip p v‖ ≤ K := by
    intro f v hf
    obtain ⟨K, hK⟩ := hf.2 1
    refine ⟨K * ‖v‖, fun p hp => ((fderivWithin ℝ f strip p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))⟩
    have := hK p hp
    rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this
  -- continuity in the parameter
  have hQc : IsSupContinuous Q (Icc 0 1) := by
    obtain ⟨K, hK⟩ := hbdd hG.hasBoundedDeriv.1
    exact isSupContinuous_segment continuousOn_id (C := K + C) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hG₀n p hp).1)
  have hQd : ∀ v, IsSupContinuous
      (fun u p => fderivWithin ℝ (Q u) strip p v) (Icc 0 1) := fun v => by
    obtain ⟨K₀, hK₀⟩ := hbd1 v h₀.hasBoundedDeriv.1
    obtain ⟨K, hK⟩ := hbd1 v hG.hasBoundedDeriv.1
    refine (isSupContinuous_segment (c := id) continuousOn_id (C := K + K₀)
      (S := fun p => fderivWithin ℝ G₀ strip p v)
      (S' := fun p => fderivWithin ℝ G strip p v) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hK₀ p hp))).congr fun u _ p hp => ?_
    have h1 := ((h₀.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 := ((hG.contDiffOn p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
    simp only [hQ]
    rw [((h1.fun_const_smul (1 - u)).fun_add (h2.fun_const_smul u)).fderivWithin
      (uniqueDiffOn_strip p hp)]
    rfl
  have hQi : IsSupContinuous (fun u p => Ring.inverse (Q u p)) (Icc 0 1) :=
    hQc.inverse hQu fun u hu => hbdd (hQb u hu).2
  have hA : IsSupContinuous (fun u => gaugedLead (Q u)) (Icc 0 1) := by
    refine (hQc.mul (isSupContinuous_const fun _ => Gauge.mulI d) (fun u hu => hbdd (hQb u hu).1)
      fun _ _ => ⟨C, fun _ _ => hI⟩).mul hQi (fun u hu => ?_) fun u hu => hbdd (hQb u hu).2
    obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
    exact ⟨K * C, fun p hp => (norm_mul_le _ _).trans
      (mul_le_mul (hK p hp) hI (norm_nonneg _) ((norm_nonneg _).trans (hK p hp)))⟩
  have hcorr : ∀ ε, IsSupContinuous
      (fun u (p : ℝ × ℝ) => ρ ε p.2 • c ε u p.1) (Icc 0 1) := fun ε => by
    refine isSupContinuous_of_uniform_ends (f := fun u (p : ℝ × ℝ) => ρ ε p.2 • c ε u p.1)
      (((hρs ε).continuous.comp continuous_snd).continuousOn.smul
        ((hcc ε).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun a ha => ⟨ha.1, ha.2.1⟩)) fun ε' e he => ⟨1, fun u _ s _ t t' ht ht' => ?_⟩
    have : ρ ε t = ρ ε t' := by
      rcases eq_or_ne ε ε' with rfl | hne
      · rw [(hlate ε (s, t) ht).1, (hlate ε (s, t') ht').1]
      · obtain rfl : ε = -ε' := Int.units_ne_iff_eq_neg.1 hne
        rw [(hlate ε' (s, t) ht).2, (hlate ε' (s, t') ht').2]
    simp [this, he.le]
  have hBc : IsSupContinuous B (Icc 0 1) := by
    obtain ⟨K, hK⟩ := hbdd hG.hasBoundedDeriv.2.2
    obtain ⟨K₀, hK₀⟩ := hbdd h₀.hasBoundedDeriv.2.2
    exact (isSupContinuous_segment (c := id) continuousOn_id (C := K + K₀) fun p hp =>
      (norm_sub_le _ _).trans (add_le_add (hK p hp) (hK₀ p hp))).add ((hcorr 1).add (hcorr (-1)))
  refine ⟨Q, B, ⟨hQu, fun u hu => ⟨(hQb u hu).1, (hQb u hu).2, hBl u hu⟩,
    fun u hu p hp he v hv => ?_, fun u hu => ?_, hQc, hA, hBc, ?_⟩, fun p _ => ?_, fun p hp => ?_,
    fun p _ => ?_, fun p hp => ?_, fun u hu p hp => ⟨?_, ?_⟩⟩
  · have key : ∀ w ∈ realVectors d, Q u p w ∈ realVectors d := fun w hw =>
      (CR.realSubspace d).add_mem
        ((CR.realSubspace d).smul_mem _ (h₀.mem_realVectors p hp he w hw))
        ((CR.realSubspace d).smul_mem _ (hG.mem_realVectors p hp he w hw))
    exact ⟨key v hv, inverse_mem_realVectors (hQu u hu p hp) key hv⟩
  · refine isPotential_of_endLimits (contDiffOn_gaugedPotential (hQs u) (hQu u hu) (hBs u hu))
      ?_ ?_
    · simpa [hB] using hcS (-1) u hu _ (hD u hu (-1))
    · simpa [hB] using hcS 1 u hu _ (hD u hu 1)
  · refine hQi.mul ((((hQd (1, 0)).add (hA.mul (hQd (0, 1)) (fun u hu => ?_)
      fun u hu => hbd1 _ (hQb u hu).1))).add (hBc.mul hQc (fun u hu => hbdd (hBl u hu))
        fun u hu => hbdd (hQb u hu).1)) (fun u hu => hbdd (hQb u hu).2) fun u hu => ?_
    · obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
      obtain ⟨K', hK'⟩ := hbdd (hQb u hu).2
      refine ⟨K * C * K', fun p hp => (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul (hK p hp) hI (norm_nonneg _) ((norm_nonneg _).trans (hK p hp)))) (hK' p hp)
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans (hK p hp)) hC0.le))⟩
    · obtain ⟨K₁, hK₁⟩ := hbd1 (1, 0) (hQb u hu).1
      obtain ⟨K₂, hK₂⟩ := hbd1 (0, 1) (hQb u hu).1
      obtain ⟨K, hK⟩ := hbdd (hQb u hu).1
      obtain ⟨K', hK'⟩ := hbdd (hQb u hu).2
      obtain ⟨L, hL⟩ := hbdd (hBl u hu)
      refine ⟨K₁ + |K| * C * |K'| * K₂ + |L| * K, fun p hp => ?_⟩
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hK₁ p hp)
        ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul ((hK p hp).trans (le_abs_self K)) hI
            (norm_nonneg _) (abs_nonneg K))) ((hK' p hp).trans (le_abs_self K')) (norm_nonneg _)
              (mul_nonneg (abs_nonneg K) hC0.le))) (hK₂ p hp) (norm_nonneg _) (by positivity)))))
        ((norm_mul_le _ _).trans (mul_le_mul ((hL p hp).trans (le_abs_self L)) (hK p hp)
          (norm_nonneg _) (abs_nonneg L))))
  · simp only [hQ]; module
  · simp only [hB, (hc0 1 p.1 hp.1).1, (hc0 (-1) p.1 hp.1).1]; module
  · simp only [hQ]; module
  · simp only [hB, (hc0 1 p.1 hp.1).2, (hc0 (-1) p.1 hp.1).2]; module
  · obtain ⟨hd, hu', hi⟩ := hQn u hu p hp
    obtain ⟨hn, hin⟩ := hG₀n p hp
    have e : gaugedLead (Q u) p - gaugedLead G₀ p =
        (Q u p - G₀ p) * Gauge.mulI d * Ring.inverse (Q u p) + G₀ p * Gauge.mulI d *
          (Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p)) := by
      have h2 : Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p) =
          Ring.inverse (Q u p) - Ring.inverse (G₀ p) := by
        rw [mul_sub, Ring.inverse_mul_cancel _ (h₀.isUnit p hp), sub_mul, one_mul, mul_assoc,
          Ring.mul_inverse_cancel _ hu', mul_one]
      rw [h2, gaugedLead, gaugedLead, sub_mul (Q u p), sub_mul, mul_sub]
      abel
    rw [e]
    have h1 : ‖(Q u p - G₀ p) * Gauge.mulI d * Ring.inverse (Q u p)‖ ≤ δ * C * (2 * C) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hd hI (norm_nonneg _) hδ.le)) hi (norm_nonneg _) (by positivity))
    have h2 : ‖G₀ p * Gauge.mulI d *
        (Ring.inverse (G₀ p) * (G₀ p - Q u p) * Ring.inverse (Q u p))‖ ≤
          C * C * (C * δ * (2 * C)) :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul hn hI (norm_nonneg _) hC0.le)) ((norm_mul_le _ _).trans
          (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hin
            (by rw [norm_sub_rev]; exact hd) (norm_nonneg _) hC0.le)) hi (norm_nonneg _)
              (by positivity))) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have : C ^ 2 * δ ≤ C ^ 4 * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 (by norm_num)) hδ.le
    nlinarith [pow_pos hC0 4]
  · have e : B u p - B₀ p = u • (B₁ p - B₀ p) +
        (ρ 1 p.2 • c 1 u p.1 + ρ (-1) p.2 • c (-1) u p.1) := by simp only [hB]; module
    rw [e]
    have hsm : ∀ {t K : ℝ} {w : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 ≤ t → t ≤ 1 → ‖w‖ ≤ K →
        ‖t • w‖ ≤ K := fun {t K w} h0 h1 hw => by
      rw [norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hw
    refine (norm_add_le _ _).trans ((add_le_add (hsm hu.1 hu.2 (hclose p hp).2)
      ((norm_add_le _ _).trans (add_le_add (hsm (hρn 1 p.2).1 (hρn 1 p.2).2 (hcn 1 u hu p.1 hp.1))
        (hsm (hρn (-1) p.2).1 (hρn (-1) p.2).2 (hcn (-1) u hu p.1 hp.1))))).trans ?_)
    have : δ ≤ C ^ 4 * δ := le_mul_of_one_le_left hδ.le (one_le_pow₀ hC1)
    nlinarith [pow_pos hC0 4]

end IsGaugedField

open SeidelSmith.StripIndex (IsStripGauge exists_hasEndFrame endLimit_gauge)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {Bm Bp : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θm θp : Fin d → ℝ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hr : r.IsOver φ)
  (hG : IsStripGauge r x y Bm Bp θm θp G)
include hr hG

/-- A gauge carries `i` to the structure in the frame. -/
theorem eqOn_gaugedLead : EqOn (gaugedLead G) (frameStructure r) strip := fun q hq => by
  refine ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hG.isUnit q hq)).2 ?_).symm
  show r.coframe q * (Gauge.mulI d * (r.frame q * G q)) = _
  rw [← (hG.commute q hq).eq, ← mul_assoc, ← mul_assoc,
    show r.coframe q * r.frame q = 1 from (hr.2.1 q hq).2, one_mul]

/-- The two forms of the potential in a gauge agree. -/
theorem eqOn_gaugedPotential : EqOn (gaugedPotential G r.potential) (gaugePotential r G) strip :=
  fun q hq => by
    rw [gaugedPotential, eqOn_gaugedLead hr hG hq]
    rfl

/-- **A gauge of a strip** is such a field. -/
theorem isGaugedField_of_isStripGauge
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d X)) (hm : IsUnit Bm)
    (hp : IsUnit Bp) : IsGaugedField θm θp G r.potential where
  contDiffOn := hG.contDiffOn
  contDiffOn_term := hr.2.2.2.1
  isUnit := hG.isUnit
  mem_realVectors q hq he v hv := (hG.edge q hq he v).2 hv
  exists_limit ε := by
    have key {z : X} {σ : ℤˣ} (he : r.HasEnd z σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        (hB : IsUnit B) {θ : Fin d → ℝ} (hl : EndLimit (fun q => r.frameInChart z q * G q)
          (fun s => B * TR.endRotation θ s) σ) :
        ∃ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m s)) ∧
          EndLimit G m σ ∧ EndLimit (gaugedPotential G r.potential) (fun _ => diagI θ) σ := by
      obtain ⟨l, h, hlm, -, hsrc⟩ := exists_hasEndFrame hI hI hr he
      have hGl := endLimit_gauge hr hsrc hlm h.isUnit hl
      exact ⟨_, fun s hs => ((h.isUnit s hs).ringInverse.mul hB).mul (isUnit_endRotation θ s), hGl,
        (h.endLimit_potential hB hGl).congr (T₀ := 0) fun q hq _ => eqOn_gaugedPotential hr hG hq⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact key hr.2.2.2.2.2.2 hp hG.right
    · exact key hr.2.2.2.2.2.1 hm hG.left

end FloerAnalysis.Orientation
