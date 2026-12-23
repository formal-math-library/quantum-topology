/-
Two operators in close gauges on the triangle are joined by a path of operators in gauges.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.GaugedFields

/-!
# Interpolating operators in gauges on the triangle

Between two close gauges the segment consists of invertible fields, real on the edges.  The terms
of order zero are interpolated after multiplication by the gauges; near the middle corner this is
done in its coordinates, where it costs a term of the size of the difference of the structures.
So the potentials in the fields keep their ends.

## Main definitions

* `FarFloer.Signs.gaugeSegment`: the segment between two fields.
* `FarFloer.Signs.segmentTerm`: the interpolated term of order zero.

## Main results

* `FarFloer.Signs.IsGaugedFields.segment`: the members are operators in gauges with the same ends.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap)
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The segment from `Q₀` to `Q₁` at the parameter `u`. -/
def gaugeSegment (Q₀ Q₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (1 - u) • Q₀ p + u • Q₁ p

/-- The interpolated term of order zero: the segment of the products with the two fields and a
correction of size the difference of the structures, times the number `m`. -/
def segmentTerm (m : ℝ × ℝ → ℂ) (Q₀ B₀ Q₁ B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (u : ℝ)
    (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ((1 - u) • (B₀ p * Q₀ p) + u • (B₁ p * Q₁ p) +
      scaleBy (m p) (gaugedLead (gaugeSegment Q₀ Q₁ u) p) *
        ((1 - u) • ((gaugedLead Q₀ p - gaugedLead (gaugeSegment Q₀ Q₁ u) p) * (B₀ p * Q₀ p)) +
          u • ((gaugedLead Q₁ p - gaugedLead (gaugeSegment Q₀ Q₁ u) p) * (B₁ p * Q₁ p)))) *
    Ring.inverse (gaugeSegment Q₀ Q₁ u p)

/-- Smooth numbers near the middle corner that mix the two ways of interpolating. -/
theorem exists_cornerMixing :
    ∃ (m : ℝ × ℝ → ℂ) (T : ℝ), ContDiffOn ℝ ∞ m triangleStrip ∧ (∀ p ∈ triangleStrip, ‖m p‖ ≤ 1) ∧
      (∀ p : ℝ × ℝ, 1 ≤ |p.2| → m p = 0) ∧ ∀ q ∈ strip, q.2 ≤ -T →
        m (cornerPoint q) =
          ((conj (cornerDerivative q)).im : ℂ) * (conj (cornerDerivative q))⁻¹ := by
  obtain ⟨ε₁, hε₁, hε₁2, hlt⟩ := exists_cornerCoordinate_lt 2
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ε₁ / 4, ε₁ / 2, by linarith, by linarith⟩
  obtain ⟨T, hT⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt
    (show (0 : ℝ) < ε₁ / 4 by linarith)
  set g : ℝ × ℝ → ℂ := fun p => ((conj (cornerDerivative (cornerCoordinate p))).im : ℂ) *
    (conj (cornerDerivative (cornerCoordinate p)))⁻¹
  refine ⟨fun p => (β p : ℂ) * g p, max T 1, fun p hp => ?_, fun p _ => ?_, fun p hp => ?_,
    fun q hq hqT => ?_⟩
  · rcases lt_or_ge ‖p‖ ε₁ with hn | hn
    · have hmem : triangleStrip ∩ {q | ‖q‖ < ε₁} ∈ 𝓝[triangleStrip] p :=
        inter_mem_nhdsWithin _ ((isOpen_lt continuous_norm continuous_const).mem_nhds hn)
      have hs : ∀ q ∈ triangleStrip ∩ {q : ℝ × ℝ | ‖q‖ < ε₁}, q.1 < 1 / 2 := fun q hq => by
        linarith [(le_abs_self q.1).trans (norm_fst_le q), show ‖q‖ < ε₁ from hq.2]
      have hk := Complex.conjCLE.contDiff.comp_contDiffOn
        ((contDiffOn_cornerDerivative.comp contDiffOn_cornerCoordinate fun q hq =>
          (cornerCoordinate_mem hq.1 hq.2).2).mono fun q hq => ⟨hq.1, hs q hq⟩)
      refine ContDiffWithinAt.mono_of_mem_nhdsWithin (s := triangleStrip ∩ {q | ‖q‖ < ε₁})
        ((Complex.ofRealCLM.contDiff.comp β.contDiff).contDiffOn.mul
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn
            (Complex.imCLM.contDiff.comp_contDiffOn hk)).mul
            (hk.inv fun q hq => by
              simpa using cornerDerivative_ne_zero
                (cornerCoordinate_mem hq.1 (hs q hq)).2)) p ⟨hp, hn⟩) hmem
    · refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℂ)) ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
          continuous_norm).mem_nhds (show ε₁ / 2 < ‖p‖ by linarith))] with q hq
        simp [β.zero_of_le_dist (x := q) (by simpa [dist_zero_right] using hq.le)]
      · simp [β.zero_of_le_dist (x := p) (show ε₁ / 2 ≤ dist p 0 by
          rw [dist_zero_right]; linarith)]
  · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg β.nonneg,
      norm_inv]
    refine mul_le_one₀ β.le_one (by positivity) (mul_inv_le_one_of_le₀ ?_ (norm_nonneg _))
    rw [Real.norm_eq_abs]
    exact Complex.abs_im_le_norm _
  · simp [β.zero_of_le_dist (x := p) (show ε₁ / 2 ≤ dist p 0 by
      rw [dist_zero_right]
      linarith [norm_snd_le p, Real.norm_eq_abs p.2])]
  · have hq0 : q.2 < 0 := by linarith [le_max_right T 1]
    have e : β (cornerPoint q) = 1 := β.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hT q (by linarith [le_max_left T 1])).le)
    simp only [g, e, ContactIndependence.cornerCoordinate_cornerPoint hq0 hq.1,
      Complex.ofReal_one, one_mul]

/-- Scaling by the mixing number carries the interpolated term to the interpolation of the terms
read at the corner. -/
theorem scaleBy_mul_mixing {A A' E : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1) {κ : ℂ}
    (hκ : κ ≠ 0) :
    scaleBy κ A * (E + scaleBy ((κ.im : ℂ) * κ⁻¹) A * ((A' - A) * E)) = scaleBy κ A' * E := by
  rw [mul_add, ← mul_assoc (scaleBy κ A), scaleBy_mul_scaleBy hA,
    mul_left_comm κ, mul_inv_cancel₀ hκ, mul_one]
  ext w : 1
  simp [scaleBy]
  module

/-- An interpolated potential has the limit of the two. -/
theorem endLimit_segment_potential {Q₀ Q₁ S₀ S₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {m₀ m₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {θ : Fin d → ℝ} {σ : ℤˣ} {u : ℝ}
    (h₀ : EndLimit Q₀ m₀ σ) (h₁ : EndLimit Q₁ m₁ σ) (hu₀ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m₀ s))
    (hu₁ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m₁ s))
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s))
    (hS₀ : EndLimit S₀ (fun _ => diagI θ) σ) (hS₁ : EndLimit S₁ (fun _ => diagI θ) σ) :
    EndLimit (fun p => Ring.inverse (gaugeSegment Q₀ Q₁ u p) *
      ((1 - u) • (Q₀ p * S₀ p + (gaugedLead (gaugeSegment Q₀ Q₁ u) p - gaugedLead Q₀ p) *
          fderivWithin ℝ Q₀ strip p (0, 1)) +
        u • (Q₁ p * S₁ p + (gaugedLead (gaugeSegment Q₀ Q₁ u) p - gaugedLead Q₁ p) *
          fderivWithin ℝ Q₁ strip p (0, 1))))
      (fun _ => diagI θ) σ := by
  have hQ : EndLimit (gaugeSegment Q₀ Q₁ u) (fun s => (1 - u) • m₀ s + u • m₁ s) σ :=
    h₀.combination h₁ (1 - u) u
  have hA := (hQ.mul (EndLimit.const (FloerAnalysis.Gauge.mulI d) σ)).mul (hQ.inverse hu)
  have hA₀ := (h₀.mul (EndLimit.const (FloerAnalysis.Gauge.mulI d) σ)).mul (h₀.inverse hu₀)
  have hA₁ := (h₁.mul (EndLimit.const (FloerAnalysis.Gauge.mulI d) σ)).mul (h₁.inverse hu₁)
  refine (((hQ.inverse hu).mul (((h₀.mul hS₀).add ((hA.sub hA₀).mul
    (h₀.fderivWithin_apply (0, 1)))).combination ((h₁.mul hS₁).add ((hA.sub hA₁).mul
      (h₁.fderivWithin_apply (0, 1)))) (1 - u) u)).congr (T₀ := 0)
        fun p _ _ => rfl).congr_limit fun s hs => ?_
  beta_reduce
  rw [show ∀ m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ((0 : ℝ), (1 : ℝ)).1 • derivWithin m (Icc 0 1) s = 0 from fun m => by simp only; module,
    show ((0 : ℝ), (1 : ℝ)).1 • derivWithin m₁ (Icc 0 1) s = 0 by simp only; module, mul_zero,
    mul_zero, add_zero, add_zero]
  symm
  rw [show (1 - u) • (m₀ s * diagI θ) + u • (m₁ s * diagI θ) =
      ((1 - u) • m₀ s + u • m₁ s) * diagI θ by
    ext w : 1
    simp, Ring.inverse_mul_cancel_left _ _ (hu s hs)]

/-- A field close to one with a bounded inverse has segments with invertible limits. -/
theorem isUnit_limit_segment {f g : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {m₀ m₁ : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} (hf : EndLimit f m₀ σ)
    (hg : EndLimit g m₁ σ) (hm₀ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (m₀ s)) {C δ T : ℝ}
    (hT : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖g p - f p‖ ≤ δ ∧ ‖Ring.inverse (f p)‖ ≤ C)
    (hδ : C * δ ≤ 1 / 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsUnit ((1 - u) • m₀ s + u • m₁ s) := by
  have key : ∀ {h : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {l : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ}, EndLimit h l σ →
      (∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖h p‖ ≤ c) → ‖l s‖ ≤ c := by
    intro h l c hh hc
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨T', hT'⟩ := hh.exists_norm_sub_le he
    set t := ((σ : ℤ) : ℝ) * max T T'
    have et : ((σ : ℤ) : ℝ) * t = max T T' := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [t]
    have hp : (s, t) ∈ strip := ⟨hs, mem_univ _⟩
    have a₁ := hc _ hp (et ▸ le_max_left T T')
    have a₂ := hT' _ hp (et ▸ le_max_right T T')
    have := norm_le_norm_add_norm_sub' (l s) (h (s, t))
    rw [norm_sub_rev] at this
    linarith
  have hi := key (hf.inverse hm₀) fun p hp hpT => (hT p hp hpT).2
  refine (isUnit_and_norm_inverse_le (hm₀ s hs) hi ?_).1
  have e : (1 - u) • m₀ s + u • m₁ s - m₀ s = u • (m₁ s - m₀ s) := by module
  rw [e, norm_smul, Real.norm_of_nonneg hu.1]
  exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans
    (key (hg.sub hf) fun p hp hpT => (hT p hp hpT).1)) ((norm_nonneg _).trans hi)).trans hδ

/-- **Interpolation of fields.**  Between two operators in close gauges with the same ends the
members of the segment, with the interpolated terms, are such operators. -/
theorem IsGaugedFields.segment {a b c : Fin d → ℝ} {m : ℝ × ℝ → ℂ} {T : ℝ}
    {Q₀ B₀ Q₁ B₁ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hm : ContDiffOn ℝ ∞ m triangleStrip) (hm0 : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → m p = 0)
    (hmc : ∀ q ∈ strip, q.2 ≤ -T → m (cornerPoint q) =
      ((conj (cornerDerivative q)).im : ℂ) * (conj (cornerDerivative q))⁻¹)
    (h₀ : IsGaugedFields a b c Q₀ B₀) (h₁ : IsGaugedFields a b c Q₁ B₁) {C δ : ℝ}
    (hC : ∀ p ∈ triangleStrip, ‖Q₁ p - Q₀ p‖ ≤ δ ∧ ‖Ring.inverse (Q₀ p)‖ ≤ C)
    (hδ : C * δ ≤ 1 / 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGaugedFields a b c (gaugeSegment Q₀ Q₁ u) (segmentTerm m Q₀ B₀ Q₁ B₁ u) := by
  set Q := gaugeSegment Q₀ Q₁ u with hQdef
  set A := gaugedLead Q with hAdef
  have hQu : ∀ p ∈ triangleStrip, IsUnit (Q p) := fun p hp => by
    refine (isUnit_and_norm_inverse_le (h₀.isUnit p hp) (hC p hp).2 ?_).1
    have e : Q p - Q₀ p = u • (Q₁ p - Q₀ p) := by simp only [hQdef, gaugeSegment]; module
    rw [e, norm_smul, Real.norm_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans
      (hC p hp).1) ((norm_nonneg _).trans (hC p hp).2)).trans hδ
  have hQs : ContDiffOn ℝ ∞ Q triangleStrip :=
    (h₀.contDiffOn.const_smul _).add (h₁.contDiffOn.const_smul _)
  have hlead : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ H triangleStrip → (∀ p ∈ triangleStrip, IsUnit (H p)) →
      ContDiffOn ℝ ∞ (gaugedLead H) triangleStrip := fun hH hu =>
    (hH.clm_comp contDiffOn_const).clm_comp (contDiffOn_inverse hH hu)
  have hBs : ContDiffOn ℝ ∞ (segmentTerm m Q₀ B₀ Q₁ B₁ u) triangleStrip := by
    have e₀ := h₀.contDiffOn_term.clm_comp h₀.contDiffOn
    have e₁ := h₁.contDiffOn_term.clm_comp h₁.contDiffOn
    have hA := hlead hQs hQu
    exact (((e₀.const_smul _).add (e₁.const_smul _)).add
      ((((Complex.reCLM.contDiff.comp_contDiffOn hm).smul contDiffOn_const).add
        ((Complex.imCLM.contDiff.comp_contDiffOn hm).smul hA)).clm_comp
          ((((hlead h₀.contDiffOn h₀.isUnit).sub hA).clm_comp e₀).const_smul _ |>.add
            ((((hlead h₁.contDiffOn h₁.isUnit).sub hA).clm_comp e₁).const_smul _)))).clm_comp
              (contDiffOn_inverse hQs hQu)
  have hdiff : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContDiffOn ℝ ∞ H triangleStrip → ∀ p ∈ triangleStrip,
        DifferentiableWithinAt ℝ H strip p := fun hH p hp =>
    (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
      ((hH p hp).differentiableWithinAt (by simp))
  have hBQ : ∀ p ∈ triangleStrip, segmentTerm m Q₀ B₀ Q₁ B₁ u p * Q p =
      (1 - u) • (B₀ p * Q₀ p) + u • (B₁ p * Q₁ p) + scaleBy (m p) (A p) *
        ((1 - u) • ((gaugedLead Q₀ p - A p) * (B₀ p * Q₀ p)) +
          u • ((gaugedLead Q₁ p - A p) * (B₁ p * Q₁ p))) := fun p hp => by
    rw [segmentTerm, mul_assoc, Ring.inverse_mul_cancel _ (hQu p hp), mul_one]
  have hfar : ∀ (σ : ℤˣ), ∀ p ∈ strip, 1 ≤ ((σ : ℤ) : ℝ) * p.2 → p ∈ triangleStrip ∧
      segmentTerm m Q₀ B₀ Q₁ B₁ u p * Q p = (1 - u) • (B₀ p * Q₀ p) + u • (B₁ p * Q₁ p) :=
    fun σ p hp hT => by
    have hpm := mem_triangleStrip_of_end hp (lt_of_lt_of_le one_pos hT)
    have e : m p = 0 := hm0 p (hT.trans (by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using le_abs_self p.2
      · simpa using neg_le_abs p.2))
    refine ⟨hpm, ?_⟩
    rw [hBQ p hpm, e]
    ext w : 1
    simp [scaleBy]
  have hcorner : ∀ q ∈ strip, q.2 < 0 → cornerPoint q ∈ triangleStrip := fun q hq hτ =>
    (cornerPoint_mem hq hτ).1
  have hnear : ∀ q ∈ strip, max T 1 ≤ -q.2 → q.2 < 0 ∧
      cornerField A (segmentTerm m Q₀ B₀ Q₁ B₁ u) q * Q (cornerPoint q) =
        (1 - u) • (cornerField (gaugedLead Q₀) B₀ q * Q₀ (cornerPoint q)) +
          u • (cornerField (gaugedLead Q₁) B₁ q * Q₁ (cornerPoint q)) := fun q hq hT => by
    have hτ : q.2 < 0 := by linarith [le_max_right T 1]
    have hp := hcorner q hq hτ
    refine ⟨hτ, ?_⟩
    set κ := conj (cornerDerivative q) with hκdef
    have hκ : κ ≠ 0 := by simpa [hκdef] using cornerDerivative_ne_zero hτ
    have hsq : A (cornerPoint q) * A (cornerPoint q) = -1 := gaugedLead_mul_self (hQu _ hp)
    show scaleBy κ (A (cornerPoint q)) * segmentTerm m Q₀ B₀ Q₁ B₁ u (cornerPoint q) * _ =
      (1 - u) • (scaleBy κ (gaugedLead Q₀ (cornerPoint q)) * B₀ (cornerPoint q) * _) +
        u • (scaleBy κ (gaugedLead Q₁ (cornerPoint q)) * B₁ (cornerPoint q) * _)
    rw [mul_assoc, hBQ _ hp, mul_assoc, mul_assoc,
      hmc q hq (by linarith [le_max_left T 1]), ← hκdef,
      ← scaleBy_mul_mixing (A' := gaugedLead Q₀ (cornerPoint q))
        (E := B₀ (cornerPoint q) * Q₀ (cornerPoint q)) hsq hκ,
      ← scaleBy_mul_mixing (A' := gaugedLead Q₁ (cornerPoint q))
        (E := B₁ (cornerPoint q) * Q₁ (cornerPoint q)) hsq hκ]
    ext w : 1
    simp
    module
  -- the limits
  obtain ⟨mc₀, nc₀, hcu₀, hcm₀, hcn₀⟩ := h₀.corner
  obtain ⟨mc₁, nc₁, hcu₁, hcm₁, hcn₁⟩ := h₁.corner
  have hcu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • mc₀ s + u • mc₁ s) := fun s hs =>
    isUnit_limit_segment (T := 1) hcm₀ hcm₁ hcu₀ (fun q hq hT =>
      hC _ (hcorner q hq (by simp at hT; linarith))) hδ hu hs
  have hcQ : EndLimit (Q ∘ cornerPoint) (fun s => (1 - u) • mc₀ s + u • mc₁ s) (-1) :=
    hcm₀.combination hcm₁ (1 - u) u
  refine ⟨hQs, hBs, hQu, fun σ => ?_, ?_, fun p hp he w hw => ?_, ?_⟩
  · obtain ⟨m₀, n₀, hu₀, hm₀, hn₀⟩ := h₀.endLimit σ
    obtain ⟨m₁, n₁, hu₁, hm₁, hn₁⟩ := h₁.endLimit σ
    have hu' : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit ((1 - u) • m₀ s + u • m₁ s) := fun s hs =>
      isUnit_limit_segment (T := 1) hm₀ hm₁ hu₀ (fun p hp hT =>
        hC _ (mem_triangleStrip_of_end hp (lt_of_lt_of_le one_pos hT))) hδ hu hs
    have hQl : EndLimit Q _ σ := hm₀.combination hm₁ (1 - u) u
    refine ⟨_, _, hu', hQl,
      (((hn₀.mul hm₀).combination (hn₁.mul hm₁) (1 - u) u).mul (hQl.inverse hu')).congr (T₀ := 1)
        fun p hp hT => ?_⟩
    rw [← (hfar σ p hp hT).2, mul_assoc,
      Ring.mul_inverse_cancel _ (hQu p (hfar σ p hp hT).1), mul_one]
  · refine ⟨_, _, hcu, hcQ, (((hcn₀.mul hcm₀).combination (hcn₁.mul hcm₁) (1 - u) u).mul
      (hcQ.inverse hcu)).congr (T₀ := max T 1) fun q hq hT => ?_⟩
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    obtain ⟨hτ, e⟩ := hnear q hq hT
    show cornerField A (segmentTerm m Q₀ B₀ Q₁ B₁ u) q =
      ((1 - u) • (cornerField (gaugedLead Q₀) B₀ q * Q₀ (cornerPoint q)) +
        u • (cornerField (gaugedLead Q₁) B₁ q * Q₁ (cornerPoint q))) *
          Ring.inverse (Q (cornerPoint q))
    rw [← e, mul_assoc, Ring.mul_inverse_cancel _ (hQu _ (hcorner q hq hτ)), mul_one]
  · have key : ∀ z ∈ realVectors d, Q p z ∈ realVectors d := fun z hz =>
      (FloerAnalysis.CR.realSubspace d).add_mem
        ((FloerAnalysis.CR.realSubspace d).smul_mem _ (h₀.mem_realVectors p hp he z hz).1)
        ((FloerAnalysis.CR.realSubspace d).smul_mem _ (h₁.mem_realVectors p hp he z hz).1)
    exact ⟨key w hw, inverse_mem_realVectors (hQu p hp) key hw⟩
  -- the potential
  have hP₀ := h₀.isPotential
  have hP₁ := h₁.isPotential
  have hsm : ContDiffOn ℝ ∞ (gaugedPotential Q (segmentTerm m Q₀ B₀ Q₁ B₁ u)) triangleStrip := by
    have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ Q strip) triangleStrip :=
      (hQs.fderivWithin uniqueDiffOn_triangleStrip le_rfl).congr fun p hp =>
        (fderivWithin_triangleStrip _ hp).symm
    exact (contDiffOn_inverse hQs hQu).clm_comp
      (((hd.clm_apply contDiffOn_const).add ((hlead hQs hQu).clm_comp
        (hd.clm_apply contDiffOn_const))).add (hBs.clm_comp hQs))
  have hend : ∀ σ : ℤˣ, EndLimit (gaugedPotential Q (segmentTerm m Q₀ B₀ Q₁ B₁ u))
      (fun _ => diagI (if σ = 1 then c else a)) σ := by
    intro σ
    have hpe : ∀ {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTrianglePotential a b c S →
        EndLimit S (fun _ => diagI (if σ = 1 then c else a)) σ := fun hS =>
      endLimit_of_convergesAtEnd (hS.contDiffOn.mono (endRegion_subset_triangleStrip σ))
        contDiffOn_const (by
          rcases Int.units_eq_one_or σ with rfl | rfl
          · simpa using hS.right
          · simpa using hS.left)
    obtain ⟨m₀, n₀, hu₀, hm₀, -⟩ := h₀.endLimit σ
    obtain ⟨m₁, n₁, hu₁, hm₁, -⟩ := h₁.endLimit σ
    refine (endLimit_segment_potential hm₀ hm₁ hu₀ hu₁ (fun s hs =>
      isUnit_limit_segment (T := 1) hm₀ hm₁ hu₀ (fun p hp hT =>
        hC _ (mem_triangleStrip_of_end hp (lt_of_lt_of_le one_pos hT))) hδ hu hs)
      (hpe hP₀) (hpe hP₁)).congr (T₀ := 1) fun p hp hT => ?_
    obtain ⟨hpm, e⟩ := hfar σ p hp hT
    rw [hQdef, show gaugeSegment Q₀ Q₁ u = fun q => (1 - u) • Q₀ q + u • Q₁ q from rfl,
      gaugedPotential_segment hpm.1 (hdiff h₀.contDiffOn p hpm) (hdiff h₁.contDiffOn p hpm)
        (h₀.isUnit p hpm) (h₁.isUnit p hpm) (D := 0) (e.trans (add_zero _).symm), add_zero]
  refine ⟨hsm, by simpa using (hend (-1)).convergesAtEnd, ?_,
    by simpa using (hend 1).convergesAtEnd⟩
  have hpc : ∀ {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTrianglePotential a b c S →
      EndLimit (cornerPotential S) (fun _ => diagI b) (-1) := fun hS =>
    endLimit_of_convergesAtEnd ((contDiffOn_cornerPotential hS.contDiffOn).mono
      endRegion_subset_corner) contDiffOn_const hS.corner
  refine ((endLimit_segment_potential hcm₀ hcm₁ hcu₀ hcu₁ hcu (hpc hP₀) (hpc hP₁)).congr
    (T₀ := max T 1) fun q hq hT => ?_).convergesAtEnd
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
  obtain ⟨hτ, e⟩ := hnear q hq hT
  have hp := hcorner q hq hτ
  have hdc : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ContDiffOn ℝ ∞ H triangleStrip →
      DifferentiableWithinAt ℝ (fun a => H (cornerPoint a)) strip q := fun hH =>
    (differentiableWithinAt_inter ((isOpen_lt continuous_snd continuous_const).mem_nhds hτ)).1
      ((hdiff hH _ hp).comp q (hasFDerivAt_cornerPoint hτ).differentiableAt.differentiableWithinAt
        fun a (ha : a ∈ strip ∩ {a : ℝ × ℝ | a.2 < 0}) => (cornerPoint_mem ha.1 ha.2).1.1)
  rw [← gaugedPotential_comp_cornerPoint hq hτ (hdiff hQs _ hp) (hQu _ hp),
    ← gaugedPotential_comp_cornerPoint hq hτ (hdiff h₀.contDiffOn _ hp) (h₀.isUnit _ hp),
    ← gaugedPotential_comp_cornerPoint hq hτ (hdiff h₁.contDiffOn _ hp) (h₁.isUnit _ hp),
    show (fun a => Q (cornerPoint a)) =
      (fun a => (1 - u) • Q₀ (cornerPoint a) + u • Q₁ (cornerPoint a)) from rfl,
    gaugedPotential_segment hq (hdc h₀.contDiffOn) (hdc h₁.contDiffOn) (h₀.isUnit _ hp)
      (h₁.isUnit _ hp) (D := 0) (e.trans (add_zero _).symm), add_zero]
  rfl

end FarFloer.Signs
