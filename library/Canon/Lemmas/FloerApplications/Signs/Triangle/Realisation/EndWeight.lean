/-
Exponential decay at the three ends of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular
import Canon.Lemmas.FloerAnalysis.Transverse.DecayingPreimage

/-!
# Exponential decay at the three ends of the triangle

One weight `e^{-k W}` measures exponential decay at the three ends: `W` is the sum of `√(1 + t²)`
and of the same function of the height `log |e^{iπ (s + i t)} - 1| / π` of the coordinate at the
origin.  At each end it is at most an affine function of the time of that end and at least an
affine one.  The good right-hand sides decay at such a rate, and such weights are in every `L^p`
of the measure of the cylindrical metric.

## Main definitions

* `FarFloer.Signs.endWeight`: the weight `W`.

## Main results

* `FarFloer.Signs.triangle_cases`: every point is late at one of the ends or in a compact set.
* `FarFloer.Signs.exists_decay_end`: decay of a function and of its derivative at one end.
* `FarFloer.Signs.exists_le_exp_endWeight`: decay of the good right-hand sides.
* `FarFloer.Signs.memLp_exp_endWeight`: integrability.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip timeWeight)
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal NNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The height of the coordinate at the origin. -/
def cornerHeight (x : ℝ × ℝ) : ℝ :=
  Real.log ‖halfPlanePoint x - 1‖ / π

/-- A weight of the order of the time at each of the three ends. -/
def endWeight (x : ℝ × ℝ) : ℝ :=
  timeWeight x.2 + timeWeight (cornerHeight x)

/-- The point of the half plane is the exponential of the punctured strip. -/
theorem cornerExp_zero (x : ℝ × ℝ) : cornerExp 0 (equivRealProdCLM.symm x) = halfPlanePoint x := by
  rw [cornerExp, halfPlanePoint, equivRealProdCLM_symm_apply]
  congr 1
  simp only [ofReal_zero, zero_mul, sub_zero]
  ring

/-- The squared distance to one is the size at the puncture. -/
theorem cornerSize_zero (x : ℝ × ℝ) :
    cornerSize 0 (equivRealProdCLM.symm x) = ‖halfPlanePoint x - 1‖ ^ 2 := by
  rw [cornerSize, cornerExp_zero, normSq_eq_norm_sq]

/-- On the triangle the point of the half plane is not one. -/
theorem halfPlanePoint_ne_one {x : ℝ × ℝ} (hx : x ∈ triangleStrip) : halfPlanePoint x ≠ 1 :=
  fun h => ((puncturedStrip_zero.symm ▸ hx : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ))).2 0
    (Finset.mem_singleton_self 0) (by simp [cornerSize_zero, h])

/-- The weight is smooth on the triangle. -/
theorem contDiffAt_endWeight {x : ℝ × ℝ} (hx : x ∈ triangleStrip) :
    ContDiffAt ℝ ∞ endWeight x :=
  ((Transverse.contDiff_timeWeight.contDiffAt).comp x contDiffAt_snd).add
    (Transverse.contDiff_timeWeight.contDiffAt.comp x
      ((((contDiff_halfPlanePoint.contDiffAt.sub contDiffAt_const).norm ℝ
        (sub_ne_zero.2 (halfPlanePoint_ne_one hx))).log
          (norm_ne_zero_iff.2 (sub_ne_zero.2 (halfPlanePoint_ne_one hx)))).div_const π))

/-- The weight is at least the time and at least the height at the origin. -/
theorem le_endWeight (x : ℝ × ℝ) : |x.2| ≤ endWeight x ∧ |cornerHeight x| ≤ endWeight x := by
  have h₁ := Transverse.abs_le_timeWeight x.2
  have h₂ := Transverse.abs_le_timeWeight (cornerHeight x)
  refine ⟨?_, ?_⟩ <;> (unfold endWeight; linarith [abs_nonneg x.2, abs_nonneg (cornerHeight x)])

/-- Late at an end of the strip the weight is bounded by the time. -/
theorem endWeight_le_of_time {x : ℝ × ℝ} (hx : 1 ≤ |x.2|) : endWeight x ≤ 2 * |x.2| + 3 := by
  have hlog2 : Real.log 2 < π := (Real.log_lt_sub_one_of_pos two_pos (by norm_num)).trans
    (by linarith [Real.pi_gt_three])
  set a := Real.exp (-(π * x.2)) with ha
  have hn : ‖halfPlanePoint x‖ = a := norm_halfPlanePoint x
  have hup : ‖halfPlanePoint x - 1‖ ≤ 2 * Real.exp (π * |x.2|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [hn, norm_one]
    have h1 : a ≤ Real.exp (π * |x.2|) :=
      Real.exp_le_exp.2 (by nlinarith [neg_le_abs x.2, Real.pi_pos])
    linarith [Real.one_le_exp (show 0 ≤ π * |x.2| by positivity)]
  have hlow : 1 / 2 ≤ ‖halfPlanePoint x - 1‖ := by
    have hπ : Real.exp (-π) ≤ 1 / 2 := by
      have h2 := Real.exp_le_exp.2 (neg_le_neg hlog2.le)
      rwa [Real.exp_neg (Real.log 2), Real.exp_log two_pos, ← one_div] at h2
    have h2 : 2 ≤ Real.exp π := by
      have := Real.add_one_le_exp π
      linarith [Real.pi_gt_three]
    rcases le_abs.1 hx with h | h
    · have h1 : a ≤ Real.exp (-π) := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have := norm_sub_norm_le (1 : ℂ) (halfPlanePoint x)
      rw [norm_one, hn, norm_sub_rev] at this
      linarith
    · have h1 : Real.exp π ≤ a := Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      have := norm_sub_norm_le (halfPlanePoint x) 1
      rw [norm_one, hn] at this
      linarith
  have hpos : 0 < ‖halfPlanePoint x - 1‖ := by linarith
  have hl1 := Real.log_le_log hpos hup
  have hl2 := Real.log_le_log (by norm_num) hlow
  rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at hl1
  rw [one_div, Real.log_inv] at hl2
  have hh : |cornerHeight x| ≤ |x.2| + 1 := by
    rw [cornerHeight, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos, abs_le]
    constructor <;> nlinarith [abs_nonneg x.2, Real.pi_pos]
  unfold endWeight
  linarith [Transverse.timeWeight_le x.2, Transverse.timeWeight_le (cornerHeight x)]

/-- Early at the middle corner the height is the time up to one. -/
theorem abs_cornerHeight_cornerPoint {q : ℝ × ℝ} (hq : q.2 ≤ -1) :
    -q.2 - 1 ≤ |cornerHeight (cornerPoint q)| ∧ |cornerHeight (cornerPoint q)| ≤ -q.2 + 1 := by
  have hq' : q.2 < 0 := by linarith
  set w := halfPlanePoint q
  set R := Real.exp (-(π * q.2)) with hR
  have hn : ‖w‖ = R := norm_halfPlanePoint q
  have hw := ContactIndependence.add_one_ne_zero hq'
  have e : halfPlanePoint (cornerPoint q) - 1 = -2 / (w + 1) := by
    rw [halfPlanePoint_cornerPoint hq', div_sub_one hw]
    ring
  have hR2 : 2 ≤ R := by
    have := Real.add_one_le_exp (-(π * q.2))
    nlinarith [Real.pi_gt_three]
  have h1 : R / 2 ≤ ‖w + 1‖ := by
    have := norm_sub_norm_le w (-1)
    rw [norm_neg, norm_one, hn, sub_neg_eq_add] at this
    linarith
  have h2 : ‖w + 1‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_
    rw [hn, norm_one]
    linarith
  have hl1 := Real.log_le_log (by linarith) h1
  have hl2 := Real.log_le_log (by linarith) h2
  rw [Real.log_div (by linarith) two_ne_zero, hR, Real.log_exp] at hl1
  rw [Real.log_mul two_ne_zero (by linarith), hR, Real.log_exp] at hl2
  have hlog : Real.log ‖halfPlanePoint (cornerPoint q) - 1‖ = Real.log 2 - Real.log ‖w + 1‖ := by
    rw [e, norm_div, norm_neg, Complex.norm_ofNat, Real.log_div two_ne_zero (by linarith)]
  have hlog2 : Real.log 2 * 2 < π := by
    linarith [Real.log_lt_sub_one_of_pos two_pos (by norm_num), Real.pi_gt_three]
  have hb : q.2 ≤ cornerHeight (cornerPoint q) ∧ cornerHeight (cornerPoint q) ≤ q.2 + 1 := by
    rw [cornerHeight, hlog, le_div_iff₀ Real.pi_pos, div_le_iff₀ Real.pi_pos]
    constructor <;> nlinarith
  rw [abs_of_nonpos (show cornerHeight (cornerPoint q) ≤ 0 by linarith)]
  constructor <;> linarith

/-- Every point of the triangle is late at an end of the strip, early at the middle corner or in a
compact subset. -/
theorem triangle_cases (R : ℝ) : ∃ K : Set (ℝ × ℝ), IsCompact K ∧ K ⊆ triangleStrip ∧
    ∀ x ∈ triangleStrip, x ∈ K ∨ R ≤ |x.2| ∨
      ∃ q : ℝ × ℝ, q ∈ strip ∧ q.2 < 0 ∧ q.2 ≤ -R ∧ cornerPoint q = x := by
  obtain ⟨ε, hε, hε2, hcase⟩ := exists_cornerCoordinate_lt (max R 0)
  refine ⟨(Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∩ {x | ε ≤ ‖x‖},
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_norm),
    fun x hx => ⟨⟨hx.1.1, mem_univ _⟩, fun h => ?_⟩, fun x hx => ?_⟩
  · have := hx.2
    rw [mem_ofPred_eq, mem_singleton_iff.1 h, norm_zero] at this
    linarith
  rcases le_or_gt R |x.2| with h | h
  · exact Or.inr (Or.inl h)
  rcases le_or_gt ε ‖x‖ with h' | h'
  · exact Or.inl ⟨⟨hx.1.1, abs_le.1 h.le⟩, h'⟩
  have hs : x.1 < 1 / 2 := ((le_abs_self x.1).trans ((norm_fst_le x).trans h'.le)).trans_lt hε2
  have hlt := hcase x hx h'
  exact Or.inr (Or.inr ⟨cornerCoordinate x, (cornerCoordinate_mem hx hs).1,
    by linarith [le_max_right R 0], by linarith [le_max_left R 0],
    cornerPoint_cornerCoordinate hx hs⟩)

/-- **Decay at one end.**  A function that is smooth near an end with the limit zero there is
bounded there, with its derivative, by an exponential of the time. -/
theorem exists_decay_end {f : ℝ × ℝ → Fin d → ℂ} {σ : ℤˣ}
    (hf : ContDiffOn ℝ ∞ f (endRegion σ 0)) (h : EndLimit f (fun _ => 0) σ) {a : ℝ} (ha : 0 < a) :
    ∃ k > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ strip, a ≤ ((σ : ℤ) : ℝ) * x.2 →
      ‖f x‖ ≤ K * Real.exp (-k * |x.2|) ∧
        ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (-k * |x.2|) := by
  have hd : ∀ v : ℝ × ℝ, EndLimit (fun x => fderivWithin ℝ f strip x v) (fun _ => 0) σ := fun v =>
    (h.fderivWithin_apply v).congr_limit fun s _ => by simp
  obtain ⟨T₀, δ₀, C₀, -, hC₀, -, hδ₀, -, h₀⟩ := h.exists_bounds_ge 0
  obtain ⟨T₁, δ₁, C₁, hT₁, hC₁, -, hδ₁, -, h₁⟩ := (hd (1, 0)).exists_bounds_ge T₀
  obtain ⟨T₂, δ₂, C₂, hT, hC₂, -, hδ₂, -, h₂⟩ := (hd (0, 1)).exists_bounds_ge T₁
  set k := min δ₀ (min δ₁ δ₂)
  have hk : 0 < k := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hend : endRegion σ 0 ⊆ strip := inter_subset_left
  -- the compact band
  have hband : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-(max T₂ a)) (max T₂ a)) ∩
      {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_const.mul continuous_snd))
  have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (-(max T₂ a)) (max T₂ a)) ∩
      {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2} ⊆ endRegion σ 0 := fun x hx =>
    ⟨⟨hx.1.1, mem_univ _⟩, ha.trans_le hx.2⟩
  obtain ⟨D, hD⟩ := hband.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  obtain ⟨D', hD'⟩ := hband.exists_bound_of_continuousOn (f := fun x => fderivWithin ℝ f strip x)
    ((((hf.fderivWithin (uniqueDiffOn_endRegion σ 0) (m := 0) (by simp)).continuousOn).congr
      fun x hx => (fderivWithin_inter ((isOpen_end σ 0).mem_nhds hx.2)).symm).mono hsub)
  set K := max (max |C₀| (|C₁| + |C₂|)) ((max |D| |D'|) * Real.exp (k * max T₂ a))
  refine ⟨k, hk, K, le_max_of_le_left (le_max_of_le_left (abs_nonneg C₀)), fun x hx hxa => ?_⟩
  have habs : |x.2| = ((σ : ℤ) : ℝ) * x.2 := by
    have hx0 : 0 < ((σ : ℤ) : ℝ) * x.2 := ha.trans_le hxa
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at hx0 ⊢ <;> linarith
  rcases le_or_gt (max T₂ a) |x.2| with hfar | hnear
  · set p := endMap σ x
    have hp2 : p.2 = |x.2| := by simp [p, endMap_apply, habs]
    have hp : ∀ {T}, T ≤ T₂ → p ∈ halfStrip T := fun hT' =>
      ⟨(endMap_mem_strip σ hx).1, by
        rw [mem_Ici, hp2]; exact hT'.trans ((le_max_left _ _).trans hfar)⟩
    have e : endMap σ p = x := Transverse.endMap_endMap σ x
    have hb : ∀ {δ C : ℝ}, k ≤ δ → C * Real.exp (-δ * |x.2|) ≤ |C| * Real.exp (-k * |x.2|) :=
      fun hδ => mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.2]))
        (Real.exp_nonneg _) (abs_nonneg _)
    have b₀ := h₀ p (hp (hT₁.trans hT))
    have b₁ := h₁ p (hp hT)
    have b₂ := h₂ p (hp le_rfl)
    rw [e, hp2, sub_zero] at b₀ b₁ b₂
    refine ⟨(b₀.trans (hb (min_le_left _ _))).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)), ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg ((abs_nonneg C₀).trans ((le_max_left _ _).trans (le_max_left _ _)))
        (Real.exp_nonneg _)) fun v => ?_
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul]
    have hv : v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) = v := by simp
    rw [hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    refine (add_le_add
      (mul_le_mul (norm_fst_le v) (b₁.trans (hb ((min_le_right _ _).trans (min_le_left _ _))))
        (norm_nonneg _) (norm_nonneg v))
      (mul_le_mul (norm_snd_le v) (b₂.trans (hb ((min_le_right _ _).trans (min_le_right _ _))))
        (norm_nonneg _) (norm_nonneg v))).trans ?_
    rw [← mul_add, ← add_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (Real.exp_nonneg _)) (norm_nonneg v)
  · have hm : x ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (-(max T₂ a)) (max T₂ a)) ∩
        {x : ℝ × ℝ | a ≤ ((σ : ℤ) : ℝ) * x.2} := ⟨⟨hx.1, abs_le.1 hnear.le⟩, hxa⟩
    have hexp : max |D| |D'| ≤ K * Real.exp (-k * |x.2|) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
      nlinarith
    exact ⟨(hD x hm).trans (((le_abs_self D).trans (le_max_left _ _)).trans hexp),
      (hD' x hm).trans (((le_abs_self D').trans (le_max_right _ _)).trans hexp)⟩

/-- **Decay.**  A good right-hand side is bounded by an exponential of the weight. -/
theorem exists_le_exp_endWeight {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleTargets d) :
    ∃ k > 0, ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K * Real.exp (-k * endWeight x) := by
  obtain ⟨h0, hsm, he, hc⟩ := mem_triangleTargets_iff.1 hf
  obtain ⟨k₁, hk₁, K₁, hK₁, h₁⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip 1)) (he 1) one_pos
  obtain ⟨k₂, hk₂, K₂, hK₂, h₂⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip (-1))) (he (-1)) one_pos
  obtain ⟨k₃, hk₃, K₃, hK₃, h₃⟩ := exists_decay_end (hsm.comp (contDiffOn_cornerPoint.mono
    fun q hq => by simpa using hq.2) mapsTo_cornerPoint) hc one_pos
  obtain ⟨C, hC, hCs, hcases⟩ := triangle_cases 1
  set k := min k₁ (min k₂ k₃) / 2 with hk
  have hk0 : 0 < k := by positivity
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (f := fun x => Real.exp (k * endWeight x) • f x)
    (fun x hx => (Real.continuous_exp.continuousAt.comp
      ((contDiffAt_endWeight (hCs hx)).continuousAt.const_mul k)).continuousWithinAt.smul
        ((hsm.continuousOn.mono hCs) x hx))
  set M := (max K₁ (max K₂ K₃)) * Real.exp (4 * k)
  refine ⟨k, hk0, max |D| M, fun x => ?_⟩
  by_cases hx : x ∈ triangleStrip
  swap
  · rw [h0 x hx, norm_zero]
    exact mul_nonneg ((abs_nonneg D).trans (le_max_left _ _)) (Real.exp_nonneg _)
  rcases hcases x hx with hm | ht | ⟨q, hq, hq0, hq1, rfl⟩
  · have := hD x hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _)]
    exact this.trans ((le_abs_self D).trans (le_max_left _ _))
  · have hW := endWeight_le_of_time ht
    have hbound : ∀ {k' K' : ℝ}, min k₁ (min k₂ k₃) ≤ k' → K' ≤ max K₁ (max K₂ K₃) → 0 ≤ K' →
        ‖f x‖ ≤ K' * Real.exp (-k' * |x.2|) → ‖f x‖ ≤ max |D| M * Real.exp (-k * endWeight x) := by
      intro k' K' hk' hK' hK'0 hle
      refine (hle.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_nonneg _))
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul hK' (Real.exp_le_exp.2 (by nlinarith [abs_nonneg x.2]))
        (Real.exp_nonneg _) (hK'0.trans hK')
    rcases le_abs.1 ht with h | h
    · exact hbound (min_le_left _ _) (le_max_left _ _) hK₁ (h₁ x hx.1 (by simpa using h)).1
    · exact hbound ((min_le_right _ _).trans (min_le_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) hK₂ (h₂ x hx.1 (by simpa using h)).1
  · have hle := (h₃ q hq (by simp; linarith)).1
    have hW : endWeight (cornerPoint q) ≤ -q.2 + 4 ∨ 1 ≤ |(cornerPoint q).2| := by
      rcases le_or_gt 1 |(cornerPoint q).2| with h | h
      · exact Or.inr h
      · left
        unfold endWeight
        linarith [Transverse.timeWeight_le (cornerPoint q).2,
          Transverse.timeWeight_le (cornerHeight (cornerPoint q)),
          (abs_cornerHeight_cornerPoint hq1).2]
    rcases hW with hW | ht
    · refine (hle.trans ?_).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.exp_nonneg _))
      have hk3 : 2 * k ≤ k₃ := by
        rw [hk]; linarith [(min_le_right k₁ (min k₂ k₃)).trans (min_le_right k₂ k₃)]
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
        (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) (hK₁.trans (le_max_left _ _))
      rw [abs_of_neg hq0]
      nlinarith
    · have hx2 := endWeight_le_of_time ht
      rcases le_abs.1 ht with h | h
      · refine ((h₁ _ hx.1 (by simpa using h)).1.trans ?_).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
          (hK₁.trans (le_max_left _ _))
        nlinarith [min_le_left k₁ (min k₂ k₃), abs_nonneg (cornerPoint q).2]
      · refine ((h₂ _ hx.1 (by simpa using h)).1.trans ?_).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_le_exp.2 ?_)
          (Real.exp_nonneg _) (hK₁.trans (le_max_left _ _))
        nlinarith [(min_le_right k₁ (min k₂ k₃)).trans (min_le_left k₂ k₃),
          abs_nonneg (cornerPoint q).2]

/-- **Integrability.**  Exponentially small functions of the weight are in every `L^p`. -/
theorem memLp_exp_endWeight {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {k : ℝ} (hk : 0 < k) (K : ℝ) :
    MemLp (fun x => K * Real.exp (-k * endWeight x)) p (puncturedMeasure {0}) := by
  set g : ℝ × ℝ → ℝ := fun x => K * Real.exp (-k * endWeight x)
  set U := punctureRegion 0
  have hU : MeasurableSet U := (measurableSet_regions 0).2
  have hgm : Measurable g := by
    simp only [g, endWeight, timeWeight, cornerHeight]
    have := contDiff_halfPlanePoint.continuous
    fun_prop
  have hexp := TR.memLp_exp_decay (p := p) hp hp' |K| hk
  have hmono : ∀ {x : ℝ × ℝ} {t : ℝ}, |t| ≤ endWeight x →
      ‖g x‖ ≤ ‖|K| * Real.exp (-k * |t|)‖ := fun h => by
    simp only [g, norm_mul, Real.norm_eq_abs, abs_abs, Real.abs_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (abs_nonneg K)
  have hin : MemLp g p ((puncturedMeasure {0}).restrict U) := by
    obtain ⟨M, hM⟩ := exists_density_le_mul_corner (C := {0}) isSpaced_zero
    have hmap := map_cornerMap_le (C := {0}) (c := 0) (M := M) fun x hx =>
      hM 0 (Finset.mem_singleton_self 0) x hx.2 fun h => by
        have := im_cornerExp_pos (c := 0) (mem_interior_strip_iff.1 hx.1)
        rw [cornerSize, normSq_eq_zero, sub_eq_zero] at h
        simp [h] at this
    have hm : AEMeasurable (holoMap (cornerMap 0)) ((puncturedMeasure {0}).restrict U) :=
      ContinuousOn.aemeasurable (fun x hx => (hasFDerivAt_holoMap (hasDerivAt_cornerMap
        (mem_interior_strip_iff.1 hx.1))).continuousAt.continuousWithinAt) hU
    refine MemLp.mono ((hexp.of_measure_le_smul ENNReal.coe_ne_top hmap).comp_of_map hm)
      hgm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have he : (holoMap (cornerMap 0) x).2 = cornerHeight x := by
      simp [holoMap, equivRealProdCLM_apply, im_cornerMap, cornerExp_zero, cornerHeight]
    exact (hmono (le_endWeight x).2).trans_eq (by simp [Function.comp_apply, he])
  have hout : MemLp g p ((puncturedMeasure {0}).restrict (interior strip \ U)) := by
    obtain ⟨M, hM, hMx⟩ := exists_density_le ({0} : Finset ℝ) (δ := 1 / 4) (by norm_num)
    have hle : (puncturedMeasure {0}).restrict (interior strip \ U) ≤
        (ENNReal.ofNNReal ⟨M, hM.le⟩) • volume.restrict strip := by
      have h := map_id_punctured_le (C := {0}) (M := ⟨M, hM.le⟩)
        (isOpen_interior.measurableSet.diff hU) fun x hx => hMx x fun c hc => by
          rw [Finset.mem_singleton.1 hc]
          have : 1 / 12 ≤ cornerSize 0 (equivRealProdCLM.symm x) :=
            not_lt.1 fun h => hx.2 ⟨hx.1, h⟩
          norm_num
          linarith
      rwa [Measure.map_id] at h
    exact (hexp.of_measure_le_smul ENNReal.coe_ne_top hle).mono hgm.aestronglyMeasurable
      (Eventually.of_forall fun x => hmono (le_endWeight x).1)
  have hae : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), x ∈ interior strip :=
    Punctured.ae_mem_interior {0}
  refine (((memLp_indicator_iff_restrict hU).2 hin).add ((memLp_indicator_iff_restrict
    (isOpen_interior.measurableSet.diff hU)).2 hout)).ae_eq ?_
  filter_upwards [hae] with x hx
  by_cases h : x ∈ U <;> simp [h, hx, g]

end FarFloer.Signs
