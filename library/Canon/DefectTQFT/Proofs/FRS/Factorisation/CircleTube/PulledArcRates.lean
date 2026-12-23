/-
The rates of the pull near the bent arc.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledArc
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.PulledCore

/-!
# The rates of the pull near the arc

Near the arc the pull is a turn about one of the poles, or in the middle the turn of the disc, and
a raise along the core.  So along any curve through a point of the arc its rate is a closed
expression in that of the curve.  The rates of the two coordinates of the arc are tied by the
identity which comes from the abscissa being the cosine of the angle times the radius.

Everything here is a helper for the factorisation of the correlators.

## Main results

* `DefectTQFT.FRS.Horseshoe.exists_arcRates`: the rates of the arc and their identity.
* `DefectTQFT.FRS.Horseshoe.hasDerivAt_risingPull_upper`,
  `DefectTQFT.FRS.Horseshoe.hasDerivAt_risingPull_lower`,
  `DefectTQFT.FRS.Horseshoe.hasDerivAt_risingPull_turn`: the rates of the pull.
-/

open Set Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.Horseshoe

variable {ε R : ℝ}

/-- The abscissa and the height of the bent line, from the coordinates of the arc. -/
theorem arcPlace_coords (R x : ℝ) :
    -(arcPlace R x).2.1 * cos (arcPlace R x).1 = x ∧
      -(arcPlace R x).2.1 * sin (arcPlace R x).1 = bendHeight R x := by
  simp only [arcPlace, neg_neg]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

/-- The rates of the arc: the angle falls, and the abscissa has the rate `1`. -/
theorem exists_arcRates (hR : 0 < R) (x : ℝ) :
    ∃ u' a', HasDerivAt (arcPlace R) (u', a', 0) x ∧ u' ≤ 0 ∧
      (FRS.bendCutoff (x / R) ≠ 0 → u' < 0) ∧
      -a' * cos (arcPlace R x).1 + (arcPlace R x).2.1 * sin (arcPlace R x).1 * u' = 1 := by
  obtain ⟨d, hd, hd0, hd1⟩ := exists_hasDerivAt_arcPlace_fst hR x
  have h := (((contDiff_arcPlace hR).differentiable (by simp)) x).hasDerivAt
  set v := deriv (arcPlace R) x
  have h1 : HasDerivAt (fun x => (arcPlace R x).2.1) v.2.1 x := h.snd.fst
  have h3 : HasDerivAt (fun x => (arcPlace R x).2.2) v.2.2 x := h.snd.snd
  have h4 : HasDerivAt (fun x => (arcPlace R x).1) v.1 x := h.fst
  have h2 : v.2.2 = 0 := h3.unique (hasDerivAt_const x (0 : ℝ))
  have hu : v.1 = d := h4.unique hd
  refine ⟨d, v.2.1, ?_, hd0, hd1, ?_⟩
  · rwa [show v = (d, v.2.1, 0) from Prod.ext hu (Prod.ext rfl h2)] at h
  · refine HasDerivAt.unique ?_ ((hasDerivAt_id x).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (arcPlace_coords R t).1))
    exact (h1.neg.mul hd.cos).congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- The framing of the arc against its velocity. -/
theorem arcFraming_rates (hR : 0 < R) (x : ℝ) {u' a' : ℝ}
    (h : -a' * cos (arcPlace R x).1 + (arcPlace R x).2.1 * sin (arcPlace R x).1 * u' = 1) :
    (arcFraming R x).2.1 * u' - (arcFraming R x).1 * a' =
        (1 - FRS.bendCutoff (x / R) ^ 2) / -(arcPlace R x).2.1 ∧
      (arcFraming R x).2.2 = -(-(arcPlace R x).2.1 * FRS.bendCutoff (x / R) / R) := by
  obtain ⟨h1, h2⟩ := arcPlace_coords R x
  set u := (arcPlace R x).1
  set n := ‖(⟨x, bendHeight R x⟩ : ℂ)‖ with hn
  have ha : (arcPlace R x).2.1 = -n := rfl
  rw [ha, neg_neg] at h1 h2
  rw [ha] at h
  simp only [arcFraming, ← hn, ha, neg_neg]
  have hn0 : n ≠ 0 := norm_ne_zero_iff.2 (bendLine_ne_zero hR x)
  set T := FRS.bendCutoff (x / R)
  refine ⟨?_, trivial⟩
  rw [← h2]
  field_simp
  linear_combination (1 - T ^ 2) * h * n + a' * (1 - T ^ 2) * h1

/-- The turn across a vertical along a curve through the core. -/
theorem hasDerivAt_poleCurve {f g : ℝ → ℝ} {f' g' t X H : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hg0 : g t = 0) (hX : HasDerivAt polePlace X (f t))
    (hH : HasDerivAt poleDepth H (f t)) :
    HasDerivAt (fun s => (spiral 0 1 (g s, f s, 0)).1)
        (H * f' + cos (spiralTurn (f t ^ 2)) * g') t ∧
      HasDerivAt (fun s => (spiral 0 1 (g s, f s, 0)).2.1)
        (X * f' - sin (spiralTurn (f t ^ 2)) * g') t := by
  have hψ : HasDerivAt spiralTurn (deriv spiralTurn (f t ^ 2)) (f t ^ 2) := by
    refine (DifferentiableAt.hasDerivAt ?_)
    exact (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).comp _
      (by fun_prop)).const_mul _
  have hq : HasDerivAt (fun s => spiralTurn (f s ^ 2 + g s ^ 2))
      (deriv spiralTurn (f t ^ 2) * (2 * f t * f')) t :=
    (hψ.comp_of_eq t ((hf.pow 2).add (hg.pow 2)) (by simp [hg0])).congr_deriv (by simp [hg0])
  have hz := hψ.comp_of_eq (f t) ((hasDerivAt_id (f t)).pow 2) (by simp)
  have hX' := hX.unique ((hasDerivAt_id (f t)).mul hz.cos)
  have hH' := hH.unique ((hasDerivAt_id (f t)).mul hz.sin)
  simp only [Function.comp_apply, id_eq, Pi.pow_apply, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, mul_one, one_mul] at hX' hH'
  simp only [spiral, sub_zero, one_mul, add_zero, planeSpin]
  refine ⟨((hq.sin.mul hf).add (hq.cos.mul hg)).congr_deriv ?_,
    ((hq.cos.mul hf).sub (hq.sin.mul hg)).congr_deriv ?_⟩ <;>
    simp only [hg0, hX', hH', zero_pow two_ne_zero, add_zero] <;> ring

theorem continuousAt_curve {γ : ℝ → ℝ × ℝ × ℝ} {γ' q : ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (h0 : γ t = q) : Tendsto γ (𝓝 t) (𝓝 q) :=
  h0 ▸ hγ.continuousAt

variable {γ : ℝ → ℝ × ℝ × ℝ} {t u a u' a' b' X H g d : ℝ}

/-- **The rate of the pull near the upper pole.** -/
theorem hasDerivAt_risingPull_upper (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) (hγ : HasDerivAt γ (u', a', b') t) (h0 : γ t = (u, a, 0))
    (hu : u ∈ Icc (π - 3 / 4) π) (ha : a ∈ Icc (-(ε / 32)) 0) (haR : R / 2 < -a)
    (hg : HasDerivAt (archShift R) g u) (hX : HasDerivAt polePlace X (π - u))
    (hH : HasDerivAt poleDepth H (π - u)) (hd : HasDerivAt columnAcross d (polePlace (π - u))) :
    HasDerivAt (fun s => risingPull ε R (γ s))
      (5 / 12 * (-H * u' - cos (spiralTurn ((π - u) ^ 2)) * b'),
        d * (-X * u' + sin (spiralTurn ((π - u) ^ 2)) * b'), (-a' + g * u') / (50 * ε)) t := by
  have hπ := pi_gt_three
  have hu0 : u ∈ Icc 0 π := ⟨by linarith [hu.1], hu.2⟩
  have hv : π - u ≤ 3 / 4 := by linarith [hu.1]
  have hside : 7 / 10 < π - u ∨ R / 2 < a * cos (tubeTurn (π - u)) :=
    Or.inr (by rw [tubeTurn_of_le (by linarith), cos_pi]; linarith)
  have f1 : HasDerivAt (fun s => (γ s).1) u' t := hγ.fst
  have f2 : HasDerivAt (fun s => (γ s).2.1) a' t := hγ.snd.fst
  have f3 : HasDerivAt (fun s => (γ s).2.2) b' t := hγ.snd.snd
  obtain ⟨e1, e2⟩ := hasDerivAt_poleCurve (g := fun s => -(γ s).2.2) (f1.const_sub π) f3.neg
    (by simp [h0]) (by simpa [h0])
    (show HasDerivAt poleDepth H (π - (γ t).1) by simpa [h0])
  have hy : (spiral 0 1 (-(γ t).2.2, π - (γ t).1, 0)).2.1 = polePlace (π - u) := by
    simp [h0, spiral, planeSpin, polePlace, mul_comm]
  refine (((hasDerivAt_columnUndo (ε := ε) (d := d) (by rw [hy]; exact hd) e1 e2
    ((f2.neg.add_const (ε / 4)).add (hg.comp_of_eq t f1 (by simp [h0])))).congr_deriv
      ?_).congr_of_eventuallyEq ?_)
  · simp only [h0]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · have hnear : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)), π - q.1 < 4 / 5 :=
      ((continuous_const.sub continuous_fst).tendsto _).eventually
        (isOpen_Iio.mem_nhds (show π - u ∈ Iio (4 / 5 : ℝ) by simp only [mem_Iio]; linarith))
    filter_upwards [(continuousAt_curve hγ h0).eventually
      ((risingPull_near_axis hε hε1 hR hRε hu0 ha hside).and hnear)] with s ⟨hs, hv'⟩
    rw [hs]
    have e : tubeUndo (γ s) = (-(γ s).2.2, π - (γ s).1, -(γ s).2.1) := by
      simp [tubeUndo, planeSpin, tubeTurn_of_le hv'.le]
    have e' : spiralsUndo (tubeUndo (γ s)) =
        ((spiral 0 1 (-(γ s).2.2, π - (γ s).1, 0)).1,
          (spiral 0 1 (-(γ s).2.2, π - (γ s).1, 0)).2.1, -(γ s).2.1) := by
      rw [e, spiralsUndo, Function.comp_apply,
        spiral_of_far _ (c := π) (p := (-(γ s).2.2, π - (γ s).1, -(γ s).2.1))
          (by nlinarith [sq_nonneg (γ s).2.2])]
      rfl
    rw [e', e]
    rfl

/-- **The rate of the pull near the lower pole.** -/
theorem hasDerivAt_risingPull_lower (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) (hγ : HasDerivAt γ (u', a', b') t) (h0 : γ t = (u, a, 0))
    (hu : u ∈ Icc 0 (13 / 20)) (ha : a ∈ Icc (-(ε / 32)) 0)
    (hg : HasDerivAt (archShift R) g u) (hX : HasDerivAt polePlace X u)
    (hH : HasDerivAt poleDepth H u) (hd : HasDerivAt columnAcross d (π - polePlace u)) :
    HasDerivAt (fun s => risingPull ε R (γ s))
      (5 / 12 * (H * u' + cos (spiralTurn (u ^ 2)) * b'),
        d * (-X * u' + sin (spiralTurn (u ^ 2)) * b'), (a' + g * u') / (50 * ε)) t := by
  have hπ := pi_gt_three
  have hu0 : u ∈ Icc 0 π := ⟨hu.1, by linarith [hu.2]⟩
  have f1 : HasDerivAt (fun s => (γ s).1) u' t := hγ.fst
  have f2 : HasDerivAt (fun s => (γ s).2.1) a' t := hγ.snd.fst
  have f3 : HasDerivAt (fun s => (γ s).2.2) b' t := hγ.snd.snd
  obtain ⟨e1, e2⟩ := hasDerivAt_poleCurve f1 f3 (by simp [h0]) (by simpa [h0])
    (show HasDerivAt poleDepth H (γ t).1 by simpa [h0])
  have hy : π - (spiral 0 1 ((γ t).2.2, (γ t).1, 0)).2.1 = π - polePlace u := by
    simp [h0, spiral, planeSpin, polePlace, mul_comm]
  refine (((hasDerivAt_columnUndo (ε := ε) (d := d) (by rw [hy]; exact hd) e1 (e2.const_sub π)
    ((f2.add_const (ε / 4)).add (hg.comp_of_eq t f1 (by simp [h0])))).congr_deriv
      ?_).congr_of_eventuallyEq ?_)
  · simp only [h0]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  · have hnear : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)), q.1 < 7 / 10 ∧
        3 / 5 ≤ (spiral π (-1) (q.2.2, π - q.1, q.2.1)).2.1 := by
      refine ((continuous_fst.tendsto _).eventually
        (isOpen_Iio.mem_nhds (show u ∈ Iio (7 / 10 : ℝ) by simp only [mem_Iio]; linarith [hu.2]))
          ).and ?_
      have hc : Continuous fun q : ℝ × ℝ × ℝ =>
          (spiral π (-1) (q.2.2, π - q.1, q.2.1)).2.1 :=
        ((contDiff_spiral π (-1)).continuous.comp (by fun_prop)).snd.fst
      refine (hc.tendsto _).eventually (Ici_mem_nhds ?_)
      have hm := (polePlace_mem (t := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.2
      have hle : polePlace u ≤ u := mul_le_of_le_one_right hu.1 (cos_le_one _)
      simp [spiral, planeSpin, polePlace] at hle ⊢
      linarith [hu.2]
    filter_upwards [(continuousAt_curve hγ h0).eventually
      ((risingPull_near_axis hε hε1 hR hRε hu0 ha (Or.inl (by linarith [hu.2]))).and hnear)]
      with s ⟨hs, hv', hfar⟩
    rw [hs]
    have e : tubeUndo (γ s) = ((γ s).2.2, π - (γ s).1, (γ s).2.1) := by
      simp [tubeUndo, planeSpin, tubeTurn_of_ge (show 6 / 5 ≤ π - (γ s).1 by linarith)]
    have e' : spiralsUndo (tubeUndo (γ s)) =
        ((spiral 0 1 ((γ s).2.2, (γ s).1, 0)).1,
          π - (spiral 0 1 ((γ s).2.2, (γ s).1, 0)).2.1, (γ s).2.1) := by
      rw [e, spiralsUndo, Function.comp_apply, spiral_of_far (c := 0)]
      · simp only [spiral, planeSpin, sub_sub_cancel_left, neg_sq, sub_zero, one_mul, neg_one_mul,
          cos_neg, sin_neg, add_zero]
        refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring
      · nlinarith [sq_nonneg (spiral π (-1) ((γ s).2.2, π - (γ s).1, (γ s).2.1)).1]
    rw [e', e]
    rfl

/-- **The rate of the pull in the middle**, where only the disc turns. -/
theorem hasDerivAt_risingPull_turn (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hR : 0 < R)
    (hRε : R ≤ ε / 256) (hγ : HasDerivAt γ (u', a', b') t) (h0 : γ t = (u, a, 0))
    (hv : π - u ∈ Ioo (7 / 10) (π - 3 / 5)) (ha : a ∈ Icc (-(ε / 32)) 0) {θ' : ℝ}
    (hθ : HasDerivAt tubeTurn θ' (π - u)) (hg : HasDerivAt (archShift R) g u)
    (hd : HasDerivAt columnAcross d (π - u)) :
    HasDerivAt (fun s => risingPull ε R (γ s))
      (5 / 12 * (-a' * sin (tubeTurn (π - u)) + a * cos (tubeTurn (π - u)) * θ' * u' +
          cos (tubeTurn (π - u)) * b'), d * -u',
        (a' * cos (tubeTurn (π - u)) + a * sin (tubeTurn (π - u)) * θ' * u' +
          sin (tubeTurn (π - u)) * b' + g * u') / (50 * ε)) t := by
  have hπ := pi_gt_three
  have hu0 : u ∈ Icc 0 π := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have f1 : HasDerivAt (fun s => (γ s).1) u' t := hγ.fst
  have f2 : HasDerivAt (fun s => (γ s).2.1) a' t := hγ.snd.fst
  have f3 : HasDerivAt (fun s => (γ s).2.2) b' t := hγ.snd.snd
  have fθ : HasDerivAt (fun s => tubeTurn (π - (γ s).1)) (θ' * -u') t :=
    hθ.comp_of_eq t (f1.const_sub π) (by simp [h0])
  refine (((hasDerivAt_columnUndo (ε := ε) (d := d) (by simpa [h0] using hd)
    ((f2.neg.mul fθ.sin).add (f3.mul fθ.cos)) (f1.const_sub π)
    ((((f2.mul fθ.cos).add (f3.mul fθ.sin)).add_const (ε / 4)).add
      (hg.comp_of_eq t f1 (by simp [h0])))).congr_deriv ?_
      ).congr_of_eventuallyEq ?_)
  · simp only [h0, Pi.neg_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  · have hnear : ∀ᶠ q in 𝓝 (u, a, (0 : ℝ)), π - q.1 ∈ Ioo (7 / 10) (π - 3 / 5) :=
      ((continuous_const.sub continuous_fst).tendsto _).eventually (isOpen_Ioo.mem_nhds hv)
    filter_upwards [(continuousAt_curve hγ h0).eventually
      ((risingPull_near_axis hε hε1 hR hRε hu0 ha (Or.inl hv.1)).and hnear)] with s ⟨hs, hv'⟩
    rw [hs]
    have e : tubeUndo (γ s) =
        (-(γ s).2.1 * sin (tubeTurn (π - (γ s).1)) + (γ s).2.2 * cos (tubeTurn (π - (γ s).1)),
          π - (γ s).1,
          (γ s).2.1 * cos (tubeTurn (π - (γ s).1)) +
            (γ s).2.2 * sin (tubeTurn (π - (γ s).1))) := by
      simp only [tubeUndo, planeSpin, cos_neg, sin_neg]
      refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp only <;> ring
    rw [e, spiralsUndo_middle ⟨by linarith [hv'.1], hv'.2.le⟩]
    rfl

end DefectTQFT.FRS.Horseshoe

end
