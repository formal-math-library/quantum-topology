/-
Complex frames along a chart family on the strip, constant at the ends and compatible with the
edges.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Intertwiner

/-!
# Complex frames on the strip

A smooth family `I(p, v)` of complex structures of `ℂ^d` on the strip times a ball, independent
of `t` near the ends, is `Θ ∘ i ∘ Θ⁻¹` for a smooth field `Θ` of invertible maps.  It can be
corrected to be prescribed, up to a constant complex linear factor, at the two ends, and, when
`ℝ^d` is totally real for `I` on the edges, so that on each edge the vectors sent to real
vectors do not depend on the real `v`.

## Main results

* `FloerAnalysis.IndexBridge.exists_normalised_frame`: the frame with prescribed ends.
* `FloerAnalysis.IndexBridge.exists_edge_frame`: the correction at the edges.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.IndexBridge

open Gauge

variable {d : ℕ}

/-- A map inverse to an intertwiner intertwines in the other direction. -/
theorem mul_ringInverse_of_intertwines {R : Type*} [Ring R] {A J J' : R} (hA : IsUnit A)
    (h : A * J = J' * A) : J * Ring.inverse A = Ring.inverse A * J' := by
  calc J * Ring.inverse A = Ring.inverse A * A * J * Ring.inverse A := by
        rw [Ring.inverse_mul_cancel _ hA, one_mul]
    _ = Ring.inverse A * J' * (A * Ring.inverse A) := by
        rw [mul_assoc (Ring.inverse A) A, h]; simp only [mul_assoc]
    _ = Ring.inverse A * J' := by rw [Ring.mul_inverse_cancel _ hA, mul_one]

/-- Two intertwiners of the same pair differ by a map that commutes with the source. -/
theorem commute_ringInverse_mul {R : Type*} [Ring R] {A B J J' : R} (hA : IsUnit A)
    (hAJ : A * J = J' * A) (hBJ : B * J = J' * B) :
    Commute (Ring.inverse A * B) J := by
  rw [Commute, SemiconjBy, mul_assoc, hBJ, ← mul_assoc, ← mul_ringInverse_of_intertwines hA hAJ,
    mul_assoc]

/-- The inverse of a smooth field of invertible maps is smooth. -/
theorem contDiffOn_ringInverse {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set Z}
    {F : Z → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hF : ContDiffOn ℝ ∞ F s)
    (hu : ∀ q ∈ s, IsUnit (F q)) : ContDiffOn ℝ ∞ (fun q => Ring.inverse (F q)) s := by
  intro q hq
  obtain ⟨u, hu'⟩ := hu q hq
  have h := u.contDiffAt_ringInverse (n := ∞)
  rw [hu'] at h
  exact h.comp_contDiffWithinAt q (hF q hq)

variable {r : ℝ}

/-- **The frame with prescribed ends.** For a smooth family of complex structures, independent of
`t` beyond `R`, and smooth paths `Dp`, `Dm` of maps carrying `i` to its values at `v = 0` at the
two ends, a smooth frame that carries `i` to the family, is independent of `t` beyond `R + 2` and
equals there, at `v = 0`, the paths times constant maps commuting with `i`. -/
theorem exists_normalised_frame {R : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    {I : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hI : ContDiffOn ℝ ∞ I ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r))
    (hI2 : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r, I q * I q = -1)
    (hp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ t t', R < t → R < t' →
      I ((s, t), v) = I ((s, t'), v))
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ t t', t < -R → t' < -R →
      I ((s, t), v) = I ((s, t'), v))
    {Dp Dm : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hDp : ContDiffOn ℝ ∞ Dp (Icc 0 1))
    (hDm : ContDiffOn ℝ ∞ Dm (Icc 0 1))
    (hDpI : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (Dp s) ∧ Dp s * mulI d = I ((s, R + 1), 0) * Dp s)
    (hDmI : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (Dm s) ∧ Dm s * mulI d = I ((s, -(R + 1)), 0) * Dm s) :
    ∃ (Θ : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
      (Kp Km : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      ContDiffOn ℝ ∞ Θ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
        IsUnit (Θ q) ∧ Θ q * mulI d = I q * Θ q) ∧
      (∀ s v t, R + 2 ≤ t → Θ ((s, t), v) = Θ ((s, R + 2), v)) ∧
      (∀ s v t, t ≤ -(R + 2) → Θ ((s, t), v) = Θ ((s, -(R + 2)), v)) ∧
      IsUnit Kp ∧ IsUnit Km ∧ Commute Kp (mulI d) ∧ Commute Km (mulI d) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Θ ((s, R + 2), 0) = Dp s * Kp ∧ Θ ((s, -(R + 2)), 0) = Dm s * Km := by
  set b := R + 1 with hb
  obtain ⟨Θ₀, hΘs, hΘ, hΘp, hΘm⟩ := exists_static_intertwiner hR hI hI2 hp hm
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      ((s, t), (0 : Fin d → ℂ)) ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r :=
    fun s hs t => ⟨⟨hs, trivial⟩, mem_closedBall_self hr⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set C₀ := Ring.inverse (Θ₀ ((0, b), 0)) * Dp 0 with hC₀
  have hu₀ := (hΘ _ (hmem 0 h0 b)).1
  have hC₀u : IsUnit C₀ := hu₀.ringInverse.mul (hDpI 0 h0).1
  have hC₀I : C₀ * mulI d = I ((0, 0), 0) * C₀ := by
    rw [hC₀, mul_assoc, (hDpI 0 h0).2, ← mul_assoc,
      ← mul_ringInverse_of_intertwines hu₀ (hΘ _ (hmem 0 h0 b)).2, mul_assoc]
  set Θ₁ := fun q => Θ₀ q * C₀ with hΘ₁
  have hΘ₁I : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
      IsUnit (Θ₁ q) ∧ Θ₁ q * mulI d = I q * Θ₁ q := fun q hq =>
    ⟨(hΘ q hq).1.mul hC₀u, by
      rw [hΘ₁]; simp only; rw [mul_assoc, hC₀I, ← mul_assoc, (hΘ q hq).2, mul_assoc]⟩
  have hΘ₁b : Θ₁ ((0, b), 0) = Dp 0 := by
    simp only [hΘ₁, hC₀, ← mul_assoc, Ring.mul_inverse_cancel _ hu₀, one_mul]
  have hsl : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun s : ℝ => Ring.inverse (Θ₁ ((s, t), 0))) (Icc 0 1) :=
    fun t => contDiffOn_ringInverse
      ((hΘs.clm_comp contDiffOn_const).comp ((contDiff_id.prodMk contDiff_const).prodMk
        contDiff_const).contDiffOn fun s hs => hmem s hs t)
      fun s hs => (hΘ₁I _ (hmem s hs t)).1
  set Km : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Ring.inverse (Dm 0) * Θ₁ ((0, -b), 0) with hKm
  have hKmu : IsUnit Km := (hDmI 0 h0).1.ringInverse.mul (hΘ₁I _ (hmem 0 h0 _)).1
  have hKmI : Commute Km (mulI d) :=
    commute_ringInverse_mul (hDmI 0 h0).1 (hDmI 0 h0).2 (hΘ₁I _ (hmem 0 h0 (-b))).2
  set Cp := fun s => Ring.inverse (Θ₁ ((s, b), 0)) * Dp s with hCp
  set Cm := fun s => Ring.inverse (Θ₁ ((s, -b), 0)) * Dm s * Km with hCm
  have hCp0 : Cp 0 = 1 := by
    simp only [hCp, hΘ₁b]
    exact Ring.inverse_mul_cancel _ (hDpI 0 h0).1
  have hCm0 : Cm 0 = 1 := by
    simp only [hCm, hKm, ← mul_assoc]
    rw [mul_assoc (Ring.inverse (Θ₁ ((0, -b), 0))), Ring.mul_inverse_cancel _ (hDmI 0 h0).1,
      mul_one, Ring.inverse_mul_cancel _ (hΘ₁I _ (hmem 0 h0 _)).1]
  have hCps : ContDiffOn ℝ ∞ Cp (Icc 0 1) := (hsl b).clm_comp hDp
  have hCms : ContDiffOn ℝ ∞ Cm (Icc 0 1) := ((hsl (-b)).clm_comp hDm).clm_comp contDiffOn_const
  have hCpI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Cp s) ∧ Commute (Cp s) (mulI d) := fun s hs =>
    ⟨(hΘ₁I _ (hmem s hs b)).1.ringInverse.mul (hDpI s hs).1,
      commute_ringInverse_mul (hΘ₁I _ (hmem s hs b)).1 (hΘ₁I _ (hmem s hs b)).2 (hDpI s hs).2⟩
  have hCmI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Cm s) ∧ Commute (Cm s) (mulI d) := fun s hs =>
    ⟨((hΘ₁I _ (hmem s hs _)).1.ringInverse.mul (hDmI s hs).1).mul hKmu,
      (commute_ringInverse_mul (hΘ₁I _ (hmem s hs (-b))).1 (hΘ₁I _ (hmem s hs (-b))).2
        (hDmI s hs).2).mul_left hKmI⟩
  set lp : ℝ → ℝ := fun t => Real.smoothTransition (t - b) with hlp
  set lm : ℝ → ℝ := fun t => Real.smoothTransition (-t - b) with hlm
  have hlin : ∀ (l : ℝ → ℝ), (∀ t, l t ∈ Icc (0 : ℝ) 1) → ∀ q ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r,
      q.1.1 * l q.1.2 ∈ Icc (0 : ℝ) 1 := fun l hl q hq =>
    ⟨mul_nonneg hq.1.1.1 (hl _).1, mul_le_one₀ hq.1.1.2 (hl _).1 (hl _).2⟩
  have hlpm : ∀ t, lp t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlmm : ∀ t, lm t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsT : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞
      fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.1 * Real.smoothTransition (f q.1.2) := fun f hf =>
    contDiff_fst.fst.mul (Real.smoothTransition.contDiff.comp (hf.comp contDiff_fst.snd))
  refine ⟨fun q => Θ₁ q * (Cp (q.1.1 * lp q.1.2) * Cm (q.1.1 * lm q.1.2)), 1, Km, ?_,
    fun q hq => ?_, fun s v t ht => ?_, fun s v t ht => ?_, isUnit_one, hKmu,
    Commute.one_left _, hKmI, fun s hs => ⟨?_, ?_⟩⟩
  · refine (hΘs.clm_comp contDiffOn_const).clm_comp (ContDiffOn.clm_comp ?_ ?_)
    · exact hCps.comp (hsT _ (contDiff_id.sub contDiff_const)).contDiffOn (hlin lp hlpm)
    · exact hCms.comp (hsT _ (contDiff_id.neg.sub contDiff_const)).contDiffOn (hlin lm hlmm)
  · obtain ⟨hu, hi⟩ := hΘ₁I q hq
    obtain ⟨hpu, hpi⟩ := hCpI _ (hlin lp hlpm q hq)
    obtain ⟨hmu, hmi⟩ := hCmI _ (hlin lm hlmm q hq)
    refine ⟨hu.mul (hpu.mul hmu), ?_⟩
    rw [mul_assoc, (hpi.mul_left hmi).eq, ← mul_assoc, hi, mul_assoc]
  · simp only [hΘ₁, hlp, hlm, hΘp s v t (by linarith), hΘp s v (R + 2) (by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ t - b by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ R + 2 - b by linarith),
      Real.smoothTransition.zero_of_nonpos (show -t - b ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -(R + 2) - b ≤ 0 by linarith)]
  · simp only [hΘ₁, hlp, hlm, hΘm s v t (by linarith), hΘm s v (-(R + 2)) (by linarith),
      Real.smoothTransition.zero_of_nonpos (show t - b ≤ 0 by linarith),
      Real.smoothTransition.zero_of_nonpos (show -(R + 2) - b ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -t - b by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ - -(R + 2) - b by linarith)]
  · have e : Θ₁ ((s, R + 2), 0) = Θ₁ ((s, b), 0) := by
      simp only [hΘ₁, hΘp s 0 (R + 2) (by linarith), hb]
    simp only [hlp, hlm, e, Real.smoothTransition.one_of_one_le (show 1 ≤ R + 2 - b by linarith),
      Real.smoothTransition.zero_of_nonpos (show -(R + 2) - b ≤ 0 by linarith), mul_one, mul_zero,
      hCm0]
    simp only [hCp, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ₁I _ (hmem s hs b)).1, one_mul]
  · have e : Θ₁ ((s, -(R + 2)), 0) = Θ₁ ((s, -b), 0) := by
      simp only [hΘ₁, hΘm s 0 (-(R + 2)) (by linarith), hb]
    simp only [hlp, hlm, e, Real.smoothTransition.zero_of_nonpos
        (show -(R + 2) - b ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ - -(R + 2) - b by linarith), mul_one, mul_zero,
      hCp0, one_mul]
    simp only [hCm, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ₁I _ (hmem s hs (-b))).1, one_mul]

/-- An invertible edge gauge sends exactly the real vectors to real vectors. -/
theorem edgeMap_real_iff {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : IsUnit (edgeMap J))
    (v : Fin d → ℂ) : (∀ k, (edgeMap J v k).im = 0) ↔ ∀ k, (v k).im = 0 := by
  refine ⟨fun h => ?_, fun h => by rwa [edgeMap_of_real J h]⟩
  have hv : v = edgeMap J v :=
    ((ContinuousLinearMap.isUnit_iff_bijective).1 hJ).1 (edgeMap_of_real J h).symm
  intro k
  rw [congrFun hv k]
  exact h k

/-- **The correction at the edges.** Let `Θ` carry `i` to `I`, and let the real vectors be totally
real for `I` on the edges at real `v`.  Then a frame with the same values at `v = 0` has, on each
edge, the same vectors sent to real vectors for all real `v`. -/
theorem exists_edge_frame {T : ℝ}
    {I Θ : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hI2 : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r, I q * I q = -1)
    (hΘs : ContDiffOn ℝ ∞ Θ ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r))
    (hΘ : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
      IsUnit (Θ q) ∧ Θ q * mulI d = I q * Θ q)
    (hΘp : ∀ s v t, T ≤ t → Θ ((s, t), v) = Θ ((s, T), v))
    (hΘm : ∀ s v t, t ≤ -T → Θ ((s, t), v) = Θ ((s, -T), v))
    (hedge : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → IsUnit (edgeMap (I ((j, t), v)))) :
    ∃ Θ' : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ Θ' ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      (∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
        IsUnit (Θ' q) ∧ Θ' q * mulI d = I q * Θ' q) ∧
      (∀ s v t, T ≤ t → Θ' ((s, t), v) = Θ' ((s, T), v)) ∧
      (∀ s v t, t ≤ -T → Θ' ((s, t), v) = Θ' ((s, -T), v)) ∧
      (∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ r → Θ' (p, 0) = Θ (p, 0)) ∧
      ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ t : ℝ, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u,
          (∀ k, (Θ' ((j, t), v) u k).im = 0) ↔ ∀ k, (Θ' ((j, t), 0) u k).im = 0 := by
  set M : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q =>
    Ring.inverse (Θ q) * edgeMap (Θ q * mulI d * Ring.inverse (Θ q)) with hM
  have hMeq : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
      Θ q * mulI d * Ring.inverse (Θ q) = I q ∧ Θ q * M q = edgeMap (I q) := fun q hq => by
    have h : Θ q * mulI d * Ring.inverse (Θ q) = I q := by
      rw [(hΘ q hq).2, mul_assoc, Ring.mul_inverse_cancel _ (hΘ q hq).1, mul_one]
    exact ⟨h, by simp only [hM, h, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ q hq).1, one_mul]⟩
  have hMI : ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
      Commute (M q) (mulI d) := fun q hq => by
    have hJ : ∀ v, I q (I q v) = -v := fun v =>
      congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) (hI2 q hq)
    have he : edgeMap (I q) * mulI d = I q * edgeMap (I q) :=
      ContinuousLinearMap.ext fun v => edgeMap_I hJ v
    simp only [hM, (hMeq q hq).1]
    exact commute_ringInverse_mul (hΘ q hq).1 (hΘ q hq).2 he
  set χ₀ : ℝ → ℝ := fun s => Real.smoothTransition (2 - 4 * s) with hχ₀
  set χ₁ : ℝ → ℝ := fun s => Real.smoothTransition (4 * s - 2) with hχ₁
  set P : ℝ → (ℝ → ℝ) → (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun j χ q =>
    ((j, q.1.2), χ q.1.1 • realPart d q.2) with hP
  have hPmem : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ χ : ℝ → ℝ, (∀ s, χ s ∈ Icc (0 : ℝ) 1) → ∀ q ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r,
      P j χ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r ∧
        ∀ k, ((P j χ q).2 k).im = 0 := fun j hj χ hχ q hq => by
    refine ⟨⟨⟨by rcases hj with rfl | rfl <;> simp [hP], trivial⟩, ?_⟩, fun k => by simp [hP]⟩
    have h2 := hq.2
    rw [mem_closedBall_zero_iff] at h2 ⊢
    refine le_trans ?_ h2
    simp only [hP, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ q.1.1).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ _).2).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    simp only [realPart_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm q.2 k)
  have hMu : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
      q.1.1 = j → (∀ k, (q.2 k).im = 0) → IsUnit (M q) := fun j hj q hq hqj hqr => by
    simp only [hM, (hMeq q hq).1]
    obtain ⟨⟨s, t⟩, v⟩ := q
    simp only at hqj
    subst hqj
    exact (hΘ _ hq).1.ringInverse.mul (hedge _ hj t v hq.2 hqr)
  set Z : ℝ → (ℝ × ℝ) × (Fin d → ℂ) → (ℝ × ℝ) × (Fin d → ℂ) := fun j q => ((j, q.1.2), 0) with hZ
  set H : ℝ → (ℝ → ℝ) → (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun j χ q =>
    M (P j χ q) * Ring.inverse (M (Z j q)) with hH
  have hZmem : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ q ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r,
      Z j q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r ∧ IsUnit (M (Z j q)) :=
    fun j hj q hq => by
    have hmem : Z j q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r :=
      ⟨⟨by rcases hj with rfl | rfl <;> simp [hZ], trivial⟩, by
        have := mem_closedBall_zero_iff.1 hq.2
        simpa [hZ] using (norm_nonneg _).trans this⟩
    exact ⟨hmem, hMu j hj _ hmem rfl fun k => by simp [hZ]⟩
  have hMs : ContDiffOn ℝ ∞ M ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) := by
    have hinv := contDiffOn_ringInverse hΘs fun q hq => (hΘ q hq).1
    exact hinv.clm_comp (contDiffOn_const.add
      (((hΘs.clm_comp contDiffOn_const).clm_comp hinv).clm_comp contDiffOn_const))
  have hHs : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ χ : ℝ → ℝ, (∀ s, χ s ∈ Icc (0 : ℝ) 1) → ContDiff ℝ ∞ χ →
      ContDiffOn ℝ ∞ (H j χ) ((Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r) ∧
      ∀ q ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r,
        IsUnit (H j χ q) ∧ Commute (H j χ q) (mulI d) := fun j hj χ hχ hχs => by
    refine ⟨ContDiffOn.clm_comp ?_ ?_, fun q hq => ?_⟩
    · exact hMs.comp ((contDiff_const.prodMk contDiff_fst.snd).prodMk
        ((hχs.comp contDiff_fst.fst).smul ((realPart d).contDiff.comp contDiff_snd))).contDiffOn
        fun q hq => (hPmem j hj χ hχ q hq).1
    · exact contDiffOn_ringInverse (hMs.comp ((contDiff_const.prodMk contDiff_fst.snd).prodMk
        contDiff_const).contDiffOn fun q hq => (hZmem j hj q hq).1) fun q hq => (hZmem j hj q hq).2
    · obtain ⟨hm1, hm2⟩ := hPmem j hj χ hχ q hq
      obtain ⟨hz1, hz2⟩ := hZmem j hj q hq
      refine ⟨(hMu j hj _ hm1 rfl hm2).mul hz2.ringInverse, (hMI _ hm1).mul_left ?_⟩
      exact (mul_ringInverse_of_intertwines hz2 (hMI _ hz1).eq).symm
  have hχ₀m : ∀ s, χ₀ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ₁m : ∀ s, χ₁ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨h0s, h0⟩ := hHs 0 (.inl rfl) χ₀ hχ₀m
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  obtain ⟨h1s, h1⟩ := hHs 1 (.inr rfl) χ₁ hχ₁m
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hone : ∀ j : ℝ, j = 0 ∨ j = 1 → ∀ χ : ℝ → ℝ, ∀ q ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall (0 : Fin d → ℂ) r,
      χ q.1.1 • realPart d q.2 = 0 → H j χ q = 1 := fun j hj χ q hq h => by
    simp only [hH, hP, h]
    exact Ring.mul_inverse_cancel _ (hZmem j hj q hq).2
  have hstat : ∀ T' : ℝ, ∀ (s : ℝ) (v : Fin d → ℂ) (t : ℝ),
      (∀ (s : ℝ) (v : Fin d → ℂ), Θ ((s, t), v) = Θ ((s, T'), v)) →
      Θ ((s, t), v) * (H 0 χ₀ ((s, t), v) * H 1 χ₁ ((s, t), v)) =
        Θ ((s, T'), v) * (H 0 χ₀ ((s, T'), v) * H 1 χ₁ ((s, T'), v)) := fun T' s v t h => by
    simp only [hH, hP, hZ, hM, h]
  refine ⟨fun q => Θ q * (H 0 χ₀ q * H 1 χ₁ q), hΘs.clm_comp (h0s.clm_comp h1s), fun q hq => ?_,
    fun s v t ht => hstat T s v t fun s v => hΘp s v t ht,
    fun s v t ht => hstat (-T) s v t fun s v => hΘm s v t ht, fun p hp hr0 => ?_, ?_⟩
  · refine ⟨(hΘ q hq).1.mul ((h0 q hq).1.mul (h1 q hq).1), ?_⟩
    rw [mul_assoc, ((h0 q hq).2.mul_left (h1 q hq).2).eq, ← mul_assoc, (hΘ q hq).2, mul_assoc]
  · have hq : ((p, 0) : (ℝ × ℝ) × (Fin d → ℂ)) ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r :=
      ⟨⟨hp, trivial⟩, mem_closedBall_self hr0⟩
    simp only [hone 0 (.inl rfl) χ₀ _ hq (by simp), hone 1 (.inr rfl) χ₁ _ hq (by simp), mul_one]
  · intro j hj t v hv hvr u
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hv)
    have hjm : j ∈ Icc (0 : ℝ) 1 := by rcases hj with rfl | rfl <;> simp
    have hq : (((j, t), v) : (ℝ × ℝ) × (Fin d → ℂ)) ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r := ⟨⟨hjm, trivial⟩, hv⟩
    have hq0 : (((j, t), (0 : Fin d → ℂ)) : (ℝ × ℝ) × (Fin d → ℂ)) ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r :=
      ⟨⟨hjm, trivial⟩, mem_closedBall_self hr0⟩
    have hre : realPart d v = v := by
      funext k
      exact Complex.ext (by simp) (by simp [hvr k])
    have hkey : ∀ w : Fin d → ℂ, (∀ k, (w k).im = 0) →
        (((j, t), w) : (ℝ × ℝ) × (Fin d → ℂ)) ∈
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ×ˢ closedBall 0 r → realPart d w = w →
        Θ ((j, t), w) * (H 0 χ₀ ((j, t), w) * H 1 χ₁ ((j, t), w)) =
          edgeMap (I ((j, t), w)) * Ring.inverse (M ((j, t), 0)) := fun w hw hwq hwr => by
      rcases hj with rfl | rfl
      · have e : χ₀ 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
        have e' : χ₁ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
        rw [hone 1 (.inr rfl) χ₁ _ hwq (by simp [e']), mul_one]
        simp only [hH, hP, hZ, e, one_smul, hwr, ← mul_assoc, (hMeq _ hwq).2]
      · have e : χ₁ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
        have e' : χ₀ 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
        rw [hone 0 (.inl rfl) χ₀ _ hwq (by simp [e']), one_mul]
        simp only [hH, hP, hZ, e, one_smul, hwr, ← mul_assoc, (hMeq _ hwq).2]
    simp only []
    rw [hkey v hvr hq hre, hkey 0 (fun k => by simp) hq0 (map_zero _)]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [edgeMap_real_iff (hedge j hj t v hv hvr),
      edgeMap_real_iff (hedge j hj t 0 (mem_closedBall_self hr0) fun k => by simp)]

end FloerAnalysis.IndexBridge
