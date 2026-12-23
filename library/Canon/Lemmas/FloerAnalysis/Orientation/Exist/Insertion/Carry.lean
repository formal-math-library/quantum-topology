/-
A change of frame with a given first column near an interior point.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ColumnPath
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeHomotopy

/-!
# A change of frame with a given first column

When the segment from the first basis vector to the value at an interior point of a smooth field
of vectors avoids zero, a change of frame, one outside a small disc, carries that basis vector
to the field near the point.

## Main results

* `FloerAnalysis.Orientation.exists_change_column`: the change.
-/

open Set Filter Topology HeegaardFloer
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} [NeZero d]

/-- **A change of frame with a given first column near an interior point.** -/
theorem exists_change_column {w : ℝ × ℝ → Fin d → ℂ} (hw : ContDiff ℝ ∞ w) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo (0 : ℝ) 1)
    (hseg : ∀ s : ℝ, (1 - s) • (Pi.single 0 1 : Fin d → ℂ) + s • w p ≠ 0) :
    ∃ G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsChange G ∧
      ∀ᶠ q in 𝓝 p, G q (Pi.single 0 1) = w q := by
  set e : Fin d → ℂ := Pi.single 0 1
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hev : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • e + s • w q ≠ 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : Continuous fun z : (ℝ × ℝ) × ℝ => (1 - z.2) • e + z.2 • w z.1 :=
      ((continuous_const.sub continuous_snd).smul continuous_const).add
        (continuous_snd.smul (hw.continuous.comp continuous_fst))
    exact (hc.continuousAt (x := (p, s))).eventually_ne (hseg s)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (hopen.mem_nhds (show p ∈ Ioo (0 : ℝ) 1 ×ˢ univ from ⟨hp, mem_univ _⟩)))
  let χ : ContDiffBump p := ⟨r / 3, r / 2, by positivity, by linarith⟩
  set w' : ℝ × ℝ → Fin d → ℂ := fun q => e + χ q • (w q - e) with hw'
  have hfar : ∀ q, r ≤ dist q p → w' q = e := fun q hq => by
    simp [hw', χ.zero_of_le_dist (show χ.rOut ≤ dist q p from le_trans (half_le_self hr.le) hq)]
  have hw's : ContDiff ℝ ∞ w' := contDiff_const.add (χ.contDiff.smul (hw.sub contDiff_const))
  obtain ⟨T, hT, hTdet, -, hTw, hT1⟩ := exists_carry_of_segment (v := fun _ : ℝ × ℝ => e)
    (w := w') (isCompact_closedBall p r) (fun _ => contDiff_const) (fun i => contDiff_pi.1 hw's i)
    (fun q hq => (hfar q (le_of_not_ge hq)).symm) (fun s hs q => by
      by_cases hq : q ∈ Metric.ball p r
      · have hσ : s * χ q ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hs.1 χ.nonneg, mul_le_one₀ hs.2 χ.nonneg χ.le_one⟩
        convert (hball q hq).1 _ hσ using 1
        simp only [hw']
        module
      · rw [hfar q (not_lt.1 hq), ← add_smul, sub_add_cancel, one_smul]
        exact fun he => one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin d => ℂ) 0 1).symm.trans
          (congrFun he 0)))
  have hone : ∀ q, r ≤ dist q p → ofMatrix (T (1, q)) = 1 := fun q hq => by
    rw [hT1 1 q (hfar q hq).symm, ofMatrix_one]
  refine ⟨fun q => ofMatrix (T (1, q)), ⟨?_, fun q _ => isUnit_ofMatrix (hTdet _),
    fun q _ => commute_ofMatrix _, fun q _ hq => hone q (not_lt.1 fun h => ?_), fun σ => ?_⟩, ?_⟩
  · exact ((contDiff_ofMatrix hT).comp
      (contDiff_const.prodMk contDiff_id)).contDiffOn
  · have h' := (hball q h).2
    rcases hq with e0 | e0
    · exact lt_irrefl (0 : ℝ) (e0 ▸ h'.1.1)
    · exact lt_irrefl (1 : ℝ) (e0 ▸ h'.1.2)
  · refine (EndLimit.const (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) σ).congr (T₀ := |p.2| + r)
      fun q _ hq => hone q ?_
    have h1 : |p.2| + r ≤ |q.2| := by
      refine hq.trans ?_
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
    calc r ≤ |q.2| - |p.2| := by linarith
      _ ≤ |q.2 - p.2| := abs_sub_abs_le_abs_sub _ _
      _ ≤ dist q p := by
        rw [dist_eq_norm]
        exact norm_snd_le (q - p)
  · filter_upwards [χ.eventuallyEq_one] with q hq
    rw [ofMatrix_apply, hTw q]
    simp [hw', hq]

end FloerAnalysis.Orientation
