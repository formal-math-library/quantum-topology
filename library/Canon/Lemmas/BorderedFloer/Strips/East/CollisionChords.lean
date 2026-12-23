/-
Composable chords of neighbouring levels lie on one sheet.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.SheetLog
import Canon.Lemmas.BorderedFloer.CurveOccupancy

/-!
# Chords that become composed

Just above a puncture a sheet runs on the arc of the final point of its chord and just below it on
that of the initial point.  So if a chord of the lower of two nearby levels ends where a chord of
the upper one begins, the two are on the same sheet, as an arc holds one point at each height:
merging the levels replaces every composable pair by its composite.

## Main results

* `BorderedFloer.Strips.East.IsSheetLog.mem_arc_above`, `mem_arc_below`: the two sides.
* `BorderedFloer.Strips.East.IsSheetLog.eq_of_composable`: one sheet.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer SectorPuncture

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} {u : X → H.Surface} {σ σ' : ℂ → X} {R R' θ θ' : ℝ} {Q Q' : Finset ℝ}
  {c c' : ℝ → Fin (4 * k) × Fin (4 * k)} {g g' : ℂ → ℂ}

namespace IsSheetLog

variable [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The argument on the axis counts the chords above. -/
theorem exp_arg_eq (h : IsSheetLog H u σ R θ Q c g) {s : ℝ} (hs : |s| < R) (hsQ : s ∉ Q) :
    H.endChart (u (σ s)) = (‖H.endChart (u (σ s))‖ : ℂ) *
      Complex.exp (((θ + π * ∑ q ∈ Q.filter (s < ·), exponent H (c q) : ℝ) : ℂ) * Complex.I) := by
  have hsB : (s : ℂ) ∈ ball (0 : ℂ) R := by simpa using hs
  have hg : (g s).im = 0 := by
    have := h.2.1 _ hsB
    rw [Complex.conj_ofReal] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  set W := (θ : ℂ) * Complex.I + (∑ q ∈ Q, (exponent H (c q) : ℂ) * upperLog ((s : ℂ) - q)) + g s
  have hW : H.endChart (u (σ s)) = Complex.exp W := h.2.2.1 s ⟨hsB, by simp⟩ fun q hq e =>
    hsQ (Complex.ofReal_injective e ▸ hq)
  have him : W.im = θ + π * ∑ q ∈ Q.filter (s < ·), exponent H (c q) := by
    simp only [W, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.im_sum, mul_zero, mul_one, zero_mul, add_zero, hg,
      Finset.mul_sum, Finset.sum_filter]
    refine congrArg (θ + ·) (Finset.sum_congr rfl fun q hq => ?_)
    split_ifs with hqs
    · rw [upperLog_im_of_neg (by simp) (by simpa using hqs)]
      ring
    · have : q < s := lt_of_le_of_ne (not_lt.1 hqs) fun e => hsQ (e ▸ hq)
      rw [upperLog_im_of_pos (by simp) (by simpa using this)]
      ring
  rw [hW, Complex.norm_exp, ← him, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **Above a puncture: the arc of the final point.** -/
theorem mem_arc_above (h : IsSheetLog H u σ R θ Q c g) {q s : ℝ} (hq : q ∈ Q) (hqs : q < s)
    (hs : |s| < R) (hnone : ∀ q' ∈ Q, q < q' → s < q') (hsrc : u (σ s) ∈ H.endChart.source) :
    u (σ s) ∈ range (H.arc (Z.matching (c q).2)) := by
  refine CurveOccupancy.mem_arc_of_polar hsrc ((h.exp_arg_eq hs fun hsQ => ?_).trans ?_)
  · exact lt_irrefl s (hnone s hsQ hqs)
  have hf : Q.filter (s < ·) = Q.filter (q < ·) := Finset.filter_congr fun q' hq' =>
    ⟨fun e => hqs.trans e, hnone q' hq'⟩
  rw [hf, (h.2.2.2 q hq).2.2]

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **Below a puncture: the arc of the initial point.** -/
theorem mem_arc_below (h : IsSheetLog H u σ R θ Q c g) {q s : ℝ} (hq : q ∈ Q) (hsq : s < q)
    (hs : |s| < R) (hnone : ∀ q' ∈ Q, q' < q → q' < s) (hsrc : u (σ s) ∈ H.endChart.source) :
    u (σ s) ∈ range (H.arc (Z.matching (c q).1)) := by
  refine CurveOccupancy.mem_arc_of_polar hsrc ((h.exp_arg_eq hs fun hsQ => ?_).trans ?_)
  · exact lt_irrefl s (hnone s hsQ hsq)
  have hf : Q.filter (s < ·) = insert q (Q.filter (q < ·)) := by
    ext q'
    simp only [Finset.mem_filter, Finset.mem_insert]
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun h => h.elim (fun e => e ▸ ⟨hq, hsq⟩)
      fun ⟨h1, h2⟩ => ⟨h1, hsq.trans h2⟩⟩
    rcases lt_trichotomy q' q with e | e | e
    · exact absurd (hnone q' h1 e) (not_lt.2 h2.le)
    · exact Or.inl e
    · exact Or.inr ⟨h1, e⟩
  have hexp : π * exponent H (c q) = H.angle (c q).1 - H.angle (c q).2 := by
    rw [exponent, mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [hf, Finset.sum_insert (by simp), show θ + π * (exponent H (c q) +
    ∑ r ∈ Q.filter (q < ·), exponent H (c r)) = (θ + π * ∑ r ∈ Q.filter (q < ·), exponent H (c r)) +
      (H.angle (c q).1 - H.angle (c q).2) by rw [← hexp]; ring, Complex.ofReal_add, add_mul,
    Complex.exp_add, ← (h.2.2.2 q hq).2.2, ← Complex.exp_add]
  push_cast
  ring_nf

/-- **Composable chords of nearby levels are on one sheet.** -/
theorem eq_of_composable {J : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {v : X → ℂ}
    (hc : IsSimpleCurve H J x y ρs Pm Pp E u v) {t : ℝ} (hσ : IsSheet Pm Pp v t R σ)
    (hσ' : IsSheet Pm Pp v t R σ') (h : IsSheetLog H u σ R θ Q c g)
    (h' : IsSheetLog H u σ' R θ' Q' c' g') {q q' : ℝ} (hq : q ∈ Q) (hq' : q' ∈ Q')
    (hlt : q < q') (hnone : ∀ r ∈ Q, q < r → q' ≤ r) (hnone' : ∀ r ∈ Q', r < q' → r ≤ q)
    (hcomp : (c q).2 = (c' q').1)
    (hsrc : ∀ s : ℝ, |s| < R → u (σ s) ∈ H.endChart.source ∧ u (σ' s) ∈ H.endChart.source)
    (hE : ∀ s : ℝ, q < s → s < q' → σ s ∉ E ∧ σ' s ∉ E) :
    ∃ s : ℝ, |s| < R ∧ σ s = σ' s := by
  set s := (q + q') / 2 with hs
  have h1 : q < s := by rw [hs]; linarith
  have h2 : s < q' := by rw [hs]; linarith
  have hsR : |s| < R := abs_lt.2 ⟨by linarith [(abs_lt.1 (h.2.2.2 q hq).1).1],
    by linarith [(abs_lt.1 (h'.2.2.2 q' hq').1).2]⟩
  have hsD : (s : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} :=
    ⟨by simpa using hsR, by simp⟩
  obtain ⟨hP, hv⟩ := hσ.lifts _ hsD
  obtain ⟨hP', hv'⟩ := hσ'.lifts _ hsD
  have hval : eastPoint t s = 1 + ((t + s : ℝ) : ℂ) * Complex.I := by
    simp [eastPoint]; ring
  obtain ⟨e, e'⟩ := hE s h1 h2
  refine ⟨s, hsR, (hc.monotone (t + s)).2.2 (Z.matching (c q).2)
    ⟨fun e₁ => e₁.elim hP e, hv.trans hval,
      h.mem_arc_above hq h1 hsR (fun r hr hqr => h2.trans_le (hnone r hr hqr)) (hsrc s hsR).1⟩
    ⟨fun e₁ => e₁.elim hP' e', hv'.trans hval, ?_⟩⟩
  rw [hcomp]
  exact h'.mem_arc_below hq' h2 hsR (fun r hr hrq => (hnone' r hr hrq).trans_lt h1) (hsrc s hsR).2

end IsSheetLog

end BorderedFloer.Strips.East
