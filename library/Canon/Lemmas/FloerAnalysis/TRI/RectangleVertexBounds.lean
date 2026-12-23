/-
How coefficients in chart families change with a small parameter of a path at an end.
-/
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexGlue
import Canon.Lemmas.FloerAnalysis.TRI.StripCoeffAlong

/-!
# Coefficients along a path with a parameter

Over a compact interval of parameters the coefficients of a smooth family of paths in a chart
family along a disc are Lipschitz in the parameter, so are their derivatives in the value, and the
term of order zero changes at the zero section only over a core.  In a chart family along a
rectangle the same holds at the two infinite ends, where the chart only depends on the abscissa
and the zero section is the vertex, so there is no core.

## Main definitions

* `FloerAnalysis.HasPathBounds`: the bounds on a set of points.

## Main results

* `FloerAnalysis.exists_pathBounds_of_isStripCoeff`: along a disc.
* `FloerAnalysis.IsRectangleChart.exists_pathBounds`: at an infinite end of a rectangle.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- On the points of `D` the coefficients change with the parameter in `S` at most by `B` times
it, the term of order zero against the value and `g`, and so does their change with the value. -/
structure HasPathBounds (D : Set (ℝ × ℝ)) (S : Set ℝ) (r B : ℝ) (g : ℝ × ℝ → ℝ)
    (A : TR.LeadCoeff d ℝ) (Z : TR.ZeroCoeff d ℝ) : Prop where
  /-- The leading coefficient is Lipschitz in the parameter. -/
  lead : ∀ x ∈ D, ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    ‖A x (u, v) - A x (u', v)‖ ≤ B * |u - u'|
  /-- So is the term of order zero, and at the zero section it only changes where `g` is seen. -/
  zero : ∀ x ∈ D, ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    ‖Z x (u, v) - Z x (u', v)‖ ≤ B * |u - u'| * (‖v‖ + g x)
  /-- The change of the leading coefficient is Lipschitz in the value. -/
  lead_change : ∀ x ∈ D, ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(A x (u, v) - A x (u', v)) - (A x (u, v') - A x (u', v'))‖ ≤ B * |u - u'| * ‖v - v'‖
  /-- So is that of the term of order zero. -/
  zero_change : ∀ x ∈ D, ∀ u ∈ S, ∀ u' ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(Z x (u, v) - Z x (u', v)) - (Z x (u, v') - Z x (u', v'))‖ ≤ B * |u - u'| * ‖v - v'‖

/-- Two functions with close derivatives on a ball have a Lipschitz difference. -/
theorem norm_sub_sub_le_of_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : (Fin d → ℂ) → F} {r C : ℝ}
    (hf : ∀ v ∈ closedBall (0 : Fin d → ℂ) r, HasFDerivAt f (fderiv ℝ f v) v)
    (hf' : ∀ v ∈ closedBall (0 : Fin d → ℂ) r, HasFDerivAt f' (fderiv ℝ f' v) v)
    (hC : ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ‖fderiv ℝ f v - fderiv ℝ f' v‖ ≤ C)
    {v v' : Fin d → ℂ} (hv : v ∈ closedBall (0 : Fin d → ℂ) r)
    (hv' : v' ∈ closedBall (0 : Fin d → ℂ) r) :
    ‖(f v - f' v) - (f v' - f' v')‖ ≤ C * ‖v - v'‖ :=
  (convex_closedBall (0 : Fin d → ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v => f v - f' v) (fun w hw => ((hf w hw).sub (hf' w hw)).hasFDerivWithinAt) hC hv' hv

/-- **Bounds along a disc.** -/
theorem exists_pathBounds_of_isStripCoeff {U S : Set ℝ} {ρ R r : ℝ} {a : TR.LeadCoeff d ℝ}
    {b : TR.ZeroCoeff d ℝ} (h : TR.IsStripCoeff U ρ R a b) (hS : IsCompact S) (hSc : Convex ℝ S)
    (hSU : S ⊆ U) (hr : 0 < r) (hrρ : r < ρ) :
    ∃ B, 0 ≤ B ∧
      HasPathBounds strip S r B ((Punctured.core ∅ (max R 0)).indicator 1) a b := by
  obtain ⟨B, hB, -, hdist⟩ :=
    Punctured.exists_coefficients_along 1 h hS hSc hSU hr hrρ
  have hd : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {f : ℝ × ℝ → ℝ × (Fin d → ℂ) → G},
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ × (Fin d → ℂ) => f q.1 q.2)
        (strip ×ˢ U ×ˢ ball 0 ρ) →
      ∀ x ∈ strip, ∀ u ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        HasFDerivAt (fun v => f x (u, v)) (fderiv ℝ (fun v => f x (u, v)) v) v := by
    intro G _ _ f hf x hx u hu v hv
    refine ((hf.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
      (s := ball (0 : Fin d → ℂ) ρ) fun w hw => ⟨hx, hSU hu, hw⟩).contDiffAt
        (isOpen_ball.mem_nhds (closedBall_subset_ball hrρ hv))).differentiableAt
      (by simp) |>.hasFDerivAt
  refine ⟨B, hB, ⟨fun x hx u hu u' hu' v hv => (hdist x hx u hu u' hu' v hv).1,
    fun x hx u hu u' hu' v hv => (hdist x hx u hu u' hu' v hv).2.2.2,
    fun x hx u hu u' hu' v hv v' hv' => ?_, fun x hx u hu u' hu' v hv v' hv' => ?_⟩⟩
  · exact norm_sub_sub_le_of_fderiv_le (f := fun v => a x (u, v)) (f' := fun v => a x (u', v))
      (hd h.contDiffOn_lead x hx u hu) (hd h.contDiffOn_lead x hx u' hu')
      (fun w hw => (hdist x hx u hu u' hu' w hw).2.1) hv hv'
  · exact norm_sub_sub_le_of_fderiv_le (f := fun v => b x (u, v)) (f' := fun v => b x (u', v))
      (hd h.contDiffOn_zero x hx u hu) (hd h.contDiffOn_zero x hx u' hu')
      (fun w hw => (hdist x hx u hu u' hu' w hw).2.2.1) hv hv'

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- **Bounds at an infinite end of a rectangle.** -/
theorem IsRectangleChart.exists_pathBounds {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X}
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R r : ℝ}
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (k : Bool) {U S : Set ℝ}
    (hU : IsOpen U) (Jc : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc b.1) x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hS : IsCompact S) (hSc : Convex ℝ S) (hSU : S ⊆ U) (hr : 0 < r) (hrρ : r < ρ) :
    ∃ B, 0 ≤ B ∧ HasPathBounds {x | x ∈ strip ∧ IsDiscSide k (R + h + 1) x.2} S r B
      (fun _ => 0) (TR.chartLead Φ Jc) (TR.chartZero Φ Jc) := by
  have hh := H.height_pos
  have hR := H.time_nonneg
  set t₀ : ℝ := bif k then -(R + h + 2) else R + h + 2 with ht₀
  set P : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, t₀)
  have hP : ∀ x ∈ strip, P x ∈ rectangleStrip h := fun x hx => by
    refine ⟨⟨hx.1, mem_univ _⟩, ?_⟩
    cases k <;> simp [P, ht₀, Prod.ext_iff] <;> constructor <;> intro _ <;> linarith
  set S' : Set ((ℝ × ℝ) × ℝ × (Fin d → ℂ)) := rectangleStrip h ×ˢ U ×ˢ ball 0 ρ
  obtain ⟨hsA, hsB⟩ := TR.contDiffOn_chartLead_and_chartZero (S := S') H.isOpen_source
    H.contMDiffOn H.isInvertible Jc hsm fun q hq =>
      ⟨hq.1.1.1, hq.2.1, H.subset_source ⟨hq.1, hq.2.2⟩⟩
  have hmap : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ × (Fin d → ℂ) => (P q.1, q.2) :=
    ((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd
  have hA := hsA.comp hmap.contDiffOn (s := strip ×ˢ U ×ˢ ball 0 ρ)
    fun q hq => ⟨hP _ hq.1, hq.2.1, hq.2.2⟩
  have hB := hsB.comp hmap.contDiffOn (s := strip ×ˢ U ×ˢ ball 0 ρ)
    fun q hq => ⟨hP _ hq.1, hq.2.1, hq.2.2⟩
  have hstat : ∀ x : ℝ × ℝ, P x = P (GLUB.clampTime 0 x) := fun x => by
    simp [P, GLUB.clampTime]
  obtain ⟨hda, -, Ba, hBa, hla⟩ := Punctured.exists_bounds_of_static
    (f := fun x z => TR.chartLead Φ Jc (P x) z) hA hU hS hSc hSU hrρ le_rfl
    fun x _ z _ => by rw [hstat]
  obtain ⟨hdb, -, Bb, hBb, hlb⟩ := Punctured.exists_bounds_of_static
    (f := fun x z => TR.chartZero Φ Jc (P x) z) hB hU hS hSc hSU hrρ le_rfl
    fun x _ z _ => by rw [hstat]
  -- on the end the coefficients are those on the line `t = t₀`
  have hline : ∀ x ∈ {x : ℝ × ℝ | x ∈ strip ∧ IsDiscSide k (R + h + 1) x.2}, ∀ (u : ℝ)
      (w : Fin d → ℂ), w ∈ ball (0 : Fin d → ℂ) ρ →
      TR.chartLead Φ Jc x (u, w) = TR.chartLead Φ Jc (P x) (u, w) ∧
        TR.chartZero Φ Jc x (u, w) = TR.chartZero Φ Jc (P x) (u, w) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ u w hw
    have hx : ((s, t) : ℝ × ℝ) ∈ rectangleStrip h := by
      refine ⟨hs, ?_⟩
      cases k <;> simp only [IsDiscSide, cond_true, cond_false] at ht <;>
        simp [Prod.ext_iff] <;> constructor <;> intro _ <;> linarith
    obtain ⟨e₁, e₂⟩ := GLUB.chart_coefficients_eq_clamp_of_ends (J := Jc u) hR H.isOpen_source
      H.contMDiffOn H.static_pos H.static_neg (H.subset_source ⟨hx, hw⟩)
    obtain ⟨e₃, e₄⟩ := GLUB.chart_coefficients_eq_clamp_of_ends (J := Jc u) hR H.isOpen_source
      H.contMDiffOn H.static_pos H.static_neg (H.subset_source ⟨hP _ hs, hw⟩)
    have hc : GLUB.clampTime (R + 1) (s, t) = GLUB.clampTime (R + 1) (P (s, t)) := by
      cases k <;> simp only [IsDiscSide, cond_true, cond_false] at ht <;>
        simp only [GLUB.clampTime, P, ht₀, cond_true, cond_false]
      · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
      · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
          max_eq_left (by linarith)]
    rw [hc] at e₁ e₂
    exact ⟨e₁.trans e₃.symm, e₂.trans e₄.symm⟩
  have hzero : ∀ q ∈ strip, ∀ u : ℝ, TR.chartZero Φ Jc (P q) (u, 0) = 0 := fun a hx u => by
    have hV : (P a, (0 : Fin d → ℂ)) ∈ V :=
      H.subset_source ⟨hP _ hx, mem_ball_self H.radius_pos⟩
    have hmd := (H.contMDiffOn.contMDiffAt (H.isOpen_source.mem_nhds hV)).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hnear : ∀ᶠ q in 𝓝 (P a), (q, (0 : Fin d → ℂ)) ∈ V :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (H.isOpen_source.mem_nhds hV)
    cases k
    · refine GLUB.chartB_eq_zero (y := v) hmd ?_
      filter_upwards [hnear, (isOpen_lt continuous_const continuous_snd).mem_nhds
        (show R < (P a).2 by simp only [P, ht₀, cond_false]; linarith)] with q h₁ h₂
      exact H.zero_pos q h₁ h₂
    · refine GLUB.chartB_eq_zero (y := x) hmd ?_
      filter_upwards [hnear, (isOpen_lt continuous_snd continuous_const).mem_nhds
        (show (P a).2 < -R by simp only [P, ht₀, cond_true]; linarith)] with q h₁ h₂
      exact H.zero_neg q h₁ h₂
  have hn : ∀ (u u' : ℝ) (w : Fin d → ℂ), ‖((u, w) : ℝ × (Fin d → ℂ)) - (u', w)‖ = |u - u'| :=
    fun u u' w => by simp [Prod.norm_def]
  have hball := closedBall_subset_ball (x := (0 : Fin d → ℂ)) hrρ
  refine ⟨max Ba Bb, hBa.trans (le_max_left _ _), ⟨fun q hq u hu u' hu' w hw => ?_,
    fun q hq u hu u' hu' w hw => ?_, fun q hq u hu u' hu' w hw w' hw' => ?_,
    fun q hq u hu u' hu' w hw w' hw' => ?_⟩⟩
  · rw [(hline q hq u w (hball hw)).1, (hline q hq u' w (hball hw)).1]
    have := ((hla q hq.1 (u, w) ⟨hu, hw⟩).2.2 (u', w) ⟨hu', hw⟩).1
    rw [hn] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · rw [(hline q hq u w (hball hw)).2, (hline q hq u' w (hball hw)).2, add_zero]
    have := norm_sub_sub_le_of_fderiv_le (f := fun w => TR.chartZero Φ Jc (P q) (u, w))
      (f' := fun w => TR.chartZero Φ Jc (P q) (u', w)) (r := r) (C := max Ba Bb * |u - u'|)
      (fun w hw => hdb q hq.1 (u, w) ⟨hSU hu, hball hw⟩)
      (fun w hw => hdb q hq.1 (u', w) ⟨hSU hu', hball hw⟩)
      (fun w hw => by
        have := ((hlb q hq.1 (u, w) ⟨hu, hw⟩).2.2 (u', w) ⟨hu', hw⟩).2
        rw [hn] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      hw (mem_closedBall_self hr.le)
    simpa [hzero q hq.1] using this
  · rw [(hline q hq u w (hball hw)).1, (hline q hq u' w (hball hw)).1,
      (hline q hq u w' (hball hw')).1, (hline q hq u' w' (hball hw')).1]
    exact norm_sub_sub_le_of_fderiv_le (f := fun w => TR.chartLead Φ Jc (P q) (u, w))
      (f' := fun w => TR.chartLead Φ Jc (P q) (u', w))
      (fun w hw => hda q hq.1 (u, w) ⟨hSU hu, hball hw⟩)
      (fun w hw => hda q hq.1 (u', w) ⟨hSU hu', hball hw⟩)
      (fun w hw => by
        have := ((hla q hq.1 (u, w) ⟨hu, hw⟩).2.2 (u', w) ⟨hu', hw⟩).2
        rw [hn] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      hw hw'
  · rw [(hline q hq u w (hball hw)).2, (hline q hq u' w (hball hw)).2,
      (hline q hq u w' (hball hw')).2, (hline q hq u' w' (hball hw')).2]
    exact norm_sub_sub_le_of_fderiv_le (f := fun w => TR.chartZero Φ Jc (P q) (u, w))
      (f' := fun w => TR.chartZero Φ Jc (P q) (u', w))
      (fun w hw => hdb q hq.1 (u, w) ⟨hSU hu, hball hw⟩)
      (fun w hw => hdb q hq.1 (u', w) ⟨hSU hu', hball hw⟩)
      (fun w hw => by
        have := ((hlb q hq.1 (u, w) ⟨hu, hw⟩).2.2 (u', w) ⟨hu', hw⟩).2
        rw [hn] at this
        exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))
      hw hw'

end FloerAnalysis
