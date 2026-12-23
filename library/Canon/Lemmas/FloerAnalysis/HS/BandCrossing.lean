/-
A curve transverse to the core of a band meets a small graph in the band once near each crossing.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A transverse curve and a small graph

In band coordinates `(s, t)` a curve that crosses the core transversally has, near the crossing,
a height with non-vanishing derivative.  So it meets the graph of every function that is small
with its derivative exactly once there.

## Main results

* `FloerAnalysis.HS.exists_unique_crossing`: the crossing with a small graph.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate Real

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- Two points of the strip with one image have equal values of a periodic function. -/
theorem eq_apply_of_band_eq {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {h : ℝ → ℝ}
    (hper : Periodic h (2 * π)) {p : ℝ × ℝ} (hp : |p.2| < 1) {s : ℝ} (hs : |h s| < 1)
    (he : G p = G (s, h s)) : p.2 = h p.1 := by
  obtain ⟨h2, k, hk⟩ := hG.injective p (s, h s) hp hs he
  rw [h2, show p.1 = s + k * (2 * π) by linarith]
  exact (hper.int_mul k s).symm

/-- **One crossing with a small graph.**  Near a transverse crossing of the curve `a` with the core
`b` of the band, on an interval of angles as short as wished, `a` stays in the band and meets the
graph of every function that is small with its derivative exactly once. -/
theorem exists_unique_crossing {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {a b : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ))
    (hb : ∀ s : ℝ, b (Circle.exp s) = G (s, 0)) {θ₀ s₀ : ℝ}
    (h₀ : a (Circle.exp θ₀) = G (s₀, 0))
    (htr : (conj (velocity a (Circle.exp θ₀)) * velocity b (Circle.exp s₀)).im ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ ∈ Ioc 0 δ, (∀ θ ∈ Icc (θ₀ - ρ) (θ₀ + ρ), ∃ p : ℝ × ℝ, |p.2| < 1 ∧
        G p = a (Circle.exp θ)) ∧
      ∃ τ > 0, ∀ h : ℝ → ℝ, Differentiable ℝ h → Periodic h (2 * π) → (∀ s, |h s| < τ) →
        (∀ s, |deriv h s| < τ) →
        ∃ θ ∈ Ioo (θ₀ - ρ) (θ₀ + ρ), a (Circle.exp θ) ∈ range (fun s => G (s, h s)) ∧
          ∀ θ' ∈ Icc (θ₀ - ρ) (θ₀ + ρ), a (Circle.exp θ') ∈ range (fun s => G (s, h s)) →
            θ' = θ := by
  set P := a (Circle.exp θ₀) with hP
  obtain ⟨Φ, hΦ0, hΦG⟩ := hG.isLocalDiffeomorphAt (s₀, 0) (by simp)
  have hPt : P ∈ Φ.target := by
    rw [h₀, hΦG hΦ0]
    exact Φ.map_source hΦ0
  set L : ℝ → ℝ × ℝ := fun θ => Φ.invFun (a (Circle.exp θ)) with hL
  have hL0 : L θ₀ = (s₀, 0) := by
    simp only [hL]
    rw [← hP, h₀, hΦG hΦ0]
    exact Φ.left_inv hΦ0
  set U : Set ℝ := (fun θ : ℝ => a (Circle.exp θ)) ⁻¹' Φ.target with hU
  have hUo : IsOpen U := Φ.open_target.preimage ha.continuous
  have hLd : ContDiffOn ℝ 1 L U := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact (Φ.contMDiffOn_invFun.of_le (by simp)).comp ha.contMDiffOn subset_rfl
  have hLder : ∀ θ ∈ U, HasDerivAt L (deriv L θ) θ := fun θ hθ =>
    ((hLd.contDiffAt (hUo.mem_nhds hθ)).differentiableAt one_ne_zero).hasDerivAt
  have hDc : ContinuousOn (deriv L) U := hLd.continuousOn_deriv_of_isOpen hUo le_rfl
  have hGL : ∀ θ ∈ U, L θ ∈ Φ.source ∧ G (L θ) = a (Circle.exp θ) := fun θ hθ =>
    ⟨Φ.map_target hθ, (hΦG (Φ.map_target hθ)).trans (Φ.right_inv hθ)⟩
  -- the height has a non-zero derivative at the crossing
  have hslope : (deriv L θ₀).2 ≠ 0 := by
    intro hzero
    set Γ : ℝ × ℝ → ℂ := fun q => chartAt ℂ P (G q) with hΓ
    have hΓd : DifferentiableAt ℝ Γ (s₀, 0) := by
      have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 Γ (s₀, 0) :=
        (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
          (IsManifold.chart_mem_maximalAtlas P) (h₀ ▸ mem_chart_source ℂ P)).comp _
          ((hG.contMDiff.of_le (by simp)) _)
      exact (contMDiffAt_iff_contDiffAt.1 hc).differentiableAt one_ne_zero
    set D := fderiv ℝ Γ (s₀, 0)
    have hva : velocity a (Circle.exp θ₀) = D (deriv L θ₀) := by
      have h1 : HasDerivAt (fun θ => Γ (L θ)) (D (deriv L θ₀)) θ₀ := by
        have hθ₀ : θ₀ ∈ U := hPt
        exact hΓd.hasFDerivAt.comp_hasDerivAt_of_eq θ₀ (hLder θ₀ hθ₀) hL0.symm
      refine ((hasDerivAt_velocity ha θ₀).congr_of_eventuallyEq ?_).unique h1
      filter_upwards [hUo.mem_nhds (show θ₀ ∈ U from hPt)] with θ hθ
      simp only [hΓ, (hGL θ hθ).2, hP]
    have hvb : velocity b (Circle.exp s₀) = D (1, 0) := by
      have h1 : HasDerivAt (fun s : ℝ => Γ (s, 0)) (D (1, 0)) s₀ :=
        hΓd.hasFDerivAt.comp_hasDerivAt_of_eq s₀
          ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))) rfl
      refine ((hasDerivAt_velocity hb1 s₀).congr_of_eventuallyEq ?_).unique h1
      exact Eventually.of_forall fun s => by simp only [hΓ, hb, h₀]
    apply htr
    have hmul : deriv L θ₀ = (deriv L θ₀).1 • ((1 : ℝ), (0 : ℝ)) :=
      Prod.ext (by simp) (by simp [hzero])
    rw [hva, hvb, hmul, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.im_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im, mul_zero]
  -- an interval on which the height is strictly monotone
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (deriv L θ₀).2 := by
    rcases lt_or_gt_of_ne hslope with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  set c₀ := σ * (deriv L θ₀).2 with hc₀
  set C := |(deriv L θ₀).1| + 1 with hC
  have hnear : ∀ᶠ θ in 𝓝 θ₀, θ ∈ U ∧ c₀ / 2 < σ * (deriv L θ).2 ∧ |(deriv L θ).1| < C ∧
      |(L θ).2| < 1 / 2 := by
    have hθ₀ : θ₀ ∈ U := hPt
    have hd := hDc.continuousAt (hUo.mem_nhds hθ₀)
    have hl : ContinuousAt L θ₀ := (hLder θ₀ hθ₀).continuousAt
    refine (hUo.eventually_mem hθ₀).and ((ContinuousAt.eventually_lt continuousAt_const
      (continuousAt_const.mul (continuous_snd.continuousAt.comp hd)) ?_).and
      (((continuous_abs.comp continuous_fst).continuousAt.comp hd |>.eventually_lt
        continuousAt_const ?_).and
      ((continuous_abs.comp continuous_snd).continuousAt.comp hl |>.eventually_lt
        continuousAt_const ?_)))
    · show c₀ / 2 < c₀
      linarith
    · show |(deriv L θ₀).1| < C
      linarith
    · show |(L θ₀).2| < 1 / 2
      rw [hL0]
      norm_num
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.eventually_nhds_iff.1 hnear
  set ρ := min (ρ₀ / 2) δ with hρ
  have hρpos : 0 < ρ := lt_min (by linarith) hδ
  have hmem : ∀ θ ∈ Icc (θ₀ - ρ) (θ₀ + ρ), θ ∈ U ∧ c₀ / 2 < σ * (deriv L θ).2 ∧
      |(deriv L θ).1| < C ∧ |(L θ).2| < 1 / 2 := fun θ hθ => hρ₀' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, min_le_left (ρ₀ / 2) δ])
  -- the height at the two ends of the interval
  have hends : StrictMonoOn (fun θ => σ * (L θ).2) (Icc (θ₀ - ρ) (θ₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun θ hθ => ?_
    · exact fun θ hθ => (continuousAt_const.mul (continuous_snd.continuousAt.comp
        (hLder θ (hmem θ hθ).1).continuousAt)).continuousWithinAt
    · have hθ' := hmem θ (interior_subset hθ)
      have hd : HasDerivAt (fun t => σ * (L t).2) (σ * (deriv L θ).2) θ :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt θ
          (hLder θ hθ'.1)).const_mul σ
      rw [hd.deriv]
      linarith [hθ'.2.1]
  have hlow : σ * (L (θ₀ - ρ)).2 < 0 := by
    have := hends (left_mem_Icc.2 (by linarith)) ⟨by linarith, by linarith⟩
      (show θ₀ - ρ < θ₀ by linarith)
    simpa [hL0] using this
  have hhigh : 0 < σ * (L (θ₀ + ρ)).2 := by
    have := hends (a := θ₀) ⟨by linarith, by linarith⟩ (right_mem_Icc.2 (by linarith))
      (show θ₀ < θ₀ + ρ by linarith)
    simpa [hL0] using this
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨ρ, ⟨hρpos, min_le_right _ _⟩, fun θ hθ =>
    ⟨L θ, by linarith [(hmem θ hθ).2.2.2], (hGL θ (hmem θ hθ).1).2⟩,
    min (min (-(σ * (L (θ₀ - ρ)).2)) (σ * (L (θ₀ + ρ)).2)) (min (1 / 2) (c₀ / (2 * C))),
    lt_min (lt_min (by linarith) hhigh) (lt_min (by norm_num) (by positivity)), ?_⟩
  intro h hdiff hper hval hder
  set τ := min (min (-(σ * (L (θ₀ - ρ)).2)) (σ * (L (θ₀ + ρ)).2)) (min (1 / 2) (c₀ / (2 * C)))
  have hτ₁ : τ ≤ -(σ * (L (θ₀ - ρ)).2) := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₂ : τ ≤ σ * (L (θ₀ + ρ)).2 := (min_le_left _ _).trans (min_le_right _ _)
  have hτ₃ : τ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₄ : τ ≤ c₀ / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  set g : ℝ → ℝ := fun θ => σ * ((L θ).2 - h (L θ).1) with hg
  -- on the interval the graph is met exactly at the zeros of `g`
  have hiff : ∀ θ ∈ Icc (θ₀ - ρ) (θ₀ + ρ),
      a (Circle.exp θ) ∈ range (fun s => G (s, h s)) ↔ g θ = 0 := by
    intro θ hθ
    obtain ⟨hθU, -, -, hθT⟩ := hmem θ hθ
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [hg, mul_eq_zero, hσ0, false_or, sub_eq_zero]
    refine ⟨?_, fun he => ⟨(L θ).1, ?_⟩⟩
    · rintro ⟨s, hs⟩
      refine eq_apply_of_band_eq hG hper (by linarith) (s := s) (by linarith [hval s]) ?_
      rw [(hGL θ hθU).2]
      exact hs.symm
    · show G ((L θ).1, h (L θ).1) = _
      rw [← he]
      exact (hGL θ hθU).2
  have hgder : ∀ θ ∈ Icc (θ₀ - ρ) (θ₀ + ρ), HasDerivAt g
      (σ * ((deriv L θ).2 - deriv h (L θ).1 * (deriv L θ).1)) θ := by
    intro θ hθ
    have hd := hLder θ (hmem θ hθ).1
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hd).sub
      ((hdiff _).hasDerivAt.comp θ
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt θ hd))).const_mul σ
  have hgc : ContinuousOn g (Icc (θ₀ - ρ) (θ₀ + ρ)) := fun θ hθ =>
    (hgder θ hθ).continuousAt.continuousWithinAt
  have hgm : StrictMonoOn g (Icc (θ₀ - ρ) (θ₀ + ρ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hgc fun θ hθ => ?_
    have hθ' := interior_subset hθ
    rw [(hgder θ hθ').deriv, mul_sub]
    obtain ⟨-, h1, h2, -⟩ := hmem θ hθ'
    have h3 : |σ * (deriv h (L θ).1 * (deriv L θ).1)| ≤ τ * C := by
      rw [abs_mul, hσabs, one_mul, abs_mul]
      exact mul_le_mul (hder _).le h2.le (abs_nonneg _) ((abs_nonneg _).trans (hder θ).le)
    have h4 : τ * C ≤ c₀ / 2 := by
      have hC0 : C ≠ 0 := ne_of_gt (by positivity)
      refine (mul_le_mul_of_nonneg_right hτ₄ (by positivity)).trans_eq ?_
      field_simp
    linarith [le_abs_self (σ * (deriv h (L θ).1 * (deriv L θ).1))]
  have habs : ∀ s, |σ * h s| < τ := fun s => by
    rw [abs_mul, hσabs, one_mul]
    exact hval s
  have hgl : g (θ₀ - ρ) < 0 := by
    simp only [hg, mul_sub]
    linarith [(abs_lt.1 (habs (L (θ₀ - ρ)).1)).1]
  have hgh : 0 < g (θ₀ + ρ) := by
    simp only [hg, mul_sub]
    linarith [(abs_lt.1 (habs (L (θ₀ + ρ)).1)).2]
  obtain ⟨θ, hθ, hθ0⟩ := intermediate_value_Ioo (by linarith) hgc ⟨hgl, hgh⟩
  exact ⟨θ, hθ, (hiff θ (Ioo_subset_Icc_self hθ)).2 hθ0, fun θ' hθ' hmem' =>
    hgm.injOn hθ' (Ioo_subset_Icc_self hθ) (((hiff θ' hθ').1 hmem').trans hθ0.symm)⟩

end FloerAnalysis.HS
