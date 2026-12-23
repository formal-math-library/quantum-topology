/-
A reading of the target that is, near a point of a chart family, nearly a given form.
-/
import Canon.Lemmas.FloerApplications.Signs.PointReading
import Canon.Lemmas.FloerApplications.Signs.SectionCoordinate
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Windows of readings

A form on the fibre of a chart family at a point is, read in the chart of the target at the value,
a form on the model.  Its reading is then nearly the given form on the fibres of the nearby times
and values.  So a reading is nearly linear on a small ball, and numbers solving two nearly
orthonormal equations with a positive first right hand side have a positive first combination.

## Main results

* `FarFloer.Signs.exists_reading_window`: the reading.
* `FarFloer.Signs.inFrame_chartRep_eq`: its evaluation along a representative of any family with
  the same fibre.
* `FarFloer.Signs.exists_pos_of_nearly_solved`: the numbers.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer SingularInstanton
open FloerAnalysis FloerAnalysis.TR

noncomputable section

namespace FarFloer.Signs

/-- Numbers which solve two nearly orthonormal equations with right hand sides near `(x, y)`,
`x > 0`, have a positive combination near the first unit vector. -/
theorem exists_pos_of_nearly_solved {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ ε > 0, ∀ {A B m₁ n₁ m₂ n₂ m n : ℝ}, |m₁ - 1| ≤ ε → |n₁| ≤ ε → |m₂| ≤ ε → |n₂ - 1| ≤ ε →
      |m - 1| ≤ ε → |n| ≤ ε → |A * m₁ + B * n₁ - x| ≤ ε → |A * m₂ + B * n₂ - y| ≤ ε →
      0 < A * m + B * n := by
  set K := 2 * (x + |y| + 2)
  have hK : 0 < K := by positivity
  refine ⟨min (1 / 4) (x / (4 * K + 4)), lt_min (by norm_num) (by positivity),
    fun {A B m₁ n₁ m₂ n₂ m n} h₁ h₁' h₂ h₂' h h' hA hB => ?_⟩
  set ε := min (1 / 4 : ℝ) (x / (4 * K + 4))
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₁'
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεx : ε * (4 * K + 4) ≤ x := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  have bound : ∀ {a b X Y : ℝ}, |X| ≤ ε → |Y| ≤ ε → |a * X + b * Y| ≤ ε * (|a| + |b|) :=
    fun {a b X Y} hX hY => (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, mul_add]
      nlinarith [abs_nonneg a, abs_nonneg b])
  set N := |A| + |B|
  have eA : |A - x| ≤ ε * N + ε := by
    refine (le_of_eq (congrArg abs (show A - x =
      (A * m₁ + B * n₁ - x) + (A * (1 - m₁) + B * -n₁) by ring))).trans
      ((abs_add_le _ _).trans ?_)
    linarith [bound (a := A) (b := B) (X := 1 - m₁) (Y := -n₁) (by rwa [abs_sub_comm])
      (by rwa [abs_neg])]
  have eB : |B - y| ≤ ε * N + ε := by
    refine (le_of_eq (congrArg abs (show B - y =
      (A * m₂ + B * n₂ - y) + (A * -m₂ + B * (1 - n₂)) by ring))).trans
      ((abs_add_le _ _).trans ?_)
    linarith [bound (a := A) (b := B) (X := -m₂) (Y := 1 - n₂) (by rwa [abs_neg])
      (by rwa [abs_sub_comm])]
  have hεN : ε * N ≤ 1 / 4 * N := mul_le_mul_of_nonneg_right hε4 (by positivity)
  have hN : N ≤ K := by
    have := abs_sub_abs_le_abs_sub A x
    have := abs_sub_abs_le_abs_sub B y
    rw [abs_of_pos hx] at *
    simp only [N, K] at *
    linarith
  have e := bound (a := A) (b := B) (X := m - 1) (Y := n) h h'
  have hεK : ε * N ≤ ε * K := mul_le_mul_of_nonneg_left hN hε
  rw [show A * m + B * n = A + (A * (m - 1) + B * n) by ring]
  linarith [(abs_le.1 e).1, (abs_le.1 eA).1]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A reading of the target along a fibre of a chart family is differentiable, with the derivative
of the family read in the chart along the fibre. -/
theorem hasFDerivAt_fibre_reading (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ}
    {w : Fin d → ℂ} {z : X} (hw : (q, w) ∈ V)
    (hz : Φ (q, w) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) (f : (Fin d → ℂ) →L[ℝ] ℝ) :
    HasFDerivAt (fun w' => f (extChartAt 𝓘(ℝ, Fin d → ℂ) z (Φ (q, w'))))
      (f.comp ((fderiv ℝ (extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ) (q, w)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)))) w := by
  obtain ⟨hU, hgs⟩ := Transverse.contDiffOn_chart_comp hc z
  rw [extChartAt_source] at hz
  exact f.hasFDerivAt.comp w (((hgs.contDiffAt (hU.mem_nhds ⟨hw, hz⟩)).differentiableAt
    (by simp)).hasFDerivAt.comp w (hasFDerivAt_prodMk_right q w))

/-- **The reading.**  A form on the fibre at a point is, in the chart at the value, a form whose
reading is nearly it on the fibres at nearby times and values, and nearly linear on a small
ball. -/
theorem exists_reading_window (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∈ strip) {v₀ : Fin d → ℂ} (hv₀ : ‖v₀‖ < ρ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ∃ f : (Fin d → ℂ) →L[ℝ] ℝ, ∀ ε > 0, ∃ δ > 0,
      (∀ σ, |σ| ≤ δ → ∀ w ∈ closedBall v₀ δ, ((q₀.1, q₀.2 + σ), w) ∈ V ∧
        Φ ((q₀.1, q₀.2 + σ), w) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (q₀, v₀))).source ∧
        ‖fderiv ℝ (fun w' => f (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (q₀, v₀))
          (Φ ((q₀.1, q₀.2 + σ), w')))) w - ℓ‖ ≤ ε) ∧
      ∀ w ∈ closedBall v₀ δ, ∀ w' ∈ closedBall v₀ δ,
        |f (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (q₀, v₀)) (Φ (q₀, w))) -
          f (extChartAt 𝓘(ℝ, Fin d → ℂ) (Φ (q₀, v₀)) (Φ (q₀, w'))) - ℓ (w - w')| ≤
            ε * ‖w - w'‖ := by
  set z := Φ (q₀, v₀)
  set g := extChartAt 𝓘(ℝ, Fin d → ℂ) z ∘ Φ
  obtain ⟨hU, hgs⟩ := Transverse.contDiffOn_chart_comp hc z
  have hv : (q₀, v₀) ∈ V := hc.subset_source ⟨hq₀, mem_ball_zero_iff.2 hv₀⟩
  have hsrc : z ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  have h₀ : (q₀, v₀) ∈ V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source :=
    ⟨hv, mem_chart_source _ z⟩
  -- the fibre derivative at the point is invertible
  have hfib : fderiv ℝ g (q₀, v₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ) =
      GLUB.fibreDeriv Φ (q₀, v₀) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) v₀ (g := extChartAt 𝓘(ℝ, Fin d → ℂ) z)
      (f := fun w => Φ (q₀, w))
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) (mem_chart_source _ z))
      (((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hv)).comp v₀
        (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))).mdifferentiableAt
          (by simp))
    rw [mfderiv_eq_fderiv, mfderiv_fibre hc hv, show mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z) z = ContinuousLinearMap.id ℝ _ from
        mfderiv_extChartAt_self] at h1
    have h2 : HasFDerivAt (fun w => g (q₀, w))
        (fderiv ℝ g (q₀, v₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ)) v₀ :=
      ((hgs.contDiffAt (hU.mem_nhds h₀)).differentiableAt (by simp)).hasFDerivAt.comp v₀
        (hasFDerivAt_prodMk_right q₀ v₀)
    rw [← h2.fderiv]
    exact h1.trans (ContinuousLinearMap.id_comp _)
  obtain ⟨E, hE⟩ := hc.isInvertible _ hv
  refine ⟨ℓ.comp E.symm.toContinuousLinearMap, fun ε hε => ?_⟩
  set f := ℓ.comp E.symm.toContinuousLinearMap
  have hcont : ContinuousAt (fun a : ℝ × (Fin d → ℂ) => f.comp ((fderiv ℝ g
      ((q₀.1, q₀.2 + a.1), a.2)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))))
      (0, v₀) := by
    refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_ continuousAt_const)
    refine ContinuousAt.comp (g := fderiv ℝ g)
      (f := fun a : ℝ × (Fin d → ℂ) => ((q₀.1, q₀.2 + a.1), a.2)) ?_ (by fun_prop)
    rw [show ((q₀.1, q₀.2 + (0 : ℝ)) : ℝ × ℝ) = q₀ by simp]
    exact (hgs.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h₀)
  have hmem : ∀ᶠ a : ℝ × (Fin d → ℂ) in 𝓝 (0, v₀),
      ((q₀.1, q₀.2 + a.1), a.2) ∈ V ∩ Φ ⁻¹' (chartAt (Fin d → ℂ) z).source :=
    (show ContinuousAt (fun a : ℝ × (Fin d → ℂ) => ((q₀.1, q₀.2 + a.1), a.2)) (0, v₀) by
      fun_prop).preimage_mem_nhds (hU.mem_nhds (by simpa using h₀))
  have hval : f.comp ((fderiv ℝ g ((q₀.1, q₀.2 + 0), v₀)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin d → ℂ))) = ℓ := by
    simp only [add_zero, Prod.mk.eta]
    rw [hfib, ← hE]
    ext w
    simp [f]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hmem.and (hcont.eventually (closedBall_mem_nhds _ hε)))
  have hin : ∀ σ, |σ| ≤ δ → ∀ w ∈ closedBall v₀ δ, (σ, w) ∈ closedBall ((0 : ℝ), v₀) δ :=
    fun σ hσ w hw => by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_le hσ hw
  have key : ∀ σ, |σ| ≤ δ → ∀ w ∈ closedBall v₀ δ, ((q₀.1, q₀.2 + σ), w) ∈ V ∧
      Φ ((q₀.1, q₀.2 + σ), w) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source ∧
      ‖fderiv ℝ (fun w' => f (extChartAt 𝓘(ℝ, Fin d → ℂ) z (Φ ((q₀.1, q₀.2 + σ), w')))) w -
        ℓ‖ ≤ ε := fun σ hσ w hw => by
    obtain ⟨⟨hV, hs⟩, hd⟩ := hball (hin σ hσ w hw)
    have hs' : Φ ((q₀.1, q₀.2 + σ), w) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
      rw [extChartAt_source]; exact hs
    refine ⟨hV, hs', ?_⟩
    rw [(hasFDerivAt_fibre_reading hc hV hs' f).fderiv, ← hval, ← dist_eq_norm]
    exact hd
  refine ⟨δ, hδ, key, fun w hw w' hw' => ?_⟩
  have hk := fun u hu => key 0 (by simpa using hδ.le) u hu
  simp only [add_zero, Prod.mk.eta] at hk
  exact (convex_closedBall v₀ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (𝕜 := ℝ) (f := fun w' => f (extChartAt 𝓘(ℝ, Fin d → ℂ) z (Φ (q₀, w'))))
    (fun u hu => ((hasFDerivAt_fibre_reading hc (hk u hu).1 (hk u hu).2.1
      f).differentiableAt.hasFDerivAt).hasFDerivWithinAt)
    (fun u hu => (hk u hu).2.2) hw' hw

/-- The evaluation of a reading along the representative of a section is the derivative of the
reading along the fibre, which may be read in any family with the same fibre. -/
theorem inFrame_chartRep_eq (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {e : PointReading d X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {g : ℝ × ℝ → Fin d → ℂ}
    (hg : (e.point, g e.point) ∈ V)
    (hz : Φ (e.point, g e.point) ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre).source)
    {Φ' : (Fin d → ℂ) → X} (h : ∀ w, Φ (e.point, w) = Φ' w) :
    e.inFrame (Transverse.chartRep Φ J g) =
      fderiv ℝ (fun w => e.form (extChartAt 𝓘(ℝ, Fin d → ℂ) e.centre (Φ' w))) (g e.point) := by
  simp only [← h]
  rw [(hasFDerivAt_fibre_reading hc hg hz e.form).fderiv]
  rw [extChartAt_source] at hz
  simp only [PointReading.inFrame]
  rw [Transverse.frameInChart_chartRep hc hg hz]

end FarFloer.Signs

end
