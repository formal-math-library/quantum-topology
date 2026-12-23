/-
The analytic input of breaking in a neck.
-/
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay
import Canon.Lemmas.FloerAnalysis.TRI.EndInput
import Canon.Lemmas.FloerAnalysis.TRI.NeckBreaking

/-!
# Breaking in a neck, from the analysis of strips

In the neck of a degenerating polygon the maps solve the translation invariant equation of a path
on bands `b n - 1 < t < c n + 1` of the strip.  With little Dirichlet integral in small discs
their derivatives are bounded uniformly in `n`, and with bounded Dirichlet integral and tamed
corners they satisfy the hypotheses of `CornerBreaking.NeckInput` on `[b n, c n]`.

## Main definitions

* `FloerAnalysis.neckDomain b c`: the band.
* `FloerAnalysis.IsBoundedNeck`: the hypotheses in a neck.

## Main results

* `FloerAnalysis.IsBoundedNeck.exists_input`: the input.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The band `b - 1 < t < c + 1`. -/
def neckDomain (b c : ℝ) : Set (ℝ × ℝ) :=
  {p | b - 1 < p.2 ∧ p.2 < c + 1}

/-- The unit ball at a point of `[b, c]` lies in the closure of the band only. -/
theorem mem_Icc_of_closedBall_subset {b c : ℝ} {z : ℝ × ℝ}
    (h : closedBall z 1 ⊆ neckDomain b c) : z.2 ∈ Icc b c := by
  have h1 : (z.1, z.2 + 1) ∈ neckDomain b c := h (by simp [Prod.dist_eq])
  have h2 : (z.1, z.2 - 1) ∈ neckDomain b c := h (by simp [Prod.dist_eq])
  exact ⟨by linarith [h2.1], by linarith [h1.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The maps `v n` solve on the bands the equation of the path `P`, a family for compactness with
tamed corners, with Dirichlet integral at most `A` and little of it in small discs. -/
structure IsBoundedNeck (T₀ T₁ : Set X) (e : X → W) (A : ℝ) (b c : ℕ → ℝ)
    (P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (v : ℕ → ℝ × ℝ → X) : Prop where
  target : IsStripTarget (E := E) T₀ T₁ e
  le : ∀ n, b n ≤ c n
  solution : ∀ n, IsStripSolution T₀ T₁ (fun z => P z.1) (neckDomain (b n) (c n)) (v n)
  family : IsStructureFamily T₀ T₁ fun (_ : Unit) (z : ℝ × ℝ) => P z.1
  small : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ ρ,
    closedBall z s ⊆ neckDomain (b n) (c n) →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ v n) w‖ ^ 2) ≤ ENNReal.ofReal η
  energy : ∀ n, dirichletIntegral (e ∘ v n) univ ≤ ENNReal.ofReal A
  path_continuous : ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    ∀ y ∈ (chartAt E x).target,
      Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
        (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y)))
  corner : ∀ x ∈ T₀ ∩ T₁, IsTamedCorner T₀ T₁ (fun (_ : Unit) (z : ℝ × ℝ) => P z.1) x

namespace IsBoundedNeck

variable {T₀ T₁ : Set X} {e : X → W} {A : ℝ} {b c : ℕ → ℝ}
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {v : ℕ → ℝ × ℝ → X}

omit [FiniteDimensional ℝ W] in
/-- The derivatives are bounded in the neck, uniformly in `n`. -/
theorem exists_bounds (h : IsBoundedNeck T₀ T₁ e A b c P v) :
    ∃ C : ℝ → ℕ → ℝ, ∀ r > (0 : ℝ), ∀ k n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      closedBall z r ⊆ neckDomain (b n) (c n) →
      ‖iteratedFDerivWithin ℝ k (e ∘ v n) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C r k := by
  have hJ : IsStructureFamily T₀ T₁ fun (_ : ℕ) (z : ℝ × ℝ) => P z.1 :=
    h.family.comp fun _ => ()
  choose! C hC using fun (r : ℝ) (hr : 0 < r) (k : ℕ) => exists_deriv_bound_of_small_energy h.target
    hJ h.solution isCompact_univ (fun i z _ => mem_univ _) h.small hr k
  exact ⟨C, hC⟩

/-- **The input of breaking in a neck.** -/
theorem exists_input (h : IsBoundedNeck T₀ T₁ e A b c P v)
    {γ : ℕ → ℝ → C(Icc (0 : ℝ) 1, X)} (hγ : ∀ n t s, γ n t s = v n ((s : ℝ), t))
    (hγc : ∀ n, Continuous (γ n)) :
    ∃ (C : ℕ → ℝ) (ε κ : ℝ), CornerBreaking.NeckInput (IsEndLine T₀ T₁ e P A C 1)
      (ContinuousMap.const _ '' (T₀ ∩ T₁)) ε κ γ b c (fun n => endEnergy 1 (e ∘ v n)) := by
  obtain ⟨C₀, hC₀⟩ := h.exists_bounds
  set C := C₀ 1
  have hC := hC₀ 1 one_pos
  obtain ⟨ε, κ, hε, hκ, hbot, htop, heq, hsep, hquantum⟩ := exists_endLine_constants h.target
    h.path_continuous (h.family.sq_apply ()) h.corner C A (σ := 1) (Or.inl rfl)
  have hwin : ∀ φ : ℕ → ℕ, ∀ τ : ℕ → ℝ, Tendsto (fun n => τ n - b (φ n)) atTop atTop →
      Tendsto (fun n => c (φ n) - τ n) atTop atTop → ∀ R : ℝ, ∀ᶠ n in atTop,
        ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), |z.2 - 1 * τ n| ≤ R →
          closedBall z 1 ⊆ neckDomain (b (φ n)) (c (φ n)) ∧ P z.1 = P z.1 := fun φ τ hτ hτ' R => by
    filter_upwards [hτ.eventually_ge_atTop (R + 1), hτ'.eventually_ge_atTop (R + 1)]
      with n hn hn' z _ hzR
    refine ⟨fun w hw => ?_, rfl⟩
    have hd := (le_max_right _ _).trans (Prod.dist_eq.symm.trans_le (mem_closedBall.1 hw))
    rw [Real.dist_eq, abs_le] at hd
    rw [one_mul, abs_le] at hzR
    exact ⟨by linarith [hd.1, hzR.1], by linarith [hd.2, hzR.2]⟩
  have hPφ : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (x : X), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ∀ y ∈ (chartAt E x).target,
        Tendsto (fun p : ℕ × E => chartCoeff (chartAt E x) (fun z => P z.1) (z, p.2))
          (atTop ×ˢ 𝓝 y) (𝓝 (chartCoeff (chartAt E x) (fun z => P z.1) (z, y))) :=
    fun _ _ => h.path_continuous
  refine ⟨C, ε, κ, h.le, hε, hκ, fun n => (hγc n).continuousOn,
    fun n t _ => ENNReal.toReal_nonneg, fun n t _ t' _ htt => ?_, fun φ hφ τ hτ hτ' => ?_,
    hbot, htop, heq, hsep, fun φ hφ τ v' hv' hne hτ hτ' hlim => ?_⟩
  · exact ENNReal.toReal_mono
      ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans_lt
        ((h.energy n).trans_lt ENNReal.ofReal_lt_top)).ne
      (lintegral_mono_set (prod_mono subset_rfl fun x hx => htt.trans hx))
  · exact exists_translatesTo_endLine h.target (J := fun _ z => P z.1) (P := fun _ => P)
      (D := fun n => neckDomain (b (φ n)) (c (φ n))) (v := fun n => v (φ n))
      (γ := fun n => γ (φ n)) (hPφ φ hφ) (fun n => h.solution (φ n)) (fun k n => hC k (φ n))
      (fun n => h.energy (φ n)) (Or.inl rfl) (hwin φ τ hτ hτ')
      fun n t s => by rw [one_mul]; exact hγ (φ n) t s
  · obtain ⟨w, hw, hline⟩ := hv'
    exact exists_drop_endLine h.target (J := fun _ z => P z.1) (P := fun _ => P)
      (D := fun n => neckDomain (b (φ n)) (c (φ n))) (v := fun n => v (φ n))
      (γ := fun n => γ (φ n)) (hPφ φ hφ) (fun n => h.solution (φ n)) (fun k n => hC k (φ n))
      (fun n => h.energy (φ n)) (Or.inl rfl) (hwin φ τ hτ hτ')
      (fun n t s => by rw [one_mul]; exact hγ (φ n) t s) hline hlim
      (hquantum v' w hw hline hne)

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- The energy beyond a time is at most the bound. -/
theorem endEnergy_le (h : IsBoundedNeck T₀ T₁ e A b c P v) (n : ℕ) (t : ℝ) :
    endEnergy 1 (e ∘ v n) t ≤ max A 0 := by
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((lintegral_mono_set (prod_mono subset_rfl (subset_univ _))).trans (h.energy n))).trans ?_
  rw [ENNReal.toReal_ofReal']

end IsBoundedNeck

end FloerAnalysis
