/-
Raising a closed curve in a fibre chart near one of its parameters.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.CoreTube

/-!
# Raising a curve in a fibre chart

A fibre chart `ψ : ℝ³ → M` of a map `p : M → F` reads the fibres of `p` as vertical lines.  For a
point `x` of its image, `Skein.Fibred.fibreRaise ψ x z` is the point of the same fibre whose
third coordinate in the chart is larger by `z`.  This file gives the basic properties of this
operation and the step used to separate the two branches of a curve over a double point of its
shadow: a closed curve in the interior of `M` which passes through the image of the fibre chart
at a parameter `q` can be raised by a given height near `q`, keeping its shadow, and without
changing it near finitely many other parameters
(`Skein.Fibred.IsFibreChart.exists_contMDiff_fibreBump`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The point at the height `z` above the point `x`, in the fibre chart `ψ`: the third coordinate
of `x` in the chart is increased by `z`.  For `x` outside the image of `ψ` the value has no
meaning. -/
def fibreRaise (ψ : EuclideanSpace ℝ (Fin 3) → M) (x : M) (z : ℝ) : M :=
  ψ (fibreInv ψ x + heightLift z)

namespace IsFibreChart

/-- Raising a point of the image of a fibre chart by the height `0` gives the point. -/
theorem fibreRaise_zero (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) :
    fibreRaise ψ x 0 = x := by
  unfold fibreRaise
  rw [map_zero, add_zero, h.apply_fibreInv hx]

/-- A raised point lies on the fibre of the point. -/
theorem proj_fibreRaise (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) (z : ℝ) :
    p (fibreRaise ψ x z) = p x := by
  have h1 : p x = e.symm !₂[fibreInv ψ x 0, fibreInv ψ x 1] := by
    conv_lhs => rw [← h.apply_fibreInv hx]
    rw [h.proj]
  unfold fibreRaise
  rw [h.proj, h1]
  congr 1
  ext i
  fin_cases i <;> simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- A raised point is an interior point. -/
theorem isInteriorPoint_fibreRaise (h : IsFibreChart o p e ψ) (x : M) (z : ℝ) :
    I.IsInteriorPoint (fibreRaise ψ x z) :=
  h.isInteriorPoint _

/-- Raising a point of the image of a fibre chart by `z` increases its height in the chart by
`z`. -/
theorem chartHeight_fibreRaise (h : IsFibreChart o p e ψ) {x : M} (hx : x ∈ range ψ) (z : ℝ) :
    chartHeight ψ (fibreRaise ψ x z) = chartHeight ψ x + z := by
  obtain ⟨q, rfl⟩ := hx
  unfold fibreRaise chartHeight
  rw [Function.leftInverse_invFun h.injective, Function.leftInverse_invFun h.injective,
    h.fibreInv_apply]
  simp [heightLift, ContinuousLinearMap.toSpanSingleton_apply]

/-- Raising the points of a smooth map into the image of a fibre chart by a smooth height gives
a smooth map. -/
theorem contMDiffAt_fibreRaise (h : IsFibreChart o p e ψ) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {f : P → M} {g : P → ℝ} {a : P} (hf : ContMDiffAt 𝓘(ℝ, P) I ∞ f a)
    (hg : ContDiffAt ℝ ∞ g a) (ha : f a ∈ range ψ) :
    ContMDiffAt 𝓘(ℝ, P) I ∞ (fun x => fibreRaise ψ (f x) (g x)) a := by
  have h1 : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun x => fibreInv ψ (f x)) a :=
    (h.contMDiffAt_fibreInv ha).comp a hf
  have h2 : ContDiffAt ℝ ∞ (fun x => fibreInv ψ (f x) + heightLift (g x)) a :=
    (contMDiffAt_iff_contDiffAt.1 h1).add (heightLift.contDiff.contDiffAt.comp a hg)
  exact (h.contMDiff _).comp a (contMDiffAt_iff_contDiffAt.2 h2)

/-- **Raising a closed curve near a parameter.**  Let `c` be a smooth closed curve of period
`2π` in the interior of `M` whose shadow at the parameter `q` lies in the domain of the base
chart of a fibre chart `ψ`, let `η` be a height and `B` a finite set of parameters none of which
is `q` modulo `2π`.  Then there is a smooth closed curve `c'` in the interior of `M` with the
same shadow as `c` which near `q` is the curve `c` raised by `η` in the fibre chart, and near
every parameter of `B` is the curve `c`. -/
theorem exists_contMDiff_fibreBump (h : IsFibreChart o p e ψ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hper : Function.Periodic c (2 * Real.pi))
    (hint : ∀ s, I.IsInteriorPoint (c s)) {q : ℝ} (hq : p (c q) ∈ e.source) (η : ℝ)
    {B : Set ℝ} (hB : B.Finite) (hBq : ∀ q' ∈ B, Real.cos (q' - q) ≠ 1) :
    ∃ c' : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ c' ∧ Function.Periodic c' (2 * Real.pi) ∧
      (∀ s, I.IsInteriorPoint (c' s)) ∧ (∀ s, p (c' s) = p (c s)) ∧
      (∀ᶠ s in 𝓝 q, c' s = fibreRaise ψ (c s) η) ∧ ∀ q' ∈ B, ∀ᶠ s in 𝓝 q', c' s = c s := by
  have hpi := Real.pi_pos
  have hqr : c q ∈ range ψ := h.mem_range _ (hint q) hq
  -- a window about `q` over which the curve lies in the image of the chart
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 (h.isOpen_range.preimage hc.continuous) q hqr
  set δ : ℝ := min δ₀ Real.pi with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hpi
  have hδpi : δ ≤ Real.pi := min_le_right _ _
  have hcosδ : Real.cos (δ / 2) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := δ / 2) le_rfl (by linarith)
      (by linarith)
    rwa [Real.cos_zero] at this
  -- the other parameters stay away from the window
  obtain ⟨a₁, ha₁, hBa⟩ : ∃ a₁ < (1 : ℝ), ∀ q' ∈ B, Real.cos (q' - q) < a₁ := by
    refine Set.Finite.induction_on_subset (motive := fun S _ => ∃ a₁ < (1 : ℝ), ∀ q' ∈ S,
      Real.cos (q' - q) < a₁) B hB
      ⟨0, by norm_num, fun q' hq' => absurd hq' (notMem_empty q')⟩ ?_
    intro x S hx _ _ ih
    obtain ⟨a₁, ha₁, hS⟩ := ih
    have hx1 : Real.cos (x - q) < 1 := lt_of_le_of_ne (Real.cos_le_one _) (hBq x hx)
    refine ⟨max a₁ ((Real.cos (x - q) + 1) / 2), max_lt ha₁ (by linarith), fun q' hq' => ?_⟩
    rcases mem_insert_iff.1 hq' with rfl | hq'
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact lt_of_lt_of_le (hS q' hq') (le_max_left _ _)
  set a : ℝ := max a₁ (Real.cos (δ / 2)) with ha
  have ha1 : a < 1 := max_lt ha₁ hcosδ
  have hwin : ∀ s, a < Real.cos (s - q) → c s ∈ range ψ := by
    intro s hs
    have h1 : Real.cos (2 * Real.pi * (δ / (4 * Real.pi))) ≤
        Real.cos (2 * Real.pi * ((s - q) / (2 * Real.pi))) := by
      have e1 : 2 * Real.pi * (δ / (4 * Real.pi)) = δ / 2 := by field_simp; ring
      have e2 : 2 * Real.pi * ((s - q) / (2 * Real.pi)) = s - q := by field_simp
      rw [e1, e2]
      exact (le_max_right _ _).trans hs.le
    obtain ⟨k, hk⟩ := Skein.CoreTube.exists_int_abs_sub_le_of_cos_le (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; linarith) h1
    have h2 : |s - k * (2 * Real.pi) - q| ≤ δ / 2 := by
      have e3 : s - k * (2 * Real.pi) - q = 2 * Real.pi * ((s - q) / (2 * Real.pi) - k) := by
        field_simp
        ring
      rw [e3, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      calc 2 * Real.pi * |(s - q) / (2 * Real.pi) - k| ≤ 2 * Real.pi * (δ / (4 * Real.pi)) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
        _ = δ / 2 := by field_simp; ring
    have h3 : s - k * (2 * Real.pi) ∈ Metric.ball q δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : δ ≤ δ₀ := min_le_left _ _
      linarith
    have h4 : c (s - k * (2 * Real.pi)) = c s := by
      have := hper.sub_zsmul_eq (x := s) k
      rwa [zsmul_eq_mul] at this
    rw [← h4]
    exact hball h3
  -- the bump
  set a' : ℝ := (2 * a + 1) / 3 with ha'
  set a'' : ℝ := (a + 2) / 3 with ha''
  have haa' : a < a' := by rw [ha']; linarith
  have ha'a'' : a' < a'' := by rw [ha', ha'']; linarith
  set Θ : ℝ → ℝ := fun s => Real.smoothTransition ((Real.cos (s - q) - a') / (a'' - a')) with hΘ
  have hΘsm : ContDiff ℝ ∞ Θ :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hcosper : ∀ s, Real.cos (s + 2 * Real.pi - q) = Real.cos (s - q) := fun s => by
    rw [show s + 2 * Real.pi - q = s - q + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hΘ0 : ∀ s, Real.cos (s - q) ≤ a' → Θ s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hΘ1 : ∀ s, a'' ≤ Real.cos (s - q) → Θ s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  classical
  set c' : ℝ → M := fun s =>
    if a < Real.cos (s - q) then fibreRaise ψ (c s) (η * Θ s) else c s with hc'
  have hkey : ∀ s, Real.cos (s - q) ≤ a' → c' s = c s := by
    intro s hs
    simp only [hc']
    split_ifs with hw
    · rw [hΘ0 s hs, mul_zero, h.fibreRaise_zero (hwin s hw)]
    · rfl
  have hcoscont : Continuous fun s : ℝ => Real.cos (s - q) := by fun_prop
  refine ⟨c', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s₀
    by_cases hw : a < Real.cos (s₀ - q)
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s => fibreRaise ψ (c s) (η * Θ s)) s₀ :=
        h.contMDiffAt_fibreRaise (hc s₀) (contDiffAt_const.mul hΘsm.contDiffAt) (hwin s₀ hw)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hcoscont).mem_nhds hw] with s hs
      simp only [hc']
      rw [if_pos hs]
    · have hlt : Real.cos (s₀ - q) < a' := lt_of_le_of_lt (not_lt.1 hw) haa'
      refine (hc s₀).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hcoscont continuous_const).mem_nhds hlt] with s hs
      exact hkey s (le_of_lt hs)
  · intro s
    simp only [hc', hΘ]
    rw [hcosper, hper s]
  · intro s
    simp only [hc']
    split_ifs
    · exact h.isInteriorPoint_fibreRaise _ _
    · exact hint s
  · intro s
    simp only [hc']
    split_ifs with hw
    · exact h.proj_fibreRaise (hwin s hw) _
    · rfl
  · have h1 : a'' < Real.cos (q - q) := by
      rw [sub_self, Real.cos_zero, ha'']
      linarith
    filter_upwards [(isOpen_lt continuous_const hcoscont).mem_nhds h1] with s hs
    have hs' : a'' < Real.cos (s - q) := hs
    simp only [hc']
    rw [if_pos (by linarith), hΘ1 s hs'.le, mul_one]
  · intro q' hq'
    have h1 : Real.cos (q' - q) < a' :=
      lt_of_lt_of_le (hBa q' hq') ((le_max_left _ _).trans haa'.le)
    filter_upwards [(isOpen_lt hcoscont continuous_const).mem_nhds h1] with s hs
    exact hkey s (le_of_lt hs)

end IsFibreChart

end Skein.Fibred
