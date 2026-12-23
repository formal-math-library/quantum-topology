/-
Couplings that hardly see how they end.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeDerivatives
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneSums
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripZones

/-!
# Fine couplings on a wide strip

Functions on a wide strip are small behind the edges of the pages, at the points where the coupling
is cut off, and where it ends, in terms of their values under the operator. We say what this means
for a coupling with a given strength.

## Main definition

* `FloerAnalysis.IsFineCoupling`

## Main results

* `FloerAnalysis.exists_isFineCoupling`: **couplings on narrow strips are fine.**
* `FloerAnalysis.IsFineCoupling.stripMean_le`: functions on the strip are bounded by their products
  with the strength.
-/

open Complex (I)
open MeasureTheory FurtherProofs.InstantonKnot Set
open scoped BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

/-- The norm in mean square of a function on the part of the plane over `s`. -/
def stripMean {E : Type*} [NormedAddCommGroup E] (s : Set ℝ) (f : ℂ → E) : ℝ :=
  planeMean ({z : ℂ | z.re ∈ s}.indicator f)

theorem stripMean_nonneg {E : Type*} [NormedAddCommGroup E] (s : Set ℝ) (f : ℂ → E) :
    0 ≤ stripMean s f :=
  planeMean_nonneg _

/-- The norm as an integral over a part of the plane. -/
theorem stripMean_eq {E : Type*} [NormedAddCommGroup E] {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℂ → E) : stripMean s f = √(∫ z in {z : ℂ | z.re ∈ s}, ‖f z‖ ^ 2) := by
  have h1 : MeasurableSet {z : ℂ | z.re ∈ s} := hs.preimage Complex.measurable_re
  rw [stripMean, planeMean, ← integral_indicator h1]
  congr 2 with z
  by_cases hz : z.re ∈ s
  · rw [indicator_of_mem (by exact hz), indicator_of_mem (by exact hz)]
  · rw [indicator_of_notMem (by exact hz), indicator_of_notMem (by exact hz)]
    simp

/-- The constant in `StripStrength.exists_zones`. -/
def StripStrength.zoneBound : ℝ := StripStrength.exists_zones.choose

variable (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
  (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (α β : ℝ)

/-- The norm of a function on the strip together with its value under the operator. -/
def graphMean (a : ℂ → EuclideanSpace ℂ (Fin d)) : ℝ :=
  stripMean (Icc α β) a + stripMean (Icc α β) (wideOperator S m c a)

theorem graphMean_nonneg (a : ℂ → EuclideanSpace ℂ (Fin d)) : 0 ≤ graphMean S m c α β a :=
  add_nonneg (stripMean_nonneg _ _) (stripMean_nonneg _ _)

/-- **A fine coupling**: functions on the strip are small where the cut-off function `θ` is not one,
behind the edges of the pages and where the coupling ends, up to the factors `K` and `r`. The bound
is `ε` times the norm of the function and its value. -/
structure IsFineCoupling (θ : ℂ → ℝ) (Q : StripStrength d) (K r ε : ℝ) : Prop where
  cutoff_le (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :
    planeMean (fun z => (1 - θ z) • a z) ≤ ε * graphMean S m c α β a
  edge_le (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :
    K * stripMean (Icc α β \ Icc 0 1) a ≤ ε * graphMean S m c α β a
  slow_le (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :
    planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) a) ≤
      r * (stripMean (Icc α β) (wideOperator S m c a) + ε * graphMean S m c α β a)
  fderiv_le (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :
    stripMean (Icc α β \ Icc 0 1) (fun z => fderiv ℝ a z I) ≤
      stripMean (Icc α β) (wideOperator S m c a) + ε * graphMean S m c α β a
  exists_fderiv_le : ∃ C, ∀ a, IsStripTest α β a → stripMean (Icc α β) (fun z => fderiv ℝ a z I) ≤
    C * graphMean S m c α β a

/-- **Couplings on narrow strips are fine**, if the walls move slowly and the strip is hardly wider
than the pages. The bounds at the points where the coupling is cut off and where it ends are
given. -/
theorem exists_isFineCoupling (d : ℕ) {K κ A ε : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A)
    (hε : 0 < ε) (K₁ : ℝ) :
    ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)} {θ : ℂ → ℝ}
      {Q : StripStrength d} {r₁ : ℝ}, 0 < r → L ≤ L₀ → α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖S‖ ≤ A →
      (∀ a, IsStripTest α β a → planeMean (fun z => (1 - θ z) • a z) ≤ ε * graphMean S m c α β a) →
      (∀ a, IsStripTest α β a →
        planeMean (cutComponents (fun i z => (Q.slowZone i).indicator 1 z.re) a) ≤
          r₁ * (stripMean (Icc α β) (wideOperator S m c a) + ε * graphMean S m c α β a)) →
      IsFineCoupling S m c α β θ Q K₁ r₁ ε := by
  obtain ⟨C, h1⟩ := exists_stripTest_le d hK hκ hA
  obtain ⟨L₁, hL₁, h1⟩ := h1 (ε / (|K₁| + 1)) (by positivity)
  obtain ⟨L₂, hL₂, h2⟩ := exists_stripTest_fderiv_le d hK hκ hA hε
  refine ⟨min L₁ L₂, lt_min hL₁ hL₂, fun {r L α β B m m' c c' S θ Q r₁} hr hL hα hβ hm hS hθ hQ =>
    ?_⟩
  obtain ⟨hL1, hL2⟩ := le_min_iff.1 hL
  have hm' : MeasurableSet (Icc α β \ Icc 0 1) := measurableSet_Icc.diff measurableSet_Icc
  have e1 (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :=
    h1 hr hL1 hα hβ hm hS (one_mul 1) ha
  have e2 (a : ℂ → EuclideanSpace ℂ (Fin d)) (ha : IsStripTest α β a) :=
    h2 hr hL2 hα hβ hm hS (one_mul 1) ha
  simp only [one_smul, ← stripMean_eq measurableSet_Icc, ← stripMean_eq hm'] at e1 e2
  change ∀ a, IsStripTest α β a → stripMean (Icc α β) (fun z => fderiv ℝ a z I) ≤
    stripMean (Icc α β) (wideOperator S m c a) + C * stripMean (Icc α β) a ∧
      stripMean (Icc α β \ Icc 0 1) a ≤ ε / (|K₁| + 1) *
        (stripMean (Icc α β) (wideOperator S m c a) + stripMean (Icc α β) a) at e1
  change ∀ a, IsStripTest α β a → stripMean (Icc α β \ Icc 0 1) (fun z => fderiv ℝ a z I) ≤
    (1 + ε) * stripMean (Icc α β) (wideOperator S m c a) + ε * stripMean (Icc α β) a at e2
  refine ⟨hθ, fun a ha => ?_, hQ, fun a ha => ?_, |C| + 1, fun a ha => ?_⟩
  · have e3 := (e1 a ha).2
    have e4 := stripMean_nonneg (Icc α β \ Icc 0 1) a
    have e5 : |K₁| * (ε / (|K₁| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      linarith [abs_nonneg K₁]
    have e6 := mul_le_mul_of_nonneg_right e5 (graphMean_nonneg S m c α β a)
    have e7 := mul_le_mul_of_nonneg_left e3 (abs_nonneg K₁)
    have e8 := mul_le_mul_of_nonneg_right (le_abs_self K₁) e4
    rw [graphMean] at e6 ⊢
    linarith
  · rw [graphMean]
    linarith [e2 a ha]
  · have e3 := stripMean_nonneg (Icc α β) a
    have e4 := stripMean_nonneg (Icc α β) (wideOperator S m c a)
    have e5 := mul_le_mul_of_nonneg_right (le_abs_self C) e3
    have e6 := mul_nonneg (abs_nonneg C) e4
    rw [graphMean]
    linarith [(e1 a ha).1]

variable {S m c α β}

/-- **Functions on the strip are bounded by their products with the strength** of a fine coupling,
up to an error. -/
theorem IsFineCoupling.stripMean_le {θ : ℂ → ℝ} {Q : StripStrength d} {K r ε t : ℝ}
    {W : Fin d → Set ℂ} (h : IsFineCoupling S m c α β θ Q K r ε) (hK : 1 ≤ K) (ht : t ∈ Icc 0 1)
    (hk : IsStripWeight W α β θ (Q.strength t)) {a : ℂ → EuclideanSpace ℂ (Fin d)}
    (ha : IsStripTest α β a) : stripMean (Icc α β) a ≤
      Q.page⁻¹ * planeMean (cutComponents (stripWeight θ (Q.strength t)) a) +
        2 * ε * graphMean S m c α β a := by
  have hp := Q.page_pos
  have hm : MeasurableSet {z : ℂ | z.re ∈ Icc α β \ Icc 0 1} :=
    (measurableSet_Icc.diff measurableSet_Icc).preimage Complex.measurable_re
  have h1 : MemLp (cutComponents (stripWeight θ (Q.strength t)) a) 2 :=
    memLp_of_mem_componentTests (hk.cutComponents_mem ha)
  have h2 : MemLp (fun z => (1 - θ z) • a z) 2 :=
    ((continuous_const.sub hk.contDiff_cutoff.continuous).smul
      ha.contDiff.continuous).memLp_of_hasCompactSupport ha.hasCompactSupport.smul_left
  have h3 : MemLp a 2 := ha.contDiff.continuous.memLp_of_hasCompactSupport ha.hasCompactSupport
  have h4 := planeMean_le_sum (f := {z : ℂ | z.re ∈ Icc α β}.indicator a)
    (g := ![Q.page⁻¹ • cutComponents (stripWeight θ (Q.strength t)) a, fun z => (1 - θ z) • a z,
      {z : ℂ | z.re ∈ Icc α β \ Icc 0 1}.indicator a]) Finset.univ (by
        intro j _
        fin_cases j
        exacts [h1.const_smul _, h2, h3.indicator hm]) fun z => by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    by_cases hz : z.re ∈ Icc α β
    · rw [indicator_of_mem (by exact hz)]
      by_cases hz' : z.re ∈ Icc 0 1
      · have h5 : ‖θ z • a z‖ ≤
            ‖(Q.page⁻¹ • cutComponents (stripWeight θ (Q.strength t)) a) z‖ := by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            ?_ 2)
          have h7 : Q.page ≤ Q.strength t i z.re := Q.page_le_strength ht fun j _ => by
            have h8 := Q.last_add_le j
            have h9 := Q.front_add_le j
            have h10 := Q.fall_pos
            refine (by linarith : _ ≤ (0 : ℝ)).trans ?_
            rcases j with j | j
            exacts [sub_nonneg.2 hz'.2, hz'.1]
          change ‖θ z • a z i‖ ≤ ‖Q.page⁻¹ • (θ z * Q.strength t i z.re) • a z i‖
          rw [smul_smul, norm_smul, norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [show Q.page⁻¹ * (θ z * Q.strength t i z.re) =
            θ z * (Q.page⁻¹ * Q.strength t i z.re) by ring, norm_mul]
          refine le_mul_of_one_le_right (norm_nonneg _) ((?_ : _ ≤ _).trans (Real.le_norm_self _))
          rwa [← div_eq_inv_mul, one_le_div hp]
        have h6 : a z = θ z • a z + (1 - θ z) • a z := by rw [← add_smul]; simp
        calc ‖a z‖ = ‖θ z • a z + (1 - θ z) • a z‖ := by rw [← h6]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left h5 _)
          _ ≤ _ := le_add_of_nonneg_right (norm_nonneg _)
      · rw [indicator_of_mem (by exact ⟨hz, hz'⟩)]
        exact le_add_of_nonneg_left (by positivity)
    · rw [indicator_of_notMem (by exact hz), norm_zero]
      positivity
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h4
  rw [planeMean_smul, abs_of_nonneg (inv_nonneg.2 hp.le)] at h4
  have h5 := h.cutoff_le a ha
  have h6 := h.edge_le a ha
  have h7 := le_mul_of_one_le_left (stripMean_nonneg (Icc α β \ Icc 0 1) a) hK
  change stripMean (Icc α β) a ≤ _ + _ + stripMean (Icc α β \ Icc 0 1) a at h4
  linarith
end FloerAnalysis
