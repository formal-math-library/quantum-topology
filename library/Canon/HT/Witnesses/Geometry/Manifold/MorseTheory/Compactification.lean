import Canon.Geometry.Manifold.MorseTheory.Compactification
import Canon.Geometry.Manifold.MorseTheory.Compactification.Sanity

open Set Filter Bundle Complex
open scoped Topology

noncomputable section

namespace HT.Witnesses.Geometry.Manifold.MorseTheory.Compactification

/-- The trivial plane bundle `ℝ × ℂ → ℝ`. -/
abbrev S := TotalSpace ℂ (Bundle.Trivial ℝ ℂ)

lemma continuous_mkS : Continuous fun p : ℝ × ℂ ↦ (⟨p.1, p.2⟩ : S) :=
  (Bundle.Trivial.homeomorphProd ℝ ℂ).symm.continuous

lemma tendsto_mkS (b : ℝ) {l : Filter ℝ} {γ : ℝ → ℂ} {w : ℂ} (h : Tendsto γ l (𝓝 w)) :
    Tendsto (fun t ↦ (⟨b, γ t⟩ : S)) l (𝓝 ⟨b, w⟩) :=
  ((continuous_mkS.comp (continuous_const.prodMk continuous_id)).tendsto w).comp h

/-- The saddle field `ξ(w) = (w₁ - 1) + (1 - w₂) i`, the gradient of
`((w₁ - 1)² - (w₂ - 1)²) / 2`. -/
def ξSaddle : S → ℂ := fun x ↦ ((x.2.re - 1 : ℝ) : ℂ) + ((1 - x.2.im : ℝ) : ℂ) * I

/-- The incoming piece `t ↦ (1 + e^{-t}) + i` on `[0, ∞)`, along the stable line. -/
def γStable : ℝ → ℂ := fun t ↦ ((1 + Real.exp (-t) : ℝ) : ℂ) + I

/-- The outgoing piece `t ↦ 1 + (1 + e^t) i` on `(-∞, 0]`, along the unstable line. -/
def γUnstable : ℝ → ℂ := fun t ↦ 1 + ((1 + Real.exp t : ℝ) : ℂ) * I

lemma ξSaddle_eq_zero_iff (y : S) : ξSaddle y = 0 ↔ y.2 = 1 + I := by
  simp only [ξSaddle, Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩; exact ⟨by linarith, by linarith⟩

lemma pathComponentIn_saddleLine :
    pathComponentIn {y : S | y.2 = 1 + I} ⟨1, 1 + I⟩ = {y | y.2 = 1 + I} := by
  refine Subset.antisymm pathComponentIn_subset fun y hy ↦ ?_
  have hP : IsPathConnected (range fun b : ℝ ↦ (⟨b, 1 + I⟩ : S)) :=
    isPathConnected_range (continuous_mkS.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ ↦ (1 + I : ℂ))))
  obtain ⟨b, w⟩ := y
  change w = 1 + I at hy
  subst hy
  refine (hP.joinedIn _ ⟨1, rfl⟩ _ ⟨b, rfl⟩).mono ?_
  rintro _ ⟨c, rfl⟩
  rfl

/-- The once-broken flow-line of the saddle field over `b = 1`, from `2 + i` into the saddle
locus `{w = 1 + i}` and out to `1 + 2i`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.6, p. 23 (broken flow-lines through a critical locus). -/
def brokenSaddle : BrokenFlowLine ξSaddle (⟨1, 2 + I⟩ : S) ⟨1, 1 + 2 * I⟩ 1 where
  curve := ![γStable, γUnstable]
  locus := fun _ ↦ {x | x.2 = 1 + I}
  one_le := le_rfl
  ne h := by
    have : (2 + I : ℂ).re = (1 + 2 * I : ℂ).re := congrArg (fun x : S ↦ x.2.re) h
    norm_num at this
  regular := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Complex.re h
      simp [ξSaddle] at this
      norm_num at this
    · have := congrArg Complex.im h
      simp [ξSaddle] at this
      norm_num at this
  integral := by
    intro i
    fin_cases i
    · intro t _
      have h₁ : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-t)) t :=
        ((hasDerivAt_neg' t).exp.const_add 1).congr_deriv (mul_neg_one _)
      refine (h₁.ofReal_comp.add_const I).hasDerivWithinAt.congr_deriv ?_
      apply Complex.ext <;> simp [ξSaddle, γStable, fiberPoint, -Complex.ofReal_exp]
    · intro t _
      have h₂ : HasDerivAt (fun t ↦ 1 + Real.exp t) (Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_add 1
      refine ((h₂.ofReal_comp.mul_const I).const_add 1).hasDerivWithinAt.congr_deriv ?_
      apply Complex.ext <;> simp [ξSaddle, γUnstable, fiberPoint, -Complex.ofReal_exp]
  start := by
    show (⟨1, γStable 0⟩ : S) = ⟨1, 2 + I⟩
    congr 1
    apply Complex.ext <;> norm_num [γStable]
  finish := by
    show (⟨1, γUnstable 0⟩ : S) = ⟨1, 1 + 2 * I⟩
    congr 1
    apply Complex.ext <;> norm_num [γUnstable]
  locus_mem _ := by
    refine ⟨⟨1, 1 + I⟩, (ξSaddle_eq_zero_iff _).2 rfl, ?_⟩
    rw [Set.ext ξSaddle_eq_zero_iff, pathComponentIn_saddleLine]
  locus_injective := Function.injective_of_subsingleton _
  limit := by
    intro i
    fin_cases i
    refine ⟨⟨1, 1 + I⟩, rfl, ?_, ?_⟩
    · refine tendsto_mkS 1 (γ := γStable) ?_
      have h : Tendsto γStable atTop (𝓝 (((1 + 0 : ℝ) : ℂ) + I)) :=
        ((continuous_ofReal.tendsto _).comp
          (Real.tendsto_exp_neg_atTop_nhds_zero.const_add 1)).add_const I
      rwa [add_zero, ofReal_one] at h
    · refine tendsto_mkS 1 (γ := γUnstable) ?_
      have h : Tendsto γUnstable atBot (𝓝 (1 + ((1 + 0 : ℝ) : ℂ) * I)) :=
        (((continuous_ofReal.tendsto _).comp
          (Real.tendsto_exp_atBot.const_add 1)).mul_const I).const_add 1
      rwa [add_zero, ofReal_one, one_mul] at h

/-- The saddle field has a once-broken flow-line from `2 + i` to `1 + 2i` over `b = 1`. -/
theorem brokenFlowLine_saddle :
    Nonempty (BrokenFlowLine ξSaddle (⟨1, 2 + I⟩ : S) ⟨1, 1 + 2 * I⟩ 1) :=
  ⟨brokenSaddle⟩

end HT.Witnesses.Geometry.Manifold.MorseTheory.Compactification
