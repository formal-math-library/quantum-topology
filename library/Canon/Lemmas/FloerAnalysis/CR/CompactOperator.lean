/-
Terms of order zero that decay at the ends are compact perturbations.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactMultiplication
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.FloerAnalysis.CR.Space

/-!
# Compact perturbations of Cauchy-Riemann operators

If the representatives of sections are bounded and equicontinuous by the norm, then a term of
order zero that tends to zero at both ends is compact from sections to `L^p`; so two
Cauchy-Riemann operators whose terms of order zero agree at the ends are Fredholm together, with
the same index.

## Main results

* `FloerAnalysis.CR.isCompactOperator_zeroOrder`: the compactness.
* `FloerAnalysis.CR.isFredholm_index_eq_of_sub_tendsto`: the comparison of the two operators.
-/

open scoped ENNReal Topology
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- The representatives of sections are bounded and equicontinuous by the norm: the form in which
the embedding of `W^{1,p}` in the continuous maps, `2 < p`, is used. -/
def HasEquicontinuousReps (F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  (∃ C : ℝ, ∀ ξ : stripBoundarySpace F₀ F₁ p, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖rep ξ x‖ ≤
      C * ‖ξ‖) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ ξ : stripBoundarySpace F₀ F₁ p, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ∀
      y ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
      dist x y < δ → ‖rep ξ x - rep ξ y‖ ≤ ε * ‖ξ‖

/-- The map `ξ ↦ A ξ` from sections to `L^p`. -/
def zeroOrder (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    stripBoundarySpace F₀ F₁ p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) :=
  (coeffMap fun x => (A x).comp
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).comp
    (stripBoundarySpace F₀ F₁ p).subtypeL

/-- The map `ξ ↦ A ξ` is pointwise multiplication of the representative. -/
theorem zeroOrder_ae_eq {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A
    (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C) (ξ : stripBoundarySpace F₀ F₁
      p) :
    ⇑(zeroOrder A ξ) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => A x (rep ξ x)
      := by
  have hc : ContinuousOn (fun x => (A x).comp
      (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    hA.clm_comp continuousOn_const
  have hcb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖(A x).comp
      (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))‖ ≤ C := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨_, fun x hx => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _))⟩
  filter_upwards [coeffMap_ae_eq hc hcb (jet ξ), rep_ae_eq ξ] with x h₁ h₂
  rw [show zeroOrder A ξ = coeffMap (fun y => (A y).comp
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) (jet ξ) from rfl, h₁,
    ← h₂]
  rfl

/-- A window `[0, 1] × [-R, R]` is a totally bounded, measurable part of the strip, of finite
measure. -/
theorem window_props (R : ℝ) :
    Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ⊆ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ MeasurableSet
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      TotallyBounded (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ∧
      (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
        (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) ≠ ⊤ :=
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  ⟨prod_mono le_rfl (subset_univ _), hK.isClosed.measurableSet, hK.totallyBounded,
    ((Measure.restrict_le_self _).trans_lt hK.measure_lt_top).ne⟩

/-- A continuous bounded term of order zero that tends to zero at both ends is a compact map from
sections to `L^p`. -/
theorem isCompactOperator_zeroOrder (hrep : HasEquicontinuousReps F₀ F₁ p)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : ContinuousOn A
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ |x.2| → ‖A x‖ ≤
      ε) :
    IsCompactOperator (zeroOrder (F₀ := F₀) (F₁ := F₁) (p := p) A) := by
  obtain ⟨⟨C, hC⟩, hequi⟩ := hrep
  obtain ⟨M, hM⟩ := hb
  have hT := fun ξ : stripBoundarySpace F₀ F₁ p => zeroOrder_ae_eq hA ⟨M, hM⟩ ξ
  have hsup : ∀ ξ : stripBoundarySpace F₀ F₁ p, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖rep ξ x‖
      ≤ max C 1 * ‖ξ‖ :=
    fun ξ x hx => (hC ξ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hm := fun ξ : stripBoundarySpace F₀ F₁ p =>
    aestronglyMeasurable_strip (continuousOn_rep ξ)
  have hLp : ∀ ξ : stripBoundarySpace F₀ F₁ p,
      eLpNorm (rep ξ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) ≤ ENNReal.ofReal (max
        C 1 * ‖ξ‖) := fun ξ =>
    (eLpNorm_rep_le ξ).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)))
  have htail : ∀ ε > 0, ∃ K ⊆ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), MeasurableSet K ∧ TotallyBounded
      K ∧
      (volume : Measure (ℝ × ℝ)).restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) K ≠ ⊤ ∧ ∀ z ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), z ∉ K → ‖A z‖ ≤ ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := h0 ε hε
    obtain ⟨h₁, h₂, h₃, h₄⟩ := window_props R
    refine ⟨_, h₁, h₂, h₃, h₄, fun x hx hxK => hR x hx ?_⟩
    by_contra! hlt
    exact hxK ⟨hx.1, abs_le.1 hlt.le⟩
  have h := isCompactOperator_of_equicontinuous_rep (α := ℝ × ℝ)
    (X := stripBoundarySpace F₀ F₁ p) (E := Fin d → ℂ) (F := Fin d → ℂ)
    (μ := volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (p := p) (zeroOrder A) rep A
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) M (max C 1)
  exact h (aestronglyMeasurable_strip hA) hM ae_mem_strip hT hsup hm hLp hequi htail

/-- The difference of two Cauchy-Riemann operators is the difference of their terms of order
zero. -/
theorem crOperator_eq_add_zeroOrder {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hAb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C)
    (hB : ContinuousOn B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hBb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖B x‖ ≤ C) :
    crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A =
      crOperator B + zeroOrder fun x => A x - B x := by
  have hsb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x - B x‖ ≤ C := by
    obtain ⟨a, ha⟩ := hAb
    obtain ⟨b, hb⟩ := hBb
    exact ⟨a + b, fun x hx => (norm_sub_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩
  have hsub : ContinuousOn (fun x => A x - B x) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := hA.sub hB
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  change ⇑(crOperator A ξ) =ᵐ[_]
    ⇑((crOperator B ξ + zeroOrder (fun x => A x - B x) ξ :
      Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))))
  filter_upwards [isCauchyRiemannOperator_crOperator hA hAb ξ,
    isCauchyRiemannOperator_crOperator hB hBb ξ, zeroOrder_ae_eq hsub hsb ξ,
    Lp.coeFn_add (crOperator B ξ) (zeroOrder (fun x => A x - B x) ξ), rep_ae_eq ξ]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₄, Pi.add_apply, h₁, h₂, h₃, ← h₅, sub_apply]
  abel

/-- Two Cauchy-Riemann operators whose continuous bounded terms of order zero differ by one that
tends to zero at both ends: if one is Fredholm, so is the other, with the same index. -/
theorem isFredholm_index_eq_of_sub_tendsto
    [CompleteSpace (stripBoundarySpace F₀ F₁ p)] (hrep : HasEquicontinuousReps F₀ F₁ p)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hAb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ C)
    (hB : ContinuousOn B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hBb : ∃ C, ∀ x ∈
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖B x‖ ≤ C)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ |x.2| → ‖A x - B
      x‖ ≤ ε)
    (hF : (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) B).IsFredholm) :
    (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A).IsFredholm ∧
      (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) A).toLinearMap.index =
        (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) B).toLinearMap.index := by
  have hsb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x - B x‖ ≤ C := by
    obtain ⟨a, ha⟩ := hAb
    obtain ⟨b, hb⟩ := hBb
    exact ⟨a + b, fun x hx => (norm_sub_le _ _).trans (add_le_add (ha x hx) (hb x hx))⟩
  rw [crOperator_eq_add_zeroOrder hA hAb hB hBb]
  exact isFredholm_add_compact hF (isCompactOperator_zeroOrder hrep (hA.sub hB) hsb h0)

end FloerAnalysis.CR
