/-
Families of endomorphisms over a parameter space, carried by a diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Pullback
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# Pullback of families over a parameter space

Let `D` be a subset of a space of parameters, `r` a smooth map of `D` into itself, `c` a number
and `Φ` a diffeomorphism.  If `dΦ ∘ J_z = c • J'_{r z} ∘ dΦ` for `z` in `D`, then in charts the
coefficients of `J` are smooth where those of `J'` are.  This covers families over the strip and
over the triangle, carried along, reversed and negated.

## Main results

* `FloerAnalysis.FamilyPullback.contDiffOn_coeff`: smoothness is carried along.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport Set Filter

noncomputable section

namespace FloerAnalysis.FamilyPullback

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace X'] [ChartedSpace E X']

/-- The coefficients in the chart at `x₀` of a family over a parameter space. -/
abbrev coeff (J : P → EndomorphismField 𝓘(ℝ, E) X) (x₀ : X) : P × E → E →L[ℝ] E :=
  fun a => coefficients (fun _ => J a.1) x₀ (0, a.2)

/-- The coefficients of a multiple. -/
theorem coefficients_smul (c : ℝ) (A : EndomorphismField 𝓘(ℝ, E) X) (x₀ : X) (p : ℝ × E) :
    coefficients (fun _ x => c • A x) x₀ p = c • coefficients (fun _ => A) x₀ p :=
  (show ∀ L B M : E →L[ℝ] E, L.comp ((c • B).comp M) = c • L.comp (B.comp M) from
    fun L B M => by ext v; simp) _ _ _

variable [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X'] {D : Set P} {r : P → P} {c : ℝ}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X'}

/-- The chart change of a coefficient. -/
def chartChange (Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X') (c : ℝ) (x₀ : X) (x₁ : X') (y : E) :
    (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  c • (ContinuousLinearMap.compL ℝ E E E
      (fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ y))).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (chartMap Φ x₀ x₁) y))

omit [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ X'] in
/-- The image point lies in the domain of the inverse. -/
theorem chartMap_mem {x₀ : X} {x₁ : X'} {y : E} (hy : y ∈ chartMapDomain (E := E) Φ x₀ x₁) :
    chartMap Φ x₀ x₁ y ∈ chartMapDomain (E := E) Φ.symm x₁ x₀ := by
  refine ⟨(extChartAt 𝓘(ℝ, E) x₁).map_source (by rw [extChartAt_source]; exact hy.2), ?_⟩
  simp only [mem_preimage, Function.comp_apply, chartMap]
  rw [(extChartAt 𝓘(ℝ, E) x₁).left_inv (by rw [extChartAt_source]; exact hy.2),
    Φ.symm_apply_apply, ← extChartAt_source 𝓘(ℝ, E) x₀]
  exact (extChartAt 𝓘(ℝ, E) x₀).map_target hy.1

/-- The chart change is smooth. -/
theorem contDiffOn_chartChange (c : ℝ) (x₀ : X) (x₁ : X') :
    ContDiffOn ℝ ∞ (chartChange Φ c x₀ x₁) (chartMapDomain (E := E) Φ x₀ x₁) := by
  have hA : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (chartMap Φ.symm x₁ x₀) (chartMap Φ x₀ x₁ y))
      (chartMapDomain (E := E) Φ x₀ x₁) :=
    ((contDiffOn_chartMap Φ.symm.contMDiff x₁ x₀).fderiv_of_isOpen
      (isOpen_chartMapDomain Φ.symm.continuous x₁ x₀) (m := ∞) le_rfl).comp
      (contDiffOn_chartMap Φ.contMDiff x₀ x₁) fun y hy => chartMap_mem hy
  have hB := (contDiffOn_chartMap (E := E) Φ.contMDiff x₀ x₁).fderiv_of_isOpen
    (isOpen_chartMapDomain Φ.continuous x₀ x₁) (m := ∞) le_rfl
  exact (((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA).clm_comp
    ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hB)).const_smul c

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The coefficients of `J` through those of `J'`. -/
theorem coeff_eq {J : P → EndomorphismField 𝓘(ℝ, E) X} {J' : P → EndomorphismField 𝓘(ℝ, E) X'}
    (h : ∀ z ∈ D, Intertwines Φ (fun _ => J z) (fun _ x => c • J' (r z) x)) {x₀ : X} {x₁ : X'}
    {q : P × E} (hq : q ∈ D ×ˢ chartMapDomain (E := E) Φ x₀ x₁) :
    coeff J x₀ q = chartChange Φ c x₀ x₁ q.2 (coeff J' x₁ (r q.1, chartMap Φ x₀ x₁ q.2)) := by
  rw [coeff, coefficients_of_intertwines (h q.1 hq.1) hq.2 (0 : ℝ), coefficients_smul]
  simp only [chartChange, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]

variable (hr : ContDiff ℝ ∞ r) (hrD : MapsTo r D D)
include hr hrD

omit [IsManifold 𝓘(ℝ, E) ∞ X'] in
/-- The change of parameters and of coordinates is smooth and lands in the domain. -/
theorem contDiffOn_change (x₀ : X) (x₁ : X') [IsManifold 𝓘(ℝ, E) ∞ X'] :
    ContDiffOn ℝ ∞ (fun q : P × E => (r q.1, chartMap Φ x₀ x₁ q.2))
        (D ×ˢ chartMapDomain (E := E) Φ x₀ x₁) ∧
      MapsTo (fun q : P × E => (r q.1, chartMap Φ x₀ x₁ q.2))
        (D ×ˢ chartMapDomain (E := E) Φ x₀ x₁) (D ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target) :=
  ⟨(hr.comp contDiff_fst).contDiffOn.prodMk
    ((contDiffOn_chartMap Φ.contMDiff x₀ x₁).comp contDiff_snd.contDiffOn fun _ hq => hq.2),
    fun _ hq => ⟨hrD hq.1, (chartMap_mem hq.2).1⟩⟩

/-- **Smoothness is carried along.** -/
theorem contDiffOn_coeff {J : P → EndomorphismField 𝓘(ℝ, E) X}
    {J' : P → EndomorphismField 𝓘(ℝ, E) X'}
    (h : ∀ z ∈ D, Intertwines Φ (fun _ => J z) (fun _ x => c • J' (r z) x))
    (hJ' : ∀ x₁, ContDiffOn ℝ ∞ (coeff J' x₁) (D ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) (x₀ : X) :
    ContDiffOn ℝ ∞ (coeff J x₀) (D ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) := by
  refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
  set x₁ : X' := Φ ((extChartAt 𝓘(ℝ, E) x₀).symm q.2)
  set T := chartMapDomain (E := E) Φ x₀ x₁ with hT
  refine ⟨univ ×ˢ T, isOpen_univ.prod (isOpen_chartMapDomain Φ.continuous x₀ x₁),
    ⟨mem_univ _, hq.2, mem_chart_source E x₁⟩, ?_⟩
  rw [prod_inter_prod, inter_univ, inter_eq_right.2 (show T ⊆ _ from inter_subset_left)]
  obtain ⟨hH, hHt⟩ := contDiffOn_change hr hrD (Φ := Φ) x₀ x₁
  exact (((contDiffOn_chartChange c x₀ x₁).comp contDiff_snd.contDiffOn fun _ hp => hp.2).clm_apply
    ((hJ' x₁).comp hH hHt)).congr fun p hp => coeff_eq h hp

end FloerAnalysis.FamilyPullback
