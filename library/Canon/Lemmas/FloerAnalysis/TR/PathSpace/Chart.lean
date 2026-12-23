/-
Coefficients of families of endomorphisms of the tangent spaces in two charts.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Coefficients of paths of endomorphisms in two charts

In the chart at `x₁`, the coefficients of a path of endomorphisms are those of the chart at `x₀`
conjugated by the derivative of the change of coordinates.  So convergence of all derivatives on
compact sets in one chart gives it in another, and the values of a path are
recovered from its coefficients.

## Main results

* `FloerAnalysis.PathSpace.coefficients_change`: the change of chart.
* `FloerAnalysis.PathSpace.exists_bound_iteratedFDerivWithin_change`: the derivatives after a
  change of chart are bounded by those before it.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis.PathSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

variable (E) in
/-- Families of endomorphisms of the tangent spaces of `X`, a manifold modelled on `E`. -/
abbrev Family (X : Type*) [TopologicalSpace X] [ChartedSpace E X] : Type _ :=
  EndomorphismPath 𝓘(ℝ, E) X

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The derivative of a chart after that of its inverse, as maps of the model space. -/
theorem mfderiv_chart_symm_apply (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
          ((extChartAt 𝓘(ℝ, E) x₀).symm y) v) = v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  exact ContinuousLinearMap.ext_iff.1 h v

/-- The derivative of the inverse of a chart after that of the chart, as maps of the model
space. -/
theorem mfderiv_chart_apply_symm (x₀ : X) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y v) = v := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
  exact ContinuousLinearMap.ext_iff.1 h v

/-- The value of a path at a point of a chart, from its coefficients. -/
theorem apply_eq_coefficients (J : Family E X) (s : ℝ) {x₀ x : X}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    (J s x : E →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ x) :
        E →L[ℝ] E).comp ((coefficients J x₀ (s, extChartAt 𝓘(ℝ, E) x₀ x)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x : E →L[ℝ] E)) := by
  have hy := (extChartAt 𝓘(ℝ, E) x₀).map_source hx
  have h1 := mfderiv_chart_symm_apply x₀ hy
  rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx] at h1
  have hsymm := (extChartAt 𝓘(ℝ, E) x₀).left_inv hx
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [coefficients]
  generalize extChartAt 𝓘(ℝ, E) x₀ x = y at hsymm h1 ⊢
  subst hsymm
  exact ((congrArg (fun w => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₀).symm y)
      (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y) w))) (h1 v)).trans (h1 _)).symm

variable (E) in
/-- The domain of the change of coordinates from the chart at `x₁` to the chart at `x₀`. -/
def changeDomain (x₁ x₀ : X) : Set E :=
  (extChartAt 𝓘(ℝ, E) x₁).target ∩
    (extChartAt 𝓘(ℝ, E) x₁).symm ⁻¹' (extChartAt 𝓘(ℝ, E) x₀).source

/-- The change of coordinates from the chart at `x₁` to the chart at `x₀`. -/
noncomputable def change (x₁ x₀ : X) : E → E :=
  extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x₁).symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The domain of a change of coordinates is open. -/
theorem isOpen_changeDomain (x₁ x₀ : X) : IsOpen (changeDomain E x₁ x₀) :=
  (continuousOn_extChartAt_symm x₁).isOpen_inter_preimage (isOpen_extChartAt_target x₁)
    (isOpen_extChartAt_source x₀)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A change of coordinates maps its domain into that of the opposite one. -/
theorem change_mem {x₁ x₀ : X} {y : E} (hy : y ∈ changeDomain E x₁ x₀) :
    change x₁ x₀ y ∈ changeDomain E x₀ x₁ := by
  refine ⟨(extChartAt 𝓘(ℝ, E) x₀).map_source hy.2, ?_⟩
  rw [mem_preimage, change, Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy.2]
  exact (extChartAt 𝓘(ℝ, E) x₁).map_target hy.1

/-- A change of coordinates is smooth. -/
theorem contDiffOn_change (x₁ x₀ : X) :
    ContDiffOn ℝ ∞ (change (E := E) x₁ x₀) (changeDomain E x₁ x₀) :=
  contDiffOn_ext_coord_change x₀ x₁

/-- The derivative of a change of coordinates is the composite of the derivatives of the charts. -/
theorem fderiv_change {x₁ x₀ : X} {y : E} (hy : y ∈ changeDomain E x₁ x₀) (v : E) :
    fderiv ℝ (change x₁ x₀) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) ((extChartAt 𝓘(ℝ, E) x₁).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm y v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
      ((extChartAt 𝓘(ℝ, E) x₁).symm y) := by
    refine mdifferentiableAt_extChartAt ?_
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]
    exact hy.2
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁).symm y := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hy.1
    rwa [modelWithCornersSelf_coe, Set.range_id, mdifferentiableWithinAt_univ] at h
  have h3 := mfderiv_comp y h1 h2
  rw [mfderiv_eq_fderiv] at h3
  exact ContinuousLinearMap.ext_iff.1 h3 v

/-- Conjugation by the derivatives of the two changes of coordinates between two charts. -/
noncomputable def conjugation (x₁ x₀ : X) (y : E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (change x₀ x₁) (change x₁ x₀ y))).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip (fderiv ℝ (change x₁ x₀) y))

/-- The conjugation depends smoothly on the point. -/
theorem contDiffOn_conjugation (x₁ x₀ : X) :
    ContDiffOn ℝ ∞ (conjugation (E := E) x₁ x₀) (changeDomain E x₁ x₀) := by
  have hd : ∀ a b : X, ContDiffOn ℝ ∞ (fderiv ℝ (change (E := E) a b)) (changeDomain E a b) :=
    fun a b => (contDiffOn_change a b).fderiv_of_isOpen (isOpen_changeDomain a b) (by simp)
  exact ((ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn
      ((hd x₀ x₁).comp (contDiffOn_change x₁ x₀) fun y hy => change_mem hy)).clm_comp
    ((ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn (hd x₁ x₀))

/-- **Change of chart.**  The coefficients in the chart at `x₁` are the conjugates of the
coefficients in the chart at `x₀`. -/
theorem coefficients_change (J : Family E X) {x₁ x₀ : X} (s : ℝ) {y : E}
    (hy : y ∈ changeDomain E x₁ x₀) :
    coefficients J x₁ (s, y) = conjugation x₁ x₀ y (coefficients J x₀ (s, change x₁ x₀ y)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  show _ = fderiv ℝ (change x₀ x₁) (change x₁ x₀ y)
    (coefficients J x₀ (s, change x₁ x₀ y) (fderiv ℝ (change x₁ x₀) y v))
  rw [fderiv_change (change_mem hy), fderiv_change hy]
  have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (change x₁ x₀ y) = (extChartAt 𝓘(ℝ, E) x₁).symm y :=
    (extChartAt 𝓘(ℝ, E) x₀).left_inv hy.2
  have h := apply_eq_coefficients J s (x₀ := x₀) hy.2
  rw [hs]
  simp only [coefficients] at h ⊢
  erw [h]
  rfl

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- After composition with a smooth map and application of a smooth family of linear maps, the
derivatives of order at most `k` on a compact set are bounded by those before. -/
theorem exists_bound_iteratedFDerivWithin_clm_comp {D F G G' : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {u : Set D} {t : Set F}
    (huu : UniqueDiffOn ℝ u) (htu : UniqueDiffOn ℝ t) {f : D → F} {Λ : D → G →L[ℝ] G'}
    (hf : ContDiffOn ℝ ∞ f u) (hΛ : ContDiffOn ℝ ∞ Λ u) (hmaps : MapsTo f u t) {K : Set D}
    (hK : IsCompact K) (hKs : K ⊆ u) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : F → G, ContDiffOn ℝ ∞ H t → ∀ p ∈ K, ∀ η : ℝ,
      (∀ j ≤ k, ‖iteratedFDerivWithin ℝ j H t (f p)‖ ≤ η) →
        ‖iteratedFDerivWithin ℝ k (fun q => Λ q (H (f q))) u p‖ ≤ C * η := by
  choose a ha using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) huu).mono hKs)
  choose b hb using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hΛ.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top) huu).mono hKs)
  set M : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), |a i| with hM
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hai : ∀ i ≤ k, a i ≤ M := fun i hi =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (le_add_of_nonneg_left zero_le_one))
  refine ⟨‖ContinuousLinearMap.id ℝ (G →L[ℝ] G')‖ *
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * |b i| * ((k - i).factorial * M ^ (k - i)),
    by positivity, fun H hH p hp η hη => ?_⟩
  have hcomp : ∀ j ≤ k, ‖iteratedFDerivWithin ℝ j (H ∘ f) u p‖ ≤ j.factorial * η * M ^ j :=
    fun j hj => norm_iteratedFDerivWithin_comp_le hH hf (by exact_mod_cast le_top) htu huu hmaps
      (hKs hp) (fun i hi => hη i (hi.trans hj))
      (fun i h1 hi => ((ha i p hp).trans (hai i (hi.trans hj))).trans
        (le_self_pow₀ hM1 (Nat.one_le_iff_ne_zero.1 h1)))
  refine ((ContinuousLinearMap.id ℝ (G →L[ℝ] G')).norm_iteratedFDerivWithin_le_of_bilinear hΛ
    (hH.comp hf hmaps) huu (hKs hp) (n := k) (by exact_mod_cast le_top)).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (norm_nonneg _)
  have hbb := mul_le_mul ((hb i p hp).trans (le_abs_self _)) (hcomp (k - i) (Nat.sub_le _ _))
    (norm_nonneg _) (abs_nonneg _)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hbb (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  ring

/-- After a change of chart, the derivatives of order at most `k` of coefficients on a compact
set are bounded by those before it on its image. -/
theorem exists_bound_iteratedFDerivWithin_change (x₁ x₀ : X) {K : Set (ℝ × E)} (hK : IsCompact K)
    (hKs : K ⊆ Icc (0 : ℝ) 1 ×ˢ changeDomain E x₁ x₀) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ × E → E →L[ℝ] E,
      ContDiffOn ℝ ∞ H (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) →
      ∀ p ∈ K, ∀ η : ℝ, (∀ j ≤ k, ‖iteratedFDerivWithin ℝ j H
          (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target) (p.1, change x₁ x₀ p.2)‖ ≤ η) →
        ‖iteratedFDerivWithin ℝ k (fun q => conjugation x₁ x₀ q.2 (H (q.1, change x₁ x₀ q.2)))
          (Icc (0 : ℝ) 1 ×ˢ changeDomain E x₁ x₀) p‖ ≤ C * η :=
  exists_bound_iteratedFDerivWithin_clm_comp
    (f := fun q : ℝ × E => (q.1, change x₁ x₀ q.2))
    (Λ := fun q : ℝ × E => conjugation x₁ x₀ q.2)
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_changeDomain x₁ x₀).uniqueDiffOn)
    ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
    (contDiff_fst.contDiffOn.prodMk
      ((contDiffOn_change x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2))
    ((contDiffOn_conjugation x₁ x₀).comp contDiff_snd.contDiffOn fun _ hq => hq.2)
    (t := Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target)
    (fun _ hq => ⟨hq.1, (change_mem hq.2).1⟩) hK hKs k

end FloerAnalysis.PathSpace
