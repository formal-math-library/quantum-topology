/-
The normal forms on the triangle as maps of the Banach spaces of the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleSpaces
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator

/-!
# The maps of the normal forms on the triangle

The normal form of a potential is the operator of the fields `i` and `S`.  Multiplied by the scale
of the strip without the origin, its term of order zero is bounded, so the normal form is given by
a bounded map from `W^{1,4}` to `L⁴`, which depends continuously on the potential in the weighted
sup norm.

## Main definitions

* `FarFloer.Signs.triangleModelMap`: the map of a potential.

## Main results

* `FarFloer.Signs.IsTrianglePotential.isTriangleField`: a potential gives coefficient fields.
* `FarFloer.Signs.coeFn_triangleModelMap`: the values of the map.
* `FarFloer.Signs.continuousOn_triangleModelMap`: continuity in the potential.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open FloerAnalysis.Transverse (endMap)
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The field of order zero of a potential at the middle corner is the potential read there. -/
theorem cornerField_mulI (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    cornerField (fun _ => Gauge.mulI d) S = cornerPotential S :=
  rfl

/-- The normal form is the operator of the fields `i` and `S`. -/
theorem triangleFieldOperator_mulI (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    triangleFieldOperator (fun _ => Gauge.mulI d) S = triangleModelOperator S :=
  rfl

/-- The structure `i` is uniformly totally real. -/
theorem norm_le_coordIm_mulI (v : Fin d → ℂ) :
    ‖v‖ ≤ ‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (Gauge.mulI d v)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  have h1 : |(v k).im| ≤ ‖TorusChart.coordIm d v‖ := norm_le_pi_norm (TorusChart.coordIm d v) k
  have h2 : |(v k).re| ≤ ‖TorusChart.coordIm d (Gauge.mulI d v)‖ := by
    simpa [TorusChart.coordIm] using norm_le_pi_norm (TorusChart.coordIm d (Gauge.mulI d v)) k
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- A potential gives coefficient fields with bounded derivatives at the three ends. -/
theorem IsTrianglePotential.isTriangleField (hS : IsTrianglePotential a b c S) :
    IsTriangleField (fun _ => Gauge.mulI d) S := by
  have hconst : ∀ (σ : ℤˣ) (T : ℝ),
      HasBoundedDerivs ((fun _ : ℝ × ℝ => Gauge.mulI d) ∘ endMap σ) T := fun σ T =>
    ⟨contDiffOn_const, fun n => by
      rcases n with _ | n
      · exact ⟨‖Gauge.mulI d‖, fun p _ => by simp [norm_iteratedFDerivWithin_zero]⟩
      · exact ⟨0, fun p _ => by simp [Function.comp_def, iteratedFDerivWithin_succ_const]⟩⟩
  refine ⟨contDiffOn_const, hS.contDiffOn, fun x _ v => by simp [smul_smul],
    ⟨1, fun x _ _ v => by simpa using norm_le_coordIm_mulI v⟩, fun σ => ?_, ?_⟩
  · have h : ConvergesAtEnd S (fun _ => diagI (if σ = 1 then c else a)) σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using hS.right
      · simpa using hS.left
    obtain ⟨T, -, -, -, -, -, -, hb, -⟩ := (endLimit_of_convergesAtEnd
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip σ)) contDiffOn_const h).exists_bounds_ge 0
    exact ⟨T, hconst σ T, hb⟩
  · obtain ⟨T, -, -, -, -, -, -, hb, -⟩ := (endLimit_of_convergesAtEnd
      ((contDiffOn_cornerPotential hS.contDiffOn).mono endRegion_subset_corner) contDiffOn_const
      hS.corner).exists_bounds_ge 0
    exact ⟨T, hconst (-1) T, by rwa [cornerField_mulI]⟩

/-- A field that is bounded after multiplication by the weight is bounded, up to one factor,
after multiplication by the scale. -/
theorem exists_scale_smul_le : ∃ M, 0 ≤ M ∧ ∀ (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (C : ℝ)
    (x : ℝ × ℝ), x ∈ triangleStrip → ‖triangleWeight x • B x‖ ≤ C →
      ‖Punctured.scale ({0} : Finset ℝ) x • B x‖ ≤ M * C := by
  obtain ⟨M, hM⟩ := exists_scaleRatio_le
  refine ⟨max M 0, le_max_right _ _, fun B C x hx hC => ?_⟩
  have hρ := triangleWeight_pos hx.2
  rw [show Punctured.scale ({0} : Finset ℝ) x = scaleRatio x * triangleWeight x by
      rw [scaleRatio, div_mul_cancel₀ _ hρ.ne'],
    ← smul_smul, norm_smul, Real.norm_of_nonneg (scaleRatio_pos hx).le]
  exact mul_le_mul ((hM x hx).trans (le_max_left _ _)) hC (norm_nonneg _) (le_max_right _ _)

/-- The interior of the strip lies in the triangle. -/
theorem interior_strip_subset_triangleStrip : interior strip ⊆ triangleStrip :=
  Punctured.interior_strip_eq_openStrip ▸ openStrip_subset_triangleStrip

/-- The potential times the scale is a term of order zero of the strip without the origin. -/
theorem IsTrianglePotential.isPuncturedTerm (hS : IsTrianglePotential a b c S) :
    Punctured.IsPuncturedTerm fun x => Punctured.scale ({0} : Finset ℝ) x • S x := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨M, -, hM⟩ := exists_scale_smul_le (d := d)
  refine ⟨?_, M * C, fun x hx => hM S C x (interior_strip_subset_triangleStrip hx)
    (hC x (interior_strip_subset_triangleStrip hx))⟩
  have h1 : ContinuousOn (fun x => scaleRatio x * triangleWeight x) triangleStrip :=
    continuousOn_scaleRatio.mul fun x hx =>
      (contDiffAt_triangleWeight hx.2).continuousAt.continuousWithinAt
  refine ((h1.congr fun x hx => ?_).smul hS.contDiffOn.continuousOn).mono
    interior_strip_subset_triangleStrip
  rw [scaleRatio, div_mul_cancel₀ _ (triangleWeight_pos hx.2).ne']

/-- The sections of class `W^{1,4}` of the triangle. -/
abbrev TriangleW (d : ℕ) : Type := ↥(Punctured.PuncturedSections d isSpaced_zero 4)

/-- The right-hand sides of class `L⁴` of the triangle. -/
abbrev TriangleE (d : ℕ) : Type := ↥(Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ)))

variable (d) in
open Classical in
/-- The map of the normal form with the potential `S`, zero unless the scale times `S` is a term
of order zero. -/
def triangleModelMap (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    TriangleW d →L[ℝ] TriangleE d :=
  if h : Punctured.IsPuncturedTerm fun x => Punctured.scale ({0} : Finset ℝ) x • S x then
    Punctured.puncturedOperator h isSpaced_zero
  else 0

/-- The map of a potential is the operator of its term. -/
theorem triangleModelMap_eq
    (h : Punctured.IsPuncturedTerm fun x => Punctured.scale ({0} : Finset ℝ) x • S x) :
    triangleModelMap d S = Punctured.puncturedOperator h isSpaced_zero :=
  dif_pos h

/-- **The values of the map of a potential.** -/
theorem coeFn_triangleModelMap (hS : IsTrianglePotential a b c S) (η : TriangleW d) :
    triangleModelMap d S η =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x =>
      ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
        (puncturedMeasure ({0} : Finset ℝ))) x).2.1 +
        Gauge.mulI d ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
          (puncturedMeasure ({0} : Finset ℝ))) x).2.2 +
          Punctured.scale ({0} : Finset ℝ) x •
            S x ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
              (puncturedMeasure ({0} : Finset ℝ))) x).1 := by
  rw [triangleModelMap_eq hS.isPuncturedTerm]
  filter_upwards [Punctured.coeFn_puncturedOperator hS.isPuncturedTerm isSpaced_zero η] with x hx
  simpa using hx

/-- **Continuity.** The map depends continuously on a family of potentials that is continuous in
the weighted sup norm. -/
theorem continuousOn_triangleModelMap {P : Type*} [TopologicalSpace P] {K : Set P}
    {S : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ∀ τ ∈ K, IsTrianglePotential a b c (S τ)) (hc : IsTriangleSupContinuous S K) :
    ContinuousOn (fun τ => triangleModelMap d (S τ)) K := by
  obtain ⟨M, hM0, hM⟩ := exists_scale_smul_le (d := d)
  intro τ₀ hτ₀
  refine (Metric.tendsto_nhds (α := TriangleW d →L[ℝ] TriangleE d)).2 fun ε hε => ?_
  filter_upwards [hc τ₀ hτ₀ (ε / (2 * (M + 1))) (by positivity), self_mem_nhdsWithin] with τ hτ hτK
  refine lt_of_le_of_lt ((dist_eq_norm (triangleModelMap d (S τ))
    (triangleModelMap d (S τ₀))).trans_le <|
      ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun η => ?_) (half_lt_self hε)
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (triangleModelMap d (S τ) η) (triangleModelMap d (S τ₀) η),
    coeFn_triangleModelMap (hS τ hτK) η, coeFn_triangleModelMap (hS τ₀ hτ₀) η,
    ae_mem_openStrip] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_left_eq_sub, ← smul_sub, ← sub_apply, ← smul_apply]
  have hx' := openStrip_subset_triangleStrip hx
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul ?_ (norm_fst_le _) (norm_nonneg _)
    (half_pos hε).le)
  refine (hM (fun p => S τ p - S τ₀ p) _ x hx' (hτ x hx')).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

end FarFloer.Signs
