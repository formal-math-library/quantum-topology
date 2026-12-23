/-
The maps of the operators of two fields on the triangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.OperatorMap
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleRegularity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.WeightedOperator

/-!
# The maps of the operators of two fields on the triangle

The operator of two fields `A`, `B` is that of `i` and `B` plus the bounded difference `A - i`
applied to the derivative in time.  So it is given by a bounded map from `W^{1,4}` to `L⁴`, which
depends continuously on `A` in the sup norm and on `B` in the weighted one.

## Main definitions

* `FarFloer.Signs.triangleFieldMap`: the map of two fields.

## Main results

* `FarFloer.Signs.IsTriangleField.coeFn_triangleFieldMap`: its values.
* `FarFloer.Signs.IsTriangleField.realises_triangleFieldMap`: the realisation, if it is Fredholm.
* `FarFloer.Signs.exists_norm_triangleFieldMap_sub_le`: close fields have close maps.
* `FarFloer.Signs.continuousOn_triangleFieldMap`: continuity in the fields.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

variable (d) in
open Classical in
/-- The map of the operator of the fields `A` and `B`, zero unless `A - i` and the scale times
`B` are terms of order zero. -/
def triangleFieldMap (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    TriangleW d →L[ℝ] TriangleE d :=
  if h : Punctured.IsPuncturedTerm (fun x => A x - Gauge.mulI d) then
    triangleModelMap d B + Punctured.zeroPart h ∘L
      (((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))).compLpL 4
        (puncturedMeasure ({0} : Finset ℝ))) ∘L
      (Punctured.PuncturedSections d isSpaced_zero 4).subtypeL
  else 0

/-- Coefficient fields are bounded on the triangle, the second after multiplication by the
weight. -/
theorem IsTriangleField.exists_bound (h : IsTriangleField A B) :
    ∃ C, ∀ x ∈ triangleStrip, ‖A x‖ ≤ C ∧ ‖triangleWeight x • B x‖ ≤ C := by
  obtain ⟨CA, -, hCA⟩ := exists_bound_of_ends h.contDiffOn_lead.continuousOn
    (fun σ => (h.stripBounds σ).imp fun _ hT => hT.1) (h.cornerBounds.imp fun _ hT => hT.1)
  obtain ⟨T, -, hT⟩ := h.cornerBounds
  obtain ⟨T₁, -, h₁⟩ := h.stripBounds 1
  obtain ⟨T₂, -, h₂⟩ := h.stripBounds (-1)
  obtain ⟨C₁, hC₁⟩ := h₁.2 0
  obtain ⟨C₂, hC₂⟩ := h₂.2 0
  obtain ⟨C₃, hC₃⟩ := hT.2 0
  obtain ⟨l, -, hm, -⟩ := exists_endLimit_cornerFactor
  obtain ⟨T₄, -, C₄, -, hb₄, -⟩ := hm.exists_bounds
  obtain ⟨M, hM⟩ := hb₄.2 0
  obtain ⟨S, hS, hSs, hcases⟩ := triangle_cases (max (max T₁ T₂) (max (max T T₄) 0))
  have hρ : ContinuousOn triangleWeight triangleStrip := fun p hp =>
    (contDiffAt_triangleWeight hp.2).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn
    ((hρ.smul h.contDiffOn_zero.continuousOn).mono hSs)
  refine ⟨max CA (max D (max (max C₁ C₂) ((|M| + |M| * CA) * |C₃|))),
    fun x hx => ⟨(hCA x hx).trans (le_max_left _ _), le_trans ?_ (le_max_right _ _)⟩⟩
  have hle : ∀ p, triangleWeight p ≤ 1 := fun p => Real.sqrt_le_one.2 (by
    linarith [Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2))])
  rcases hcases x hx with hm' | ht | ⟨q, hq, hq0, hqT, rfl⟩
  · exact (hD x hm').trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ triangleWeight x from Real.sqrt_nonneg _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hle x)).trans ?_
    rcases le_abs.1 (le_refl |x.2|) with h' | h'
    · have hb := hC₁ (Transverse.endMap 1 x) ⟨(Transverse.endMap_mem_strip 1 hx.1).1, by
        simp [Transverse.endMap_apply]
        linarith [le_max_left T₁ T₂, le_max_left (max T₁ T₂) (max (max T T₄) 0)]⟩
      rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb
      exact hb.trans (le_max_left _ _)
    · have hb := hC₂ (Transverse.endMap (-1) x) ⟨(Transverse.endMap_mem_strip (-1) hx.1).1, by
        simp [Transverse.endMap_apply]
        linarith [le_max_right T₁ T₂, le_max_left (max T₁ T₂) (max (max T T₄) 0)]⟩
      rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb
      exact hb.trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    have hmem : ∀ {T' : ℝ}, T' ≤ max (max T T₄) 0 →
        Transverse.endMap (-1) q ∈ halfStrip T' := fun hT' =>
      ⟨(Transverse.endMap_mem_strip (-1) hq).1, by
        simp [Transverse.endMap_apply]
        linarith [le_max_right (max T₁ T₂) (max (max T T₄) 0)]⟩
    have hb := hC₃ _ (hmem ((le_max_left _ _).trans (le_max_left _ _)))
    have hk := hM _ (hmem ((le_max_right _ _).trans (le_max_left _ _)))
    rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, Transverse.endMap_endMap] at hb hk
    set κ : ℂ := (triangleWeight (cornerPoint q) : ℂ) / cornerDerivative q
    have e : triangleWeight (cornerPoint q) • B (cornerPoint q) =
        (Punctured.cornerFactor (A (cornerPoint q)) κ).comp (cornerField A B q) := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [cornerField, scaleBy_conj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Punctured.cornerFactor_cornerFactor (h.sq _ hx),
        div_mul_cancel₀ _ (cornerDerivative_ne_zero hq0)]
      simp [Punctured.cornerFactor_apply]
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ?_ (hb.trans (le_abs_self _)) (norm_nonneg _)
        (add_nonneg (abs_nonneg M) (mul_nonneg (abs_nonneg M) ((norm_nonneg _).trans (hCA _ hx)))))
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg (abs_nonneg M) (mul_nonneg (abs_nonneg M) ((norm_nonneg _).trans (hCA _ hx))))
      fun w => ?_
    rw [Punctured.cornerFactor_apply, add_mul, mul_assoc]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
    · exact mul_le_mul_of_nonneg_right
        ((abs_re_le_norm κ).trans (hk.trans (le_abs_self M))) (norm_nonneg _)
    · exact mul_le_mul ((abs_im_le_norm κ).trans (hk.trans (le_abs_self M)))
        (((A _).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hCA _ hx) (norm_nonneg _)))
        (norm_nonneg _) (abs_nonneg M)

/-- The difference from `i` and the scale times the term are terms of order zero. -/
theorem IsTriangleField.isPuncturedTerm (h : IsTriangleField A B) :
    Punctured.IsPuncturedTerm (fun x => A x - Gauge.mulI d) ∧
      Punctured.IsPuncturedTerm fun x => Punctured.scale ({0} : Finset ℝ) x • B x := by
  obtain ⟨C, hC⟩ := h.exists_bound
  obtain ⟨M, -, hM⟩ := exists_scale_smul_le (d := d)
  refine ⟨⟨(h.contDiffOn_lead.continuousOn.sub continuousOn_const).mono
    interior_strip_subset_triangleStrip, C + ‖Gauge.mulI d‖, fun x hx =>
      (norm_sub_le _ _).trans (add_le_add ((hC x (interior_strip_subset_triangleStrip hx)).1)
        le_rfl)⟩, ?_, M * C, fun x hx =>
      hM B C x (interior_strip_subset_triangleStrip hx)
        (hC x (interior_strip_subset_triangleStrip hx)).2⟩
  have h1 : ContinuousOn (fun x => scaleRatio x * triangleWeight x) triangleStrip :=
    continuousOn_scaleRatio.mul fun x hx =>
      (contDiffAt_triangleWeight hx.2).continuousAt.continuousWithinAt
  refine ((h1.congr fun x hx => ?_).smul h.contDiffOn_zero.continuousOn).mono
    interior_strip_subset_triangleStrip
  rw [scaleRatio, div_mul_cancel₀ _ (triangleWeight_pos hx.2).ne']

/-- **The values of the map of two fields.** -/
theorem IsTriangleField.coeFn_triangleFieldMap (h : IsTriangleField A B) (η : TriangleW d) :
    triangleFieldMap d A B η =ᵐ[puncturedMeasure ({0} : Finset ℝ)] fun x =>
      ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) x).2.1 +
        A x ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) x).2.2 +
          Punctured.scale ({0} : Finset ℝ) x •
            B x ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) x).1 := by
  obtain ⟨hA, hB⟩ := h.isPuncturedTerm
  rw [triangleFieldMap, dif_pos hA, triangleModelMap_eq hB]
  set g := ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
    (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))
  set ξ := (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0} : Finset ℝ)))
  rw [add_apply]
  filter_upwards [Lp.coeFn_add (Punctured.puncturedOperator hB isSpaced_zero η)
      (Punctured.zeroPart hA (g.compLpL 4 _ ξ)),
    Punctured.coeFn_puncturedOperator hB isSpaced_zero η,
    Punctured.coeFn_zeroPart hA (g.compLpL 4 _ ξ), g.coeFn_compLpL ξ] with x h₁ h₂ h₃ h₄
  refine h₁.trans ?_
  rw [Pi.add_apply, h₂, h₃, h₄]
  simp only [g, ξ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', sub_apply,
    Gauge.mulI_apply, smul_apply]
  abel

/-- **The realisation**, if the map is Fredholm. -/
theorem IsTriangleField.realises_triangleFieldMap (h : IsTriangleField A B)
    (hF : (triangleFieldMap d A B).IsFredholm) :
    (triangleRealisation (d := d) two_lt_four four_ne_top).Realises (triangleFieldOperator A B)
      (triangleFieldMap d A B) :=
  realises_triangleFieldOperator two_lt_four four_ne_top h hF fun η => h.coeFn_triangleFieldMap η

variable (d) in
/-- Fields that are close in the sup norm, the second weighted, have close maps. -/
theorem exists_norm_triangleFieldMap_sub_le : ∃ M, 0 < M ∧
    ∀ {A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTriangleField A B →
      IsTriangleField A' B' → ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ p ∈ triangleStrip, ‖A p - A' p‖ ≤ ε ∧ ‖triangleWeight p • (B p - B' p)‖ ≤ ε) →
      ‖triangleFieldMap d A B - triangleFieldMap d A' B'‖ ≤ M * ε := by
  obtain ⟨M, hM0, hM⟩ := exists_scale_smul_le (d := d)
  refine ⟨M + 1, by positivity, fun {A B A' B'} h h' {ε} hε hclose =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (triangleFieldMap d A B η) (triangleFieldMap d A' B' η),
    h.coeFn_triangleFieldMap η, h'.coeFn_triangleFieldMap η, ae_mem_openStrip] with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_comm, add_sub_add_left_eq_sub, ← smul_sub,
    ← sub_apply, ← sub_apply, ← smul_apply]
  set j := ((η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4
    (puncturedMeasure ({0} : Finset ℝ))) x)
  have hx' := openStrip_subset_triangleStrip hx
  refine (norm_add_le _ _).trans ((add_le_add
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hclose x hx').1
      ((norm_snd_le _).trans (norm_snd_le j)) (norm_nonneg _) hε))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((hM (fun p => B p - B' p) _ x hx' (hclose x hx').2).trans (b := M * ε) le_rfl)
      (norm_fst_le j) (norm_nonneg _) (by positivity)))).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **Continuity.**  The map depends continuously on a family of fields that is continuous in the
sup norm, the second field weighted. -/
theorem continuousOn_triangleFieldMap {P : Type*} [TopologicalSpace P] {K : Set P}
    {A B : P → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : ∀ τ ∈ K, IsTriangleField (A τ) (B τ))
    (hA : ∀ τ₀ ∈ K, ∀ ε > 0, ∀ᶠ τ in 𝓝[K] τ₀, ∀ p ∈ triangleStrip, ‖A τ p - A τ₀ p‖ ≤ ε)
    (hB : IsTriangleSupContinuous B K) :
    ContinuousOn (fun τ => triangleFieldMap d (A τ) (B τ)) K := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_triangleFieldMap_sub_le d
  intro τ₀ hτ₀
  refine (Metric.tendsto_nhds (α := TriangleW d →L[ℝ] TriangleE d)).2 fun ε hε => ?_
  filter_upwards [hA τ₀ hτ₀ (ε / (2 * M)) (by positivity),
    hB τ₀ hτ₀ (ε / (2 * M)) (by positivity), self_mem_nhdsWithin] with τ hτA hτB hτK
  refine ((dist_eq_norm (triangleFieldMap d (A τ) (B τ))
    (triangleFieldMap d (A τ₀) (B τ₀))).trans_le ((hM (h τ hτK) (h τ₀ hτ₀) (by positivity)
      fun p hp => ⟨hτA p hp, hτB p hp⟩).trans_eq ?_)).trans_lt (half_lt_self hε)
  field_simp

end FarFloer.Signs
