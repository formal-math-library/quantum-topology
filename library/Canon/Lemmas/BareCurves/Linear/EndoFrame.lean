/-
Finitely many fields of endomorphisms that span all endomorphisms on a compact set.
-/
import Canon.Lemmas.BareCurves.EquationCharts
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Frames of endomorphisms

On a compact part of a manifold the endomorphisms of the tangent spaces are combinations of finitely
many smooth fields with compact support.  The coefficients are continuous, and they are near each
other for endomorphisms that are near in the norm of a symplectic form.

## Main result

* `BareCurves.exists_endoFrame`
-/

open Bundle Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

variable (E) in
/-- The coordinates of endomorphisms near the point `a`. -/
private abbrev endoCoordinates (a : X) : Trivialization (E →L[ℝ] E)
    (TotalSpace.proj : TotalSpace (E →L[ℝ] E) (fun x : X =>
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) → X) :=
  trivializationAt (E →L[ℝ] E) _ a

private theorem mem_baseSet {a x : X} (hx : x ∈ (chartAt E a).source) :
    x ∈ (endoCoordinates E a).baseSet := ⟨hx, hx⟩

/-- Coordinates of endomorphisms in a chart. -/
private theorem chartCoeff_eq {a x : X} (hx : x ∈ (chartAt E a).source) (K : EndoField E X) :
    FloerAnalysis.chartCoeff (chartAt E a) (fun _ => K) (0, chartAt E a x) =
      (endoCoordinates E a ⟨x, K x⟩).2 := by
  let φ := (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).continuousLinearEquivAt ℝ x hx
  have h1 : (endoCoordinates E a ⟨x, K x⟩).2 =
      (φ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E) ∘L K x ∘L (φ.symm : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :=
    ContinuousLinearMap.inCoordinates_eq hx hx
  have h2 (v : TangentSpace 𝓘(ℝ, E) x) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E a) x v = φ v := by
    have h3 := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) hx
    exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E => L v) h3).symm.trans
      (congrFun (Trivialization.coe_continuousLinearEquivAt_eq _ hx).symm v)
  rw [h1]
  ext u
  have h3 := chartCoeff_mfderiv (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) a)
    (fun _ => K) 0 hx (φ.symm u)
  rw [h2, h2, φ.apply_symm_apply] at h3
  exact h3

private theorem localFrameCoeff_eq {ι : Type} (b : Module.Basis ι ℝ (E →L[ℝ] E)) (i : ι) {a x : X}
    (hx : x ∈ (chartAt E a).source) (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    (endoCoordinates E a).localFrameCoeff 𝓘(ℝ, E) b i x B =
      b.coord i (endoCoordinates E a ⟨x, B⟩).2 := by
  classical
  simpa using (endoCoordinates E a).localFrameCoeff_eq_coeff (I := 𝓘(ℝ, E)) (b := b) (i := i)
    (s := Function.update 0 x B) (mem_baseSet hx)

private theorem eq_sum_localFrame {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (E →L[ℝ] E))
    {a x : X} (hx : x ∈ (chartAt E a).source)
    (B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) :
    B = ∑ i, (endoCoordinates E a).localFrameCoeff 𝓘(ℝ, E) b i x B •
      (endoCoordinates E a).localFrame b i x := by
  classical
  simpa using (endoCoordinates E a).eq_sum_localFrameCoeff_smul (I := 𝓘(ℝ, E)) (b := b)
    (s := Function.update 0 x B) (mem_baseSet hx)

variable [FiniteDimensional ℝ E]

/-- Endomorphisms that are near in the norm of `σ` and `J` have near coordinates. -/
private theorem exists_norm_coordinates_sub_le {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {a x₀ : X}
    (hx : x₀ ∈ (chartAt E a).source) :
    ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ ε ≥ 0, ∀ B B' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsWithin σ J ε x B B' →
        ‖(endoCoordinates E a ⟨x, B⟩).2 - (endoCoordinates E a ⟨x, B'⟩).2‖ ≤ C * ε := by
  classical
  obtain ⟨C, hC⟩ := exists_norm_chartCoeff_sub_le hJ hσ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) a) hx
  refine ⟨C, ?_⟩
  filter_upwards [hC, (chartAt E a).open_source.mem_nhds hx] with x h1 h2 ε hε B B' hB
  have h3 := h1 ε hε (fun _ => Function.update 0 x B) (fun _ => Function.update 0 x B') 0
  rw [chartCoeff_eq h2, chartCoeff_eq h2, Function.update_self, Function.update_self] at h3
  exact h3 hB

/-- On a compact part of a chart the constant does not depend on the point. -/
private theorem exists_forall_norm_coordinates_sub_le {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {a : X} {D : Set X}
    (hD : IsCompact D) (hDa : D ⊆ (chartAt E a).source) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ D, ∀ ε ≥ 0,
      ∀ B B' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin σ J ε x B B' →
        ‖(endoCoordinates E a ⟨x, B⟩).2 - (endoCoordinates E a ⟨x, B'⟩).2‖ ≤ C * ε := by
  refine hD.induction_on (p := fun D => ∃ C, 0 ≤ C ∧ ∀ x ∈ D, ∀ ε ≥ 0,
    ∀ B B' : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x, IsWithin σ J ε x B B' →
      ‖(endoCoordinates E a ⟨x, B⟩).2 - (endoCoordinates E a ⟨x, B'⟩).2‖ ≤ C * ε)
    ⟨0, le_rfl, by simp⟩ (fun s t hst ⟨C, h0, h⟩ => ⟨C, h0, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨C, h0, h⟩ ⟨C', h0', h'⟩ => ⟨C + C', add_nonneg h0 h0', fun x hx ε hε B B' hB => ?_⟩)
    fun x hx => ?_
  · rcases hx with hx | hx
    · exact (h x hx ε hε B B' hB).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h0') hε)
    · exact (h' x hx ε hε B B' hB).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h0) hε)
  · obtain ⟨C, hC⟩ := exists_norm_coordinates_sub_le hJ hσ (hDa hx)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, |C|, abs_nonneg C, fun y hy ε hε B B' hB =>
      (hy ε hε B B' hB).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hε)⟩

/-- **Finitely many fields span the endomorphisms** of the tangent spaces on a compact set, with
coefficients that depend continuously on the point. -/
theorem exists_endoFrame [T2Space X] {K : Set X} (hK : IsCompact K) :
    ∃ (N : ℕ) (R : Fin N → EndoField E X) (c : Fin N → ∀ x : X,
        (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℝ] ℝ),
      (∀ j x, IsSmoothEndoAt (R j) x) ∧ (∃ C, IsCompact C ∧ ∀ j, ∀ x ∉ C, R j x = 0 ∧ c j x = 0) ∧
      (∀ {Q : Type} [TopologicalSpace Q] (g : Q → X)
        (B : ∀ q, TangentSpace 𝓘(ℝ, E) (g q) →L[ℝ] TangentSpace 𝓘(ℝ, E) (g q)),
        (Continuous fun q => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) (g q)
          (B q)) → ∀ j, Continuous fun q => c j (g q) (B q)) ∧
      (∀ x ∈ K, ∀ B, ∑ j, c j x B • R j x = B) ∧
      ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (J : EndoField E X), IsAlmostComplexStructure J →
        σ.IsTamed J → ∃ C, ∀ j x, ∀ ε, 0 ≤ ε → ∀ B B', IsWithin σ J ε x B B' →
          |c j x B - c j x B'| ≤ C * ε := by
  -- finitely many charts
  let χ (a : X) : SmoothBumpFunction 𝓘(ℝ, E) a := Classical.arbitrary _
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun a => {x | χ a x = 1}) fun a _ =>
    (χ a).eventuallyEq_one
  let m (x : X) : ℝ := max 1 (∑ a ∈ t, χ a x ^ 2)
  have hm : Continuous m := continuous_const.max (continuous_finsetSum _ fun a _ =>
    (χ a).continuous.pow 2)
  have hm0 (x : X) : 0 < m x := zero_lt_one.trans_le (le_max_left _ _)
  let b := Module.finBasis ℝ (E →L[ℝ] E)
  let e := (Fintype.equivFin (t × Fin (Module.finrank ℝ (E →L[ℝ] E)))).symm
  let R (j : t × Fin (Module.finrank ℝ (E →L[ℝ] E))) : EndoField E X := fun x =>
    χ j.1 x • (endoCoordinates E j.1.1).localFrame b j.2 x
  let c (j : t × Fin (Module.finrank ℝ (E →L[ℝ] E))) (x : X) :
      (TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) →ₗ[ℝ] ℝ :=
    (χ j.1 x / m x) • (endoCoordinates E j.1.1).localFrameCoeff 𝓘(ℝ, E) b j.2 x
  refine ⟨_, fun j => R (e j), fun j => c (e j), fun j x => ?_, ⟨⋃ a ∈ t, tsupport (χ a),
    t.isCompact_biUnion fun a _ => (χ a).hasCompactSupport, fun j x hx => ?_⟩,
    fun g B hB j => ?_, fun x hx B => ?_, fun σ J hJ hσ => ?_⟩
  · by_cases hx : x ∈ tsupport (χ (e j).1)
    · exact IsSmoothEndoAt.smul (contMDiffAt_localFrame_of_mem _ _ _ _
        (mem_baseSet ((χ _).tsupport_subset_chartAt_source hx))) (χ _).contMDiffAt
    · refine isSmoothEndoAt_zero.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      simp [R, image_eq_zero_of_notMem_tsupport hy]
  · have h1 : χ (e j).1 x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (mem_biUnion (e j).1.2 h)
    simp [R, c, h1]
  · have hg : Continuous g := (FiberBundle.continuous_proj (E →L[ℝ] E) (fun x : X =>
      TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x)).comp hB
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hx : g q ∈ tsupport (χ (e j).1)
    · have h1 := (χ (e j).1).tsupport_subset_chartAt_source hx
      have h2 := (((χ (e j).1).continuous.comp hg).div (hm.comp hg) fun q => (hm0 (g q)).ne')
      have h3 := (endoCoordinates E (e j).1.1).toOpenPartialHomeomorph.continuousAt
        (x := ⟨g q, B q⟩) ((endoCoordinates E (e j).1.1).mem_source.2 (mem_baseSet h1))
      have h4 : ContinuousAt (fun q => b.coord (e j).2
          (endoCoordinates E (e j).1.1 ⟨g q, B q⟩).2) q :=
        (b.coord (e j).2).continuous_of_finiteDimensional.continuousAt.comp
          (continuousAt_snd.comp (ContinuousAt.comp h3 hB.continuousAt))
      refine (h2.continuousAt.mul h4).congr ?_
      filter_upwards [hg.continuousAt.preimage_mem_nhds
        ((chartAt E (e j).1.1).open_source.mem_nhds h1)] with q hq
      exact congrArg (_ * ·) (localFrameCoeff_eq b _ hq (B q)).symm
    · refine continuousAt_const (y := (0 : ℝ)).congr ?_
      filter_upwards [hg.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with y hy
      simp [c, image_eq_zero_of_notMem_tsupport hy]
  · rw [e.sum_comp fun j => c j x B • R j x, Fintype.sum_prod_type]
    have h1 (a : t) : ∑ i, c (a, i) x B • R (a, i) x = (χ a x ^ 2 / m x) • B := by
      by_cases hxa : x ∈ tsupport (χ a)
      · refine Eq.trans ?_ (congrArg ((χ a x ^ 2 / m x) • ·)
          (eq_sum_localFrame b ((χ a).tsupport_subset_chartAt_source hxa) B)).symm
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [c, R, LinearMap.smul_apply, smul_smul, smul_eq_mul]
        congr 1
        ring
      · have h0 : χ a x = 0 := image_eq_zero_of_notMem_tsupport hxa
        rw [h0, zero_pow two_ne_zero, zero_div, zero_smul]
        exact Finset.sum_eq_zero fun i _ => by simp only [R, h0, zero_smul, smul_zero]
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (ht hx)
    have h2 : m x = ∑ a ∈ t, χ a x ^ 2 := max_eq_right ((one_pow 2).symm.trans_le ((congrArg (· ^ 2)
      (show χ a x = 1 from hxa)).symm.trans_le (Finset.single_le_sum (f := fun a => χ a x ^ 2)
        (fun a _ => sq_nonneg _) ha)))
    rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_smul, ← Finset.sum_div,
      Finset.sum_coe_sort t fun a => χ a x ^ 2, ← h2, div_self (hm0 x).ne', one_smul]
  · have h1 (j : t × Fin (Module.finrank ℝ (E →L[ℝ] E))) : ∃ C, 0 ≤ C ∧ ∀ x, ∀ ε, 0 ≤ ε → ∀ B B',
        IsWithin σ J ε x B B' → |c j x B - c j x B'| ≤ C * ε := by
      obtain ⟨C, h0, hC⟩ := exists_forall_norm_coordinates_sub_le hJ hσ
        (χ j.1).hasCompactSupport (χ j.1).tsupport_subset_chartAt_source
      let L := (b.coord j.2).toContinuousLinearMap
      refine ⟨‖L‖ * C, by positivity, fun x ε hε B B' hB => ?_⟩
      by_cases hx : x ∈ tsupport (χ j.1)
      · have h1 := (χ j.1).tsupport_subset_chartAt_source hx
        have h2 : c j x B - c j x B' = χ j.1 x / m x * L ((endoCoordinates E j.1.1 ⟨x, B⟩).2 -
            (endoCoordinates E j.1.1 ⟨x, B'⟩).2) := by
          simp only [c, LinearMap.smul_apply, smul_eq_mul, localFrameCoeff_eq b _ h1]
          rw [← mul_sub, map_sub]
          rfl
        have h3 : |χ j.1 x / m x| ≤ 1 := by
          rw [abs_of_nonneg (div_nonneg (χ j.1).nonneg (hm0 x).le)]
          exact div_le_one_of_le₀ ((χ j.1).le_one.trans (le_max_left _ _)) (hm0 x).le
        rw [h2, abs_mul, mul_assoc]
        refine (mul_le_of_le_one_left (abs_nonneg _) h3).trans ((L.le_opNorm _).trans ?_)
        exact mul_le_mul_of_nonneg_left (hC x hx ε hε B B' hB) (norm_nonneg _)
      · have h1 : c j x = 0 := by simp [c, image_eq_zero_of_notMem_tsupport hx]
        rw [h1, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, abs_zero]
        positivity
    choose C hC hC' using h1
    exact ⟨∑ j, C j, fun j x ε hε B B' hB => (hC' (e j) x ε hε B B' hB).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ _)) hε)⟩

end BareCurves
