/-
The metric of a symplectisation and immersions in vector spaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.Topology.CommonBound

/-!
# The metric of a symplectisation

The lengths of the tangent vectors of `ℝ × M`, for a compact three-manifold `M` with a contact form,
are comparable with those of their images under an immersion of `M` in a vector space.

## Main results

* `EmbeddedContact.exists_forall_metricLength_le`: the comparison.
-/

universe u

open FarFloer.Taubes Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- Two functions are comparable with the constant `C`. -/
private def IsComparable (m n C : ℝ) : Prop := m ≤ C * n ∧ n ≤ C * m

private theorem monotone_isComparable {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    Monotone (IsComparable m n) := fun _ _ hC h =>
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hC hn), h.2.trans (mul_le_mul_of_nonneg_right hC hm)⟩

/-- **The metric of a symplectisation** is comparable with that of an immersion. -/
theorem exists_forall_metricLength_le [CompactSpace M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : M → F} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hι' : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) :
    ∃ C : ℝ, ∀ (x : M) (ξ : ℝ × Space),
      let n := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap
        (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x) ξ‖
      metricLength α J x ξ ≤ C * n ∧ n ≤ C * metricLength α J x ξ := by
  let D (x : M) : ℝ × Space →L[ℝ] ℝ × F := (ContinuousLinearMap.id ℝ ℝ).prodMap
    (show Space →L[ℝ] F from mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)
  suffices h : ∀ x₀ : M, ∃ C, ∀ᶠ x in 𝓝 x₀, ∀ ξ : ℝ × Space,
      IsComparable (metricLength α J x ξ) ‖D x ξ‖ C by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_eventually_nhdsSet
      (p := fun C x => ∀ ξ : ℝ × Space, IsComparable (metricLength α J x ξ) ‖D x ξ‖ C)
      (fun x C C' hC h ξ => monotone_isComparable (Real.sqrt_nonneg _) (norm_nonneg _) hC (h ξ))
      fun x _ => h x
    rw [nhdsSet_univ, Filter.eventually_top] at hC
    exact ⟨C, hC⟩
  intro x₀
  set φ := extChartAt (𝓡 3) x₀
  have hx₀ := mem_extChartAt_source (I := 𝓡 3) x₀
  have ht := isOpen_extChartAt_target_of_boundaryless (I := 𝓡 3) x₀
  let m (q : M × ℝ × Space) : ℝ := metricLength α J q.1 (lineChange x₀ q.1 q.1 q.2)
  let n (q : M × ℝ × Space) : ℝ := ‖D q.1 (lineChange x₀ q.1 q.1 q.2)‖
  have hl {x : M} (hx : x ∈ φ.source) (w : ℝ × Space) :
      lineChange x x₀ x (lineChange x₀ x x w) = w :=
    lineChange_lineChange hx (mem_extChartAt_source x) w
  have hφ (d : ℝ × Space) : ∀ᶠ q in 𝓝 (x₀, d), q.1 ∈ φ.source :=
    continuous_fst.continuousAt.eventually_mem ((isOpen_extChartAt_source x₀).mem_nhds hx₀)
  have hφc (d : ℝ × Space) : ContinuousAt (fun q : M × ℝ × Space => φ q.1) (x₀, d) :=
    ContinuousAt.comp (f := Prod.fst) (x := (x₀, d)) (continuousAt_extChartAt x₀) continuousAt_fst
  have hm (d : ℝ × Space) : ContinuousAt m (x₀, d) := by
    have h1 : ContinuousAt (fun q : M × ℝ × Space => chartMetric α J x₀ (φ q.1) q.2 q.2) (x₀, d) :=
      ContinuousAt.comp (f := fun q : M × ℝ × Space => (φ q.1, q.2, q.2))
        ((contDiffOn_chartMetric hα hJ).continuousOn.continuousAt
          ((ht.prod isOpen_univ).mem_nhds ⟨φ.map_source hx₀, mem_univ _⟩))
            ((hφc d).prodMk (continuousAt_snd.prodMk continuousAt_snd))
    refine h1.sqrt.congr ?_
    filter_upwards [hφ d] with q hq
    have h2 := chartMetric_lineChange (α := α) (J := J) hq (lineChange x₀ q.1 q.1 q.2)
      (lineChange x₀ q.1 q.1 q.2)
    rw [hl hq] at h2
    exact congrArg Real.sqrt h2
  have hn (d : ℝ × Space) : ContinuousAt n (x₀, d) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => ι (φ.symm y)) φ.target :=
      (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)).contDiffOn
    have h2 : ContinuousAt (fun q : M × ℝ × Space => fderiv ℝ (fun y => ι (φ.symm y)) (φ q.1))
        (x₀, d) := ContinuousAt.comp (f := fun q : M × ℝ × Space => φ q.1)
      ((h1.continuousOn_fderiv_of_isOpen ht (by simp)).continuousAt
        (ht.mem_nhds (φ.map_source hx₀))) (hφc d)
    refine (ContinuousAt.prodMk (f := fun q : M × ℝ × Space => q.2.1) (by fun_prop)
      (h2.clm_apply (g := fun q : M × ℝ × Space => q.2.2) (by fun_prop))).norm.congr ?_
    filter_upwards [hφ d] with q hq
    refine congrArg norm (Prod.ext rfl ((mfderiv_apply_eq hι hq _).trans ?_).symm)
    exact congrArg (fun w : ℝ × Space => fderiv ℝ (fun y => ι (φ.symm y)) (φ q.1) w.2) (hl hq q.2)
  have hS := isCompact_sphere (0 : ℝ × Space) 1
  obtain ⟨C, hC⟩ := ((isCompact_singleton (x := x₀)).prod hS).exists_eventually_nhdsSet
    (p := fun C q => IsComparable (m q) (n q) C)
    (fun q => monotone_isComparable (Real.sqrt_nonneg _) (norm_nonneg _)) (by
      rintro ⟨x, d⟩ ⟨rfl : x = x₀, hd⟩
      have hd0 : lineChange x x x d ≠ 0 :=
        lineChange_ne_zero hx₀ hx₀ (ne_zero_of_mem_unit_sphere ⟨d, hd⟩)
      have h1 : 0 < m (x, d) := Real.sqrt_pos.2 (metricForm_self_pos hα hJ x hd0)
      have h2 : 0 < n (x, d) := norm_pos_iff.2 fun h => hd0 (Prod.ext
        (congrArg (fun q : ℝ × F => q.1) h) (hι' x ((congrArg (fun q : ℝ × F => q.2) h).trans
          (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)).symm)))
      have h3 {a b : M × ℝ × Space → ℝ} (ha : ContinuousAt a (x, d)) (hb : ContinuousAt b (x, d))
          (ha0 : 0 < a (x, d)) (hb0 : 0 < b (x, d)) :
          ∀ᶠ q in 𝓝 (x, d), a q ≤ (a (x, d) / b (x, d) + b (x, d) / a (x, d) + 1) * b q := by
        refine (ha.eventually_lt (hb.const_mul _) ?_).mono fun _ h => h.le
        rw [add_mul, add_mul, div_mul_cancel₀ _ hb0.ne']
        have := mul_pos (div_pos hb0 ha0) hb0
        linarith
      have h4 := h3 (hn d) (hm d) h2 h1
      rw [add_comm (n (x, d) / _)] at h4
      exact ⟨_, (h3 (hm d) (hn d) h1 h2).and h4⟩)
  refine ⟨C, ?_⟩
  filter_upwards [hS.eventually_forall_of_forall_eventually
    (P := fun x d => IsComparable (m (x, d)) (n (x, d)) C) fun d hd =>
      mem_nhdsSet_iff_forall.1 hC (x₀, d) ⟨rfl, hd⟩, (isOpen_extChartAt_source x₀).mem_nhds hx₀]
    with x hx hxs ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [metricLength, IsComparable]
  set c := ‖lineChange x x₀ x ξ‖⁻¹ with hc
  have hc0 : 0 < c :=
    inv_pos.2 (norm_pos_iff.2 (lineChange_ne_zero (mem_extChartAt_source x) hxs hξ))
  have h1 : lineChange x₀ x x (c • lineChange x x₀ x ξ) = c • ξ := by
    rw [map_smul, lineChange_lineChange (mem_extChartAt_source x) hxs]
  obtain ⟨h2, h3⟩ := hx (c • lineChange x x₀ x ξ) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, hc, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (inv_pos.1 hc0).ne')
  have h4 : m (x, c • lineChange x x₀ x ξ) = c * metricLength α J x ξ := by
    change metricLength α J x (lineChange x₀ x x (c • lineChange x x₀ x ξ)) = _
    rw [h1, metricLength, map_smul, metricForm_comm hα hJ, map_smul, smul_smul, smul_eq_mul,
      Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc0.le]
    rfl
  have h5 : n (x, c • lineChange x x₀ x ξ) = c * ‖D x ξ‖ := by
    change ‖D x (lineChange x₀ x x (c • lineChange x x₀ x ξ))‖ = _
    rw [h1, map_smul, norm_smul, Real.norm_of_nonneg hc0.le]
  rw [h4, h5, mul_left_comm] at h2 h3
  exact ⟨le_of_mul_le_mul_left h2 hc0, le_of_mul_le_mul_left h3 hc0⟩

end EmbeddedContact
