import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Pushes of a manifold with boundary

Near a point of a manifold with boundary a vector field of the half space which is tangent to its
frontier, cut off by a bump function, moves the points along the straight lines of a chart. The
resulting family of self-maps of the manifold preserves the boundary and the interior and starts
with any prescribed such velocity at the point.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace DiscEmbedding

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- In the chart at any point the boundary is cut out by the coordinate of index `0`. -/
theorem mem_boundary_iff_extChartAt_eq_zero {x y : M} (hy : y ∈ (extChartAt (𝓡∂ n) x).source) :
    y ∈ (𝓡∂ n).boundary M ↔ extChartAt (𝓡∂ n) x y 0 = 0 := by
  rw [extChartAt_source] at hy
  set e := chartAt (EuclideanHalfSpace n) x with he
  have hI : e.extend (𝓡∂ n) y ∈ interior (e.extend (𝓡∂ n)).target ↔
      e.extend (𝓡∂ n) y ∈ interior (range (𝓡∂ n)) :=
    ⟨fun h => e.interior_extend_target_subset_interior_range h,
      fun h => e.mem_interior_extend_target (e.map_source hy) h⟩
  have hge : 0 ≤ extChartAt (𝓡∂ n) x y 0 := by
    have h : extChartAt (𝓡∂ n) x y ∈ range (𝓡∂ n) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace, mem_ofPred] at h
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, ModelWithCorners.interior, mem_ofPred,
    ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hy,
    hI, interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred, not_lt]
  exact ⟨fun h => le_antisymm h hge, fun h => h.le⟩

/-- Scaling of the coordinate of index `0` by that of `z`. -/
noncomputable def tangentField (z w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  w + ((z 0 - 1) * w 0) • EuclideanSpace.single 0 (1 : ℝ)

/-- The coordinate of index `0` of the scaled vector. -/
theorem tangentField_apply_zero (z w : EuclideanSpace ℝ (Fin n)) :
    tangentField z w 0 = z 0 * w 0 := by
  simp [tangentField]; ring

/-- At a point off the frontier every vector is a scaled one; at any point every vector tangent
to the frontier is. -/
theorem exists_tangentField_eq {z y : EuclideanSpace ℝ (Fin n)} (h : z 0 = 0 → y 0 = 0) :
    ∃ w, tangentField z w = y := by
  rcases eq_or_ne (z 0) 0 with h0 | h0
  · exact ⟨y, by simp [tangentField, h h0]⟩
  · refine ⟨y + ((z 0)⁻¹ * y 0 - y 0) • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    ext i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [tangentField, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_pos,
        smul_eq_mul]
      field_simp
      ring
    · simp [tangentField, hi]

variable [T2Space M]

/-- A smooth family `τ w` of self-maps of the manifold, starting at the identity and preserving
the boundary and the interior, whose velocities at the point `y₀` are all the vectors tangent to
the boundary, and all vectors at an interior point. -/
theorem exists_push (y₀ : M) :
    ∃ τ : EuclideanSpace ℝ (Fin n) × M → M,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod (𝓡∂ n)) (𝓡∂ n) ∞ τ ∧
      (∀ y, τ (0, y) = y) ∧
      (∀ w y, τ (w, y) ∈ (𝓡∂ n).boundary M ↔ y ∈ (𝓡∂ n).boundary M) ∧
      ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt (fun w => extChartAt (𝓡∂ n) y₀ (τ (w, y₀))) A 0 ∧
        ∀ y, (extChartAt (𝓡∂ n) y₀ y₀ 0 = 0 → y 0 = 0) → y ∈ range A := by
  classical
  set φ := extChartAt (𝓡∂ n) y₀ with hφ
  set c := φ y₀ with hc
  have hy₀ : y₀ ∈ φ.source := mem_extChartAt_source y₀
  obtain ⟨U, hU, hUt⟩ : ∃ U, IsOpen U ∧ φ.target = U ∩ range (𝓡∂ n) :=
    ⟨_, (chartAt _ y₀).open_target.preimage (𝓡∂ n).continuous_symm,
      extChartAt_target (I := 𝓡∂ n) y₀⟩
  have hrange : range (𝓡∂ n) = {z | 0 ≤ z 0} := range_modelWithCornersEuclideanHalfSpace n
  have hcU : c ∈ U := (hUt ▸ φ.map_source hy₀ :).1
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hcU)
  let β : ContDiffBump c := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set C := ‖c‖ + r + 2 with hCdef
  have hC0 : 0 < C := by positivity
  set δ := min (1 / 2) (r / 2 / C) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  -- a squashed parameter
  set σ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun w => (√(1 + ‖δ⁻¹ • w‖ ^ 2))⁻¹ • w with hσ
  have hσ0 : ∀ w : EuclideanSpace ℝ (Fin n), (0 : ℝ) < 1 + ‖δ⁻¹ • w‖ ^ 2 := fun w => by positivity
  have hσle : ∀ w, ‖σ w‖ ≤ δ := fun w => by
    have h : ‖δ⁻¹ • w‖ ≤ √(1 + ‖δ⁻¹ • w‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).ge.trans (Real.sqrt_le_sqrt (by linarith))
    rw [norm_smul (δ⁻¹) w, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hδ0] at h
    rw [hσ, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (Real.sqrt_pos.2 (hσ0 w))]
    simpa [norm_smul, abs_of_pos hδ0, mul_comm] using h
  have hρ : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin n) => (√(1 + ‖δ⁻¹ • w‖ ^ 2))⁻¹ :=
    ((contDiff_const.add ((contDiff_id.const_smul δ⁻¹).norm_sq (𝕜 := ℝ))).sqrt fun w =>
      (hσ0 w).ne').inv fun w => (Real.sqrt_pos.2 (hσ0 w)).ne'
  have hσsmooth : ContDiff ℝ ∞ σ := hρ.smul contDiff_id
  have hσderiv : HasFDerivAt σ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) 0 :=
    (((hρ.differentiable (by simp)) 0).hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv
      (by ext; simp)
  -- the moved point in the chart
  set g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p => p.2 + β p.2 • tangentField p.2 (σ p.1) with hg
  have hproj : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin n) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff
  have hgsmooth : ContDiff ℝ ∞ g :=
    contDiff_snd.add ((β.contDiff.comp contDiff_snd).smul ((hσsmooth.comp contDiff_fst).add
      ((((hproj.comp contDiff_snd).sub contDiff_const).mul
        (hproj.comp (hσsmooth.comp contDiff_fst))).smul contDiff_const)))
  have hg0 : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∃ a, 1 / 2 ≤ a ∧ g p 0 = a * p.2 0 := fun p => by
    refine ⟨1 + β p.2 * σ p.1 0, ?_, ?_⟩
    · have h : |β p.2 * σ p.1 0| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg β.nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans
          ((PiLp.norm_apply_le (σ p.1) 0).trans ((hσle _).trans (min_le_left _ _)))
      linarith [(abs_le.1 h).1]
    · simp [hg, tangentField_apply_zero]; ring
  have hgzero : ∀ p, g p 0 = 0 ↔ p.2 0 = 0 := fun p => by
    obtain ⟨a, ha, h⟩ := hg0 p
    rw [h, mul_eq_zero, or_iff_right (by linarith)]
  have hgtarget : ∀ t, ∀ z ∈ φ.target, g (t, z) ∈ φ.target := by
    intro t z hz
    by_cases hβ : β z = 0
    · simpa [hg, hβ] using hz
    rw [hUt] at hz ⊢
    have hzb : z ∈ ball c (r / 2) := by
      have : z ∈ Function.support β := hβ
      rwa [β.support_eq] at this
    rw [mem_ball, dist_eq_norm] at hzb
    refine ⟨hrU ?_, ?_⟩
    · have hz0 : |z 0 - 1| + 1 ≤ C := by
        have h1 : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
        have h2 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        have h3 : |z 0 - 1| ≤ |z 0| + 1 := by simpa using abs_sub (z 0) 1
        linarith
      have hb : ‖β z • tangentField z (σ t)‖ ≤ r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg β.nonneg]
        calc β z * ‖tangentField z (σ t)‖ ≤ ‖tangentField z (σ t)‖ :=
              mul_le_of_le_one_left (norm_nonneg _) β.le_one
          _ ≤ ‖σ t‖ + |z 0 - 1| * ‖σ t‖ := by
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (σ t) 0) (abs_nonneg _)
          _ ≤ C * δ := by nlinarith [hσle t, norm_nonneg (σ t), abs_nonneg (z 0 - 1)]
          _ ≤ C * (r / 2 / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
          _ = r / 2 := by field_simp
      rw [mem_closedBall, dist_eq_norm]
      calc ‖g (t, z) - c‖ = ‖(z - c) + β z • tangentField z (σ t)‖ := by
            simp only [hg]; congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · rw [hrange] at hz ⊢
      show 0 ≤ g (t, z) 0
      obtain ⟨a, ha, h⟩ := hg0 (t, z)
      rw [h]
      exact mul_nonneg (by linarith) hz.2
  set τ : EuclideanSpace ℝ (Fin n) × M → M :=
    fun p => if p.2 ∈ φ.source then φ.symm (g (p.1, φ p.2)) else p.2 with hτ
  set K := φ.symm '' (closedBall c (r / 2) ∩ range (𝓡∂ n)) with hK
  have hKsub : closedBall c (r / 2) ∩ range (𝓡∂ n) ⊆ φ.target := fun z hz =>
    hUt ▸ ⟨hrU (closedBall_subset_closedBall (by linarith) hz.1), hz.2⟩
  have hKc : IsClosed K :=
    (((isCompact_closedBall c (r / 2)).inter_right (𝓡∂ n).isClosed_range).image_of_continuousOn
      ((continuousOn_extChartAt_symm y₀).mono hKsub)).isClosed
  have hid : ∀ t, ∀ y ∉ K, τ (t, y) = y := by
    intro t y hy
    simp only [hτ]
    split_ifs with hys
    · have hβ : β (φ y) = 0 := β.zero_of_le_dist (le_of_not_gt fun hlt => hy ⟨φ y,
        ⟨le_of_lt hlt, (hUt ▸ φ.map_source hys :).2⟩, φ.left_inv hys⟩)
      simp [hg, hβ, φ.left_inv hys]
    · rfl
  have hmem : ∀ t, ∀ y ∈ φ.source, τ (t, y) ∈ φ.source ∧ φ (τ (t, y)) = g (t, φ y) := by
    intro t y hy
    have h := hgtarget t _ (φ.map_source hy)
    simp only [hτ, if_pos hy]
    exact ⟨φ.map_target h, φ.right_inv h⟩
  refine ⟨τ, fun p => ?_, fun y => ?_, fun t y => ?_, ?_⟩
  · by_cases hp : p.2 ∈ φ.source
    · have hopen : IsOpen ((univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ φ.source) :=
        isOpen_univ.prod (isOpen_extChartAt_source y₀)
      have h1 : ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod (𝓡∂ n))
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞
          (fun q : EuclideanSpace ℝ (Fin n) × M => (q.1, φ q.2)) (univ ×ˢ φ.source) :=
        contMDiffOn_fst.prodMk_space ((contMDiffOn_extChartAt (x := y₀)).comp contMDiffOn_snd
          fun q hq => by simpa [extChartAt_source, hφ] using hq.2)
      have h2 := (contMDiffOn_extChartAt_symm y₀).comp
        (hgsmooth.contMDiff.comp_contMDiffOn h1) fun q hq => hgtarget _ _ (φ.map_source hq.2)
      refine (h2.contMDiffAt (hopen.mem_nhds ⟨mem_univ _, hp⟩)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (x := p) ⟨mem_univ _, hp⟩] with q hq
      simp only [hτ, if_pos hq.2, Function.comp_apply, ← hφ]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hKc.isOpen_compl).mem_nhds (x := p)
        ⟨mem_univ _, fun ⟨z, hz, hzp⟩ => hp (hzp ▸ φ.map_target (hKsub hz))⟩]
        with q hq using hid q.1 q.2 hq.2
  · by_cases hy : y ∈ φ.source
    · simp [hτ, hg, hσ, tangentField, hy, φ.left_inv hy]
    · simp [hτ, hy]
  · by_cases hy : y ∈ φ.source
    · obtain ⟨h1, h2⟩ := hmem t y hy
      rw [mem_boundary_iff_extChartAt_eq_zero h1, mem_boundary_iff_extChartAt_eq_zero hy, ← hφ, h2]
      exact hgzero (t, φ y)
    · simp [hτ, hy]
  · have h : (fun t => φ (τ (t, y₀))) = fun t => c + tangentField c (σ t) := funext fun t => by
      rw [(hmem t y₀ hy₀).2, hg]
      simp [← hc, β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)]
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj (0 : Fin n)).smulRight
        ((c 0 - 1) • EuclideanSpace.single 0 (1 : ℝ))
    have hA : tangentField c = A := funext fun w => by
      simp [A, tangentField, smul_smul, mul_comm]
    refine ⟨A, ?_, fun y hy => hA ▸ exists_tangentField_eq hy⟩
    rw [h, hA]
    simpa using ((A.hasFDerivAt.comp 0 hσderiv).const_add c)

end DiscEmbedding
