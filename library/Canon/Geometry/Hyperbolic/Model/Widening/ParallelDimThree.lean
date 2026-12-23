import Canon.Geometry.Hyperbolic.Model
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

namespace PoincareBallParallelDimThree

open scoped RealInnerProductSpace Topology
open Filter PoincareBall

/-- The diameter of `D³` along `e₀` and the arc in `D³` of the unit circle about `(1, 1, 0)` in the
plane `x₂ = 0` are parallel lines of `H³`: both are hyperbolic lines, they do not meet in `H³`,
and both converge to the point `e₀` of the sphere at infinity (the arc along
`u ↦ (1 - 2u / (1 + u²), 2u² / (1 + u²), 0)`, `u → 0⁺`). This is an instance of
`PoincareBall.IsParallel` in dimension three, outside the printed two-dimensional model.
See more: thurston-gt3m-notes, §2.4, unnumbered, p. 14.
Catalogue: qt-def-parallel-lines-in-hyperbolic-geometry. -/
theorem isParallel_diameter_arc :
    IsParallel 3
      (poincareBall 3 ∩ (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} : Set _))
      (poincareBall 3 ∩
          ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ : Set _) ∩
        Metric.sphere !₂[1, 1, 0] 1) := by
  have hnorm (a b c : ℝ) : ‖!₂[a, b, c]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsph (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) : ‖!₂[a, b, c]‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hnorm, h]
  have he : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = !₂[1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have hv : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hV (a b c : ℝ) : !₂[a, b, c] ∈
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ ↔ c = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simp
  refine ⟨Or.inl ⟨_, finrank_span_singleton (by simp), rfl⟩, ?_, ?_, ?_⟩
  · refine Or.inr ⟨_, !₂[1, 1, 0], (hV 1 1 0).2 rfl, 1, one_pos, ?_, ?_, rfl⟩
    · exact Submodule.finrank_add_finrank_orthogonal'
        (by rw [finrank_span_singleton (by simp), finrank_euclideanSpace_fin])
    · rw [hnorm]; norm_num
  · refine Set.disjoint_left.2 fun x ⟨hx, hxs⟩ ⟨_, hxc⟩ => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxs
    rw [he] at hx hxc
    have h1 : a • !₂[(1 : ℝ), 0, 0] - !₂[1, 1, 0] = !₂[a - 1, -1, 0] := by
      ext i; fin_cases i <;> simp
    have h2 : a • !₂[(1 : ℝ), 0, 0] = !₂[a, 0, 0] := by
      ext i; fin_cases i <;> simp
    rw [mem_sphere_iff_norm, h1, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      hnorm] at hxc
    rw [poincareBall, mem_ball_zero_iff, h2, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm] at hx
    nlinarith
  · refine ⟨EuclideanSpace.single 0 1, ⟨?_, by simp [sphereAtInfinity]⟩, ?_,
      by simp [sphereAtInfinity]⟩
    ·
      have hc : Continuous fun t : ℝ =>
          t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) :=
        continuous_id.smul continuous_const
      have ht : Tendsto (fun t : ℝ => t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
          (𝓝[<] 1) (𝓝 (EuclideanSpace.single 0 1)) := by
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
        fun t ⟨ht0, ht1⟩ => ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
      rw [poincareBall, mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs,
        abs_of_pos ht0]
      exact ht1
    ·
      set f : ℝ → EuclideanSpace ℝ (Fin 3) := fun u =>
        (1 - 2 * u / (1 + u ^ 2)) • EuclideanSpace.single 0 1 +
          (2 * u ^ 2 / (1 + u ^ 2)) • EuclideanSpace.single 1 1
      have hf (u : ℝ) : f u = !₂[1 - 2 * u / (1 + u ^ 2), 2 * u ^ 2 / (1 + u ^ 2), 0] := by
        ext i; fin_cases i <;> simp [f]
      have hc : Continuous f := by
        have hd : ∀ u : ℝ, 1 + u ^ 2 ≠ 0 := fun u => by positivity
        fun_prop (disch := exact hd _)
      have ht : Tendsto f (𝓝[>] 0) (𝓝 (EuclideanSpace.single 0 1)) := by
        simpa [f] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
        fun u ⟨hu0, hu1⟩ => ?_)
      have hd : 0 < 1 + u ^ 2 := by positivity
      refine ⟨⟨?_, by rw [hf]; exact (hV _ _ _).2 rfl⟩, ?_⟩
      · rw [poincareBall, mem_ball_zero_iff, hf, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
        have key : (1 - 2 * u / (1 + u ^ 2)) ^ 2 + (2 * u ^ 2 / (1 + u ^ 2)) ^ 2 + 0 ^ 2 =
            1 - 4 * (u * (1 - u)) / (1 + u ^ 2) := by
          field_simp
          ring
        have hpos : 0 < 4 * (u * (1 - u)) / (1 + u ^ 2) :=
          div_pos (mul_pos four_pos (mul_pos hu0 (sub_pos.2 hu1))) hd
        linarith
      · rw [mem_sphere_iff_norm, hf]
        have : !₂[1 - 2 * u / (1 + u ^ 2), 2 * u ^ 2 / (1 + u ^ 2), 0] - !₂[(1 : ℝ), 1, 0] =
            !₂[-(2 * u / (1 + u ^ 2)), 2 * u ^ 2 / (1 + u ^ 2) - 1, 0] := by
          ext i; fin_cases i <;> simp
        rw [this]
        apply hsph
        field_simp
        ring

/-- The space `ℝ³` that holds the ball `D³` of `isParallel_diameter_arc` is three-dimensional, not
two-dimensional: the printed standing assumption (the two-dimensional projective model) fails at
that instance.
See more: thurston-gt3m-notes, §2.4, unnumbered, p. 14.
Catalogue: qt-def-parallel-lines-in-hyperbolic-geometry. -/
theorem finrank_ne_two : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 2 := by
  simp

end PoincareBallParallelDimThree
