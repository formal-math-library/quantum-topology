import Canon.Geometry.Hyperbolic.Model
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section

namespace PoincareBallUltraparallelSkew

open scoped RealInnerProductSpace
open PoincareBall

/-- The diameter of `D³` along `e₂` and the arc in `D³` of the unit circle about `(1, 1, 0)` in the
plane `x₂ = 0` are ultraparallel lines of `H³`: both are hyperbolic lines, and they meet neither in
`H³` nor at infinity (the closure of the diameter lies on the axis `ℝ e₂`, that of the arc on the
circle about `(1, 1, 0)`, and a point `(0, 0, t)` is at distance `√(2 + t²) > 1` from `(1, 1, 0)`).
This is an instance of `PoincareBall.IsUltraparallel` in dimension three, outside the printed
two-dimensional model.
See more: thurston-gt3m-notes, §2.4, unnumbered, p. 14.
Catalogue: qt-def-ultraparallel-lines. -/
theorem isUltraparallel_diameter_arc :
    IsUltraparallel 3
      (poincareBall 3 ∩ (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} : Set _))
      (poincareBall 3 ∩
          ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ : Set _) ∩
        Metric.sphere !₂[1, 1, 0] 1) := by
  have hnorm (a b c : ℝ) : ‖!₂[a, b, c]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hV (a b c : ℝ) : !₂[a, b, c] ∈
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ ↔ c = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simp
  have key : Disjoint
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} : Set _)
      (Metric.sphere !₂[(1 : ℝ), 1, 0] 1) := by
    refine Set.disjoint_left.2 fun x hxs hxc => ?_
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hxs
    have h1 : a • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) - !₂[1, 1, 0] =
        !₂[-1, -1, a] := by
      ext i; fin_cases i <;> simp
    rw [mem_sphere_iff_norm, h1, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      hnorm] at hxc
    nlinarith [sq_nonneg a]
  have hcl₁ : closure (poincareBall 3 ∩
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} : Set _)) ⊆
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} : Set _) :=
    closure_minimal Set.inter_subset_right (Submodule.closed_of_finiteDimensional _)
  have hcl₂ : closure (poincareBall 3 ∩
      ((Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ : Set _) ∩
        Metric.sphere !₂[1, 1, 0] 1) ⊆ Metric.sphere !₂[1, 1, 0] 1 :=
    closure_minimal Set.inter_subset_right Metric.isClosed_sphere
  refine ⟨Or.inl ⟨_, finrank_span_singleton (by simp), rfl⟩, ?_, ?_, ?_⟩
  · refine Or.inr ⟨_, !₂[1, 1, 0], (hV 1 1 0).2 rfl, 1, one_pos, ?_, ?_, rfl⟩
    · exact Submodule.finrank_add_finrank_orthogonal'
        (by rw [finrank_span_singleton (by simp), finrank_euclideanSpace_fin])
    · rw [hnorm]; norm_num
  · exact key.mono Set.inter_subset_right Set.inter_subset_right
  · exact key.mono (Set.inter_subset_left.trans hcl₁) (Set.inter_subset_left.trans hcl₂)

/-- The two ultraparallel lines of `isUltraparallel_diameter_arc` are skew: no hyperbolic plane of
`D³` holds both. A plane that is the trace of a linear `2`-subspace `W` would hold `e₂ / 2` and the
points `(1/5, 2/5, 0)`, `(2/5, 1/5, 0)` of the arc, which span `ℝ³`; a plane that is the trace of a
sphere orthogonal to `∂D³` misses the centre of `D³`, which lies on the diameter. So the pair is
not a pair of the two-dimensional picture set in a larger space.
See more: thurston-gt3m-notes, §2.4, unnumbered, p. 14.
Catalogue: qt-def-ultraparallel-lines. -/
theorem not_exists_plane :
    ¬ ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsHyperbolicSubspace 3 2 P ∧
      poincareBall 3 ∩
          (Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} : Set _) ⊆ P ∧
      poincareBall 3 ∩
          ((Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})ᗮ : Set _) ∩
        Metric.sphere !₂[1, 1, 0] 1 ⊆ P := by
  have hnorm (a b c : ℝ) : ‖!₂[a, b, c]‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hV (a b c : ℝ) : !₂[a, b, c] ∈
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))})ᗮ ↔ c = 0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_single_left]
    simp
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ poincareBall 3 ∩
      (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} : Set _) :=
    ⟨by simp [poincareBall], Submodule.zero_mem _⟩
  rintro ⟨P, (⟨W, hW, rfl⟩ | ⟨V, c, -, r, -, -, hc, rfl⟩), h₁, h₂⟩
  ·
    have hz : !₂[(0 : ℝ), 0, 1 / 2] ∈ W := by
      have hm : !₂[(0 : ℝ), 0, 1 / 2] ∈ poincareBall 3 ∩
          (Submodule.span ℝ {(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))} : Set _) := by
        refine ⟨?_, Submodule.mem_span_singleton.2 ⟨1 / 2, ?_⟩⟩
        · rw [poincareBall, mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
          norm_num
        · ext i; fin_cases i <;> simp
      exact (h₁ hm).2
    have harc (a b : ℝ) (hab : (a - 1) ^ 2 + (b - 1) ^ 2 = 1) (hab' : a ^ 2 + b ^ 2 < 1) :
        !₂[a, b, 0] ∈ W := by
      refine (h₂ ⟨⟨?_, (hV a b 0).2 rfl⟩, ?_⟩).2
      · rw [poincareBall, mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hnorm]
        linarith
      · have hs : !₂[a, b, 0] - !₂[(1 : ℝ), 1, 0] = !₂[a - 1, b - 1, 0] := by
          ext i; fin_cases i <;> simp
        rw [mem_sphere_iff_norm, hs, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
          hnorm]
        linarith
    have hp := harc (1 / 5) (2 / 5) (by norm_num) (by norm_num)
    have hq := harc (2 / 5) (1 / 5) (by norm_num) (by norm_num)
    have htop : W = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      have hx : x = (x 0 * 5 / 3) • ((2 : ℝ) • !₂[(2 / 5 : ℝ), 1 / 5, 0] - !₂[1 / 5, 2 / 5, 0]) +
          (x 1 * 5 / 3) • ((2 : ℝ) • !₂[(1 / 5 : ℝ), 2 / 5, 0] - !₂[2 / 5, 1 / 5, 0]) +
          (2 * x 2) • !₂[(0 : ℝ), 0, 1 / 2] := by
        ext i; fin_cases i <;> simp <;> ring
      rw [hx]
      exact W.add_mem (W.add_mem (W.smul_mem _ (W.sub_mem (W.smul_mem _ hq) hp))
        (W.smul_mem _ (W.sub_mem (W.smul_mem _ hp) hq))) (W.smul_mem _ hz)
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hW
    exact absurd hW (by norm_num)
  ·
    have hr := mem_sphere_iff_norm.1 (h₁ h0).2
    rw [zero_sub, norm_neg] at hr
    rw [hr] at hc
    linarith

/-- The space `ℝ³` that holds the ball `D³` of `isUltraparallel_diameter_arc` is three-dimensional,
not two-dimensional: the printed standing assumption (the two-dimensional projective model) fails
at that instance.
See more: thurston-gt3m-notes, §2.4, unnumbered, p. 14.
Catalogue: qt-def-ultraparallel-lines. -/
theorem finrank_ne_two : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) ≠ 2 := by
  simp

end PoincareBallUltraparallelSkew
