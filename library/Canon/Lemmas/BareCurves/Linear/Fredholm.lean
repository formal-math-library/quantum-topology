/-
Cauchy-Riemann operators on a compact surface with boundary are Fredholm operators.
-/
import Canon.Lemmas.BareCurves.Linear.Cutoff
import Canon.Lemmas.BareCurves.Linear.Parametrix
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# The Fredholm property

By the elliptic estimate a Cauchy-Riemann operator has a finite dimensional kernel and closed range.
Its range has finite codimension since it is onto up to a compact operator.

## Main results

* `BareCurves.isFredholm_operator`: the Fredholm property.
-/

open FloerAnalysis Metric Set SkeinCount Topology
open scoped Manifold

noncomputable section

namespace BareCurves

/-- An operator with closed range that is onto up to a compact operator has a range of finite
codimension. -/
theorem finiteDimensional_quotient {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {D : X →L[ℝ] Y} (hD : IsClosed (D.range : Set Y)) {K : Z →L[ℝ] Y} (hK : IsCompactOperator K)
    {T : Set Y} (hT : Dense T) {C : ℝ} (h : ∀ y ∈ T, ‖y‖ ≤ 1 → ∃ x z, ‖z‖ ≤ C ∧ D x = y + K z) :
    FiniteDimensional ℝ (Y ⧸ D.range) := by
  obtain ⟨P, hP, hKP⟩ := hK.image_closedBall_subset_compact C
  have hc : Continuous (D.range.mkQ) := continuous_quot_mk
  have hPc : IsCompact ((fun y => -D.range.mkQ y) '' P) := hP.image hc.neg
  refine .of_isCompact_closedBall₀ ℝ (half_pos one_pos) (hPc.of_isClosed_subset isClosed_closedBall
    fun a ha => ?_)
  obtain ⟨y, rfl, hy⟩ := Submodule.Quotient.norm_mk_lt a (half_pos one_pos)
  have hy1 : y ∈ ball 0 1 := by
    rw [mem_closedBall_zero_iff] at ha
    rw [mem_ball_zero_iff]
    linarith
  refine closure_minimal (s := ball 0 1 ∩ T)
    (t := D.range.mkQ ⁻¹' ((fun y => -D.range.mkQ y) '' P)) (fun b hb => ?_)
    (hPc.isClosed.preimage hc) (hT.open_subset_closure_inter isOpen_ball hy1)
  obtain ⟨x, z, hz, hx⟩ := h b hb.2 (mem_ball_zero_iff.1 hb.1).le
  refine ⟨K z, hKP ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩, ?_⟩
  have h2 : D.range.mkQ (b + K z) = 0 := by
    rw [← hx]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  rw [map_add] at h2
  exact (eq_neg_of_add_eq_zero_left h2).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- **The Fredholm property.** -/
theorem isFredholm_operator (A : potentials S n) : (operator A).IsFredholm := by
  have h0 : (operator (0 : potentials S n)).IsFredholm := by
    obtain ⟨C, hC⟩ := exists_norm_le S n
    obtain ⟨h1, h2⟩ := semiFredholm_of_norm_le (operator 0) (inclusion S n)
      (isCompactOperator_inclusion S n) (C := C) fun u => by
        rw [add_comm]
        exact hC u
    obtain ⟨K, C', hK, hC'⟩ := exists_parametrix S n
    refine isFredholm_of_semiFredholm h1 h2 (finiteDimensional_quotient h2 hK
      (T := {y | ∃ η : antilinearForms S n, (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), η.1 p = 0) ∧
        ofForm S n η = y}) ?_ (C := max C' 0) ?_)
    · refine dense_iff.2 fun y r hr => ?_
      obtain ⟨f, hf⟩ := denseRange_iff.1 (denseRange_ofForm S n) y (r / 2) (half_pos hr)
      obtain ⟨-, g, -, hg, hgf⟩ := exists_form_cutoff f (half_pos hr)
      refine ⟨ofForm S n g, ?_, g, hg, rfl⟩
      rw [← dist_eq_norm] at hgf
      rw [mem_ball]
      linarith [dist_triangle_right (ofForm S n g) y (ofForm S n f)]
    · rintro _ ⟨η, hη, rfl⟩ h3
      obtain ⟨u, v, hv, hu⟩ := hC' η hη
      exact ⟨u, v, hv.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans
        (mul_le_of_le_one_right (le_max_right _ _) h3)), hu⟩
  have h4 := (isFredholm_add_compact h0 (isCompactOperator_sub A 0)).1
  rwa [add_sub_cancel] at h4

end BareCurves

end
