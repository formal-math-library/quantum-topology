/-
A small lift of the first axis.
-/
import Canon.Other.Proofs.Lemmas.Analysis.FibreDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PlanarDiffeomorphism

/-!
# A small lift of the first axis

A positive diffeomorphism of space raises the first axis a little where it is far from the three
spheres of the round pants and moves nothing outside a thin tube about these parts of the axis.
It moves along vertical lines and is even in the second coordinate.

## Main results

* `CGP.PantsMoves.exists_axisLift`.
-/

noncomputable section

open Real Set
open scoped Manifold ContDiff

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parts of the first axis that are lifted. -/
def liftSet : Set ℝ :=
  {x | x ^ 2 < (19 / 20) ^ 2 ∨ ((61 / 20) ^ 2 < x ^ 2 ∧ x ^ 2 < (39 / 10) ^ 2)}

/-- The height of the lift before it is made small. -/
def liftShape (p : E3) : ℝ :=
  smoothTransition (1 - 4 * (p 1 ^ 2 + p 2 ^ 2)) *
    (smoothTransition ((19 / 20) ^ 2 - p 0 ^ 2) +
      smoothTransition ((p 0 ^ 2 - (61 / 20) ^ 2) * ((39 / 10) ^ 2 - p 0 ^ 2)))

private theorem contDiff_liftShape : ContDiff ℝ ∞ liftShape := by
  have hc : ∀ i, ContDiff ℝ ∞ fun p : E3 ↦ p i := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul
    (((hc 1).pow 2).add ((hc 2).pow 2))))).mul
    ((smoothTransition.contDiff.comp (contDiff_const.sub ((hc 0).pow 2))).add
      (smoothTransition.contDiff.comp ((((hc 0).pow 2).sub contDiff_const).mul
        (contDiff_const.sub ((hc 0).pow 2)))))

private theorem liftShape_nonneg (p : E3) : 0 ≤ liftShape p :=
  mul_nonneg (smoothTransition.nonneg _)
    (add_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))

private theorem liftShape_le (p : E3) : liftShape p ≤ 2 := by
  refine (mul_le_of_le_one_left (add_nonneg (smoothTransition.nonneg _)
    (smoothTransition.nonneg _)) (smoothTransition.le_one _)).trans ?_
  linarith [smoothTransition.le_one ((19 / 20 : ℝ) ^ 2 - p 0 ^ 2),
    smoothTransition.le_one ((p 0 ^ 2 - (61 / 20) ^ 2) * ((39 / 10) ^ 2 - p 0 ^ 2))]

private theorem liftShape_eq_zero {p : E3}
    (h : ¬(p 1 ^ 2 + p 2 ^ 2 < 1 / 4 ∧ p 0 ∈ liftSet)) : liftShape p = 0 := by
  by_cases h1 : p 1 ^ 2 + p 2 ^ 2 < 1 / 4
  · obtain ⟨hm, hs⟩ := not_or.1 (fun hx ↦ h ⟨h1, hx⟩)
    rw [liftShape, smoothTransition.zero_of_nonpos (x := (19 / 20 : ℝ) ^ 2 - p 0 ^ 2)
      (by linarith [not_lt.1 hm]), zero_add, smoothTransition.zero_of_nonpos
      (x := (p 0 ^ 2 - (61 / 20) ^ 2) * ((39 / 10) ^ 2 - p 0 ^ 2)), mul_zero]
    rcases not_and_or.1 hs with e | e
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 e])
        (by nlinarith [not_lt.1 e])
    · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith [not_lt.1 e]) (by linarith [not_lt.1 e])
  · rw [liftShape, smoothTransition.zero_of_nonpos (by linarith [not_lt.1 h1]), zero_mul]

private theorem liftShape_pos {p : E3} (h₁ : p 1 = 0) (h₂ : p 2 = 0) (h : p 0 ∈ liftSet) :
    0 < liftShape p := by
  refine mul_pos (smoothTransition.pos_of_pos (by simp [h₁, h₂])) ?_
  rcases h with h | ⟨h, h'⟩
  · exact add_pos_of_pos_of_nonneg (smoothTransition.pos_of_pos (sub_pos.2 h))
      (smoothTransition.nonneg _)
  · exact add_pos_of_nonneg_of_pos (smoothTransition.nonneg _)
      (smoothTransition.pos_of_pos (mul_pos (sub_pos.2 h) (sub_pos.2 h')))

private theorem eventually_liftShape_eq_zero :
    ∀ᶠ p : E3 in Filter.cocompact E3, liftShape p = 0 := by
  refine Filter.mem_cocompact.2 ⟨Metric.closedBall 0 5, isCompact_closedBall _ _, fun p hp ↦
    liftShape_eq_zero fun ⟨h, h'⟩ ↦ ?_⟩
  have hn : (5 : ℝ) < ‖p‖ := by simpa using hp
  have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have h0 : p 0 ^ 2 < (39 / 10) ^ 2 := by rcases h' with e | e <;> linarith [e]
  nlinarith

/-- The lift of the first axis: it adds a height `g` that vanishes off the tube about the lifted
parts of the axis and is positive on them. -/
theorem exists_axisLift :
    ∃ (Λ : E3 ≃ₘ[ℝ] E3) (g : E3 → ℝ),
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) Λ ∧
      (∀ p, Λ p = p + g p • EuclideanSpace.single 2 1) ∧ ContDiff ℝ ∞ g ∧
      (∀ p, 0 ≤ g p ∧ g p ≤ 1 / 20) ∧
      (∀ p, ¬(p 1 ^ 2 + p 2 ^ 2 < 1 / 4 ∧ p 0 ∈ liftSet) → g p = 0) ∧
      (∀ p, p 1 = 0 → p 2 = 0 → p 0 ∈ liftSet → 0 < g p) ∧
      (∀ p : E3, p 1 = 0 → fderiv ℝ g p (EuclideanSpace.single 1 1) = 0) ∧
      ∀ p, |fderiv ℝ g p (EuclideanSpace.single 2 1)| ≤ 1 / 2 := by
  have hs : HasCompactSupport liftShape := hasCompactSupport_iff_eventuallyEq.2
    ((Filter.coclosedCompact_eq_cocompact (X := E3)).symm ▸ eventually_liftShape_eq_zero)
  obtain ⟨C, hC⟩ := (contDiff_liftShape.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hs.fderiv (𝕜 := ℝ))
  set η : ℝ := min (1 / 40) (1 / (2 * |C| + 1)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  set g : E3 → ℝ := fun p ↦ η * liftShape p with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_const.mul contDiff_liftShape
  have hgd : ∀ p, ‖fderiv ℝ g p‖ ≤ 1 / 2 := fun p ↦ by
    rw [hg, fderiv_const_mul (contDiff_liftShape.differentiable (by simp) p), norm_smul,
      Real.norm_of_nonneg hη0.le]
    calc η * ‖fderiv ℝ liftShape p‖ ≤ 1 / (2 * |C| + 1) * |C| :=
          mul_le_mul (min_le_right _ _) ((hC p).trans (le_abs_self C)) (norm_nonneg _)
            (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith [abs_nonneg C]
  -- coordinates
  let L : E3 ≃L[ℝ] (EuclideanSpace ℝ (Fin 2)) × ℝ := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ (!₂[p 0, p 1], p 2)
      invFun := fun q ↦ !₂[q.1 0, q.1 1, q.2]
      map_add' := fun p q ↦ by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp
      map_smul' := fun c p ↦ by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp
      left_inv := fun p ↦ by
        ext i
        fin_cases i <;> simp
      right_inv := fun q ↦ by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i <;> simp }
  have hLe : L.symm ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = EuclideanSpace.single 2 1 := by
    show (!₂[(0 : EuclideanSpace ℝ (Fin 2)) 0, (0 : EuclideanSpace ℝ (Fin 2)) 1, 1] : E3) = _
    ext i
    fin_cases i <;> simp
  obtain ⟨Ψ, hΨ⟩ := Canon.exists_diffeomorph_fibre (v := g ∘ L.symm)
    (hgs.comp L.symm.contDiff) fun q w ↦ by
      rw [fderiv_comp q (hgs.differentiable (by simp) _) L.symm.differentiableAt,
        ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,
        show ((0 : EuclideanSpace ℝ (Fin 2)), w) = w • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) by
          simp, map_smul, hLe]
      refine ((fderiv ℝ g _).le_opNorm _).trans ?_
      rw [norm_smul, show ‖(EuclideanSpace.single 2 1 : E3)‖ = 1 by simp, mul_one]
      exact mul_le_mul_of_nonneg_right (hgd _) (norm_nonneg w)
  let Λ : E3 ≃ₘ[ℝ] E3 := (L.toDiffeomorph.trans Ψ).trans L.symm.toDiffeomorph
  have hΛ : ∀ p, Λ p = p + g p • EuclideanSpace.single 2 1 := fun p ↦ by
    show L.symm (Ψ (L p)) = _
    rw [hΨ, Function.comp_apply, L.symm_apply_apply,
      show ((L p).1, (L p).2 + g p) =
        L p + g p • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) by simp [Prod.ext_iff], map_add, map_smul,
      L.symm_apply_apply, hLe]
  have hzero : ∀ p, ¬(p 1 ^ 2 + p 2 ^ 2 < 1 / 4 ∧ p 0 ∈ liftSet) → g p = 0 := fun p hp ↦ by
    simp [hg, liftShape_eq_zero hp]
  refine ⟨Λ, g, Canon.isOrientationPreserving_of_eventually_eq_id
      (eventually_liftShape_eq_zero.mono fun p hp ↦ by simp [hΛ, hg, hp]),
    hΛ, hgs, fun p ↦ ⟨mul_nonneg hη0.le (liftShape_nonneg p), ?_⟩, hzero,
    fun p h₁ h₂ h ↦ mul_pos hη0 (liftShape_pos h₁ h₂ h), fun p h₁ ↦ ?_, fun p ↦ ?_⟩
  · exact (mul_le_mul (min_le_left _ _) (liftShape_le p) (liftShape_nonneg p)
      (by norm_num)).trans (by norm_num)
  · have hd : HasDerivAt (fun ε : ℝ ↦ g (p + ε • EuclideanSpace.single 1 1))
        (fderiv ℝ g p (EuclideanSpace.single 1 1)) 0 := by
      have hc : HasDerivAt (fun ε : ℝ ↦ p + ε • (EuclideanSpace.single 1 1 : E3))
          (EuclideanSpace.single 1 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single 1 1 : E3)).const_add p
      have := (show HasFDerivAt g (fderiv ℝ g p) p from
        (hgs.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
      exact this
    have heven : ∀ ε : ℝ, g (p + (-ε) • EuclideanSpace.single 1 1) =
        g (p + ε • EuclideanSpace.single 1 1) := fun ε ↦ by
      simp [hg, liftShape, h₁]
    have hneg := hd.scomp_of_eq 0 (hasDerivAt_neg (0 : ℝ)) (by simp)
    have := (hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
      (heven ε).symm)).unique hd
    simp at this
    linarith
  · rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ g p).le_opNorm _).trans ?_
    rw [show ‖(EuclideanSpace.single 2 1 : E3)‖ = 1 by simp, mul_one]
    exact hgd p

end CGP.PantsMoves

end
