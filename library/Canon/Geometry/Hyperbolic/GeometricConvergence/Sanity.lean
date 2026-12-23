import Canon.Geometry.Hyperbolic.GeometricConvergence
import Canon.Geometry.Hyperbolic.IdealTetrahedron.Sanity

section GeometricConvergenceSanity

noncomputable section

open scoped MatrixGroups ENNReal Topology
open Filter UpperHalfSpace Matrix.SpecialLinearGroup

namespace GeometricConvergence.Sanity

/-- The point `(0, 0, z)` of `H³`. -/
def vpt (z : ℝ) (hz : 0 < z) : UpperHalfSpace := ⟨!₂[0, 0, z], by simpa using hz⟩

theorem norm_sub_sq (p q : UpperHalfSpace) :
    ‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2 + (p.1 2 - q.1 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem moebius_parabolicTranslation (w : ℂ) (q : Quaternion ℝ) :
    (parabolicTranslation w).moebiusQuaternion q = q + (w : Quaternion ℝ) := by
  have h00 : parabolicTranslation w 0 0 = 1 := rfl
  have h01 : parabolicTranslation w 0 1 = w := rfl
  have h10 : parabolicTranslation w 1 0 = 0 := rfl
  have h11 : parabolicTranslation w 1 1 = 1 := rfl
  simp [Matrix.SpecialLinearGroup.moebiusQuaternion, h00, h01, h10, h11]

/-- `d(p, q) ≥ 0` for the distance `UpperHalfSpace.hyperbolicDist` of `H³` used by the quotient
distance. Catches a distance formula that goes negative, or a denominator `z_p - z_q` that can be
negative.
Catalogue: qt-con-the-space-h-of-isometry-classes-of-complete-finite-volume-hy. -/
theorem hyperbolicDist_nonneg (p q : UpperHalfSpace) : 0 ≤ hyperbolicDist p q :=
  mul_nonneg zero_le_two (Real.arsinh_nonneg_iff.2 (div_nonneg (norm_nonneg _)
    (mul_nonneg zero_le_two (Real.sqrt_nonneg _))))

/-- The cosh form of the distance of `H³`: `cosh d(p, q) = 1 + ‖p - q‖² / (2 z_p z_q)`, the
formula of the source, for the `2 arsinh` form `UpperHalfSpace.hyperbolicDist`. -/
theorem cosh_hyperbolicDist (p q : UpperHalfSpace) :
    Real.cosh (hyperbolicDist p q) =
      1 + ‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ ^ 2 / (2 * p.1 2 * q.1 2) := by
  have hz := mul_pos p.height_pos q.height_pos
  rw [hyperbolicDist, Real.cosh_two_mul, Real.cosh_sq, Real.sinh_arsinh, div_pow, mul_pow,
    Real.sq_sqrt hz.le]
  field_simp
  ring

/-- The arcosh form of the distance of `H³`, `d(p, q) = arcosh (1 + ‖p - q‖² / (2 z_p z_q))`. -/
theorem hyperbolicDist_eq_arcosh (p q : UpperHalfSpace) :
    hyperbolicDist p q =
      Real.arcosh (1 + ‖(p : EuclideanSpace ℝ (Fin 3)) - q‖ ^ 2 / (2 * p.1 2 * q.1 2)) := by
  rw [← cosh_hyperbolicDist, Real.arcosh_cosh (hyperbolicDist_nonneg p q)]

/-- Degenerate case: for `ε ≤ 0` the thick part is the whole manifold (elements with fixed
points move them a distance `0 ≥ ε`). Catches a thick part defined by a strict inequality, or
one that removes the fixed points of `Γ`.
Catalogue: qt-def-geometric-convergence-of-hyperbolic-manifolds. -/
theorem quotientThickPart_of_nonpos (Γ : Subgroup SL(2, ℂ)) {ε : ℝ} (hε : ε ≤ 0) :
    quotientThickPart Γ ε = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ _ _ _ _ => hε.trans (hyperbolicDist_nonneg _ _)

/-- Degenerate case: if `Γ ⊆ {±1}` (so `H³/Γ = H³`), there are no non-trivial loops and the
thick part is everything, for every `ε`; `-1` acts trivially and is not a loop. Catches a thick
part that counts `-1` as a non-trivial loop, which would make every point thin once
`-1 ∈ Γ`. Catalogue: qt-def-geometric-convergence-of-hyperbolic-manifolds. -/
theorem quotientThickPart_of_le_pm_one (Γ : Subgroup SL(2, ℂ)) (hΓ : ∀ g ∈ Γ, g = 1 ∨ g = -1)
    (ε : ℝ) : quotientThickPart Γ ε = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ g hg h1 h2 => ((hΓ g hg).elim h1 h2).elim

/-- The parabolic translation by `1` moves `(0, 0, z)` a distance `arcosh(1 + 1 / (2 z²))`.
Catches a missing factor `2` or a wrong height normalisation.
Catalogue: qt-con-the-space-h-of-isometry-classes-of-complete-finite-volume-hy. -/
theorem hyperbolicDist_parabolicTranslation_one (z : ℝ) (hz : 0 < z) :
    hyperbolicDist (vpt z hz) (parabolicTranslation 1 • vpt z hz) =
      Real.arcosh (1 + 1 / (2 * z ^ 2)) := by
  have e0 : (parabolicTranslation 1 • vpt z hz).1 0 = 1 := by
    change ((parabolicTranslation 1).moebiusQuaternion (vpt z hz).toQuaternion).re = 1
    rw [moebius_parabolicTranslation]
    simp [vpt, Quaternion.re_one]
  have e1 : (parabolicTranslation 1 • vpt z hz).1 1 = 0 := by
    change ((parabolicTranslation 1).moebiusQuaternion (vpt z hz).toQuaternion).imI = 0
    rw [moebius_parabolicTranslation]
    simp [vpt, Quaternion.imI_one]
  have e2 : (parabolicTranslation 1 • vpt z hz).1 2 = z := by
    change ((parabolicTranslation 1).moebiusQuaternion (vpt z hz).toQuaternion).imJ = z
    rw [moebius_parabolicTranslation]
    simp [vpt, Quaternion.imJ_one]
  rw [hyperbolicDist_eq_arcosh, norm_sub_sq, e0, e1, e2]
  congr 1
  simp only [vpt]
  simp
  ring

/-- A cusp reaches into every thin part: if `Γ` contains a parabolic translation, then for every
`ε > 0` some point of `H³/Γ` (high up the cusp) is not in the `ε`-thick part. Catches a thick
part that ignores parabolic elements, or that asks only that some lift be moved `ε`.
Catalogue: qt-def-geometric-convergence-of-hyperbolic-manifolds. -/
theorem exists_not_mem_quotientThickPart {Γ : Subgroup SL(2, ℂ)}
    (hΓ : parabolicTranslation 1 ∈ Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, x ∉ quotientThickPart Γ ε := by
  obtain ⟨c, hc0, hcε⟩ : ∃ c : ℝ, 0 < c ∧ Real.cosh ε = 1 + c :=
    ⟨Real.cosh ε - 1, by linarith [Real.one_lt_cosh.2 hε.ne'], by ring⟩
  obtain ⟨z, hz1, hcz⟩ : ∃ z : ℝ, 1 ≤ z ∧ c * z = c + 1 :=
    ⟨1 + 1 / c, by linarith [one_div_pos.2 hc0],
      by rw [mul_add, mul_one, mul_one_div, div_self hc0.ne']⟩
  have hz : 0 < z := by linarith
  refine ⟨Quot.mk _ (vpt z hz), fun h => ?_⟩
  have h1 : parabolicTranslation 1 ≠ 1 := by
    intro h
    have := congrArg (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    norm_num [parabolicTranslation] at this
  have h2 : parabolicTranslation 1 ≠ -1 := by
    intro h
    have := congrArg (fun g : SL(2, ℂ) => (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
    rw [Matrix.SpecialLinearGroup.coe_neg] at this
    norm_num [parabolicTranslation] at this
  have hle := h (vpt z hz) rfl _ hΓ h1 h2
  rw [hyperbolicDist_parabolicTranslation_one] at hle
  have hlt : 1 / (2 * z ^ 2) < c := by
    rw [div_lt_iff₀ (by positivity)]
    have : c * (2 * z ^ 2) = 2 * (c + 1) * z := by rw [← hcz]; ring
    rw [this]
    nlinarith
  have := (Real.arcosh_lt_arcosh (by positivity) (by positivity)).2
    (show 1 + 1 / (2 * z ^ 2) < Real.cosh ε by linarith)
  rw [Real.arcosh_cosh hε.le] at this
  linarith

end GeometricConvergence.Sanity

end
end GeometricConvergenceSanity
