/-
Tests for the regular ideal tetrahedron and the constant `v₃`.
-/
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Hyperbolic.FigureEightVolume
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# Tests for the volume `v₃` of the regular ideal tetrahedron

* Value: `v₃ = 3 Λ(π/3)`, where `Λ` is the Lobachevsky function.  The volume is computed by
  integrating `1 / t³` over the heights, which leaves the integral of `1 / (2 (1 - |z|²))` over
  the triangle, and then in polar coordinates.  Numerically `1.01493 < v₃ < 1.01496`.
* The hyperbolic volume of the regular ideal tetrahedron is finite, so that nothing is lost in
  reading it as a real number, and `v₃` is positive.
* The tetrahedron is ideal and regular: its vertices in the boundary plane are the three cube
  roots of unity, and it is mapped onto itself by the rotation of order three about the vertical
  axis and by a Möbius transformation that carries the vertex `1` to the vertex `∞`, so that its
  symmetries permute the four vertices transitively.
* Largest volume: `Λ(α) + Λ(β) + Λ(γ) ≤ v₃` for positive angles of sum `π`.
* Twice `v₃` is the value at `0` of the volume function of the figure-eight knot: two regular
  ideal tetrahedra make up the knot complement.
-/

namespace Hyperbolic

open MeasureTheory

/-- The hyperbolic volume of the regular ideal tetrahedron is `3 Λ(π/3)`. -/
theorem hyperbolicVolume_regularIdealTetrahedron :
    UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * lobachevsky (Real.pi / 3)) :=
  TetrahedronAux.volume_tetrahedron

/-- The constant `v₃` is `3 Λ(π/3)`. -/
theorem v3_eq_three_mul_lobachevsky : v3 = 3 * lobachevsky (Real.pi / 3) := by
  rw [v3, hyperbolicVolume_regularIdealTetrahedron, ENNReal.toReal_ofReal]
  linarith [three_mul_lobachevsky_pi_div_three_bounds.1]

/-- Numerically, `v₃ = 1.0149…`. -/
theorem v3_bounds : 1.01493 < v3 ∧ v3 < 1.01496 := by
  rw [v3_eq_three_mul_lobachevsky]
  exact three_mul_lobachevsky_pi_div_three_bounds

/-- The constant `v₃` is positive. -/
theorem v3_pos : 0 < v3 := by
  linarith [v3_bounds.1]

/-- The hyperbolic volume of the regular ideal tetrahedron is finite: it is the real number `v₃`,
and no default value is used in reading the measure as a real number. -/
theorem ofReal_v3 :
    ENNReal.ofReal v3 = UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron := by
  rw [v3_eq_three_mul_lobachevsky, hyperbolicVolume_regularIdealTetrahedron]

/-- The regular ideal tetrahedron is ideal, with the three cube roots of unity as its vertices in
the boundary plane: a point `z` of the boundary plane is approached by points of the tetrahedron
of arbitrarily small height exactly when `z³ = 1`. -/
theorem v3.exists_mem_regularIdealTetrahedron_near_iff (z : ℂ) :
    (∀ ε > 0, ∃ p ∈ v3.regularIdealTetrahedron, ‖p.z - z‖ < ε ∧ p.t < ε) ↔ z ^ 3 = 1 :=
  TetrahedronAux.exists_mem_near_iff z

/-- The regular ideal tetrahedron is mapped onto itself by a rotation of order three about the
vertical axis: the Möbius transformation `(z, t) ↦ (e^{2πi/3} z, t)`, which fixes the vertex `∞`
and permutes the three cube roots of unity cyclically. -/
theorem v3.exists_moebius_rotation_image_regularIdealTetrahedron :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (∀ p : UpperHalfSpace, (moebius g p).z = ⟨-1 / 2, √3 / 2⟩ * p.z ∧ (moebius g p).t = p.t) ∧
        moebius g '' v3.regularIdealTetrahedron = v3.regularIdealTetrahedron :=
  ⟨TetrahedronAux.vertexRotation,
    fun p => ⟨TetrahedronAux.vertexRotation_smul_z p, TetrahedronAux.vertexRotation_smul_t p⟩,
    TetrahedronAux.image_moebius_vertexRotation⟩

/-- The regular ideal tetrahedron is mapped onto itself by a Möbius transformation that carries
the vertex `1` to the vertex `∞`: the transformation `z ↦ (z + 2) / (z - 1)` of the boundary
plane, under which the height of the image of `(z, t)` is `3t / (|z - 1|² + t²)`, unbounded near
the vertex `1`.  With the rotation this shows that the symmetries of the tetrahedron permute its
four vertices transitively. -/
theorem v3.exists_moebius_image_regularIdealTetrahedron :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (∀ p : UpperHalfSpace,
        (moebius g p).t = 3 * p.t / ((p.z.re - 1) ^ 2 + p.z.im ^ 2 + p.t ^ 2)) ∧
        moebius g '' v3.regularIdealTetrahedron = v3.regularIdealTetrahedron :=
  ⟨TetrahedronAux.vertexSwap, TetrahedronAux.vertexSwap_smul_t,
    TetrahedronAux.image_moebius_vertexSwap⟩

/-- The regular ideal tetrahedron has the largest volume: for positive angles `α`, `β`, `γ` of
sum `π`, the sum `Λ(α) + Λ(β) + Λ(γ)` is at most `v₃`, its value at `α = β = γ = π/3`.  That sum
is the volume of the ideal tetrahedron with dihedral angles `α`, `β`, `γ`, a formula that is
proved here for the regular tetrahedron only. -/
theorem lobachevsky_add_add_le_v3 {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) : lobachevsky α + lobachevsky β + lobachevsky γ ≤ v3 := by
  rw [v3_eq_three_mul_lobachevsky]
  exact lobachevsky_add_add_le hα hβ hγ h

/-- Twice `v₃` is the value at `0` of the volume function of the figure-eight knot, whose
complement is made of two regular ideal tetrahedra. -/
theorem two_mul_v3 : 2 * v3 = figureEightVolume 0 := by
  have h : figureEightVolume 0 = 6 * lobachevsky (Real.pi / 3) := by simp [figureEightVolume]
  rw [v3_eq_three_mul_lobachevsky, h]
  ring

end Hyperbolic
