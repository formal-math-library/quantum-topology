/-
The lens space as a quotient of the solid torus.
-/
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Manifold3.OrientedLensSpace

/-!
# The lens space as a quotient of the solid torus

The map `(z, w) ↦ (z √(1 - |w|²), w)` identifies the sphere `S³` with the quotient of the solid
torus `S¹ × D²` in which each longitude `S¹ × {w}` of the boundary becomes a point. It carries the
action `(z, w) ↦ (ζ z, ζ ^ q w)` on the solid torus to the action on the sphere, so a lens space
`L(p, q)` is the quotient of the solid torus by both relations.

## Main results

* `Checks.LensSpaceSolidTorus.toSphere_eq_iff`: the fibres of the map to the sphere.
* `Checks.LensSpaceSolidTorus.toSphere_rotate`: the map is equivariant.
* `Checks.LensSpaceSolidTorus.exists_isQuotientMap`: a lens space is a quotient of the solid torus.
-/

open Manifold3 Metric Topology
open scoped Manifold ContDiff

namespace Checks.LensSpaceSolidTorus

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The map `(z, w) ↦ (z √(1 - |w|²), w)` of the solid torus to the sphere of `ℂ²`. -/
noncomputable def toSphere (x : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[(x.1 : ℂ) * (√(1 - ‖(x.2 : ℂ)‖ ^ 2) : ℝ), (x.2 : ℂ)], by
    have h : ‖(x.2 : ℂ)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2.2)
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Circle.norm_coe, Real.sq_sqrt (sub_nonneg.2 h)]⟩

/-- The first coordinate of the image. -/
theorem toSphere_zero (x : Circle × closedBall (0 : ℂ) 1) :
    (toSphere x : EuclideanSpace ℂ (Fin 2)) 0 = (x.1 : ℂ) * (√(1 - ‖(x.2 : ℂ)‖ ^ 2) : ℝ) :=
  rfl

/-- The second coordinate of the image. -/
theorem toSphere_one (x : Circle × closedBall (0 : ℂ) 1) :
    (toSphere x : EuclideanSpace ℂ (Fin 2)) 1 = x.2 :=
  rfl

/-- The map to the sphere is continuous. -/
theorem continuous_toSphere : Continuous toSphere := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · change Continuous fun x : Circle × closedBall (0 : ℂ) 1 =>
      (x.1 : ℂ) * (√(1 - ‖(x.2 : ℂ)‖ ^ 2) : ℝ)
    fun_prop
  · change Continuous fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)
    fun_prop

/-- A unit complex number times the square root is determined by the number unless the root is
zero. -/
theorem mul_sqrt_eq_iff (a b : Circle) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    (a : ℂ) * (√(1 - ‖w‖ ^ 2) : ℝ) = (b : ℂ) * (√(1 - ‖w‖ ^ 2) : ℝ) ↔ a = b ∨ ‖w‖ = 1 := by
  have h₂ : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw)
  rw [mul_eq_mul_right_iff, Circle.ext_iff, Complex.ofReal_eq_zero, Real.sqrt_eq_zero
    (sub_nonneg.2 h₂), sub_eq_zero, eq_comm (a := (1 : ℝ)),
    pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]

/-- Two points of the solid torus have the same image in the sphere exactly when they are equal or
lie on one longitude of the boundary. -/
theorem toSphere_eq_iff (x y : Circle × closedBall (0 : ℂ) 1) :
    toSphere x = toSphere y ↔ x.2 = y.2 ∧ (x.1 = y.1 ∨ ‖(x.2 : ℂ)‖ = 1) := by
  rw [← mul_sqrt_eq_iff _ _ x.2.2]
  constructor
  · intro h
    have h₂ : (x.2 : ℂ) = y.2 := by rw [← toSphere_one, h, toSphere_one]
    refine ⟨Subtype.ext h₂, ?_⟩
    rw [← toSphere_zero, h, toSphere_zero, h₂]
  · rintro ⟨h₂, h₁⟩
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h₁.trans (by rw [h₂]; rfl)
    · exact congrArg Subtype.val h₂

/-- Every point of the sphere is the image of a point of the solid torus. -/
theorem surjective_toSphere : Function.Surjective toSphere := by
  intro u
  have h : ‖(u : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(u : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
    rw [← Fin.sum_univ_two (fun i => ‖(u : EuclideanSpace ℂ (Fin 2)) i‖ ^ 2),
      ← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere u, one_pow]
  have h₁ : ‖(u : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ 1 := by
    nlinarith [sq_nonneg ‖(u : EuclideanSpace ℂ (Fin 2)) 0‖,
      norm_nonneg ((u : EuclideanSpace ℂ (Fin 2)) 1)]
  have h₀ : √(1 - ‖(u : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2) = ‖(u : EuclideanSpace ℂ (Fin 2)) 0‖ := by
    rw [← eq_sub_iff_add_eq.2 h, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨(Circle.exp ((u : EuclideanSpace ℂ (Fin 2)) 0).arg,
    ⟨(u : EuclideanSpace ℂ (Fin 2)) 1, mem_closedBall_zero_iff.2 h₁⟩), ?_⟩
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · refine (toSphere_zero _).trans ?_
    simp only [h₀, Circle.coe_exp]
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  · rfl

/-- The map carries the action of the unit complex numbers on the two factors of the solid torus to
the action on the coordinates of the sphere. -/
theorem toSphere_rotate (a b : Circle) (x y : Circle × closedBall (0 : ℂ) 1) (h₁ : y.1 = a * x.1)
    (h₂ : (y.2 : ℂ) = b * x.2) :
    toSphere y = ComplexSphere.rot a b (toSphere x) := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  · refine (toSphere_zero y).trans (.trans ?_ (ComplexSphere.rot_zero a b _).symm)
    rw [toSphere_zero, h₁, h₂, norm_mul, Circle.norm_coe, one_mul, Circle.coe_mul, mul_assoc]
  · exact h₂.trans (ComplexSphere.rot_one a b (toSphere x)).symm

/-- An oriented lens space `L(p, q)` is the quotient of the solid torus `S¹ × D²` in which `(z, w)`
becomes equal to its images under the powers of `(z, w) ↦ (ζ z, ζ ^ q w)`, `ζ = exp (2πi/p)`, and
each longitude of the boundary becomes a point. -/
theorem exists_isQuotientMap {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
    (h : IsOrientedLensSpace p q o) :
    ∃ g : Circle × closedBall (0 : ℂ) 1 → M, IsQuotientMap g ∧ ∀ x y, g x = g y ↔ ∃ k : ℤ,
      (y.2 : ℂ) = (Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) * (x.2 : ℂ) ∧
        (y.1 = Circle.exp (2 * Real.pi / p) ^ k * x.1 ∨ ‖(x.2 : ℂ)‖ = 1) := by
  obtain ⟨-, π, hπ, -⟩ := h
  refine ⟨(π ∘ complexCoordinates) ∘ toSphere, hπ.isQuotientMap.comp
    (continuous_toSphere.isClosedMap.isQuotientMap continuous_toSphere surjective_toSphere),
    fun x y => (hπ.eq_iff_exists_zpow _ _).trans (exists_congr fun k => ?_)⟩
  rw [and_comm]
  refine and_congr_right fun h₂ => ?_
  have hn : ‖(y.2 : ℂ)‖ = ‖(x.2 : ℂ)‖ := by
    rw [← toSphere_one y, h₂, norm_mul, Circle.norm_coe, one_mul, toSphere_one]
  rw [toSphere_zero, toSphere_zero, hn, ← mul_assoc, ← Circle.coe_mul, mul_sqrt_eq_iff _ _ x.2.2]

end Checks.LensSpaceSolidTorus
