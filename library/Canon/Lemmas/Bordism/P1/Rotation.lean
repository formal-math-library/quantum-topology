/-
Rotated p₁-structures.
-/
import Canon.Lemmas.Manifold.P1Structure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rotated `p₁`-structures

The values of a p₁-structure are turned by the diagonal matrices with the entries `exp (s i)`,
`exp (-s i)` and `1`.  If the angle `s` vanishes on the boundary, the result is homotopic to the
given structure relative to the boundary.  Its values are not all real if the given ones are and the
angle is not always a multiple of `π`.

## Main results

* `Manifold.P1Lift.rotate`, `Manifold.P1Lift.homotopic_rotate`: rotations and homotopies.
* `Manifold.P1Lift.IsReal`: structures with real values.
-/

open scoped Manifold ContDiff
open Module Complex

noncomputable section

namespace Manifold.P1Lift

/-- The diagonal matrix with the entries `exp (s i)`, `exp (-s i)` and `1`. -/
def rotation (s : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![exp (s * I), exp (-(s * I)), 1]

theorem continuous_rotation : Continuous rotation := by
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem hasPosDet_rotation (s : ℝ) : HasPosDet (rotation s) :=
  ⟨1, one_pos, by simp [rotation, Matrix.det_diagonal, Fin.prod_univ_three, ← exp_add]⟩

theorem rotation_zero : rotation 0 = 1 := by
  rw [rotation, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I' 1 M] {o : Orientation I' M}
  {k : ℕ}

/-- The p₁-structure `α` turned at the point `x` by the angle `s x`. -/
def rotate (α : P1Lift o k) (s : M → ℝ) (hs : Continuous s) : P1Lift o k :=
  α.twist (fun x => rotation (s x)) (continuous_rotation.comp hs) fun x => hasPosDet_rotation (s x)

/-- A rotation by an angle that vanishes on the boundary is a homotopy relative to the boundary. -/
theorem homotopic_rotate (α : P1Lift o k) {s : M → ℝ} (hs : Continuous s)
    (h : ∀ x ∈ I'.boundary M, s x = 0) : α.Homotopic (α.rotate s hs) := by
  refine ⟨fun t => α.rotate (fun x => t * s x) (continuous_const.mul hs), ?_, ?_, ?_, ?_⟩
  · refine ext_toFun (funext fun x => LinearMap.ext fun u => ?_)
    simp [rotate, twist_toFun, rotation_zero]
  · refine ext_toFun (funext fun x => LinearMap.ext fun u => ?_)
    simp [rotate, twist_toFun]
  · exact (continuous_rotation.comp ((continuous_subtype_val.comp continuous_fst).mul (hs.comp
      ((FiberBundle.continuous_proj E (TangentSpace I')).comp
        (continuous_snd.comp continuous_snd))))).matrix_mulVec
      (α.continuous_toFun.comp continuous_snd)
  · intro t x hx
    refine LinearMap.ext fun u => ?_
    simp [rotate, twist_toFun, h x hx, rotation_zero]

/-- The values of the p₁-structure `α` are real vectors. -/
def IsReal (α : P1Lift o k) : Prop :=
  ∀ x u i, (α.toFun x u i).im = 0

/-- No coordinate of a p₁-structure vanishes at a point. -/
theorem exists_toFun_ne_zero (α : P1Lift o k) (x : M) (i : Fin 3) :
    ∃ u, α.toFun x u i ≠ 0 := by
  by_contra! h
  obtain ⟨r, hr, -, hdet⟩ := α.det_sign x (finBasis ℝ _)
  exact hr (ofReal_eq_zero.1 (hdet.symm.trans (Matrix.det_eq_zero_of_row_eq_zero i fun j => h _)))

/-- A real p₁-structure turned by an angle that is not a multiple of `π` is not real. -/
theorem IsReal.not_isReal_rotate {α : P1Lift o k} (hα : α.IsReal) {s : M → ℝ}
    (hs : Continuous s) {x : M} (hx : Real.sin (s x) ≠ 0) : ¬ (α.rotate s hs).IsReal := by
  intro h
  obtain ⟨u, hu⟩ := α.exists_toFun_ne_zero x 0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : ℂ) = α.toFun x u 0 := ⟨_, Complex.ext rfl (hα x u 0).symm⟩
  have h0 := h x u 0
  rw [rotate, twist_toFun, rotation, Matrix.mulVec_diagonal, ← hr] at h0
  rw [← hr, ofReal_ne_zero] at hu
  refine mul_ne_zero hx hu (Eq.trans ?_ h0)
  simp [exp_ofReal_mul_I_im]

variable {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J 1 M'] {o' : Orientation J M'}

/-- A diffeomorphism that carries one p₁-structure to another keeps reality. -/
theorem isReal_iff_of_diffeomorph {α : P1Lift o k} {β : P1Lift o' k}
    (Φ : M ≃ₘ^∞⟮I', J⟯ M')
    (h : ∀ x u, α.toFun x u = β.toFun (Φ x) (u.1, mfderiv I' J Φ x u.2)) : α.IsReal ↔ β.IsReal := by
  refine ⟨fun hα y v i => ?_,
    fun hβ x u i => (congrArg (fun w => (w i).im) (h x u)).trans (hβ _ _ i)⟩
  obtain ⟨x, rfl⟩ := Φ.surjective y
  obtain ⟨u, hu⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) x).surjective v.2
  refine Eq.trans ?_ (hα x (v.1, u) i)
  rw [h]
  exact congrArg (fun w => (β.toFun (Φ x) (v.1, w) i).im) hu.symm

end Manifold.P1Lift
