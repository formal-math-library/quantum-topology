import Canon.AlgebraicTopology.SingularHomology.Excision
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open CategoryTheory Set

namespace HT.Witnesses.AlgebraicTopology.SingularHomology.Excision

/-- The plane `ℝ²`, as the ambient space of the sphere `𝕊 1` of the library. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin ((1 : ℕ) + 1))

/-- The circle `S¹ ⊆ ℝ²` as a topological space, spelled as the library's `𝕊 1`. -/
abbrev circle : TopCat.{0} := TopCat.of (Metric.sphere (0 : Plane) 1)

/-- A point of the plane lies on the unit circle iff `a² + b² = 1`. -/
theorem mem_circle_iff (p : Plane) : p ∈ Metric.sphere (0 : Plane) 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  have e : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [mem_sphere_zero_iff_norm, ← e]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have h0 := norm_nonneg p
    nlinarith [sq_nonneg (‖p‖ - 1), sq_nonneg (‖p‖ + 1)]

/-- The squaring map of the plane, `(a, b) ↦ (a² - b², 2ab)` (`z ↦ z²` on `ℂ`). -/
def sq (p : Plane) : Plane := !₂[p 0 ^ 2 - p 1 ^ 2, 2 * p 0 * p 1]

@[simp] theorem sq_apply_zero (p : Plane) : sq p 0 = p 0 ^ 2 - p 1 ^ 2 := rfl

@[simp] theorem sq_apply_one (p : Plane) : sq p 1 = 2 * p 0 * p 1 := rfl

theorem continuous_sq : Continuous sq := by
  unfold sq
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> simp <;> fun_prop)

/-- Squaring maps the unit circle to itself. -/
theorem sq_mem_circle (p : Metric.sphere (0 : Plane) 1) : sq p.1 ∈ Metric.sphere (0 : Plane) 1 := by
  rw [mem_circle_iff, sq_apply_zero, sq_apply_one]
  have h := (mem_circle_iff p.1).1 p.2
  calc (p.1 0 ^ 2 - p.1 1 ^ 2) ^ 2 + (2 * p.1 0 * p.1 1) ^ 2 = (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 2 := by
        ring
    _ = 1 := by rw [h, one_pow]

/-- The doubling map `S¹ → S¹`, `z ↦ z²`. -/
def doubling : circle ⟶ circle :=
  TopCat.ofHom ⟨fun p ↦ ⟨sq p.1, sq_mem_circle p⟩,
    (continuous_sq.comp continuous_subtype_val).subtype_mk sq_mem_circle⟩

@[simp] theorem doubling_apply (p : circle) : (doubling p).1 = sq p.1 := rfl

/-- The base point `x = (1, 0)` of the circle. -/
def basePoint : circle := ⟨!₂[1, 0], by rw [mem_circle_iff]; simp⟩

/-- The open right half-circle `{(a, b) ∈ S¹ | a > 0}`. -/
def rightHalf : Set circle := {p | 0 < p.1 0}

theorem isOpen_rightHalf : IsOpen rightHalf :=
  isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- On the right half-circle, `x = (1, 0)` is the only point with `z² = 1`. -/
theorem eq_basePoint_of_mem_rightHalf (p : circle) (hp : p ∈ rightHalf)
    (h : doubling p = doubling basePoint) : p = basePoint := by
  have hp' : 0 < p.1 0 := hp
  have h0 : p.1 0 ^ 2 - p.1 1 ^ 2 = 1 := by
    have := congrArg (fun q : circle ↦ q.1 0) h
    simpa [doubling, basePoint] using this
  have h1 : 2 * p.1 0 * p.1 1 = 0 := by
    have := congrArg (fun q : circle ↦ q.1 1) h
    simpa [doubling, basePoint] using this
  have hb : p.1 1 = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · nlinarith
    · exact h2
  have ha : p.1 0 = 1 := by
    rw [hb] at h0
    nlinarith
  apply Subtype.ext
  ext i
  fin_cases i
  · simpa [basePoint] using ha
  · simpa [basePoint] using hb

/-- Local-degree data for the doubling map `z ↦ z²` of `S¹` at `x = (1, 0)`: `U` the open right
half-circle (which separates `x` from the other preimage `(-1, 0)` of `f x = (1, 0)`), `V = S¹`.
 -/
def doublingLocalDegreeData : TopCat.LocalDegreeData (n := 1) doubling basePoint where
  U := rightHalf
  V := univ
  isOpen_U := isOpen_rightHalf
  isOpen_V := isOpen_univ
  mem_U := show (0 : ℝ) < (!₂[(1 : ℝ), 0] : Plane) 0 by simp
  mapsTo := mapsTo_univ _ _
  eq_of_mem := eq_basePoint_of_mem_rightHalf

/-- The other preimage `(-1, 0)` of `f x` shows the half-circle `U` is needed: `U = S¹` fails. -/
theorem doubling_neg_basePoint :
    doubling ⟨!₂[-1, 0], by rw [mem_circle_iff]; simp⟩ = doubling basePoint := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [doubling, basePoint]

end HT.Witnesses.AlgebraicTopology.SingularHomology.Excision
