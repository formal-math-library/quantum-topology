/-
The normal of a direction given by a spinor.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Canon.SeibergWitten.Dirac
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The normal given by a spinor

The rotation of a spinor of a vector `v` sends the pole to the direction of `v`, so it sends
`(0, 1)` to a unit vector orthogonal to `v` (`HeegaardFloer.spinorNormal`).  A factor `μ` of the
spinor turns this normal by the angle of `conj μ ^ 2` in the positive sense about `v`
(`HeegaardFloer.spinorNormal_mul`).
-/

open scoped Manifold ContDiff Topology
open Set Matrix PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace HeegaardFloer

/-- A vector of `ℝ × ℂ` as a vector of `ℝ³`. -/
def coordVec (v : ℝ × ℂ) : Fin 3 → ℝ := ![v.1, v.2.re, v.2.im]

/-- The coordinates are homogeneous. -/
theorem coordVec_smul (r : ℝ) (v : ℝ × ℂ) : coordVec (r • v) = r • coordVec v := by
  ext i
  fin_cases i <;> simp [coordVec]

/-- The coordinates are continuous. -/
theorem continuous_coordVec : Continuous coordVec := by
  unfold coordVec
  fun_prop

/-- The square length in coordinates. -/
theorem coordVec_dot_self (v : ℝ × ℂ) : coordVec v ⬝ᵥ coordVec v = len v ^ 2 := by
  rw [len_sq]
  simp [coordVec, dotProduct, Fin.sum_univ_three, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- The direction of a field in a frame, through its coordinates. -/
theorem direction_eq_coordVec {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : M) → TangentSpace (𝓡 3) x) (x : M) :
    SeibergWitten.direction he u x =
      coordVec (unit (FloerAnalysis.SpinClass.frameMap he x (u x))) := by
  have hc : coordVec (FloerAnalysis.SpinClass.frameMap he x (u x)) =
      fun i => he.coeff i x (u x) := by
    ext i
    fin_cases i <;> simp [coordVec, FloerAnalysis.SpinClass.frameMap]
  rw [PoleDegree.unit, coordVec_smul, hc, SeibergWitten.direction]
  congr 2
  refine ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (Real.sqrt_nonneg _)).2 ?_)
  rw [← pow_two]
  change _ = len _ ^ 2
  rw [← coordVec_dot_self, hc]
  simp [dotProduct, Fin.sum_univ_three, pow_two]

/-- The rotation of a pair multiplies dot products by the square of its square norm. -/
theorem dot_spinorRotation (s : ℂ × ℂ) (p q : ℝ × ℂ) :
    coordVec (spinorRotation s p) ⬝ᵥ coordVec (spinorRotation s q) =
      (Complex.normSq s.1 + Complex.normSq s.2) ^ 2 * (coordVec p ⬝ᵥ coordVec q) := by
  simp [coordVec, dotProduct, Fin.sum_univ_three, spinorRotation_apply, Complex.normSq_apply,
    pow_two]
  ring

/-- The rotations of the pole and of `1` span a positive frame with the rotation of `I`. -/
theorem cross_spinorRotation (s : ℂ × ℂ) :
    coordVec (spinorRotation s (1, 0)) ⨯₃ coordVec (spinorRotation s (0, 1)) =
      (Complex.normSq s.1 + Complex.normSq s.2) •
        coordVec (spinorRotation s (0, Complex.I)) := by
  ext i
  fin_cases i <;>
    simp [coordVec, cross_apply, spinorRotation_apply, Complex.normSq_apply, pow_two] <;> ring

/-- The unit normal given by a pair: the rotation of `(0, 1)` by it, divided by its square
norm. -/
def spinorNormal (s : ℂ × ℂ) : Fin 3 → ℝ :=
  (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ • coordVec (spinorRotation s (0, 1))

/-- The normal is a unit vector. -/
theorem spinorNormal_dot_self {s : ℂ × ℂ} (hs : s ≠ 0) :
    spinorNormal s ⬝ᵥ spinorNormal s = 1 := by
  rw [spinorNormal, smul_dotProduct, dotProduct_smul, dot_spinorRotation, smul_eq_mul,
    smul_eq_mul]
  have := normSq_add_pos hs
  simp [coordVec, dotProduct, Fin.sum_univ_three]
  field_simp

/-- The rotation of the pole in coordinates is the unit vector of the spinor. -/
theorem coordVec_unit_eq {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0) :
    coordVec (unit v) = (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ •
      coordVec (spinorRotation s (1, 0)) := by
  have hN := normSq_add_pos hs
  have hl := len_pos hv
  have h1 := spinorRotation_north h
  rw [← coordVec_smul, PoleDegree.unit]
  congr 1
  have h2 := congrArg (fun w => ((len v)⁻¹ * (Complex.normSq s.1 + Complex.normSq s.2)⁻¹) • w) h1
  simp only [smul_smul] at h2
  rw [show (len v)⁻¹ * (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ * len v =
      (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ by field_simp,
    show (len v)⁻¹ * (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ *
      (Complex.normSq s.1 + Complex.normSq s.2) = (len v)⁻¹ by field_simp] at h2
  exact h2.symm

/-- The normal is orthogonal to the vector of the spinor. -/
theorem unit_dot_spinorNormal {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s)
    (hs : s ≠ 0) : coordVec (unit v) ⬝ᵥ spinorNormal s = 0 := by
  rw [coordVec_unit_eq hv h hs, spinorNormal, smul_dotProduct, dotProduct_smul,
    dot_spinorRotation]
  simp [coordVec, dotProduct, Fin.sum_univ_three]

/-- The cross product of the vector of the spinor and its normal is the rotation of `(0, i)`. -/
theorem unit_cross_spinorNormal {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s)
    (hs : s ≠ 0) : coordVec (unit v) ⨯₃ spinorNormal s =
      (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ •
        coordVec (spinorRotation s (0, Complex.I)) := by
  have hN := normSq_add_pos hs
  rw [coordVec_unit_eq hv h hs, spinorNormal, LinearMap.map_smul₂, map_smul,
    cross_spinorRotation, smul_smul, smul_smul]
  congr 1
  field_simp

/-- **A factor of the spinor turns the normal**: by the angle of `conj μ ^ 2`. -/
theorem spinorNormal_mul {v : ℝ × ℂ} {s : ℂ × ℂ} (hv : v ≠ 0) (h : IsSpinor v s) (hs : s ≠ 0)
    {μ : ℂ} (hμ : μ ≠ 0) :
    spinorNormal (μ * s.1, μ * s.2) =
      ((conj μ ^ 2).re / Complex.normSq μ) • spinorNormal s +
        ((conj μ ^ 2).im / Complex.normSq μ) • (coordVec (unit v) ⨯₃ spinorNormal s) := by
  rw [unit_cross_spinorNormal hv h hs]
  have hN := (normSq_add_pos hs).ne'
  have hM := (Complex.normSq_pos.2 hμ).ne'
  have key : coordVec (spinorRotation (μ * s.1, μ * s.2) (0, 1)) =
      (conj μ ^ 2).re • coordVec (spinorRotation s (0, 1)) +
        (conj μ ^ 2).im • coordVec (spinorRotation s (0, Complex.I)) := by
    ext i
    fin_cases i <;>
      simp [coordVec, spinorRotation_apply, pow_two] <;> ring
  simp only [spinorNormal, key, smul_add, smul_smul, map_mul, ← mul_add]
  congr 2 <;> field_simp

end HeegaardFloer
