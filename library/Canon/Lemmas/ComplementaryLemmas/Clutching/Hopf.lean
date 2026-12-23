import Canon.Lemmas.ComplementaryLemmas.Clutching.Sphere
import Canon.Lemmas.Manifold.SphereCone
import Canon.Published3.Seifert.HopfMap

/-!
# The Hopf fibration and its sections

The Hopf map from the three-sphere to the two-sphere, its invariance under the circle, and its
sections over the two punctured spheres that have a positive coordinate.
-/

open Set MulOpposite Manifold Metric Bundle
open scoped ContDiff ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The real dimension of the complex plane. -/
theorem finrank_complexPlane : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) :=
  ⟨by rw [finrank_real_of_complex, finrank_euclideanSpace_fin]⟩

attribute [local instance] finrank_complexPlane

/-- The columns of twice the projector of a point of the two-sphere. -/
def column (j : Fin 2) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℂ (Fin 2) :=
  ![!₂[(1 + x 2 : ℂ), conj (horizontal x)], !₂[horizontal x, (1 - x 2 : ℂ)]] j

/-- The horizontal part of the image under the Hopf map. -/
theorem horizontal_hopfMap (p : EuclideanSpace ℂ (Fin 2)) :
    horizontal (Published3.hopfMap p) = 2 * (p 0 * conj (p 1)) := by
  apply Complex.ext <;> simp [horizontal, Published3.hopfMap]

/-- The height of the image under the Hopf map. -/
theorem hopfMap_two (p : EuclideanSpace ℂ (Fin 2)) :
    ((Published3.hopfMap p 2 : ℝ) : ℂ) = p 0 * conj (p 0) - p 1 * conj (p 1) := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp [Published3.hopfMap]

/-- The columns at the image of a point under the Hopf map. -/
theorem column_hopfMap (j : Fin 2) {p : EuclideanSpace ℂ (Fin 2)} (hp : ‖p‖ = 1) :
    column j (Published3.hopfMap p) = (2 * conj (p j)) • p := by
  have h : p 0 * conj (p 0) + p 1 * conj (p 1) = 1 := by
    have h := EuclideanSpace.norm_sq_eq p
    rw [hp, Fin.sum_univ_two] at h
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_add, ← h]
    simp
  have h2 := hopfMap_two p
  have h1 := horizontal_hopfMap p
  ext i
  fin_cases j <;> fin_cases i <;> simp [column, h1, h2, map_ofNat]
  · linear_combination -h
  · ring
  · ring
  · linear_combination -h

/-- A point of space is determined by its horizontal part and its height. -/
theorem ext_horizontal {x y : EuclideanSpace ℝ (Fin 3)} (h : horizontal x = horizontal y)
    (h2 : (x 2 : ℂ) = y 2) : x = y := by
  obtain ⟨h0, h1⟩ := Complex.ext_iff.1 h
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact Complex.ofReal_injective h2

/-- The horizontal part of a real multiple. -/
theorem horizontal_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    horizontal (r • x) = r * horizontal x := by
  apply Complex.ext <;> simp [horizontal]

/-- The height of a real multiple. -/
theorem height_smul (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (((r • x) 2 : ℝ) : ℂ) = r * x 2 :=
  Complex.ofReal_mul _ _

/-- The norm of a point of space from its horizontal part and its height. -/
theorem norm_sq_eq_horizontal (x : EuclideanSpace ℝ (Fin 3)) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = horizontal x * conj (horizontal x) + (x 2 : ℂ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Complex.mul_conj, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, horizontal]
  push_cast
  ring

/-- The norm of a point of the complex plane. -/
theorem norm_sq_eq_conj (p : EuclideanSpace ℂ (Fin 2)) :
    ((‖p‖ ^ 2 : ℝ) : ℂ) = p 0 * conj (p 0) + p 1 * conj (p 1) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.mul_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_add]

/-- The Hopf map is quadratic. -/
theorem hopfMap_smul (c : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    Published3.hopfMap (c • p) = ‖c‖ ^ 2 • Published3.hopfMap p := by
  have hc : ((‖c‖ ^ 2 : ℝ) : ℂ) = c * conj c := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ext_horizontal ?_ ?_
  · rw [horizontal_smul, horizontal_hopfMap, horizontal_hopfMap, hc]
    simp
    ring
  · rw [height_smul, hopfMap_two, hopfMap_two, hc]
    simp
    ring

/-- The norm of the Hopf map. -/
theorem norm_hopfMap (p : EuclideanSpace ℂ (Fin 2)) : ‖Published3.hopfMap p‖ = ‖p‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _), ← Complex.ofReal_inj, norm_sq_eq_horizontal,
    horizontal_hopfMap, hopfMap_two, Complex.ofReal_pow, norm_sq_eq_conj]
  simp [map_ofNat]
  ring

/-- The Hopf map of a column. -/
theorem hopfMap_column (j : Fin 2) {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    Published3.hopfMap (column j x) = ‖column j x‖ ^ 2 • x := by
  have h := norm_sq_eq_horizontal x
  rw [hx, one_pow, Complex.ofReal_one] at h
  refine ext_horizontal ?_ ?_
  · rw [horizontal_smul, horizontal_hopfMap, norm_sq_eq_conj]
    fin_cases j <;> simp [column]
    · linear_combination horizontal x * h
    · linear_combination horizontal x * h
  · rw [height_smul, hopfMap_two, norm_sq_eq_conj]
    fin_cases j <;> simp [column]
    · linear_combination (1 + x 2) * h
    · linear_combination (x 2 - 1) * h

/-- A point of the three-sphere. -/
def pole : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The Hopf fibration. -/
def hopf (p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨Published3.hopfMap p.1, by simp [norm_hopfMap]⟩

/-- The action of the circle on the three-sphere. -/
def turnPoint (g : Circle) (p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨(g : ℂ) • p.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Circle.norm_coe, one_mul, norm_eq_of_mem_sphere]⟩

/-- The Hopf fibration does not change under the circle. -/
theorem hopf_turnPoint (g : Circle) (p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopf (turnPoint g p) = hopf p :=
  Subtype.ext ((hopfMap_smul g p.1).trans (by rw [Circle.norm_coe, one_pow, one_smul, hopf]))

/-- The section of the Hopf fibration with a positive coordinate. -/
def hopfSection (j : Fin 2) (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  SphereCone.radial pole (column j x.1)

/-- The section is a section where the column is not zero. -/
theorem hopf_hopfSection {j : Fin 2} {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : column j x.1 ≠ 0) : hopf (hopfSection j x) = x := by
  refine Subtype.ext ?_
  show Published3.hopfMap (hopfSection j x).1 = x.1
  rw [hopfSection, SphereCone.coe_radial _ h, ← Complex.coe_smul, hopfMap_smul,
    hopfMap_column j (norm_eq_of_mem_sphere x), smul_smul]
  rw [Complex.norm_real, norm_inv, norm_norm, ← mul_pow, inv_mul_cancel₀ (norm_ne_zero_iff.2 h),
    one_pow, one_smul]

/-- The column at the image of a point. -/
theorem column_hopf (j : Fin 2) (p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    column j (hopf p).1 = (2 * conj (p.1 j)) • p.1 :=
  column_hopfMap j (norm_eq_of_mem_sphere p)

/-- A point over the domain of the section is moved from it by the direction of its coordinate. -/
theorem turnPoint_hopfSection {j : Fin 2} {p : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1}
    (h : p.1 j ≠ 0) : turnPoint (direction (p.1 j)) (hopfSection j (hopf p)) = p := by
  have hne : column j (hopf p).1 ≠ 0 := by
    rw [column_hopf]
    exact smul_ne_zero (by simpa using h) (ne_zero_of_mem_unit_sphere p)
  refine Subtype.ext ?_
  show (direction (p.1 j) : ℂ) • (hopfSection j (hopf p)).1 = p.1
  rw [hopfSection, SphereCone.coe_radial _ hne, column_hopf, norm_smul, norm_eq_of_mem_sphere,
    mul_one, coe_direction h, ← Complex.coe_smul, smul_smul, smul_smul]
  have h1 : (‖p.1 j‖ : ℂ) ≠ 0 := by simpa using h
  have h2 := Complex.mul_conj' (p.1 j)
  convert one_smul ℂ p.1
  simp
  field_simp
  linear_combination h2

end ComplementaryLemmas.Clutching
