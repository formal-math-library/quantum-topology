import Canon.Lemmas.DerivedGeometry.DeRhamLine.Thickening
import Canon.Lemmas.DerivedGeometry.DGModule.ValueCoefficients

/-!
# The coefficients of the thickenings on values

The powers of `e` are a basis of a thickening `A[e]/eᵐ` in degree zero, so they give coefficient
maps on values.  Cycles over `eʲ/j!` combine values to an element whose `i`-th coefficient is
`1/i!` times the `i`-th value, and multiplication by `1/i!` is bijective.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.thickeningBasis`: the basis.
* `DerivedGeometry.DeRhamLine.theta_sum_exp`: the coefficients of an exponential combination.
* `DerivedGeometry.DeRhamLine.bijective_valueScalar_inv_factorial`.
-/

universe u

open CategoryTheory Opposite Simplicial Polynomial

noncomputable section

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [Algebra k A] [Algebra k[X] A]

/-- The inclusion of the point in its thickening, in degree zero. -/
abbrev thickeningInclHom (m : ℕ) :
    CommDGAlgCat.ofAlgebra k A ⟶ CommDGAlgCat.ofAlgebra k (Thickening k A m) :=
  ObjectProperty.homMk (DGModule.degreeZeroHom (Thickening.inclAlgHom k A m))

/-- The powers of `e` below `m`. -/
def thickeningBasis (m : ℕ) :
    DegreeZeroBasis (thickeningInclHom k A m).hom (Fin m) where
  coeff i := (Thickening.coeff k A m i).restrictScalars k
  elem i := Thickening.eps k A m ^ (i : ℕ)
  elem_mem _ := CommDGAlgCat.mem_degreeZeroDeg_zero _
  d_elem _ := rfl
  elem_comm i y := mul_comm (Thickening.eps k A m ^ (i : ℕ)) y
  coeff_mem i {n y} hy := by
    by_cases hn : n = 0
    · subst hn
      exact CommDGAlgCat.mem_degreeZeroDeg_zero _
    · rw [CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hn hy, map_zero]
      exact zero_mem _
  coeff_mul i a y := by
    change Thickening.coeff k A m i (algebraMap A (Thickening k A m) a * y) =
      a * Thickening.coeff k A m i y
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  sum_coeff y := (Fin.sum_univ_eq_sum_range
    (fun i => algebraMap A (Thickening k A m) (Thickening.coeff k A m i y) *
      Thickening.eps k A m ^ i) m).trans (Thickening.sum_coeff y)
  coeff_elem i j := (Thickening.coeff_eps_pow i.2 j).trans (by simp only [Fin.val_inj])

variable {k A} [Algebra ℚ k]

omit [Algebra k[X] A] in
/-- The inverse of a factorial in `A`. -/
def invFactorial (k A : Type u) [CommRing k] [Algebra ℚ k] [CommRing A] [Algebra k A] (i : ℕ) :
    A :=
  algebraMap k A (algebraMap ℚ k (i.factorial : ℚ)⁻¹)

variable {R R' : CommDGAlgCat.{u} k} (M : SemifreeModule R.obj)
  {π : R ⟶ CommDGAlgCat.ofAlgebra k A} {φ : R ⟶ R'} {m : ℕ}
  (p : R' ⟶ CommDGAlgCat.ofAlgebra k (Thickening k A m))
  (h : φ ≫ p = π ≫ thickeningInclHom k A m)

/-- **The coefficients of an exponential combination.** -/
theorem theta_sum_exp (z : Fin m → R'.obj.carrier) (hz : ∀ j, z j ∈ R'.obj.deg 0)
    (hdz : ∀ j, R'.obj.d (z j) = 0)
    (e : ∀ j, p.hom.toAlgHom (z j) =
      algebraMap A (Thickening k A m) (invFactorial k A (j : ℕ)) *
        Thickening.eps k A m ^ (j : ℕ))
    {d : SimplexCategoryᵒᵖ} (σ : Fin m → (DGModule.valueSpace M).obj d) (i : Fin m) :
    (DGModule.theta M p h (thickeningBasis k A m) i).app d
        (∑ j, (DGModule.valueScalar (M.baseChange φ.hom) (z j) (hz j) (hdz j)).app d
          ((DGModule.valuePush M φ).app d (σ j))) =
      (DGModule.valueScalar (M.baseChange π.hom) (invFactorial k A (i : ℕ))
        (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl).app d
          ((DGModule.valuePush M π).app d (σ i)) :=
  DGModule.theta_sum_scalar_push M p h (thickeningBasis k A m) z hz hdz
    (fun j => invFactorial k A (j : ℕ)) (fun _ => CommDGAlgCat.mem_degreeZeroDeg_zero _)
    (fun _ => rfl) e σ i

omit [Algebra k[X] A] in
/-- Division by a factorial is bijective on values. -/
theorem bijective_valueScalar_inv_factorial
    (N : SemifreeModule (CommDGAlgCat.ofAlgebra k A).obj) (i : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective ((DGModule.valueScalar N (invFactorial k A i)
      (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl).app d) := by
  have e : invFactorial k A i * (i.factorial : A) = 1 := by
    rw [invFactorial, ← map_natCast (algebraMap k A) i.factorial,
      ← map_natCast (algebraMap ℚ k) i.factorial, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 i.factorial_ne_zero), map_one, map_one]
  exact DGModule.bijective_valueScalar N _ rfl (b := (i.factorial : A))
    (CommDGAlgCat.mem_degreeZeroDeg_zero _) rfl e ((mul_comm _ _).trans e) d

end DerivedGeometry.DeRhamLine

end
