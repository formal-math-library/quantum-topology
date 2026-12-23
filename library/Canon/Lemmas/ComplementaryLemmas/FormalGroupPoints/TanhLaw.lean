import Canon.Lemmas.ComplementaryLemmas.FormalGroupPoints.Add
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# The formal group law of the hyperbolic tangent

The series `(X + Y) / (1 + X Y)` is a formal group law over every commutative ring. It is not a
polynomial.
-/

noncomputable section

open Finsupp MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable (R : Type*) [CommRing R]

/-- The series `(X + Y) / (1 + X Y)`. -/
def tanhSeries : MvPowerSeries (Fin 2) R :=
  (X 0 + X 1) * invOfUnit (1 + X 0 * X 1) 1

/-- `(1 + X Y) F(X, Y) = X + Y` for `F(X, Y) = (X + Y) / (1 + X Y)`. -/
theorem one_add_mul_tanhSeries : (1 + X 0 * X 1) * tanhSeries R = X 0 + X 1 := by
  rw [tanhSeries, mul_left_comm, mul_invOfUnit _ _ (by simp), mul_one]

variable {R}

/-- `(1 + f g) F(f, g) = f + g` for series `f` and `g` without constant term. -/
theorem one_add_mul_subst_tanhSeries {σ : Type*} {f g : MvPowerSeries σ R}
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    (1 + f * g) * (tanhSeries R).subst ![f, g] = f + g := by
  have hs : HasSubst ![f, g] :=
    hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> assumption
  have h := congrArg (substAlgHom (R := R) hs) (one_add_mul_tanhSeries R)
  rw [map_mul, map_add, map_one, map_mul, map_add, substAlgHom_X, substAlgHom_X,
    coe_substAlgHom] at h
  exact h

/-- The series `F(X, Y) = (X + Y) / (1 + X Y)` has no constant term. -/
theorem constantCoeff_tanhSeries : (tanhSeries R).constantCoeff = 0 := by
  simp [tanhSeries]

/-- The linear terms of `F(X, Y) = (X + Y) / (1 + X Y)` are `X + Y`. -/
theorem coeff_single_tanhSeries (i : Fin 2) : (tanhSeries R).coeff (single i 1) = 1 := by
  have h : tanhSeries R = X 0 + X 1 - X 0 * X 1 * tanhSeries R := by
    linear_combination one_add_mul_tanhSeries R
  have h0 : coeff (single i 1) (X 0 * X 1 * tanhSeries R) = 0 := by
    have hd (j : Fin 2) : (X j : MvPowerSeries (Fin 2) R) ∣ X 0 * X 1 * tanhSeries R := by
      fin_cases j
      exacts [(dvd_mul_right _ _).mul_right _, (dvd_mul_left _ _).mul_right _]
    exact X_dvd_iff.1 (hd (1 - i)) _ (by fin_cases i <;> simp)
  rw [h, map_sub, h0, map_add, sub_zero]
  fin_cases i <;> simp [coeff_index_single_X]

/-- `F(f, g)` has no constant term. -/
theorem constantCoeff_subst_tanhSeries {σ : Type*} {f g : MvPowerSeries σ R}
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    ((tanhSeries R).subst ![f, g]).constantCoeff = 0 := by
  have h := congrArg constantCoeff (one_add_mul_subst_tanhSeries hf hg)
  simpa [hf, hg] using h

/-- The formal group law `(X + Y) / (1 + X Y)`. -/
def tanhLaw (R : Type*) [CommRing R] : FormalGroup R where
  toPowerSeries := tanhSeries R
  zero_constantCoeff := constantCoeff_tanhSeries
  lin_coeff_X := coeff_single_tanhSeries 0
  lin_coeff_Y := coeff_single_tanhSeries 1
  assoc := by
    set x : MvPowerSeries (Fin 3) R := X 0
    set y : MvPowerSeries (Fin 3) R := X 1
    set z : MvPowerSeries (Fin 3) R := X 2
    have hx : x.constantCoeff = 0 := constantCoeff_X 0
    have hy : y.constantCoeff = 0 := constantCoeff_X 1
    have hz : z.constantCoeff = 0 := constantCoeff_X 2
    have h1 := one_add_mul_subst_tanhSeries hx hy
    have h2 := one_add_mul_subst_tanhSeries hy hz
    have h3 := one_add_mul_subst_tanhSeries (constantCoeff_subst_tanhSeries hx hy) hz
    have h4 := one_add_mul_subst_tanhSeries hx (constantCoeff_subst_tanhSeries hy hz)
    set p := (tanhSeries R).subst ![x, y]
    set q := (tanhSeries R).subst ![y, z]
    have hu : IsUnit (1 + x * y + y * z + x * z) := by
      rw [isUnit_iff_constantCoeff]
      simp [hx, hy, hz]
    refine hu.mul_left_cancel ?_
    have e1 : (1 + x * y + y * z + x * z) * (tanhSeries R).subst ![p, z] = x + y + z + x * y * z := by
      linear_combination (1 + x * y) * h3 - (z * (tanhSeries R).subst ![p, z] - 1) * h1
    have e2 : (1 + x * y + y * z + x * z) * (tanhSeries R).subst ![x, q] = x + y + z + x * y * z := by
      linear_combination (1 + y * z) * h4 - (x * (tanhSeries R).subst ![x, q] - 1) * h2
    rw [e1, e2]

/-- `(1 + x y) (x +_F y) = x + y` for `F(X, Y) = (X + Y) / (1 + X Y)`. -/
theorem one_add_mul_evalAdd_tanhLaw {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsLinearTopology B B]
    [CompleteSpace B] [T2Space B] {x y : B} (hx : IsTopologicallyNilpotent x)
    (hy : IsTopologicallyNilpotent y) : (1 + x * y) * (tanhLaw A).evalAdd x y = x + y := by
  let _ : UniformSpace A := ⊥
  have : DiscreteUniformity A := ⟨rfl⟩
  have ha := hasEval_pair hx hy
  have h := congrArg (eval₂Hom (φ := algebraMap A B) continuous_of_discreteTopology ha)
    (one_add_mul_tanhSeries A)
  rw [map_mul, map_add, map_one, map_mul, map_add, coe_eval₂Hom, eval₂_X, eval₂_X] at h
  rw [evalAdd_eq _ hx hy]
  exact h

end ComplementaryLemmas.FormalGroup
