import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Cardinality

universe u

open CategoryTheory MvPolynomial

noncomputable section

namespace KoszulFiniteRankExample

open MatrixFactorization

/-- The factorization `R^m --D₀--> R^m --D₁--> R^m` given by two square matrices with
`D₁ D₀ = w · 1` and `D₀ D₁ = w · 1`: the modules are the free modules `Fin m → R`, the
differentials are multiplication by the matrices. -/
def ofMatrices {R : Type u} [CommRing R] {w : R} {m : ℕ} (D₀ D₁ : Matrix (Fin m) (Fin m) R)
    (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin m) (Fin m) R))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin m) (Fin m) R)) : MatrixFactorization.{u} R w :=
  ⟨{ X₀ := ModuleCat.of R (Fin m → R)
     X₁ := ModuleCat.of R (Fin m → R)
     d₀ := Matrix.toLin' D₀
     d₁ := Matrix.toLin' D₁
     d₁_comp_d₀ := by
       rw [← Matrix.toLin'_mul, h₁₀, LinearEquiv.map_smul, Matrix.toLin'_one]
     d₀_comp_d₁ := by
       rw [← Matrix.toLin'_mul, h₀₁, LinearEquiv.map_smul, Matrix.toLin'_one] },
    (inferInstance : Module.Free R (Fin m → R)), (inferInstance : Module.Free R (Fin m → R))⟩

/-- A factorization given by two `m × m` matrices has finite rank: both of its modules are
`R^m`. -/
theorem isFiniteRank_ofMatrices {R : Type u} [CommRing R] {w : R} {m : ℕ}
    (D₀ D₁ : Matrix (Fin m) (Fin m) R) (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin m) (Fin m) R))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin m) (Fin m) R)) :
    IsFiniteRank (ofMatrices D₀ D₁ h₁₀ h₀₁) :=
  ⟨(inferInstance : Module.Finite R (Fin m → R)), (inferInstance : Module.Finite R (Fin m → R))⟩

/-- The matrices of the differentials of `R^m --D₀--> R^m --D₁--> R^m` in the standard bases are
`D₀` and `D₁`. -/
theorem toMatrix'_ofMatrices {R : Type u} [CommRing R] {w : R} {m : ℕ}
    (D₀ D₁ : Matrix (Fin m) (Fin m) R) (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin m) (Fin m) R))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin m) (Fin m) R)) :
    LinearMap.toMatrix' (R := R) (ofMatrices D₀ D₁ h₁₀ h₀₁).obj.d₀ = D₀ ∧
      LinearMap.toMatrix' (R := R) (ofMatrices D₀ D₁ h₁₀ h₀₁).obj.d₁ = D₁ :=
  ⟨LinearMap.toMatrix'_toLin' D₀, LinearMap.toMatrix'_toLin' D₁⟩

/-- Over a ring with the strong rank condition, `R^m --D₀--> R^m --D₁--> R^m` has rank `m`. -/
theorem rank_ofMatrices {R : Type u} [CommRing R] [StrongRankCondition R] {w : R} {m : ℕ}
    (D₀ D₁ : Matrix (Fin m) (Fin m) R) (h₁₀ : D₁ * D₀ = w • (1 : Matrix (Fin m) (Fin m) R))
    (h₀₁ : D₀ * D₁ = w • (1 : Matrix (Fin m) (Fin m) R)) :
    (ofMatrices D₀ D₁ h₁₀ h₀₁).rank = m :=
  rank_fin_fun m

/-- The `1 × 1` matrices `(x₀)` and `(x₁)` over `ℤ[x₀, x₁]` multiply, in either order, to
`x₀ x₁` times the identity. -/
theorem xy_mul :
    (!![X 1] : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) * !![X 0] =
        (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) • (1 : Matrix (Fin 1) (Fin 1) _) ∧
      (!![X 0] : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) * !![X 1] =
        (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) • (1 : Matrix (Fin 1) (Fin 1) _) := by
  constructor
  · ext i j
    fin_cases i
    fin_cases j
    simp [mul_comm]
  · ext i j
    fin_cases i
    fin_cases j
    simp

/-- The factorization `R --x₀--> R --x₁--> R` of `x₀ x₁` over `R = ℤ[x₀, x₁]`, with `1 × 1`
matrices `D₀ = (x₀)` and `D₁ = (x₁)`. -/
def xy : MatrixFactorization.{0} (MvPolynomial (Fin 2) ℤ) (X 0 * X 1) :=
  ofMatrices !![X 0] !![X 1] xy_mul.1 xy_mul.2

/-- `x₀ · x₁` has finite rank, its differentials have the matrices `(x₀)` and `(x₁)`, and its
rank is one. -/
theorem xy_isFiniteRank_toMatrix'_rank :
    IsFiniteRank xy ∧
      LinearMap.toMatrix' (R := MvPolynomial (Fin 2) ℤ) xy.obj.d₀ = !![X 0] ∧
      LinearMap.toMatrix' (R := MvPolynomial (Fin 2) ℤ) xy.obj.d₁ = !![X 1] ∧
      xy.rank = 1 :=
  ⟨isFiniteRank_ofMatrices _ _ _ _, (toMatrix'_ofMatrices !![X 0] !![X 1] xy_mul.1 xy_mul.2).1,
    (toMatrix'_ofMatrices !![X 0] !![X 1] xy_mul.1 xy_mul.2).2,
    by exact_mod_cast rank_ofMatrices (m := 1) _ _ xy_mul.1 xy_mul.2⟩

/-- `x₀ · x₁` has matrix entries with constant coefficient zero: the entries `x₀` and `x₁` of its
matrices have constant coefficient zero
(neither is a unit at the origin, unlike the contractible `(1, w)`), and they differ. -/
theorem xy_reduced :
    constantCoeff (X 0 : MvPolynomial (Fin 2) ℤ) = 0 ∧
      constantCoeff (X 1 : MvPolynomial (Fin 2) ℤ) = 0 ∧
      (X 0 : MvPolynomial (Fin 2) ℤ) ≠ X 1 :=
  ⟨by simp, by simp, (X_injective (σ := Fin 2) (R := ℤ)).ne (by decide)⟩

/-- `x₀ · x₁` is not a zero object of HMF^all_{x₀x₁} (it is not contractible): a null-homotopy
`1 = h d + d h` of its identity would give `1 = x₀ a + x₁ b` in `ℤ[x₀, x₁]`, whose constant
coefficient is `0`. -/
theorem xy_not_isZero :
    ¬ Limits.IsZero ((Quotient.functor homotopic).obj xy :
      HomotopyCategory (MvPolynomial (Fin 2) ℤ) (X 0 * X 1)) := by
  rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id,
    ← (Quotient.functor homotopic).map_zero xy xy, Quotient.functor_map_eq_iff]
  rintro ⟨h⟩
  have hd₀ : xy.obj.d₀ (fun _ => (1 : MvPolynomial (Fin 2) ℤ)) =
      (X 0 : MvPolynomial (Fin 2) ℤ) •
        (show xy.obj.X₁ from fun _ => (1 : MvPolynomial (Fin 2) ℤ)) := by
    funext i
    fin_cases i
    show Matrix.mulVec (!![X 0] : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ))
        (fun _ => (1 : MvPolynomial (Fin 2) ℤ)) 0 =
      (X 0 : MvPolynomial (Fin 2) ℤ) * 1
    simp [Matrix.mulVec, dotProduct]
  have hd₁ : ∀ v : xy.obj.X₁,
      xy.obj.d₁ v = (X 1 : MvPolynomial (Fin 2) ℤ) • (show xy.obj.X₀ from v) := fun v => by
    funext i
    fin_cases i
    show Matrix.mulVec (!![X 1] : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ))
        (show Fin 1 → MvPolynomial (Fin 2) ℤ from v) 0 =
      (X 1 : MvPolynomial (Fin 2) ℤ) * (show Fin 1 → MvPolynomial (Fin 2) ℤ from v) 0
    simp [Matrix.mulVec, dotProduct]
  have e := LinearMap.congr_fun h.eq₀ (fun _ => (1 : MvPolynomial (Fin 2) ℤ))
  change (fun _ => (1 : MvPolynomial (Fin 2) ℤ)) - 0 =
    h.h₁ (xy.obj.d₀ (fun _ => 1)) + xy.obj.d₁ (h.h₀ (fun _ => 1)) at e
  rw [hd₀, hd₁, map_smul] at e
  have e' := congrArg (fun u : Fin 1 → MvPolynomial (Fin 2) ℤ => constantCoeff (u 0)) e
  change constantCoeff ((1 : MvPolynomial (Fin 2) ℤ) - 0) =
    constantCoeff ((X 0 : MvPolynomial (Fin 2) ℤ) *
        (show Fin 1 → MvPolynomial (Fin 2) ℤ from h.h₁ (fun _ => 1)) 0 +
      (X 1 : MvPolynomial (Fin 2) ℤ) *
        (show Fin 1 → MvPolynomial (Fin 2) ℤ from h.h₀ (fun _ => 1)) 0) at e'
  simp at e'

/-- The Koszul matrix `D₀ = [[a, c], [-d, b]]` of `a b + c d`. -/
def koszulD₀ {R : Type u} [CommRing R] (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![a, c; -d, b]

/-- The Koszul matrix `D₁ = [[b, -c], [d, a]]` of `a b + c d`. -/
def koszulD₁ {R : Type u} [CommRing R] (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  !![b, -c; d, a]

/-- `D₁ D₀ = (a b + c d) · 1` for the Koszul matrices. -/
theorem koszulD₁_mul_koszulD₀ {R : Type u} [CommRing R] (a b c d : R) :
    koszulD₁ a b c d * koszulD₀ a b c d = (a * b + c * d) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [koszulD₁, koszulD₀, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `D₀ D₁ = (a b + c d) · 1` for the Koszul matrices. -/
theorem koszulD₀_mul_koszulD₁ {R : Type u} [CommRing R] (a b c d : R) :
    koszulD₀ a b c d * koszulD₁ a b c d = (a * b + c * d) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [koszulD₁, koszulD₀, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The rank two Koszul factorization `R² --D₀--> R² --D₁--> R²` of `a b + c d`. -/
def koszul {R : Type u} [CommRing R] (a b c d : R) : MatrixFactorization.{u} R (a * b + c * d) :=
  ofMatrices (koszulD₀ a b c d) (koszulD₁ a b c d) (koszulD₁_mul_koszulD₀ a b c d)
    (koszulD₀_mul_koszulD₁ a b c d)

/-- The Koszul factorization of `x₀ x₁ + x₂ x₃` over `ℤ[x₀, x₁, x₂, x₃]`, with
`D₀ = [[x₀, x₂], [-x₃, x₁]]` and `D₁ = [[x₁, -x₂], [x₃, x₀]]`. -/
abbrev quadric : MatrixFactorization.{0} (MvPolynomial (Fin 4) ℤ) (X 0 * X 1 + X 2 * X 3) :=
  koszul (X 0) (X 1) (X 2) (X 3)

/-- The Koszul factorization of `x₀ x₁ + x₂ x₃` has finite rank, with the matrices
`[[x₀, x₂], [-x₃, x₁]]` and `[[x₁, -x₂], [x₃, x₀]]`. -/
theorem quadric_isFiniteRank_toMatrix' :
    IsFiniteRank quadric ∧
      LinearMap.toMatrix' (R := MvPolynomial (Fin 4) ℤ) quadric.obj.d₀ =
        !![X 0, X 2; -X 3, X 1] ∧
      LinearMap.toMatrix' (R := MvPolynomial (Fin 4) ℤ) quadric.obj.d₁ =
        !![X 1, -X 2; X 3, X 0] :=
  ⟨isFiniteRank_ofMatrices _ _ _ _, toMatrix'_ofMatrices _ _ _ _⟩

/-- The Koszul factorization of `x₀ x₁ + x₂ x₃` has rank two. -/
theorem quadric_rank : quadric.rank = 2 := by
  exact_mod_cast rank_ofMatrices (m := 2) _ _ (koszulD₁_mul_koszulD₀ (X 0) (X 1) (X 2) (X 3))
    (koszulD₀_mul_koszulD₁ (X 0) (X 1) (X 2) (X 3))

/-- The Koszul factorization of `x₀ x₁ + x₂ x₃` has matrix entries with constant coefficient zero:
every entry of both matrices has
constant coefficient zero (no entry is a unit at the origin, unlike the contractible `(1, w)`),
and its two matrices differ. -/
theorem quadric_reduced :
    (koszulD₀ (X 0) (X 1) (X 2) (X 3) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℤ)).map
        constantCoeff = 0 ∧
      (koszulD₁ (X 0) (X 1) (X 2) (X 3) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℤ)).map
        constantCoeff = 0 ∧
      (koszulD₀ (X 0) (X 1) (X 2) (X 3) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4) ℤ)) ≠
        koszulD₁ (X 0) (X 1) (X 2) (X 3) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [koszulD₀]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [koszulD₁]
  · have e := congrFun (congrFun h 0) 0
    simp only [koszulD₀, koszulD₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one] at e
    exact (X_injective (σ := Fin 4) (R := ℤ)).ne (by decide) e

/-- A factorization of infinite rank of `x₀ · x₁` over `R = ℤ[x₀, x₁]`:
`R^(ℕ) --x₀--> R^(ℕ) --x₁--> R^(ℕ)`, a factorization of `x₀ x₁`. -/
def xyInfinite : MatrixFactorization.{0} (MvPolynomial (Fin 2) ℤ) (X 0 * X 1) :=
  ⟨{ X₀ := ModuleCat.of (MvPolynomial (Fin 2) ℤ) (ℕ →₀ MvPolynomial (Fin 2) ℤ)
     X₁ := ModuleCat.of (MvPolynomial (Fin 2) ℤ) (ℕ →₀ MvPolynomial (Fin 2) ℤ)
     d₀ := (X 0 : MvPolynomial (Fin 2) ℤ) • LinearMap.id
     d₁ := (X 1 : MvPolynomial (Fin 2) ℤ) • LinearMap.id
     d₁_comp_d₀ := by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul, mul_comm]
     d₀_comp_d₁ := by rw [LinearMap.smul_comp, LinearMap.id_comp, smul_smul] },
    (inferInstance : Module.Free (MvPolynomial (Fin 2) ℤ) (ℕ →₀ MvPolynomial (Fin 2) ℤ)),
    (inferInstance : Module.Free (MvPolynomial (Fin 2) ℤ) (ℕ →₀ MvPolynomial (Fin 2) ℤ))⟩

/-- The countable direct sum of copies of `x₀ · x₁` is a factorization of `x₀ x₁ ≠ 0` that does
not have finite rank. -/
theorem xyInfinite_not_isFiniteRank :
    (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧ ¬ IsFiniteRank xyInfinite := by
  refine ⟨mul_ne_zero (X_ne_zero 0) (X_ne_zero 1), fun h => ?_⟩
  have : Module.Finite (MvPolynomial (Fin 2) ℤ) (ℕ →₀ MvPolynomial (Fin 2) ℤ) := h.1
  have := Module.Finite.finite_basis
    (Finsupp.basisSingleOne (R := MvPolynomial (Fin 2) ℤ) (ι := ℕ))
  exact not_finite ℕ

end KoszulFiniteRankExample
