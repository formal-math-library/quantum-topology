import Canon.Skein.Cluster.FockGoncharov.Seed
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Seeds of rank two

Two seeds on the lattice `ℤ²` with its standard basis, used as examples: the seed of type `B₂`
with multipliers `(1, 2)` and `(e_0, e_1) = 1`, and a seed with two frozen vectors and
`(e_0, e_1) = 1/2`.
-/

noncomputable section

namespace ClusterEnsemble.LatticeSeed

/-- The skew-symmetric form on `ℤ²` with `(e_0, e_1) = c`. -/
def detForm (c : ℚ) : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℚ :=
  LinearMap.mk₂ ℤ (fun x y => c * ((x 0 : ℚ) * y 1 - x 1 * y 0))
    (fun x x' y => by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun n x y => by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply, Int.cast_add]; ring)
    (fun n x y => by simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul]; ring)

/-- The value of the form `detForm c` on two vectors. -/
theorem detForm_apply (c : ℚ) (x y : Fin 2 → ℤ) :
    detForm c x y = c * ((x 0 : ℚ) * y 1 - x 1 * y 0) :=
  rfl

/-- The form `detForm c` is skew-symmetric. -/
theorem detForm_skew (c : ℚ) (x y : Fin 2 → ℤ) : detForm c x y = -detForm c y x := by
  rw [detForm_apply, detForm_apply]
  ring

/-- The values of the form `detForm c` on the standard basis: `(e_0, e_1) = c`,
`(e_1, e_0) = -c` and `(e_i, e_i) = 0`. -/
theorem detForm_basis (c : ℚ) (i j : Fin 2) :
    detForm c (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j) =
      c * ![![0, 1], ![-1, 0]] i j := by
  rw [detForm_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- The seed of type `B₂`: the lattice `ℤ²` with its standard basis, the form with
`(e_0, e_1) = 1`, the multipliers `d = (1, 2)` and no frozen vector. -/
def b2Seed : LatticeSeed (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  frozen := ∅
  d := ![1, 2]
  d_pos := by decide
  gcd_d _ := by decide
  form := detForm 1
  form_skew := detForm_skew 1
  integral i j _ := by
    rw [detForm_basis]
    fin_cases i <;> fin_cases j
    · exact ⟨0, by simp⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by simp⟩

/-- A seed with two frozen vectors: the lattice `ℤ²` with its standard basis, the form with
`(e_0, e_1) = 1/2`, and the multipliers `d = (1, 1)`. -/
def halfSeed : LatticeSeed (Fin 2) (Fin 2 → ℤ) where
  basis := Pi.basisFun ℤ (Fin 2)
  frozen := Set.univ
  d := ![1, 1]
  d_pos := by decide
  gcd_d _ := by decide
  form := detForm (1 / 2)
  form_skew := detForm_skew (1 / 2)
  integral i j h := absurd ⟨Set.mem_univ i, Set.mem_univ j⟩ h

end ClusterEnsemble.LatticeSeed
