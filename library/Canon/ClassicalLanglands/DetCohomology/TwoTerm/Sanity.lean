import Canon.ClassicalLanglands.DetCohomology.TwoTerm
import Canon.Lemmas.Checks.TwoTermDeterminant
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Tests for determinants of maps between two-term complexes

An isomorphism of complexes has determinant `det f₀ / det f₁`, and that of a composite is the
product of the determinants; an acyclic complex is compared with the zero complex by its
differential, in the two directions inversely; the value does not depend on the splitting of the
cone; a map that is not a quasi-isomorphism has no determinant.
-/

namespace Matrix.TwoTermDetSanity

universe u

open Matrix

variable {R : Type u} [CommRing R]

/-- An isomorphism `(f₀, f₁)` of complexes has determinant `det f₀` divided by `det f₁`. -/
theorem isTwoTermDet_of_iso {n₀ n₁ : ℕ} (d d' : Matrix (Fin n₁) (Fin n₀) R)
    (f₀ : Matrix (Fin n₀) (Fin n₀) R) (f₁ g : Matrix (Fin n₁) (Fin n₁) R)
    (hc : d' * f₀ = f₁ * d) (hf₀ : IsUnit f₀.det) (hg : f₁ * g = 1) :
    IsTwoTermDet d d' f₀ f₁ (f₀.det * g.det) := by
  refine ⟨hc, rfl, 0, g, by simp [hg], hf₀.mul (IsUnit.of_mul_eq_one f₁.det
    (by rw [mul_comm, ← det_mul, hg, det_one])), ?_⟩
  · have hsign : ((-1 : R)) ^ (n₁ * (n₁ + 1)) = 1 :=
      Even.neg_one_pow (Nat.even_mul_succ_self n₁)
    rw [hsign, one_mul, coneBlock]
    rw [show (finSumFinEquiv.symm ∘ Fin.cast rfl : Fin (n₀ + n₁) → Fin n₀ ⊕ Fin n₁) =
      finSumFinEquiv.symm from funext fun _ => rfl, det_submatrix_equiv_self, det_fromBlocks_zero₁₂]

/-- The identity of a complex has determinant one. -/
theorem isTwoTermDet_id {n₀ n₁ : ℕ} (d : Matrix (Fin n₁) (Fin n₀) R) :
    IsTwoTermDet d d (1 : Matrix (Fin n₀) (Fin n₀) R) (1 : Matrix (Fin n₁) (Fin n₁) R) 1 := by
  have h := isTwoTermDet_of_iso d d 1 1 1 (by simp) (by simp) (one_mul _)
  simpa using h

/-- The determinant of a composite is the product of the determinants, for complexes of any
ranks. -/
theorem isTwoTermDet_comp {n₀ n₁ m₀ m₁ l₀ l₁ : ℕ} {d : Matrix (Fin n₁) (Fin n₀) R}
    {d' : Matrix (Fin m₁) (Fin m₀) R} {d'' : Matrix (Fin l₁) (Fin l₀) R}
    {f₀ : Matrix (Fin m₀) (Fin n₀) R} {f₁ : Matrix (Fin m₁) (Fin n₁) R}
    {g₀ : Matrix (Fin l₀) (Fin m₀) R} {g₁ : Matrix (Fin l₁) (Fin m₁) R} {δ ε : R}
    (hf : IsTwoTermDet d d' f₀ f₁ δ) (hg : IsTwoTermDet d' d'' g₀ g₁ ε) :
    IsTwoTermDet d d'' (g₀ * f₀) (g₁ * f₁) (δ * ε) :=
  Checks.TwoTermDeterminant.isTwoTermDet_comp hf hg

/-- The map from the zero complex to `c : R → R` with `c` invertible multiplies the standard
generator by `-1/c`. -/
theorem isTwoTermDet_fromZero (c c' : R) (h : c * c' = 1) :
    IsTwoTermDet (0 : Matrix (Fin 0) (Fin 0) R) (of fun _ _ => c : Matrix (Fin 1) (Fin 1) R)
      (0 : Matrix (Fin 1) (Fin 0) R) (0 : Matrix (Fin 1) (Fin 0) R) (-c') := by
  refine ⟨Matrix.ext fun _ j => j.elim0, rfl, of fun _ _ => -c', 0, ?_,
    (IsUnit.of_mul_eq_one c (by rw [mul_comm, h])).neg, ?_⟩
  · ext i j
    obtain rfl := Subsingleton.elim i j
    simp [Matrix.mul_apply, h]
  · simp [coneBlock, finSumFinEquiv, Fin.addCases]

/-- The map from `c : R → R` with `c` invertible to the zero complex multiplies the standard
generator by `-c`: the inverse of `isTwoTermDet_fromZero`, so the two compose to one. -/
theorem isTwoTermDet_toZero (c : R) (h : IsUnit c) :
    IsTwoTermDet (of fun _ _ => c : Matrix (Fin 1) (Fin 1) R) (0 : Matrix (Fin 0) (Fin 0) R)
      (0 : Matrix (Fin 0) (Fin 1) R) (0 : Matrix (Fin 0) (Fin 1) R) (-c) := by
  refine ⟨Matrix.ext fun i _ => i.elim0, rfl, 0, 0, Subsingleton.elim _ _, h.neg, ?_⟩
  simp [coneBlock, finSumFinEquiv, Fin.addCases]

/-- A determinant is invertible. -/
theorem isUnit_of_isTwoTermDet {n₀ n₁ m₀ m₁ : ℕ} {d : Matrix (Fin n₁) (Fin n₀) R}
    {d' : Matrix (Fin m₁) (Fin m₀) R} {f₀ : Matrix (Fin m₀) (Fin n₀) R}
    {f₁ : Matrix (Fin m₁) (Fin n₁) R} {δ : R} (hδ : IsTwoTermDet d d' f₀ f₁ δ) : IsUnit δ :=
  let ⟨_, _, _, _, _, hu, _⟩ := hδ
  hu

/-- The determinant is unique: it does not depend on the splitting of the cone. -/
theorem isTwoTermDet_unique {n₀ n₁ m₀ m₁ : ℕ} {d : Matrix (Fin n₁) (Fin n₀) R}
    {d' : Matrix (Fin m₁) (Fin m₀) R} {f₀ : Matrix (Fin m₀) (Fin n₀) R}
    {f₁ : Matrix (Fin m₁) (Fin n₁) R} {δ δ' : R}
    (hδ : IsTwoTermDet d d' f₀ f₁ δ) (hδ' : IsTwoTermDet d d' f₀ f₁ δ') : δ = δ' := by
  obtain ⟨hc, h, u, v, huv, hu, rfl⟩ := hδ
  obtain ⟨-, -, u', v', huv', -, rfl⟩ := hδ'
  congr 1
  let a := (finSumFinEquiv (m := m₀) (n := n₁)).symm
  let b := (finCongr h).trans (finSumFinEquiv (m := n₀) (n := m₁)).symm
  have hcone : ∀ u₁ v₁, coneBlock f₀ d u₁ v₁ h = (fromBlocks f₀ u₁ d v₁).submatrix a b :=
    fun _ _ => rfl
  let M := fromBlocks f₀ u d v
  have hM : IsUnit (M.submatrix a b).det := by
    rw [← hcone]; exact isUnit_of_mul_isUnit_right hu
  let W : Matrix (Fin n₀ ⊕ Fin m₁) (Fin m₁) R :=
    ((M.submatrix a b)⁻¹ * (fromRows (u' - u) (v' - v)).submatrix a id).submatrix b.symm id
  have hW : M * W = fromRows (u' - u) (v' - v) := by
    have := mul_nonsing_inv_cancel_left (A := M.submatrix a b)
      ((fromRows (u' - u) (v' - v)).submatrix a id) hM
    apply_fun (fun A => A.submatrix a.symm id) at this
    refine Eq.trans ?_ (this.trans (by simp))
    ext i j
    rw [submatrix_apply, mul_apply, mul_apply]
    exact (Fintype.sum_equiv b _ _ fun x => by simp [W, M]).symm
  obtain ⟨w, z, hwz⟩ : ∃ w z, W = fromRows w z :=
    ⟨W.toRows₁, W.toRows₂, (fromRows_toRows W).symm⟩
  have hψ : fromCols (-d') f₁ * M = fromCols 0 1 := by
    rw [fromCols_mul_fromBlocks, Matrix.neg_mul, Matrix.neg_mul, hc, neg_add_cancel,
      neg_add_eq_sub, huv]
  have hz : z = 0 := by
    have h₁ : fromCols (-d') f₁ * (M * W) = z := by
      rw [← Matrix.mul_assoc, hψ, hwz, fromCols_mul_fromRows, Matrix.zero_mul, zero_add,
        Matrix.one_mul]
    rw [← h₁, hW, fromCols_mul_fromRows, Matrix.mul_sub, Matrix.mul_sub, Matrix.neg_mul,
      Matrix.neg_mul]
    calc _ = (f₁ * v' - d' * u') - (f₁ * v - d' * u) := by abel
      _ = 0 := by rw [huv, huv', sub_self]
  have hM' : fromBlocks f₀ u' d v' = M * fromBlocks 1 w 0 1 := by
    rw [hwz, hz, fromBlocks_mul_fromRows, fromRows_ext_iff] at hW
    simp only [Matrix.mul_zero, add_zero] at hW
    rw [fromBlocks_multiply]
    simp [hW.1, hW.2, add_comm]
  rw [hcone, hcone, hM', ← submatrix_mul_equiv M (fromBlocks 1 w 0 1) a b b, det_mul,
    det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, det_one, mul_one, mul_one]

/-- The zero map of a complex with zero differential has no determinant: it is not a
quasi-isomorphism. -/
theorem not_isTwoTermDet_zero (δ : ℚ) :
    ¬ IsTwoTermDet (0 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 1) (Fin 1) ℚ) δ := by
  rintro ⟨-, h, u, v, huv, -, -⟩
  simp at huv

/-- A map that is surjective but not injective on cohomology has no determinant. -/
theorem not_isTwoTermDet_cohomologyKilled (δ : ℚ) :
    ¬ IsTwoTermDet (0 : Matrix (Fin 0) (Fin 1) ℚ) (0 : Matrix (Fin 0) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 1) ℚ) (0 : Matrix (Fin 0) (Fin 0) ℚ) δ := by
  rintro ⟨-, h, u, v, -, hu, rfl⟩
  simp [coneBlock, finSumFinEquiv, Fin.addCases] at hu

/-- Doubling in degree one is invertible over `ℚ`, with determinant `1/2` and not `2`. -/
theorem isTwoTermDet_double_degree_one :
    IsTwoTermDet (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)
        (of fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℚ) (1 / 2) ∧
      ¬ IsTwoTermDet (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)
        (of fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℚ) 2 := by
  have h := isTwoTermDet_of_iso (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 1
    (of fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℚ) (of fun _ _ => 1 / 2) (by simp) (by simp)
    (by ext i j; obtain rfl := Subsingleton.elim i j; simp [mul_apply])
  have h' : IsTwoTermDet (0 : Matrix (Fin 1) (Fin 1) ℚ) 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (of fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℚ) (1 / 2) := by simpa using h
  exact ⟨h', fun h2 => by
    have := isTwoTermDet_unique h' h2
    norm_num at this⟩

/-- A pair of matrices that does not commute with the differentials has no determinant: on
`1 : ℚ → ℚ`, the pair `(1, 2)`. -/
theorem not_isTwoTermDet_not_comm (δ : ℚ) :
    ¬ IsTwoTermDet (1 : Matrix (Fin 1) (Fin 1) ℚ) (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (1 : Matrix (Fin 1) (Fin 1) ℚ) (of fun _ _ => 2 : Matrix (Fin 1) (Fin 1) ℚ) δ := by
  rintro ⟨hc, -⟩
  have := congrFun (congrFun hc 0) 0
  simp at this

end Matrix.TwoTermDetSanity
