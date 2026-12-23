/-
Tests of the matrices of the fundamental solutions of the linear q-difference equations of a state
integral.
-/
import Canon.Lemmas.FurtherTheorems.FundamentalMatrix.Basis
import Canon.Lemmas.FurtherTheorems.FundamentalMatrix.FigureEight
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightDatum
import Canon.FurtherTheorems.FundamentalMatrix
import Canon.FurtherTheorems.NeumannZagierIntegral.Sanity

/-!
# Tests: the matrices of the fundamental solutions

* The columns of the matrices are solutions, and the matrices of given solutions at given places are
  unique up to invertible matrices of numbers.
* For the figure-eight knot they have two rows, and at `m` and `m + 1` they are the matrices `Wₘ(q)`
  of Garoufalidis, Gu and Mariño, for `|q| < 1` and for `|q| > 1`, up to matrices of numbers.
* The series, the determinant and the orthogonality relations of the matrices `Wₘ(q)`.
* The Stokes matrices of the figure-eight knot are determined by such matrices and by their constant
  terms.
-/

noncomputable section

open scoped Matrix

namespace FurtherTheorems.FundamentalMatrix.Sanity

open NeumannZagierIntegral

open StateIntegral.FigureEight hiding exists_isFundamentalPair

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {D : NeumannZagierDatum ι} {r : ℕ} {W W' : Fin r → (ι → ℤ) → LaurentSeries ℂ} {l : κ → ι → ℤ}
  {U U' V V' : Matrix κ κ (LaurentSeries ℂ)}

/-- **The columns are values of solutions** of the q-difference equations, for `q` in the first
matrix and for `q⁻¹` in the second. -/
theorem exists_mem_solutions (h : IsFundamentalMatrixPair D W W' l U U') (j : κ) :
    let q : LaurentSeries ℂ := HahnSeries.single 1 1
    ∃ y ∈ solutions D q, ∃ y' ∈ solutions D q⁻¹, ∀ i, U i j = y (l i) ∧ U' i j = y' (l i) :=
  h.exists_mem_solutions j

/-- **Another basis of the solutions** multiplies the matrices by invertible matrices of numbers. -/
theorem iff_exists_mul (h : IsFundamentalMatrixPair D W W' l U U') :
    IsFundamentalMatrixPair D W W' l V V' ↔ ∃ C C' : Matrix κ κ ℂ, (IsUnit C ∧ IsUnit C') ∧
      V = U * C.map HahnSeries.C ∧ V' = U' * C'.map HahnSeries.C :=
  isFundamentalMatrixPair_iff_exists_mul h

/-- Multiplied by the series `q`, the matrices no longer belong to the same solutions. -/
theorem not_scalar_mul [Nonempty κ] (h : IsFundamentalMatrixPair D W W' l U U') :
    ¬ IsFundamentalMatrixPair D W W' l (Matrix.scalar κ (HahnSeries.single 1 1) * U) U' := by
  intro h'
  obtain ⟨C, -, -, e, -⟩ := (iff_exists_mul h).1 h'
  rw [Matrix.scalar_commute _ (Commute.all _) U |>.eq] at e
  obtain ⟨i⟩ := ‹Nonempty κ›
  simpa using congrArg (fun M => HahnSeries.coeff (M i i) 1) (h.2.2.1.1.mul_left_cancel e)

end General

/-- For the figure-eight knot the matrices have two rows. -/
theorem card_eq_two {κ : Type*} [Fintype κ] [DecidableEq κ] {r : ℕ}
    {W W' : Fin r → (Bool → ℤ) → LaurentSeries ℂ} {l : κ → Bool → ℤ}
    {U U' : Matrix κ κ (LaurentSeries ℂ)} (h : IsFundamentalMatrixPair sourceDatum W W' l U U') :
    Fintype.card κ = 2 :=
  h.2.1.trans (NeumannZagierIntegral.Sanity.IsFundamentalPair.card_eq_two h.1)

/-- **The matrices `Wₘ(q)` of Garoufalidis, Gu and Mariño**, for `|q| < 1` and for `|q| > 1`, are
the matrices of two fundamental solutions at `m` and `m + 1`, and all others are their multiples by
matrices of numbers. Here `Wₘ(q⁻¹)` is made of the series at `-m` and `-m - 1`. -/
theorem exists_isFundamentalMatrixPair_iff :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ, FactorizesThrough sourceDatum W W' ∧
      ∀ (m : ℤ) (U U' : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)),
        IsFundamentalMatrixPair sourceDatum W W' ![pair m 0, pair (m + 1) 0] U U' ↔
          ∃ C C' : Matrix (Fin 2) (Fin 2) ℂ, (IsUnit C ∧ IsUnit C') ∧
            U = fundamentalMatrix m * C.map HahnSeries.C ∧
            U' = !![seriesZero (-m), -seriesOne (-m); seriesZero (-m - 1), -seriesOne (-m - 1)] *
              C'.map HahnSeries.C := by
  obtain ⟨W, W', h, h'⟩ := FigureEight.exists_isFundamentalMatrixPair (D := sourceDatum)
    ⟨rfl, rfl, rfl⟩
  exact ⟨W, W', h, fun m _ _ => iff_exists_mul (h' m)⟩

/-- **The series `G⁰` and `G¹` of Garoufalidis, Gu and Mariño**, with these values for
`0 < |q| < 1`, form a matrix of fundamental solutions at `m` and `m + 1`. -/
theorem exists_hasSum :
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ) (G : ℤ → Fin 2 → LaurentSeries ℂ), ∀ m : ℤ,
      (∃ U', IsFundamentalMatrixPair sourceDatum W W' ![pair m 0, pair (m + 1) 0]
        (.of ![G m, G (m + 1)]) U') ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
        let t (n : ℕ) : ℂ := (-1) ^ n * q ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) /
          (∏ j ∈ Finset.range n, (1 - q ^ (j + 1))) ^ 2
        let E : ℂ := 1 - 4 * ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))
        HasSum (fun k => (G m 0).coeff k * q ^ k) (∑' n, t n) ∧
          HasSum (fun k => (G m 1).coeff k * q ^ k) (∑' n, t n * (2 * m +
            (E + 2 * ∑ j ∈ Finset.range n, (1 + q ^ (j + 1)) / (1 - q ^ (j + 1))))) := by
  obtain ⟨W, W', -, h⟩ := FigureEight.exists_isFundamentalMatrixPair (D := sourceDatum)
    ⟨rfl, rfl, rfl⟩
  exact ⟨W, W', fun m => ![seriesZero m, seriesOne m], fun m => ⟨⟨_, h m⟩, fun q hq hq' =>
    ⟨hasSum_seriesZero hq hq' m, hasSum_seriesOne hq hq' m⟩⟩⟩

/-- **The series of Garoufalidis, Gu and Mariño for `|q| > 1`**, with the values of the same sums at
`q⁻¹`, where `E₁(q⁻¹) = -E₁(q)`, form the other matrix of fundamental solutions. -/
theorem exists_hasSum_inv :
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ) (G : ℤ → Fin 2 → LaurentSeries ℂ), ∀ m : ℤ,
      (∃ U, IsFundamentalMatrixPair sourceDatum W W' ![pair m 0, pair (m + 1) 0] U
        (.of ![G m, G (m + 1)])) ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
        let t (n : ℕ) : ℂ := (-1) ^ n * q⁻¹ ^ (((n * (n + 1) / 2 : ℕ) : ℤ) + m * n) /
          (∏ j ∈ Finset.range n, (1 - q⁻¹ ^ (j + 1))) ^ 2
        let E : ℂ := 1 - 4 * ∑' n : ℕ, q ^ (n + 1) / (1 - q ^ (n + 1))
        HasSum (fun k => (G m 0).coeff k * q ^ k) (∑' n, t n) ∧
          HasSum (fun k => (G m 1).coeff k * q ^ k) (∑' n, t n * (2 * m - E +
            2 * ∑ j ∈ Finset.range n, (1 + q⁻¹ ^ (j + 1)) / (1 - q⁻¹ ^ (j + 1)))) := by
  obtain ⟨W, W', -, h⟩ := FigureEight.exists_isFundamentalMatrixPair (D := sourceDatum)
    ⟨rfl, rfl, rfl⟩
  refine ⟨W, W', fun m => ![seriesZero (-m), -seriesOne (-m)], fun m =>
    ⟨⟨fundamentalMatrix m, ?_⟩, fun q hq hq' => hasSum_series_inv hq hq' m⟩⟩
  simpa only [neg_add'] using! h m

/-- **The determinant, the symmetry and the orthogonality relations** of Garoufalidis, Gu and
Mariño. The matrices `Wₘ(q)` have determinant `2`. The rows of `Wₘ(q⁻¹)` are those of `W₋ₘ₋₁(q)` in
the other order, with the opposite sign in the second column. The products `Wₘ(q) J Wₗ(q)ᵀ / 2` with
`J = (0 1; -1 0)` have determinant `1` and integral Laurent polynomials as entries, and they are `J`
for `l = m`. -/
theorem exists_relations :
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ)
      (w : ℤ → Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ)), ∀ m,
        IsFundamentalMatrixPair sourceDatum W W' ![pair m 0, pair (m + 1) 0] (w m)
          (!![0, 1; 1, 0] * w (-m - 1) * !![1, 0; 0, -1]) ∧
        (w m).det = 2 ∧ ∀ l, ∃ A : Matrix (Fin 2) (Fin 2)
          (Algebra.adjoin ℤ {(HahnSeries.single 1 1 : LaurentSeries ℂ), HahnSeries.single (-1) 1}),
          w m * !![0, 1 / 2; -1 / 2, 0] * (w l)ᵀ = A.map Subtype.val ∧ A.det = 1 ∧
            (l = m → A = !![0, 1; -1, 0]) := by
  obtain ⟨W, W', -, h⟩ := FigureEight.exists_isFundamentalMatrixPair (D := sourceDatum)
    ⟨rfl, rfl, rfl⟩
  refine ⟨W, W', _, fun m => ⟨?_, det_fundamentalMatrix m, exists_mul_transpose_eq m⟩⟩
  convert h m using 1
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [fundamentalMatrix, Matrix.mul_apply]
  all_goals ring

/-- **The Stokes matrices `P` and `M` of the figure-eight knot**, in the form in which Garoufalidis,
Gu and Mariño give them, are determined by their constant terms and by the matrices `U` and `U'` of
a pair of fundamental solutions at `-1` and `0`. -/
theorem exists_stokesMatrices :
    let c (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map HahnSeries.C
    let p (M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)) : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) :=
      M.map (HahnSeries.ofPowerSeries ℤ ℂ)
    let w : Matrix (Fin 2) (Fin 2) (LaurentSeries ℂ) := fundamentalMatrix (-1)
    ∃ (W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ)
      (U U' P M : Matrix (Fin 2) (Fin 2) (PowerSeries ℂ)),
      let Y := (U.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U
      let Y' := (U'.map PowerSeries.constantCoeff)⁻¹.map PowerSeries.C * U'
      (FactorizesThrough sourceDatum W W' ∧
        IsFundamentalMatrixPair sourceDatum W W' ![pair (-1) 0, pair 0 0] (p U) (p U')) ∧
        (IsUnit U ∧ IsUnit U') ∧
        p P = c !![0, 1; 1, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![0, -1; 1, 2] ∧
        p M = c !![-1, -1; 0, 1] * w * c !![0, 1 / 2; 1 / 2, 0] * wᵀ * c !![1, 0; -2, 1] ∧
        P = Y' * (P.map PowerSeries.constantCoeff).map PowerSeries.C * Yᵀ ∧
        M = Y'ᵀ⁻¹ * (M.map PowerSeries.constantCoeff).map PowerSeries.C * Y⁻¹ :=
  FigureEight.exists_stokesMatrices_eq ⟨rfl, rfl, rfl⟩

end FurtherTheorems.FundamentalMatrix.Sanity

end
