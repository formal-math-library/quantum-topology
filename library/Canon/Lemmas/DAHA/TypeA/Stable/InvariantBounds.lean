/-
The bounds at `q = 0` and at `t = 0` that the pairings along torus words keep.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.TorusExpansion
import Canon.Lemmas.DAHA.TypeA.Stable.RowSums
import Canon.Lemmas.DAHA.TypeA.Stable.Orders

/-!
# Bounds at `q = 0` and at `t = 0`

Both expansions are homomorphisms into Laurent series: at `q = 0` they send `c = q^(1/2)` to the
variable and `v` to a constant `w`, at `t = 0` they send `v` to the variable and `c` to `w`.

## Main definitions

* `DAHA.TypeA.seriesPart φ d P`: the coefficients of degree `d` of those of a polynomial in `a`.
* `DAHA.TypeA.RowsLE`: the dominance of partitions by partial sums of rows.
* `DAHA.TypeA.MacdonaldData.ValueBoundsQ`, `DAHA.TypeA.MacdonaldData.ValueBoundsT`: the bounds of
  the values of the Macdonald polynomials.
* `DAHA.TypeA.MacdonaldData.QBound`, `DAHA.TypeA.MacdonaldData.QLead`,
  `DAHA.TypeA.MacdonaldData.TBound`: the bounds of the pairings.
-/

noncomputable section

open YoungDiagram

namespace DAHA.TypeA

variable {K F : Type*} [Field K] [Field F]

/-- The coefficients of degree `d` of the images of the coefficients of a polynomial. -/
def seriesPart (φ : K →+* LaurentSeries F) (d : ℤ) (P : Polynomial K) : Polynomial F :=
  ∑ i ∈ P.support, Polynomial.monomial i ((φ (P.coeff i)).coeff d)

/-- The coefficients of `seriesPart`. -/
theorem coeff_seriesPart (φ : K →+* LaurentSeries F) (d : ℤ) (P : Polynomial K) (i : ℕ) :
    (seriesPart φ d P).coeff i = (φ (P.coeff i)).coeff d := by
  rw [seriesPart, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero, HahnSeries.coeff_zero]

/-- The partial sums of the rows of `κ` are at most those of `μ` and the totals agree. -/
def RowsLE (κ μ : YoungDiagram) : Prop :=
  κ.card = μ.card ∧
    ∀ i, ∑ j ∈ Finset.range i, κ.rowLen j ≤ ∑ j ∈ Finset.range i, μ.rowLen j

/-- The rows of `μ` drop wherever those of `ν` do. -/
def RowsRefine (μ ν : YoungDiagram) : Prop :=
  ∀ j, ν.rowLen (j + 1) < ν.rowLen j → μ.rowLen (j + 1) < μ.rowLen j

/-- The lowest parts of polynomials multiply. -/
theorem seriesPart_mul {φ : K →+* LaurentSeries F} {d e : ℤ} {P Q : Polynomial K}
    (hP : ∀ i, HasOrderGE φ d (P.coeff i)) (hQ : ∀ i, HasOrderGE φ e (Q.coeff i)) :
    seriesPart φ (d + e) (P * Q) = seriesPart φ d P * seriesPart φ e Q := by
  refine Polynomial.ext fun i => ?_
  rw [coeff_seriesPart, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_mul_of_hasOrderGE (hP _) (hQ _), coeff_seriesPart, coeff_seriesPart]

/-- The bounds of two polynomials add. -/
theorem hasOrderGE_coeff_mul {φ : K →+* LaurentSeries F} {d e : ℤ} {P Q : Polynomial K}
    (hP : ∀ i, HasOrderGE φ d (P.coeff i)) (hQ : ∀ i, HasOrderGE φ e (Q.coeff i)) (i : ℕ) :
    HasOrderGE φ (d + e) ((P * Q).coeff i) := by
  rw [Polynomial.coeff_mul]
  exact HasOrderGE.sum fun p _ => (hP p.1).mul (hQ p.2)

/-- The products of rows with a partition respect the order of partial sums. -/
theorem rowDot_le_of_rowsLE {κ C : YoungDiagram} (h : RowsLE κ C) (ρ : YoungDiagram) :
    rowDot κ ρ ≤ rowDot C ρ := by
  have := (sum_mul_le_sum_mul (L := ρ.colLen 0) (f := fun j => (ρ.rowLen j : ℤ))
    (b := fun j => (κ.rowLen j : ℤ)) (c := fun j => (C.rowLen j : ℤ))
    (fun i j hij => Int.ofNat_le.2 (ρ.antitone_rowLen hij))
    (fun j hj => by simp [rowLen_eq_zero_of_colLen_zero_le hj])
    (fun i _ => by exact_mod_cast h.2 i)).1
  rw [rowDot_comm κ, rowDot_comm C, rowDot, rowDot]
  exact_mod_cast this

/-- The twist ratio is `c^(-∑ μ_j²) v^(2 ∑ j μ_j)`. -/
theorem twistRatio_eq (c v : Kˣ) (μ : YoungDiagram) :
    twistRatio c v μ = c ^ (-(rowDot μ μ : ℤ)) * v ^ (2 * (rowMoment μ : ℤ)) := by
  have h : ∀ (u : Kˣ) (g : ℕ × ℕ → ℤ), ∏ b ∈ μ.cells, u ^ g b = u ^ ∑ b ∈ μ.cells, g b :=
    fun u g => by
      induction μ.cells using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  rw [twistRatio, Finset.prod_mul_distrib, h c, h v, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← sum_cells_odd, rowMoment]
  push_cast
  rfl

/-- The image of the twist ratio at `q = 0`. -/
theorem map_twistRatio_left {φ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}
    (hc : φ (c : K) = HahnSeries.single 1 1) (hv : φ (v : K) = HahnSeries.single 0 (w : F))
    (μ : YoungDiagram) :
    φ (twistRatio c v μ : K) = HahnSeries.single (-(rowDot μ μ : ℤ))
      ((w : F) ^ (2 * (rowMoment μ : ℤ))) := by
  rw [twistRatio_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    map_mul, map_zpow₀, map_zpow₀, hc, hv, ← RatFunc.single_zpow, ← HahnSeries.C_apply,
    ← map_zpow₀, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

/-- The image of the twist ratio at `t = 0`. -/
theorem map_twistRatio_right {φ : K →+* LaurentSeries F} {c v : Kˣ} {w : Fˣ}
    (hv : φ (v : K) = HahnSeries.single 1 1) (hc : φ (c : K) = HahnSeries.single 0 (w : F))
    (μ : YoungDiagram) :
    φ (twistRatio c v μ : K) = HahnSeries.single (2 * (rowMoment μ : ℤ))
      ((w : F) ^ (-(rowDot μ μ : ℤ))) := by
  rw [twistRatio_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    map_mul, map_zpow₀, map_zpow₀, hc, hv, ← RatFunc.single_zpow, ← HahnSeries.C_apply,
    ← map_zpow₀, HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp

namespace MacdonaldData

variable {c v : Kˣ} (D : MacdonaldData c v) (φ : K →+* LaurentSeries F) (w : Fˣ)

/-- The values of the Macdonald polynomials at `q = 0`. -/
structure ValueBoundsQ : Prop where
  /-- `P_ν(μ)` starts at `q^(-∑ μ_j ν_j)` or later. -/
  order : ∀ μ ν i, HasOrderGE φ (-(2 * (rowDot μ ν : ℤ))) ((D.value μ ν).coeff i)
  /-- Only `X^ν` attains the bound if the rows of `μ` drop where those of `ν` do. -/
  lead : ∀ μ ν, RowsRefine μ ν → seriesPart φ (-(2 * (rowDot μ ν : ℤ))) (D.value μ ν) =
    Polynomial.C ((w : F) ^ (2 * rowMoment ν))
  /-- The value at `t^(-ρ)` does not vanish at `q = 0`. -/
  bot_ne_zero : ∀ ν, seriesPart φ 0 (D.value ⊥ ν) ≠ 0
  /-- The values at `t^(-ρ)` of multiples differ by powers of `t`. -/
  bot_scale : ∀ ν b, 1 ≤ b → seriesPart φ 0 (D.value ⊥ (scaleRows b ν)) =
    Polynomial.C ((w : F) ^ (2 * ((b - 1) * rowMoment ν))) * seriesPart φ 0 (D.value ⊥ ν)

/-- The values of the Macdonald polynomials at `t = 0`, free of `a`. -/
structure ValueBoundsT : Prop where
  /-- `P_ν(μ)` starts at `t^(∑ j ν_j)` or later. -/
  order : ∀ μ ν, HasOrderGE φ (2 * (rowMoment ν : ℤ)) ((D.value μ ν).coeff 0)
  /-- Only `X^ν` attains the bound. -/
  lead : ∀ μ ν, (φ ((D.value μ ν).coeff 0)).coeff (2 * (rowMoment ν : ℤ)) =
    (w : F) ^ (-(2 * (rowDot μ ν : ℤ)))

/-- The bound at `q = 0` of the pairing of a word with first column `(m, k)`. -/
def qDegree (lam : YoungDiagram) (m k : ℕ) (μ ν : YoungDiagram) : ℤ :=
  -((m : ℤ) * k * rowDot lam lam + 2 * k * rowDot lam ν + 2 * m * rowDot lam μ +
    2 * rowDot μ ν)

/-- The pairings of `(m, k)` keep the bound at `q = 0`. -/
def QBound (lam : YoungDiagram) (m k : ℕ) : Prop :=
  ∀ ν θ, D.IsTorusExpansion lam m k ν θ → ∀ μ i,
    HasOrderGE φ (qDegree lam m k μ ν) ((D.torusPairing θ μ).coeff i)

/-- The leading parts at `q = 0` of the pairings of multiples of `λ`. -/
def QLead (lam : YoungDiagram) (m k : ℕ) : Prop :=
  ∀ a b θ, 1 ≤ b ∨ 1 ≤ k → D.IsTorusExpansion lam m k (scaleRows a lam) θ →
    seriesPart φ (qDegree lam m k (scaleRows b lam) (scaleRows a lam))
        (D.torusPairing θ (scaleRows b lam)) =
      Polynomial.C ((w : F) ^ (2 * ((a + b + m + k - 1) * rowMoment lam))) *
        seriesPart φ 0 (D.value ⊥ lam)

/-- The pairings of `(m, k)` keep the bound at `t = 0` in their part free of `a`. -/
def TBound (lam : YoungDiagram) (m k : ℕ) : Prop :=
  ∀ ν θ, D.IsTorusExpansion lam m k ν θ → ∀ μ,
    HasOrderGE φ (2 * ((rowMoment μ : ℤ) + rowMoment ν + (m + k) * rowMoment lam))
      ((D.torusPairing θ μ).coeff 0)

end MacdonaldData

end DAHA.TypeA
