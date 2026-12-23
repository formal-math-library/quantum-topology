/-
Tests for the coloured invariants of torus knots and their correlators.
-/
import Canon.Homfly.TorusKnotExpansion
import Canon.Combinatorics.Young.Kappa.Sanity
import Canon.Lemmas.Homfly.TorusKnot.QSeries
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.SymmetricFunction.PowerSumSpecialization.Sanity
import Canon.SymmetricFunction.Schur.Sanity

/-!
# Tests for the invariants of torus knots

* `q^a` is a homomorphism in `a` with the coefficients `a^n / n!`;
* quantum dimensions of a cell and of two cells;
* the Adams operation on power sums, at `P = 1`, and on `s_(1)` at `P = 2`;
* the invariant of the empty diagram, the framed unknots `T(1, Q)` in every colour, the unknot
  `T(2, 1)` in framing `2`, and the trefoil `T(2, 3)` in framing `6`;
* the first correlators in terms of the invariants of one and two cells, all correlators with
  parts equal to one for the series `1 + a p₁`, and the part of the square in that of `(2, 2)`;
* agreement of the Adams operation with the plethysm of the library, the dimensions of rows, and
  all dimensions as values of Schur functions;
* the planar limits of the knots `T(2, Q)`.
-/

namespace Homfly.TorusKnot.Sanity

open SymmetricFunction YoungDiagram

/-- The diagram of one cell. -/
def box : YoungDiagram := ofRowLens [1] (by decide)

/-- Two cells in a row. -/
def row : YoungDiagram := ofRowLens [2] (by decide)

/-- Two cells in a column. -/
def column : YoungDiagram := ofRowLens [1, 1] (by decide)

/-- Four cells in a square. -/
def square : YoungDiagram := ofRowLens [2, 2] (by decide)

/-- The coefficients are `a^n / n!`. -/
theorem coeff_qPow (a : ℂ) (n : ℕ) : (qPow a).coeff n = a ^ n / n.factorial := by
  rw [qPow, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

/-- No negative powers of the coupling occur. -/
theorem coeff_qPow_neg (a : ℂ) : (qPow a).coeff (-1) = 0 := by
  rw [qPow, HahnSeries.ofPowerSeries_apply]
  exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => by simp at hn

/-- The power `0` is `1`. -/
theorem qPow_zero : qPow 0 = 1 := by
  rw [qPow, PowerSeries.rescale_zero]
  simp

/-- Powers add. -/
theorem qPow_add (a b : ℂ) : qPow (a + b) = qPow a * qPow b := by
  rw [qPow, qPow, qPow, ← map_mul, PowerSeries.exp_mul_exp_eq_exp_add]

/-- Different powers differ. -/
theorem qPow_injective : Function.Injective qPow := fun a b h => by
  have h1 : (qPow a).coeff ((1 : ℕ) : ℤ) = (qPow b).coeff ((1 : ℕ) : ℤ) := by rw [h]
  rw [coeff_qPow, coeff_qPow] at h1
  simpa using h1

/-- The difference `q^a - q^(-a)` vanishes only for `a = 0`. -/
theorem sub_qPow_neg_ne_zero {a : ℂ} (ha : a ≠ 0) : qPow a - qPow (-a) ≠ 0 :=
  sub_ne_zero.2 fun h => ha (CharZero.eq_neg_self_iff.1 (qPow_injective h))

/-- The cells and hooks of the small diagrams. -/
theorem small_diagrams :
    box.cells = {(0, 0)} ∧ row.cells = {(0, 0), (0, 1)} ∧ column.cells = {(0, 0), (1, 0)} ∧
      box.hookLength (0, 0) = 1 ∧ row.hookLength (0, 0) = 2 ∧ row.hookLength (0, 1) = 1 ∧
      column.hookLength (0, 0) = 2 ∧ column.hookLength (1, 0) = 1 := by
  have a : box.rowLen 0 = 1 ∧ box.colLen 0 = 1 :=
    ⟨SymmetricFunction.Sanity.rowLen_eq fun j => by simp [box, mem_ofRowLens],
      SymmetricFunction.Sanity.colLen_eq fun i => by
        rcases i with _ | i <;> simp [box, mem_ofRowLens]⟩
  have b : row.rowLen 0 = 2 ∧ row.colLen 0 = 1 ∧ row.colLen 1 = 1 :=
    ⟨SymmetricFunction.Sanity.rowLen_eq fun j => by simp [row, mem_ofRowLens],
      SymmetricFunction.Sanity.colLen_eq fun i => by
        rcases i with _ | i <;> simp [row, mem_ofRowLens],
      SymmetricFunction.Sanity.colLen_eq fun i => by
        rcases i with _ | i <;> simp [row, mem_ofRowLens]⟩
  have c : column.rowLen 0 = 1 ∧ column.rowLen 1 = 1 ∧ column.colLen 0 = 2 :=
    ⟨SymmetricFunction.Sanity.rowLen_eq fun j => by simp [column, mem_ofRowLens],
      SymmetricFunction.Sanity.rowLen_eq fun j => by simp [column, mem_ofRowLens],
      SymmetricFunction.Sanity.colLen_eq fun i => by
        rcases i with _ | _ | i <;> simp [column, mem_ofRowLens]⟩
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hookLength, a.1, a.2, b.1, b.2.1, b.2.2, c.1, c.2.1, c.2.2]

/-- The empty diagram has quantum dimension `1`. -/
theorem quantumDimension_bot (l : ℂˣ) : quantumDimension l ⊥ = 1 := by
  simp [quantumDimension]

/-- One cell: `(l - l⁻¹) / (q^(1/2) - q^(-1/2))`. -/
theorem quantumDimension_box (l : ℂˣ) :
    quantumDimension l box = (HahnSeries.C (l : ℂ) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ)) /
      (qPow (1 / 2) - qPow (-(1 / 2))) := by
  rw [quantumDimension, small_diagrams.1, Finset.prod_singleton, small_diagrams.2.2.2.1]
  simp only [Nat.cast_zero, sub_self, zero_div, neg_zero, qPow_zero, mul_one, Nat.cast_one]

/-- Two cells in a row: the second cell has content `1`. -/
theorem quantumDimension_row (l : ℂˣ) :
    quantumDimension l row = (HahnSeries.C (l : ℂ) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ)) /
        (qPow 1 - qPow (-1)) *
      ((HahnSeries.C (l : ℂ) * qPow (1 / 2) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) * qPow (-(1 / 2))) /
        (qPow (1 / 2) - qPow (-(1 / 2)))) := by
  obtain ⟨-, h, -, -, h1, h2, -, -⟩ := small_diagrams
  rw [quantumDimension, h, Finset.prod_pair (by decide), h1, h2]
  simp [qPow_zero]

/-- Two cells in a column: the second cell has content `-1`. -/
theorem quantumDimension_column (l : ℂˣ) :
    quantumDimension l column = (HahnSeries.C (l : ℂ) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ)) /
        (qPow 1 - qPow (-1)) *
      ((HahnSeries.C (l : ℂ) * qPow (-(1 / 2)) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) * qPow (1 / 2)) /
        (qPow (1 / 2) - qPow (-(1 / 2)))) := by
  obtain ⟨-, -, h, -, -, -, h1, h2⟩ := small_diagrams
  rw [quantumDimension, h, Finset.prod_pair (by decide), h1, h2]
  simp [qPow_zero, neg_div]

/-- The Adams operation sends `p_k` to `p_(P k)`. -/
theorem adams_powerSum (P k : ℕ) : adams P (powerSum ℚ (k + 1)) = powerSum ℚ (P * (k + 1)) :=
  SpecializationSanity.specializePowerSum_powerSum _ k

/-- At `P = 1` it is the identity. -/
theorem adams_one : adams 1 = AlgHom.id ℚ (MvPolynomial ℕ ℚ) :=
  (SpecializationSanity.specializePowerSum_unique _ (AlgHom.id ℚ _) fun k => by simp).symm

/-- The first two power sums. -/
theorem powerSum_one_two :
    powerSum ℚ 1 = MvPolynomial.X 0 ∧
      powerSum ℚ 2 = schur ℚ row - schur ℚ column := by
  have h1 : powerSum ℚ 1 = MvPolynomial.X 0 := by
    simpa [Finset.sum_range_succ, complete] using
      (SymmetricFunction.Sanity.powerSum_newton ℚ 0).symm
  refine ⟨h1, ?_⟩
  have h2 := SymmetricFunction.Sanity.powerSum_newton ℚ 1
  simp [Finset.sum_range_succ, complete, h1] at h2
  rw [row, column, SymmetricFunction.Sanity.schur_row 1, SymmetricFunction.Sanity.schur_column_two]
  linear_combination -h2

/-- At `P = 2` the cell goes to the row minus the column. -/
theorem adamsCoefficient_two_box :
    adamsCoefficient 2 box = Finsupp.single row 1 - Finsupp.single column 1 := by
  have h : adams 2 (schur ℚ box) = schurBasis ℚ row - schurBasis ℚ column := by
    rw [box, SymmetricFunction.Sanity.schur_row 0, ← powerSum_one_two.1, adams_powerSum 2 0,
      schurBasis_apply, schurBasis_apply]
    exact powerSum_one_two.2
  rw [adamsCoefficient, h, map_sub, Module.Basis.repr_self, Module.Basis.repr_self]

/-- The empty colour gives `1`. -/
theorem colouredTorusKnot_bot (P Q : ℕ) (l : ℂˣ) : colouredTorusKnot P Q l ⊥ = 1 := by
  have h : adamsCoefficient P ⊥ = Finsupp.single ⊥ 1 := by
    rw [adamsCoefficient, SymmetricFunction.Sanity.schur_bot, map_one,
      ← SymmetricFunction.Sanity.schur_bot, ← schurBasis_apply, Module.Basis.repr_self]
  rw [colouredTorusKnot, h, Finsupp.sum_single_index (by simp)]
  simp [quantumDimension_bot, KappaSanity.kappa_values.1, qPow_zero]

/-- For `P = 1` it is the quantum dimension with `Q` units of framing. -/
theorem colouredTorusKnot_unknot (Q : ℕ) (l : ℂˣ) (R : YoungDiagram) :
    colouredTorusKnot 1 Q l R = HahnSeries.C ((l : ℂ) ^ (Q * R.cells.card)) *
      qPow ((R.kappa : ℂ) * Q / 2) * quantumDimension l R := by
  have h : adamsCoefficient 1 R = Finsupp.single R 1 := by
    rw [adamsCoefficient, adams_one, AlgHom.id_apply, ← schurBasis_apply, Module.Basis.repr_self]
  rw [colouredTorusKnot, h, Finsupp.sum_single_index (by simp)]
  simp

/-- The framing numbers of two cells. -/
theorem kappa_two : row.kappa = 2 ∧ column.kappa = -2 := by
  rw [KappaSanity.kappa_eq_two_mul_contentSum, KappaSanity.kappa_eq_two_mul_contentSum]
  decide

/-- With two windings the invariant of a cell is a sum over a row and a column. -/
theorem colouredTorusKnot_two_box (Q : ℕ) (l : ℂˣ) :
    colouredTorusKnot 2 Q l box = HahnSeries.C (l : ℂ) ^ Q *
      (qPow (Q / 2) * quantumDimension l row -
        qPow (-((Q : ℂ) / 2)) * quantumDimension l column) := by
  have hne : row ≠ column := fun h => absurd (congrArg YoungDiagram.cells h) (by decide)
  rw [colouredTorusKnot, adamsCoefficient_two_box, sub_eq_add_neg, ← Finsupp.single_neg,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul, map_add]),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [kappa_two.1, kappa_two.2, small_diagrams.1, Finset.card_singleton, mul_one]
  rw [show ((2 : ℤ) : ℂ) * Q / (2 * (2 : ℕ)) = Q / 2 by push_cast; ring,
    show ((-2 : ℤ) : ℂ) * Q / (2 * (2 : ℕ)) = -((Q : ℂ) / 2) by push_cast; ring]
  rw [Rat.cast_neg, Rat.cast_one, neg_mul, map_neg, one_mul, map_pow]
  ring

/-- `T(2, 1)` is the unknot in framing `2`: the value is `λ` times that of the cell. -/
theorem colouredTorusKnot_two_one (l : ℂˣ) :
    colouredTorusKnot 2 1 l box = HahnSeries.C ((l : ℂ) ^ 2) * quantumDimension l box := by
  rw [colouredTorusKnot_two_box, quantumDimension_box, quantumDimension_row,
    quantumDimension_column]
  have hd := sub_qPow_neg_ne_zero (a := 1 / 2) (by norm_num)
  have h1 := sub_qPow_neg_ne_zero (a := 1) (by norm_num)
  have e1 : qPow 1 = qPow (1 / 2) * qPow (1 / 2) := by rw [← qPow_add]; norm_num
  have e2 : qPow (-1) = qPow (-(1 / 2)) * qPow (-(1 / 2)) := by rw [← qPow_add]; norm_num
  simp only [Nat.cast_one, pow_one, map_pow]
  generalize qPow (1 / 2) = x at *
  generalize qPow (-(1 / 2)) = y at *
  generalize (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) = a at *
  generalize (HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) : LaurentSeries ℂ) = b at *
  rw [e1, e2] at h1 ⊢
  have h2 : x ^ 2 - y ^ 2 ≠ 0 := by rwa [sq, sq]
  field_simp
  ring

/-- The trefoil `T(2, 3)` in framing `6`: `l³ (l (q + q⁻¹) - l⁻¹)` times the value of the cell. -/
theorem colouredTorusKnot_trefoil (l : ℂˣ) :
    colouredTorusKnot 2 3 l box = HahnSeries.C (l : ℂ) ^ 3 *
      (HahnSeries.C (l : ℂ) * (qPow 1 + qPow (-1)) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ)) *
        quantumDimension l box := by
  rw [colouredTorusKnot_two_box, quantumDimension_box, quantumDimension_row,
    quantumDimension_column]
  have hd := sub_qPow_neg_ne_zero (a := 1 / 2) (by norm_num)
  have h1 := sub_qPow_neg_ne_zero (a := 1) (by norm_num)
  have e1 : qPow 1 = qPow (1 / 2) * qPow (1 / 2) := by rw [← qPow_add]; norm_num
  have e2 : qPow (-1) = qPow (-(1 / 2)) * qPow (-(1 / 2)) := by rw [← qPow_add]; norm_num
  have e3 : qPow ((3 : ℕ) / 2) = qPow (1 / 2) * qPow (1 / 2) * qPow (1 / 2) := by
    rw [← qPow_add, ← qPow_add]; norm_num
  have e4 : qPow (-((3 : ℕ) / 2)) = qPow (-(1 / 2)) * qPow (-(1 / 2)) * qPow (-(1 / 2)) := by
    rw [← qPow_add, ← qPow_add]; norm_num
  have e5 : qPow (1 / 2) * qPow (-(1 / 2)) = 1 := by rw [← qPow_add, add_neg_cancel, qPow_zero]
  rw [e3, e4]
  generalize qPow (1 / 2) = x at *
  generalize qPow (-(1 / 2)) = y at *
  generalize (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) = a at *
  generalize (HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) : LaurentSeries ℂ) = b at *
  rw [e1, e2] at h1 ⊢
  have h2 : x ^ 2 - y ^ 2 ≠ 0 := by rwa [sq, sq]
  field_simp
  linear_combination (a ^ 3 * b * (b - a) * (x ^ 2 - y ^ 2)) * e5

/-- A diagram with one cell is the box. -/
theorem eq_box {μ : YoungDiagram} (h : μ.cells.card = 1) : μ = box := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 h
  have h0 : ((0, 0) : ℕ × ℕ) ∈ μ :=
    μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2)
      (show c ∈ μ.cells by rw [hc]; exact Finset.mem_singleton_self c)
  have hc0 : c = (0, 0) := by
    have : ((0, 0) : ℕ × ℕ) ∈ μ.cells := h0
    rw [hc, Finset.mem_singleton] at this
    exact this.symm
  exact YoungDiagram.ext (by rw [hc, hc0, small_diagrams.1])

/-- A diagram with two cells is the row or the column. -/
theorem eq_row_or_column {μ : YoungDiagram} (h : μ.cells.card = 2) : μ = row ∨ μ = column := by
  have h0 : ((0, 0) : ℕ × ℕ) ∈ μ.cells := by
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (h ▸ two_pos : 0 < μ.cells.card)
    exact μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) (show c ∈ μ from hc)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1
    (show (μ.cells.erase (0, 0)).card = 1 by rw [Finset.card_erase_of_mem h0, h])
  have hcells : μ.cells = {(0, 0), c} := by rw [← Finset.insert_erase h0, hc]
  have hmem : c ∈ μ ∧ c ≠ (0, 0) := by
    have := hc ▸ Finset.mem_singleton_self c
    rw [Finset.mem_erase] at this
    exact ⟨this.2, this.1⟩
  obtain ⟨hcμ, hne⟩ := hmem
  obtain ⟨i, j⟩ := c
  have key : ∀ d ∈ μ.cells, d = (0, 0) ∨ d = (i, j) := fun d hd => by simpa [hcells] using hd
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rcases key (0, 1) (μ.up_left_mem le_rfl
      (Nat.one_le_iff_ne_zero.2 fun hj => hne (by rw [hj])) (show (0, j) ∈ μ from hcμ)) with h1 | h1
    · simp at h1
    · exact Or.inl (YoungDiagram.ext (by rw [hcells, small_diagrams.2.1, h1]))
  · rcases key (1, 0) (μ.up_left_mem hi (Nat.zero_le j) (show (i, j) ∈ μ from hcμ)) with h1 | h1
    · simp at h1
    · exact Or.inr (YoungDiagram.ext (by rw [hcells, small_diagrams.2.2.1, h1]))

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The specialisation to power sums of the Schur functions of one and two cells. -/
theorem powerExpansion_small :
    specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) (schur ℚ box) =
        MvPolynomial.X 0 ∧
      specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) (schur ℚ row) =
        (2 : ℚ)⁻¹ • (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1) ∧
      specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) (schur ℚ column) =
        (2 : ℚ)⁻¹ • (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1) := by
  have h1 := SpecializationSanity.specializePowerSum_powerSum
    (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) 0
  rw [powerSum_one_two.1] at h1
  have h2 := SpecializationSanity.specializePowerSum_two
    (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ))
  refine ⟨?_, ?_, ?_⟩
  · rw [box, SymmetricFunction.Sanity.schur_row 0, h1]
  · rw [row, SymmetricFunction.Sanity.schur_row 1, h2]
    simp only [Nat.sub_self, Nat.add_one_sub_one, sq]
  · rw [column, SymmetricFunction.Sanity.schur_column_two, map_sub, map_mul, h1, h2]
    simp only [Nat.sub_self, Nat.add_one_sub_one, MvPolynomial.smul_eq_C_mul]
    have hh : (MvPolynomial.C (2 : ℚ)⁻¹ : MvPolynomial ℕ ℚ) * 2 = 1 := by
      rw [show (2 : MvPolynomial ℕ ℚ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm,
        ← map_mul]
      norm_num
    linear_combination -(MvPolynomial.X 0 * MvPolynomial.X 0) * hh

/-- The coefficients of the series in degree at most two. -/
theorem generatingFunction_small (W : YoungDiagram → K) :
    generatingFunction W 0 = W ⊥ ∧ generatingFunction W (Finsupp.single 0 1) = W box ∧
      generatingFunction W (Finsupp.single 1 1) = (2 : ℚ)⁻¹ • (W row - W column) ∧
      generatingFunction W (Finsupp.single 0 2) = (2 : ℚ)⁻¹ • (W row + W column) := by
  have d : weightedDegree 0 = 0 ∧ weightedDegree (Finsupp.single 0 1) = 1 ∧
      weightedDegree (Finsupp.single 1 1) = 2 ∧ weightedDegree (Finsupp.single 0 2) = 2 :=
    ⟨by simp [weightedDegree], by simp [weightedDegree], by simp [weightedDegree],
      by simp [weightedDegree]⟩
  have s0 : {R : YoungDiagram | R.cells.card = 0} = {⊥} := Set.ext fun R =>
    ⟨fun h => YoungDiagram.ext (Finset.card_eq_zero.1 h), fun h => by subst h; simp⟩
  have s1 : {R : YoungDiagram | R.cells.card = 1} = {box} := Set.ext fun R =>
    ⟨eq_box, fun h => by subst h; simp [small_diagrams.1]⟩
  have s2 : {R : YoungDiagram | R.cells.card = 2} = {row, column} := Set.ext fun R =>
    ⟨eq_row_or_column, fun h => by
      rcases h with h | h <;> subst h <;>
        simp [small_diagrams.2.1, small_diagrams.2.2.1]⟩
  have hne : row ≠ column := fun h => absurd (congrArg YoungDiagram.cells h) (by decide)
  have hx : ∀ (f : YoungDiagram → K) (n : ℕ), (∑ᶠ (R : YoungDiagram) (_ : R.cells.card = n), f R) =
      ∑ᶠ R ∈ {R : YoungDiagram | R.cells.card = n}, f R := fun _ _ => rfl
  obtain ⟨e1, e2, e3⟩ := powerExpansion_small
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [generatingFunction, d.1, hx, s0, finsum_mem_singleton, SymmetricFunction.Sanity.schur_bot,
      map_one, MvPolynomial.coeff_zero_one, one_smul]
  · rw [generatingFunction, d.2.1, hx, s1, finsum_mem_singleton, e1, MvPolynomial.coeff_single_X]
    simp
  · rw [generatingFunction, d.2.2.1, hx, s2, finsum_mem_pair hne, e2, e3]
    simp [MvPolynomial.coeff_X_pow, Finsupp.single_eq_single_iff, sub_eq_add_neg]
  · rw [generatingFunction, d.2.2.2, hx, s2, finsum_mem_pair hne, e2, e3]
    simp [smul_add, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]

/-- The correlators of one part are the coefficients of the power sums. -/
theorem connectedCorrelator_one (W : YoungDiagram → K) :
    connectedCorrelator W ![(1 : ℕ+)] = W box ∧
      connectedCorrelator W ![(2 : ℕ+)] = W row - W column := by
  classical
  obtain ⟨-, g1, g2, -⟩ := generatingFunction_small W
  constructor
  · simp [connectedCorrelator, MvPowerSeries.coeff_one]
    simp [MvPowerSeries.coeff_apply, g1]
  · simp [connectedCorrelator, MvPowerSeries.coeff_one]
    simp [MvPowerSeries.coeff_apply, g2]
    rw [Algebra.smul_def, ← mul_assoc, ← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num

/-- One part `m`: the amplitude is the trace of the power `m`, that is `m` times the coefficient of
`p_m` in the series. -/
theorem connectedCorrelator_single (W : YoungDiagram → K) (m : ℕ+) :
    connectedCorrelator W ![m] =
      (m : ℕ) • generatingFunction W (Finsupp.single ((m : ℕ) - 1) 1) := by
  classical
  have h : MvPowerSeries.coeff (Finsupp.single ((m : ℕ) - 1) 1) (generatingFunction W - 1) =
      generatingFunction W (Finsupp.single ((m : ℕ) - 1) 1) := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, sub_zero]
  simp [connectedCorrelator, h, Nat.sub_add_cancel m.pos]

/-- Two cells in two parts: the square of the cell is subtracted. -/
theorem connectedCorrelator_one_one (W : YoungDiagram → K) (h : W ⊥ = 1) :
    connectedCorrelator W ![(1 : ℕ+), 1] = W row + W column - W box * W box := by
  classical
  obtain ⟨g0, g1, -, g3⟩ := generatingFunction_small W
  have hanti : (Finset.HasAntidiagonal.antidiagonal (Finsupp.single 0 2 : ℕ →₀ ℕ)) =
      {(0, Finsupp.single 0 2), (Finsupp.single 0 1, Finsupp.single 0 1),
        (Finsupp.single 0 2, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro he
      have ha : a = Finsupp.single 0 (a 0) ∧ b = Finsupp.single 0 (b 0) := by
        constructor <;>
        · refine Finsupp.ext fun j => ?_
          rcases j with _ | j
          · simp
          · have := DFunLike.congr_fun he (j + 1)
            simp at this
            simp [this.1, this.2]
      have h0 := DFunLike.congr_fun he 0
      simp at h0
      rw [ha.1, ha.2]
      rcases Nat.lt_or_ge (a 0) 1 with h1 | h1
      · exact Or.inl ⟨by simp [show a 0 = 0 by omega], by rw [show b 0 = 2 by omega]⟩
      · rcases Nat.lt_or_ge (a 0) 2 with h2 | h2
        · exact Or.inr (Or.inl ⟨by rw [show a 0 = 1 by omega], by rw [show b 0 = 1 by omega]⟩)
        · exact Or.inr (Or.inr ⟨by rw [show a 0 = 2 by omega], by simp [show b 0 = 0 by omega]⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [← Finsupp.single_add]
  have hm : (∑ i, Finsupp.single (((![(1 : ℕ+), 1]) i : ℕ) - 1) 1 : ℕ →₀ ℕ) =
      Finsupp.single 0 2 := by
    simp [Fin.sum_univ_two, ← Finsupp.single_add]
  have c0 : MvPowerSeries.coeff (0 : ℕ →₀ ℕ) (generatingFunction W - 1) = 0 := by
    rw [map_sub, MvPowerSeries.coeff_one, if_pos rfl, MvPowerSeries.coeff_apply, g0, h, sub_self]
  have c1 : MvPowerSeries.coeff (Finsupp.single 0 1) (generatingFunction W - 1) = W box := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, g1, sub_zero]
  have c2 : MvPowerSeries.coeff (Finsupp.single 0 2) (generatingFunction W - 1) =
      (2 : ℚ)⁻¹ • (W row + W column) := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, g3, sub_zero]
  rw [connectedCorrelator, hm, Finsupp.prod_single_index (by simp),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide), pow_one,
    pow_two (generatingFunction W - 1), MvPowerSeries.coeff_mul, hanti,
    Finset.sum_insert (by simp [Finsupp.single_eq_single_iff]),
    Finset.sum_insert (by simp [Finsupp.single_eq_single_iff]), Finset.sum_singleton, c0, c1, c2]
  simp only [Nat.factorial_two, zero_mul, mul_zero, zero_add, add_zero, Algebra.smul_def]
  have hh : algebraMap ℚ K (2 : ℚ)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  norm_num
  rw [← one_div] at hh
  linear_combination (W row + W column - W box * W box) * hh

/-- The invariants that are `1` on the empty diagram, `a` on the box and `0` on all others. -/
def uptoBox (a : K) (R : YoungDiagram) : K :=
  if R.cells = ∅ then 1 else if R.cells = {(0, 0)} then a else 0

/-- Their series is `1 + a p₁`. -/
theorem generatingFunction_uptoBox (a : K) :
    generatingFunction (uptoBox a) = 1 + MvPowerSeries.monomial (Finsupp.single 0 1) a := by
  classical
  have hb : box ≠ ⊥ := fun he => by simpa [small_diagrams.1] using congrArg YoungDiagram.cells he
  refine MvPowerSeries.ext fun m => ?_
  simp only [MvPowerSeries.coeff_apply, generatingFunction, finsum_eq_if]
  rw [finsum_eq_sum_of_support_subset (s := {⊥, box}) _ fun R hR => ?supp,
    Finset.sum_pair hb.symm]
  case supp =>
    by_contra hn
    simp [not_or] at hn
    have e0 : R.cells ≠ ∅ := fun he => hn.1 (YoungDiagram.ext he)
    have e1 : R.cells ≠ {(0, 0)} := fun he =>
      hn.2 (YoungDiagram.ext (he.trans small_diagrams.1.symm))
    exact hR (by simp only [uptoBox, if_neg e0, if_neg e1, smul_zero, ite_self])
  rw [powerExpansion_small.1, SymmetricFunction.Sanity.schur_bot, map_one]
  simp only [← MvPowerSeries.coeff_apply, map_add, MvPowerSeries.coeff_one,
    MvPowerSeries.coeff_monomial, MvPolynomial.coeff_one, MvPolynomial.coeff_X, uptoBox,
    small_diagrams.1, YoungDiagram.cells_bot, Finset.card_empty, Finset.card_singleton,
    eq_comm (a := (0 : ℕ →₀ ℕ)), eq_comm (a := Finsupp.single 0 1) (b := m)]
  rcases eq_or_ne m 0 with rfl | h0
  · simp [weightedDegree, eq_comm (a := (0 : ℕ →₀ ℕ))]
  rcases eq_or_ne m (Finsupp.single 0 1) with rfl | h1
  · simp [weightedDegree]
  simp [h0, h1]

/-- Value. For the series `1 + a p₁` the correlator of `n + 1` parts equal to one is
`(-1)^n n! a^(n+1)`, as read off from the series of the logarithm. -/
theorem connectedCorrelator_ones (a : K) (n : ℕ) :
    connectedCorrelator (uptoBox a) (fun _ : Fin (n + 1) => (1 : ℕ+)) =
      (-1) ^ n * n.factorial * a ^ (n + 1) := by
  classical
  have hw : (∑ _i : Fin (n + 1), Finsupp.single (((1 : ℕ+) : ℕ) - 1) 1 : ℕ →₀ ℕ) =
      Finsupp.single 0 (n + 1) := by simp
  rw [connectedCorrelator, hw, Finsupp.prod_single_index (by simp), generatingFunction_uptoBox,
    add_sub_cancel_left, Finset.sum_eq_single_of_mem (n + 1) (by simp) fun k _ hk => by
      rw [MvPowerSeries.monomial_pow, MvPowerSeries.coeff_monomial,
        if_neg fun he => hk (by simpa using (DFunLike.congr_fun he 0).symm), smul_zero]]
  simp only [MvPowerSeries.monomial_pow, Finsupp.smul_single, smul_eq_mul, mul_one,
    MvPowerSeries.coeff_monomial_same]
  have hq : ((n + 1).factorial : ℚ) * ((-1) ^ (n + 1 + 1) / (n + 1 : ℕ)) =
      (-1) ^ n * n.factorial := by
    push_cast [Nat.factorial_succ]
    field_simp
    ring
  rw [zero_add, one_pow, mul_one, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hq, Algebra.smul_def]
  simp

/-- Two different parts have no symmetry: with `u = W row`, `v = W column` and nothing beyond two
cells, the amplitude of `(1, 2)` is `- a (u - v)`. -/
theorem connectedCorrelator_one_two (W : YoungDiagram → K) (h : W ⊥ = 1)
    (h3 : ∀ R : YoungDiagram, R.cells.card = 3 → W R = 0) :
    connectedCorrelator W ![(1 : ℕ+), 2] = -(W box * (W row - W column)) := by
  classical
  obtain ⟨g0, g1, g2, -⟩ := generatingFunction_small W
  let e : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hanti : (Finset.HasAntidiagonal.antidiagonal e) =
      {(0, e), (Finsupp.single 0 1, Finsupp.single 1 1),
        (Finsupp.single 1 1, Finsupp.single 0 1), (e, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro he
      have hj : ∀ j, a j + b j = e j := fun j => DFunLike.congr_fun he j
      have h0 := hj 0
      have h1 := hj 1
      have hrest : ∀ j, 2 ≤ j → a j = 0 ∧ b j = 0 := fun j hj2 => by
        have := hj j
        simp [e, show (0 : ℕ) ≠ j by omega, show (1 : ℕ) ≠ j by omega] at this
        omega
      have ext2 : ∀ (x y : ℕ →₀ ℕ), x 0 = y 0 → x 1 = y 1 → (∀ j, 2 ≤ j → x j = y j) → x = y :=
        fun x y p q r => Finsupp.ext fun j => by
          rcases j with _ | _ | j
          · exact p
          · exact q
          · exact r _ (by omega)
      have hz : ∀ j, 2 ≤ j → e j = 0 := fun j hj2 => by
        simp [e, show (0 : ℕ) ≠ j by omega, show (1 : ℕ) ≠ j by omega]
      simp [e] at h0 h1
      rcases (show a 0 = 0 ∧ b 0 = 1 ∨ a 0 = 1 ∧ b 0 = 0 by omega) with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
        rcases (show a 1 = 0 ∧ b 1 = 1 ∨ a 1 = 1 ∧ b 1 = 0 by omega) with ⟨a1, b1⟩ | ⟨a1, b1⟩
      · exact Or.inl ⟨ext2 _ _ (by simp [a0]) (by simp [a1]) fun j hj2 => by simp [hrest j hj2],
          ext2 _ _ (by simp [e, b0]) (by simp [e, b1]) fun j hj2 => by
            rw [(hrest j hj2).2, hz j hj2]⟩
      · exact Or.inr (Or.inr (Or.inl ⟨ext2 _ _ (by simp [a0]) (by simp [a1]) fun j hj2 => by
            simp [hrest j hj2, show (1 : ℕ) ≠ j by omega],
          ext2 _ _ (by simp [b0]) (by simp [b1]) fun j hj2 => by
            simp [hrest j hj2, show (0 : ℕ) ≠ j by omega]⟩))
      · exact Or.inr (Or.inl ⟨ext2 _ _ (by simp [a0]) (by simp [a1]) fun j hj2 => by
            simp [hrest j hj2, show (0 : ℕ) ≠ j by omega],
          ext2 _ _ (by simp [b0]) (by simp [b1]) fun j hj2 => by
            simp [hrest j hj2, show (1 : ℕ) ≠ j by omega]⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨ext2 _ _ (by simp [e, a0]) (by simp [e, a1]) fun j hj2 => by
            rw [(hrest j hj2).1, hz j hj2],
          ext2 _ _ (by simp [b0]) (by simp [b1]) fun j hj2 => by simp [hrest j hj2]⟩))
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [e, add_comm]
  have hm : (∑ i, Finsupp.single (((![(1 : ℕ+), 2]) i : ℕ) - 1) 1 : ℕ →₀ ℕ) = e := by
    simp [Fin.sum_univ_two, e]
  have hne : e ≠ 0 := fun he => by simpa [e] using DFunLike.congr_fun he 0
  have ce : MvPowerSeries.coeff e (generatingFunction W - 1) = 0 := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg hne, MvPowerSeries.coeff_apply, sub_zero,
      generatingFunction]
    refine finsum_eq_zero_of_forall_eq_zero fun R => ?_
    rw [finsum_eq_if]
    split_ifs with hR
    · rw [h3 R (by rw [hR]; simp [e, weightedDegree, Finsupp.sum_add_index', mul_add]), smul_zero]
    · rfl
  have c0 : MvPowerSeries.coeff (0 : ℕ →₀ ℕ) (generatingFunction W - 1) = 0 := by
    rw [map_sub, MvPowerSeries.coeff_one, if_pos rfl, MvPowerSeries.coeff_apply, g0, h, sub_self]
  have c1 : MvPowerSeries.coeff (Finsupp.single 0 1) (generatingFunction W - 1) = W box := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, g1, sub_zero]
  have c2 : MvPowerSeries.coeff (Finsupp.single 1 1) (generatingFunction W - 1) =
      (2 : ℚ)⁻¹ • (W row - W column) := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, g2, sub_zero]
  have n01 : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ Finsupp.single 1 1 := by
    simp [Finsupp.single_eq_single_iff]
  have n0 : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ 0 := by simp
  have n1 : (Finsupp.single 1 1 : ℕ →₀ ℕ) ≠ 0 := by simp
  have n0e : (Finsupp.single 0 1 : ℕ →₀ ℕ) ≠ e := fun he => by
    simpa [e] using DFunLike.congr_fun he 1
  have n1e : (Finsupp.single 1 1 : ℕ →₀ ℕ) ≠ e := fun he => by
    simpa [e] using DFunLike.congr_fun he 0
  have hprod : e.prod (fun j k => k.factorial * (j + 1) ^ k) = 2 := by
    rw [Finsupp.prod, show e.support = {0, 1} by
      ext j; rcases j with _ | _ | j <;> simp [e]]
    simp [e]
  rw [connectedCorrelator, hm, hprod,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide), pow_one,
    pow_two (generatingFunction W - 1), MvPowerSeries.coeff_mul, hanti,
    Finset.sum_insert (by simp [n0.symm, n1.symm, hne.symm]),
    Finset.sum_insert (by simp [n01, n0e]), Finset.sum_insert (by simp [n1e]),
    Finset.sum_singleton, c0, c1, c2, ce]
  simp only [Algebra.smul_def, mul_zero, zero_add, add_zero]
  have hh : algebraMap ℚ K (2 : ℚ)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 2, ← map_mul]
    norm_num
  norm_num
  rw [← one_div] at hh
  linear_combination (W box * (W row - W column) * (2 * algebraMap ℚ K (1 / 2) + 1)) * hh

/-- A part above `1` taken twice, where the factor is `2! 2² = 8`: with `u = W row` and
`v = W column`, the amplitude of `(2, 2)` is `8 c - (u - v)²`, `c` the coefficient of `p₂²`. -/
theorem connectedCorrelator_two_two (W : YoungDiagram → K) (h : W ⊥ = 1) :
    connectedCorrelator W ![(2 : ℕ+), 2] =
      8 * generatingFunction W (Finsupp.single 1 2) - (W row - W column) ^ 2 := by
  classical
  obtain ⟨g0, -, g2, -⟩ := generatingFunction_small W
  have hm : (∑ i, Finsupp.single (((![(2 : ℕ+), 2]) i : ℕ) - 1) 1 : ℕ →₀ ℕ) =
      Finsupp.single 1 2 := by
    simp [Fin.sum_univ_two, ← Finsupp.single_add]
  have ce : MvPowerSeries.coeff (Finsupp.single 1 2) (generatingFunction W - 1) =
      generatingFunction W (Finsupp.single 1 2) := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, sub_zero]
  have c0 : MvPowerSeries.coeff (Finsupp.single 1 0) (generatingFunction W - 1) = 0 := by
    rw [Finsupp.single_zero, map_sub, MvPowerSeries.coeff_one, if_pos rfl,
      MvPowerSeries.coeff_apply, g0, h, sub_self]
  have c2 : MvPowerSeries.coeff (Finsupp.single 1 1) (generatingFunction W - 1) =
      (2 : ℚ)⁻¹ • (W row - W column) := by
    rw [map_sub, MvPowerSeries.coeff_one, if_neg (by simp), MvPowerSeries.coeff_apply, g2, sub_zero]
  have hs : MvPowerSeries.coeff (Finsupp.single 1 2) ((generatingFunction W - 1) ^ 2) =
      ((2 : ℚ)⁻¹ • (W row - W column)) ^ 2 := by
    rw [sq (generatingFunction W - 1), MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single,
      Finset.sum_map,
      show Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    change MvPowerSeries.coeff (Finsupp.single 1 0) _ * MvPowerSeries.coeff (Finsupp.single 1 2) _ +
      (MvPowerSeries.coeff (Finsupp.single 1 1) _ * MvPowerSeries.coeff (Finsupp.single 1 1) _ +
        MvPowerSeries.coeff (Finsupp.single 1 2) _ * MvPowerSeries.coeff (Finsupp.single 1 0) _) = _
    rw [c0, c2, mul_zero, zero_mul, zero_add, add_zero, sq]
  rw [connectedCorrelator, hm, Finsupp.prod_single_index (by simp),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide), pow_one,
    hs, ce, smul_pow, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_add, smul_smul, smul_smul]
  norm_num [Algebra.smul_def, sub_eq_add_neg]
  rw [map_ofNat]

omit K in
/-- In the power sums the Schur function of the square has the coefficient `1 / 4` at `p₂²`. -/
theorem coeff_square :
    MvPolynomial.coeff (Finsupp.single 1 2)
      (specializePowerSum (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ))
        (schur ℚ square)) = 1 / 4 := by
  have hc : square.colLen 0 = 2 := SymmetricFunction.Sanity.colLen_eq fun i => by
    rcases i with _ | _ | i <;> simp [square, mem_ofRowLens]
  have h0 : square.rowLen 0 = 2 := SymmetricFunction.Sanity.rowLen_eq fun j => by
    simp [square, mem_ofRowLens]
  have h1 : square.rowLen 1 = 2 := SymmetricFunction.Sanity.rowLen_eq fun j => by
    simp [square, mem_ofRowLens]
  have hs : schur ℚ square =
      MvPolynomial.X 1 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 0 := by
    rw [SymmetricFunction.Sanity.schur_eq_jtDet _ hc.le, JacobiTrudi.jtDet, Matrix.det_fin_two]
    simp [h0, h1, JacobiTrudi.extend, complete]
  have e1 := SpecializationSanity.specializePowerSum_two
    (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ))
  have e0 := SpecializationSanity.specializePowerSum_powerSum
    (fun k => (MvPolynomial.X (k - 1) : MvPolynomial ℕ ℚ)) 0
  rw [powerSum_one_two.1] at e0
  have hh : (MvPolynomial.C (2 : ℚ)⁻¹ : MvPolynomial ℕ ℚ) ^ 2 = MvPolynomial.C (1 / 4) := by
    rw [← map_pow]
    norm_num
  have he : ∀ T : MvPolynomial ℕ ℚ,
      (2 : ℚ)⁻¹ • (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1) *
          (2 : ℚ)⁻¹ • (MvPolynomial.X 0 * MvPolynomial.X 0 + MvPolynomial.X 1) -
          T * MvPolynomial.X 0 =
        (MvPolynomial.C (1 / 4) * (MvPolynomial.X 0 ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1) -
          T) * MvPolynomial.X 0 + MvPolynomial.C (1 / 4) * MvPolynomial.X 1 ^ 2 := fun T => by
    rw [MvPolynomial.smul_eq_C_mul, ← hh]
    ring
  rw [hs, map_sub, map_mul, map_mul, e0, e1]
  refine (congrArg _ (he _)).trans ?_
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_mul_X', if_neg (by simp), zero_add,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, if_pos rfl, mul_one]

/-- Value. If `W` vanishes on all diagrams except the empty one and the square of four cells, the
amplitude of `(2, 2)` is twice the value at the square: `2` is the character of the square at the
permutations of cycle type `(2, 2)`. -/
theorem connectedCorrelator_square (W : YoungDiagram → K) (h : W ⊥ = 1)
    (hW : ∀ R, R ≠ ⊥ → R ≠ square → W R = 0) :
    connectedCorrelator W ![(2 : ℕ+), 2] = 2 * W square := by
  classical
  have hcells : square.cells = {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  have hg : generatingFunction W (Finsupp.single 1 2) = (1 / 4 : ℚ) • W square := by
    rw [generatingFunction, finsum_eq_single _ square fun R hR => ?_, finsum_eq_if, if_pos ?_,
      coeff_square]
    · rw [hcells]; simp [weightedDegree]
    · rw [finsum_eq_if]
      split_ifs with hc
      · rw [hW R (fun he => ?_) hR, smul_zero]
        subst he
        simp [weightedDegree] at hc
      · rfl
  have hne : ∀ R : YoungDiagram, R.cells.card = 2 → W R = 0 := fun R hR =>
    hW R (by rintro rfl; simp at hR) (by rintro rfl; rw [hcells] at hR; simp at hR)
  rw [connectedCorrelator_two_two W h, hg, hne row (by rw [small_diagrams.2.1]; rfl),
    hne column (by rw [small_diagrams.2.2.1]; rfl)]
  have hh : algebraMap ℚ K (1 / 4) * 4 = 1 := by
    rw [← map_ofNat (algebraMap ℚ K) 4, ← map_mul]
    norm_num
  rw [Algebra.smul_def]
  linear_combination 2 * W square * hh

omit K in
/-- The base change of a power sum from the integers to the rationals. -/
theorem map_powerSum_cast (k : ℕ) :
    MvPolynomial.map (Int.castRingHom ℚ) (powerSum ℤ k) = powerSum ℚ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [powerSum]
    | succ k =>
      have hc : ∀ j : ℤ, MvPolynomial.map (Int.castRingHom ℚ) (complete ℤ j) = complete ℚ j :=
        fun j => by unfold complete; split_ifs <;> simp
      rw [powerSum, powerSum, map_sub, map_mul, map_natCast, hc, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_mul, hc, ih _ (by omega)])

omit K in
/-- The Adams operation is the plethysm with `p_P` of the library, over the rationals. -/
theorem adams_eq_plethysm {P : ℕ} {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm P ψ) (f : MvPolynomial ℕ ℤ) :
    adams P (MvPolynomial.map (Int.castRingHom ℚ) f) =
      MvPolynomial.map (Int.castRingHom ℚ) (ψ f) := by
  set φ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ) with hφ
  set χ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval fun j => φ (ψ (MvPolynomial.X j))
  have hagree : ∀ g, χ (φ g) = φ (ψ g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp [χ, hφ]
    | add a b ha hb => simp [ha, hb]
    | mul_X a j ha => simp [χ, hφ] at ha ⊢; simp [ha]
  have hχ : χ = adams P := SpecializationSanity.specializePowerSum_unique _ χ fun k => by
    rw [← map_powerSum_cast, ← hφ, hagree, h _ k.succ_pos, hφ, map_powerSum_cast]
  rw [← hχ, hagree]

omit K in
/-- For a row of `n` cells the product has the `n` factors of the symmetric power. -/
theorem quantumDimension_row_general (l : ℂˣ) (n : ℕ) :
    quantumDimension l (ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))) =
      ∏ j ∈ Finset.range n,
        (HahnSeries.C (l : ℂ) * qPow ((j : ℂ) / 2) -
            HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) * qPow (-((j : ℂ) / 2))) /
          (qPow (((n - j : ℕ) : ℂ) / 2) - qPow (-(((n - j : ℕ) : ℂ) / 2))) := by
  set μ := ofRowLens [n] (List.Pairwise.sortedGE (List.pairwise_singleton _ _))
  have hc : μ.cells = ({0} : Finset ℕ) ×ˢ Finset.range n := by
    ext ⟨i, j⟩
    rcases i with _ | i <;> simp [μ, mem_ofRowLens]
  rw [quantumDimension, hc, Finset.prod_product, Finset.prod_singleton]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hcol : μ.colLen j = 1 := SymmetricFunction.Sanity.colLen_eq fun i => by
    rcases i with _ | i <;> simp [μ, mem_ofRowLens, Finset.mem_range.1 hj]
  have hrow : μ.rowLen 0 = n :=
    SymmetricFunction.Sanity.rowLen_eq fun i => by simp [μ, mem_ofRowLens]
  rw [hookLength, hcol, hrow, show n + 1 - 0 - j - 1 = n - j by omega]
  simp

omit K in
/-- The dimension of the cell is the value of `p₁` at `p_k = (l^k - l^-k)/(q^(k/2) - q^(-k/2))`,
and those of two cells are the values of the two Schur functions there. -/
theorem quantumDimension_two_eq_specialization (l : ℂˣ) :
    quantumDimension l row + quantumDimension l column = quantumDimension l box ^ 2 ∧
      quantumDimension l row - quantumDimension l column =
        (HahnSeries.C ((l : ℂ) ^ 2) - HahnSeries.C (((l⁻¹ : ℂˣ) : ℂ) ^ 2)) /
          (qPow 1 - qPow (-1)) := by
  rw [quantumDimension_box, quantumDimension_row, quantumDimension_column]
  have hd := sub_qPow_neg_ne_zero (a := 1 / 2) (by norm_num)
  have h1 := sub_qPow_neg_ne_zero (a := 1) (by norm_num)
  have e1 : qPow 1 = qPow (1 / 2) * qPow (1 / 2) := by rw [← qPow_add]; norm_num
  have e2 : qPow (-1) = qPow (-(1 / 2)) * qPow (-(1 / 2)) := by rw [← qPow_add]; norm_num
  simp only [map_pow]
  generalize qPow (1 / 2) = x at *
  generalize qPow (-(1 / 2)) = y at *
  generalize (HahnSeries.C (l : ℂ) : LaurentSeries ℂ) = a at *
  generalize (HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) : LaurentSeries ℂ) = b at *
  rw [e1, e2] at h1 ⊢
  have h2 : x ^ 2 - y ^ 2 ≠ 0 := by rwa [sq, sq]
  constructor <;> (field_simp; ring)

omit K in
/-- The quantum dimension of every diagram is the value of its Schur function at
`p_k = (l^k - l^(-k)) / (q^(k/2) - q^(-k/2))`. -/
theorem quantumDimension_eq_specializePowerSum (l : ℂˣ) (R : YoungDiagram)
    {p : ℕ → LaurentSeries ℂ} (hp : ∀ k : ℕ, k ≠ 0 → p k * (qPow (k / 2) - qPow (-(k / 2))) =
      HahnSeries.C ((l : ℂ) ^ k) - HahnSeries.C (((l⁻¹ : ℂˣ) : ℂ) ^ k)) :
    quantumDimension l R = specializePowerSum p (schur ℚ R) := by
  rw [← evalStar_schur, ← RingHom.comp_apply, ringHom_specializePowerSum]
  refine DFunLike.congr_fun (congrArg MvPolynomial.aeval (funext fun m =>
    completeOfPowerSum_congr (fun k hk => ?_) (m + 1))) (schur ℚ R)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
  rw [RingHom.comp_apply, MvPolynomial.map_X, evalStar, MvPolynomial.eval_X, map_sub,
    Nat.add_sub_cancel, ← hp _ j.succ_ne_zero, div_eq_iff (varsigma_ne_zero hj)]
  congr 1
  rw [varsigma, expPow_eq_qPow, expPow_eq_qPow, Rat.smul_def]
  push_cast
  ring_nf

omit K in
/-- The difference `q^(a/2) - q^(-a/2)` is the coupling times a power series. -/
theorem qPow_sub_qPow_neg (a : ℂ) : qPow (a / 2) - qPow (-(a / 2)) =
    HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ ℂ (sinhSeries a) := by
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← varsigma_eq, varsigma, expPow_eq_qPow,
    expPow_eq_qPow, Rat.smul_def]
  push_cast
  ring_nf

omit K in
/-- **The planar limit** of `T(2, Q)`: the coefficient of the inverse of the coupling. -/
theorem coeff_colouredTorusKnot_two_box (Q : ℕ) (l : ℂˣ) :
    (colouredTorusKnot 2 Q l box).coeff (-1) = (l : ℂ) ^ Q * (l - (l⁻¹ : ℂˣ)) *
      ((Q + 1) * l - (Q - 1) * (l⁻¹ : ℂˣ)) / 2 := by
  let u : PowerSeries ℂ := sinhSeries 1 * sinhSeries 2
  let v : PowerSeries ℂ := PowerSeries.C ((l : ℂ) ^ Q * (l - (l⁻¹ : ℂˣ))) *
    (PowerSeries.C (l : ℂ) * sinhSeries (Q + 1 : ℂ) -
      PowerSeries.C ((l⁻¹ : ℂˣ) : ℂ) * sinhSeries (Q - 1 : ℂ))
  have hu : PowerSeries.constantCoeff u = 2 := by
    rw [map_mul, constantCoeff_sinhSeries, constantCoeff_sinhSeries, one_mul]
  have huu : HahnSeries.ofPowerSeries ℤ ℂ u * HahnSeries.ofPowerSeries ℤ ℂ u⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [hu]; exact two_ne_zero), map_one]
  have h1 := qPow_sub_qPow_neg 1
  have h2 := qPow_sub_qPow_neg 2
  have hp := qPow_sub_qPow_neg (Q + 1)
  have hm := qPow_sub_qPow_neg (Q - 1)
  rw [div_self two_ne_zero] at h2
  rw [add_div, neg_add, qPow_add, qPow_add] at hp
  rw [show -(((Q : ℂ) - 1) / 2) = -(Q / 2) + 1 / 2 by ring,
    show ((Q : ℂ) - 1) / 2 = Q / 2 + -(1 / 2) by ring, qPow_add, qPow_add] at hm
  have hW : colouredTorusKnot 2 Q l box * ((qPow 1 - qPow (-1)) *
      (qPow (1 / 2) - qPow (-(1 / 2)))) =
        HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ ℂ v := by
    have hd := sub_qPow_neg_ne_zero (a := 1 / 2) (by norm_num)
    have hd1 := sub_qPow_neg_ne_zero (a := 1) (by norm_num)
    rw [colouredTorusKnot_two_box, quantumDimension_row, quantumDimension_column]
    simp only [v, map_mul, map_sub, map_pow, HahnSeries.ofPowerSeries_C]
    generalize qPow (1 / 2) = x at *
    generalize qPow (-(1 / 2)) = y at *
    field_simp
    linear_combination (HahnSeries.C (l : ℂ) - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ)) *
      (HahnSeries.C (l : ℂ) * hp - HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) * hm)
  rw [h1, h2] at hW
  have hv := mul_left_cancel₀ (HahnSeries.single_ne_zero one_ne_zero)
    (show HahnSeries.single 1 1 * (colouredTorusKnot 2 Q l box * HahnSeries.single 1 1 *
      HahnSeries.ofPowerSeries ℤ ℂ u) = _ by rw [← hW, map_mul]; ring)
  have h := congrArg (HahnSeries.coeff · 0)
    (show colouredTorusKnot 2 Q l box * HahnSeries.single 1 1 =
      HahnSeries.ofPowerSeries ℤ ℂ (v * u⁻¹) by rw [map_mul, ← hv, mul_assoc, huu, mul_one])
  rw [← neg_add_cancel (1 : ℤ), HahnSeries.coeff_mul_single_add, mul_one] at h
  rw [h, neg_add_cancel, ← Nat.cast_zero, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_inv, hu]
  simp only [v, map_mul, map_sub, PowerSeries.constantCoeff_C, constantCoeff_sinhSeries]
  ring

omit K in
/-- The planar limits of the trefoil and of `T(2, 5)`. -/
theorem coeff_colouredTorusKnot_trefoil (l : ℂˣ) :
    (colouredTorusKnot 2 3 l box).coeff (-1) = l - 3 * (l : ℂ) ^ 3 + 2 * (l : ℂ) ^ 5 ∧
      (colouredTorusKnot 2 5 l box).coeff (-1) =
        (l : ℂ) ^ 3 * (3 * (l : ℂ) ^ 4 - 5 * (l : ℂ) ^ 2 + 2) := by
  have hl := l.ne_zero
  constructor <;> rw [coeff_colouredTorusKnot_two_box] <;> push_cast <;> field_simp <;> ring

end Homfly.TorusKnot.Sanity
