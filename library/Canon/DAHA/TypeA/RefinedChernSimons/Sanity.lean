import Canon.DAHA.TypeA.KnotOperator.Sanity
import Canon.DAHA.TypeA.RefinedChernSimons
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ModularRelation
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.RefinedInvariant
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.TwoLabels
import Canon.Lemmas.DAHA.TypeA.Stable.JonesValue
import Canon.Lemmas.DAHA.TypeA.TwoStrands

/-!
# Tests for refined Chern–Simons theory

*The matrices.*  The column of the vacuum in `S` holds the values `P_μ(t^ρ)`, `S` is symmetric and
satisfies the Verlinde formula.  The entries of `T` are products over the boxes.  The forms for
`SU(N)` and `GL_N` differ by a power of `q^(1/N)`, and a full column of a label changes neither
matrix of `SU(N)`.  In the form of `GL_N` they are the matrices of the operators on the space of the
torus.  At every level those of `SU(N)` satisfy the relations of `SL(2, ℤ)` up to scalars.  For
`SU(2)` the entries at one box are computed.

*Knots.*  The operator of a colour is the product with its Macdonald polynomial.  At every level
`k ≥ 1`, for every `β ≥ 1` and every root `q^(1/N)`, each torus knot and colour has exactly one
invariant.  It is `P_μ(t^ρ)` for the unknot and the same for `(m, l)`, `(l, m)` and `(-m, -l)`, and
for colours that differ by full columns.  In the colour of one box it is the DAHA-Jones polynomial;
those of `(2, 3)` and `(2, 5)` are the ones which Aganagic and Shakirov print, and that of
`(2, 2p + 1)` is computed.  Where the weights of `GL_N` have an operator `T`, the invariant is the
vacuum expectation in the form of `GL_N` times `q^(ml|μ|²/(2N))`.

*Normalised invariants.*  They too exist at every level and are unique.  The unknot has `1`, and the
framed unknot `(1, 1)` the inverse of the entry of `T`.  For `(2, 3)` and `(2, 5)` they are the
superpolynomials which Aganagic and Shakirov print, in their variables.

*Rational functions.*  For `N ≥ 2` each torus knot and colour has exactly one, the DAHA-Jones
polynomial, and its values are the normalised invariants at every level, up to the factor
`q^(ml|μ|²/(2N))`, which a full column of the colour changes.  It is `1` for the unknot, a monomial
for the framed unknot, and for `(2, 3)` and `(2, 5)` what Aganagic and Shakirov print.  Those of all
ranks are, up to monomials, the values of one polynomial in `λ = t^N t^(1/2) q^(-1/2)`.

*Examples.*  `SU(2)` with `t = q`: the matrices at level one, the trefoil at level one and at level
two, where the weights of `GL_2` have no operator `T`, and the Jones polynomials at every level.
The knot `(2, 5)` of `SU(2)` for every `t = q^β`, as Aganagic and Shakirov print it.
-/

noncomputable section

namespace DAHA.TypeA.RefinedChernSimonsSanity

open MacdonaldSanity EvaluationPairingSanity KnotOperatorSanity FurtherNotions.RefinedTorusKnots

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ n}

section Matrices

variable (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  (hz : z = 1 ∨ z ^ (n + 1) = r) (c : ℂˣ)

/-- The column and the row of the vacuum are the quantum dimensions: `S_i0 = S_0i = c M_i(t^ρ)`. -/
theorem refinedSMatrix_vacuum {o : B} (ho : o.1 = ⊥) (i : B) :
    refinedSMatrix hM hz c i o = c * evalRho v (M i : Laurent ℂ n) ∧
      refinedSMatrix hM hz c o i = c * evalRho v (M i : Laurent ℂ n) := by
  have hMo : (M o : Laurent ℂ n) = 1 :=
    isMacdonaldSpecialization_unique (hM o) (ho ▸ isMacdonaldSpecialization_bot r v)
  have hi := valueAtWeight_bot (r := r) (v := v) (z := z) (mem_symmetricLaurent.1 (M i).2)
  constructor
  · rw [refinedSMatrix, hMo, map_one, mul_one, hi]
  · rw [refinedSMatrix, hMo, map_one, mul_one, ho, hi]

/-- The two forms of `S` differ by the factor `q^(-|μ||ν|/N)`. -/
theorem refinedSMatrix_specialUnitary (hz : z ^ (n + 1) = r) (i j : B) :
    refinedSMatrix hM (Or.inr hz) c i j = ((z ^ (-(2 * i.1.card * j.1.card) : ℤ) : ℂˣ) : ℂ) *
      refinedSMatrix hM (z := 1) (Or.inl rfl) c i j := by
  have h : valueAtWeight r v z i (M j : Laurent ℂ n) =
      ((z ^ (-(2 * i.1.card * j.1.card) : ℤ) : ℂˣ) : ℂ) *
        valueAtWeight r v 1 i (M j : Laurent ℂ n) := by
    rw [valueAtWeight_eq, valueAtWeight_eq, show weightCoord n r v z i =
      fun l => z ^ (-(2 * i.1.card) : ℤ) * weightCoord n r v 1 i l from funext fun l => by
        rw [weightCoord, weightCoord, one_pow, div_one, zpow_neg, div_eq_inv_mul]
        norm_cast,
      evalPoint_mul_of_degree (hM j).sum_eq_card, ← zpow_mul, neg_mul]
  rw [refinedSMatrix, refinedSMatrix, h, valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2),
    valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2)]
  ring

/-- **`S` is symmetric**, as the invariant of the Hopf link. -/
theorem refinedSMatrix_symm (hL : IsRefinedLevel n k β r v)
    (hgap : ∀ i : B, i.1.rowLen 0 ≤ i.1.rowLen n + k) (i j : B) :
    refinedSMatrix hM hz c i j = refinedSMatrix hM hz c j i := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have key : ∀ i j : B, refinedSMatrix hM (z := 1) (Or.inl rfl) c i j =
      c * evaluationPairing n r v (M j : Laurent ℂ n) (M i) := fun i j => by
    have hs := simpleSwap_invertVars (mem_symmetricLaurent.1 (M j).2)
    rw [refinedSMatrix, valueAtWeight_bot (mem_symmetricLaurent.1 (M i).2), valueAtWeight_one,
      evalSpectrum_eq hL, evaluationPairing_eq, mul_assoc]
    congr 1
    refine Eq.symm ((((hM i).isPointEigenvector hL (hM i).length_le (hgap i)).pairing hs).trans ?_)
    rw [mul_comm]
  have h1 : refinedSMatrix hM (z := 1) (Or.inl rfl) c i j =
      refinedSMatrix hM (z := 1) (Or.inl rfl) c j i := by
    rw [key, key, evaluationPairing_comm]
  rcases hz with rfl | hz
  · exact h1
  · rw [refinedSMatrix_specialUnitary hM c hz, refinedSMatrix_specialUnitary hM c hz, h1]
    congr 4
    ring

/-- **The Verlinde formula** `S_li S_lj = S_l0 ∑_k N_k S_lk`, where `M_i M_j = ∑_k N_k M_k`. -/
theorem refinedSMatrix_verlinde {o : B} (ho : o.1 = ⊥) {i j : B} {N : B → ℂ}
    (h : M i * M j = ∑ k, N k • M k) (l : B) :
    refinedSMatrix hM hz c l i * refinedSMatrix hM hz c l j =
      refinedSMatrix hM hz c l o * ∑ k, N k * refinedSMatrix hM hz c l k := by
  have hMo : (M o : Laurent ℂ n) = 1 :=
    isMacdonaldSpecialization_unique (hM o) (ho ▸ isMacdonaldSpecialization_bot r v)
  have h' := congrArg (fun f : symmetricLaurent ℂ n => valueAtWeight r v z l (f : Laurent ℂ n)) h
  simp only [Subalgebra.coe_mul, map_mul, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul,
    map_sum, map_smul, smul_eq_mul] at h'
  simp only [refinedSMatrix, hMo, map_one, mul_one]
  rw [mul_mul_mul_comm, h', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end Matrices

section Matrices

variable (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  (hz : z = 1 ∨ z ^ (n + 1) = r) (c : ℂˣ)

/-- `T` is diagonal, with the entry `c` at the vacuum. -/
theorem refinedTMatrix_vacuum {o : B} (ho : o.1 = ⊥) (i : B) :
    refinedTMatrix hM hz c o o = c ∧ (i ≠ o → refinedTMatrix hM hz c i o = 0) := by
  classical
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  refine ⟨?_, fun h => Matrix.diagonal_apply_ne _ h⟩
  rw [refinedTMatrix, Matrix.diagonal_apply_eq, ho]
  simp [rowLen_bot, h0]

/-- At one box the square of `T` is `c² q^(1 - 1/N) t^(N - 1)`. -/
theorem refinedTMatrix_box (hz : z ^ (n + 1) = r) {i : B} (hi : i.1 = box) :
    refinedTMatrix hM (Or.inr hz) c i i ^ 2 =
      (c : ℂ) ^ 2 * ((r : ℂ) ^ 2 / (z : ℂ) ^ 2 * ((v : ℂ) ^ 2) ^ n) := by
  classical
  have hc : box.card = 1 := by decide
  have h := refinedEigenvalue_box (n := n) r v
  rw [refinedEigenvalue, one_pow, div_one] at h
  rw [refinedTMatrix, Matrix.diagonal_apply_eq, hi, hc, mul_assoc]
  norm_cast
  norm_cast at h
  rw [h, one_pow, pow_one, div_pow, mul_pow, mul_pow, pow_right_comm v, mul_div_assoc,
    mul_div_right_comm]

/-- **A full column of a label does not change the matrices of `SU(N)`.** -/
theorem refinedMatrices_column (hz : z ^ (n + 1) = r) {i i' : B}
    (h : ∀ l : Fin (n + 1), i'.1.rowLen l = i.1.rowLen l + 1) (j : B) :
    refinedSMatrix hM (Or.inr hz) c i' j = refinedSMatrix hM (Or.inr hz) c i j ∧
      refinedSMatrix hM (Or.inr hz) c j i' = refinedSMatrix hM (Or.inr hz) c j i ∧
      refinedTMatrix hM (Or.inr hz) c i' i' = refinedTMatrix hM (Or.inr hz) c i i := by
  classical
  have hi' := (hM i').length_le
  have hi := (hM i).length_le
  have hP : (M i' : Laurent ℂ n) = (fullPower ℂ n 1 : Laurent ℂ n) * M i :=
    (hM i').unique ((hM i).fullPower_mul h hi')
  have hcard : i'.1.card = i.1.card + (n + 1) := by
    have e := card_eq_sum_fin hi'
    simp_rw [h, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, ← card_eq_sum_fin hi] at e
    simpa [← Nat.cast_inj (R := ℤ)] using e
  have hval : valueAtWeight r v z i' = (valueAtWeight r v z i : Laurent ℂ n →ₐ[ℂ] ℂ) := by
    rw [valueAtWeight_eq, valueAtWeight_eq]
    congr 1
    funext l
    rw [weightCoord, weightCoord, h, hcard, mul_add, mul_add, pow_add, pow_add, mul_comm 2 (n + 1),
      pow_mul z (n + 1), hz, mul_one, mul_right_comm, mul_div_mul_right_eq_div]
  have hbot := valueAtWeight_fullPower (v := v) hz (μ := ⊥) (by simp [YoungDiagram.colLen_bot]) 1
  refine ⟨?_, ?_, ?_⟩
  · rw [refinedSMatrix, refinedSMatrix, hval, hP, map_mul, hbot, one_mul]
  · rw [refinedSMatrix, refinedSMatrix, hP, map_mul,
      valueAtWeight_fullPower hz (hM j).length_le, one_mul]
  · have h1 : ∑ l : Fin (n + 1), i'.1.rowLen l ^ 2 =
        ∑ l : Fin (n + 1), i.1.rowLen l ^ 2 + (2 * i.1.card + (n + 1)) := by
      have e := card_eq_sum_fin hi
      norm_cast at e
      simp_rw [h, add_sq, e, Finset.sum_add_distrib, Finset.mul_sum]
      simp [add_assoc]
    have h2 : ∑ l : Fin (n + 1), ((n : ℤ) - 2 * l) * i'.1.rowLen l =
        ∑ l : Fin (n + 1), ((n : ℤ) - 2 * l) * i.1.rowLen l := by
      simp_rw [h, Nat.cast_add, Nat.cast_one, mul_add, Finset.sum_add_distrib, mul_one, sum_rho,
        add_zero]
    rw [refinedTMatrix, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h1, h2, hcard,
      show (i.1.card + (n + 1)) ^ 2 = i.1.card ^ 2 + (n + 1) * (2 * i.1.card + (n + 1)) by ring,
      pow_add, pow_add z, pow_mul z (n + 1), hz, ← mul_assoc, mul_right_comm,
      mul_div_mul_right_eq_div]

/-- The operators of a basis of Macdonald polynomials have the matrices `S`, with its index raised
by the metric, and `T`. -/
theorem refinedS_refinedT_apply (hL : IsRefinedLevel n k β r v) {P : B → Laurent ℂ n}
    {b : Module.Basis B ℂ (TorusSpace n r v)} (hb : IsTorusBasis k r v B P b)
    (hMP : ∀ i, (M i : Laurent ℂ n) = P i) (j : B) :
    refinedS hL hb (b j) = ∑ i, (refinedSMatrix hM (z := 1) (Or.inl rfl) 1 i j /
      macdonaldNormRatio n β (r ^ 2) i.1) • b i ∧
    (refinedT hL hb) (b j) = ∑ i, refinedTMatrix hM (z := 1) (Or.inl rfl) 1 i j • b i := by
  classical
  refine ⟨refinedS_apply hL hb hMP hM j, (refinedT_apply hL hb hM j).trans ?_⟩
  rw [Finset.sum_eq_single j (fun i _ h => by
    rw [refinedTMatrix, Matrix.diagonal_apply_ne _ h, zero_smul]) (by simp)]

end Matrices

section Matrices

variable (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n))
  (hz : z = 1 ∨ z ^ (n + 1) = r) (c : ℂˣ)

/-- **The entries of `T` box by box**: `q^(j + 1/2) t^((N - 1)/2 - i)` for the box in row `i` and
column `j`. -/
theorem refinedTMatrix_cells (i : B) : refinedTMatrix hM hz c i i =
    ((c * (∏ b ∈ i.1.cells, r ^ (2 * (b.2 : ℤ) + 1) * v ^ ((n : ℤ) - 2 * b.1)) /
      z ^ i.1.card ^ 2 : ℂˣ) : ℂ) := by
  classical
  have hrow : ∀ (u : ℂˣ) (a : ℕ), ∏ j ∈ Finset.range a, u ^ (2 * (j : ℤ) + 1) = u ^ a ^ 2 :=
    fun u a => by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [Finset.prod_range_succ, ih, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
        congr 1
        push_cast
        ring
  have hsum : ∀ (u : ℂˣ) (f : ℕ → ℤ) (a : ℕ → ℕ) (s : Finset ℕ),
      ∏ j ∈ s, (u ^ f j) ^ a j = u ^ ∑ j ∈ s, f j * a j := fun u f a s => by
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add, zpow_mul, zpow_natCast]
  rw [refinedTMatrix, Matrix.diagonal_apply_eq, prod_cells_eq i.1 (hM i).length_le
    fun i j => r ^ (2 * (j : ℤ) + 1) * v ^ ((n : ℤ) - 2 * i)]
  simp only [Finset.prod_mul_distrib, hrow, Finset.prod_const, Finset.card_range]
  rw [Finset.prod_pow_eq_pow_sum, ← Fin.sum_univ_eq_sum_range fun j => i.1.rowLen j ^ 2,
    ← mul_assoc, hsum, ← Fin.sum_univ_eq_sum_range fun j => ((n : ℤ) - 2 * j) * i.1.rowLen j]

end Matrices

section Knots

variable (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
  (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n) {μ : YoungDiagram}

/-- **A root of unity of the right order is a level**, with `q^(1/2) = z^N` and `t = q^β`. -/
theorem isRefinedLevel_of_isPrimitiveRoot (hk : 0 < k) (hβ : 0 < β)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) :
    IsRefinedLevel n k β (z ^ (n + 1)) ((z ^ (n + 1)) ^ β) := by
  refine ⟨hk, hβ, ?_, rfl⟩
  have h := (hζ.pow (by positivity) rfl).map_of_injective (f := Units.coeHom ℂ) Units.val_injective
  simpa [← pow_mul, mul_comm 2] using h

open Classical in
include hL hz hζ hn in
/-- **`S` and `T` satisfy the relations of `SL(2, ℤ)` up to scalars**, at every level: with an index
raised by the metric, `S` is invertible, `S⁴` is a scalar and `S T⁻¹ S` is a multiple of `T S T`. -/
theorem refinedMatrices_relations
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) :
    ∃ S T : (Matrix B B ℂ)ˣ, (∀ i j, S.val i j =
        refinedSMatrix hM (Or.inr hz) 1 i j / macdonaldNormRatio n β (r ^ 2) i.1) ∧
      T.val = refinedTMatrix hM (Or.inr hz) 1 ∧ (∃ c : ℂ, (S ^ 4).val = c • 1) ∧
      ∃ c : ℂ, (S * T⁻¹ * S).val = c • (T * S * T).val := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨S, hS⟩ := exists_refinedSMatrix_unit hL hB hM hz hζ hn
  have hT : IsUnit (refinedTMatrix hM (Or.inr hz) 1) := by
    rw [refinedTMatrix, Matrix.isUnit_diagonal]
    exact Pi.isUnit_iff.2 fun i => Units.isUnit _
  obtain ⟨T, hT⟩ := hT
  exact ⟨S, T, hS, hT, exists_refinedMatrix_relations hL hz hζ hn hB hM hS hT⟩

open Classical in
include hL in
/-- **The operator of a colour is the product with its Macdonald polynomial**: the coefficients of
`M_μ M_j = ∑_i N_ij M_i`, up to the kernel of the evaluation pairing and up to powers of
`x_1 ⋯ x_N`, satisfy the Verlinde formula that describes the operator. -/
theorem refinedSMatrix_mul_of_product
    (hB : ∀ i : YoungDiagram, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) {P : Laurent ℂ n}
    (hP : IsMacdonaldSpecialization r v μ P) {N : Matrix B B ℂ} {a : B → B → ℤ}
    (ha : ∀ i j, N i j ≠ 0 → (μ.card + j.1.card : ℤ) = i.1.card + (n + 1) * a i j)
    (hN : ∀ j, ∃ f ∈ evaluationKernel n r v, (f : Laurent ℂ n) =
      P * M j - ∑ i, N i j • (mon (fun _ => a i j) * (M i : Laurent ℂ n))) :
    refinedSMatrix hM (Or.inr hz) 1 * N =
      Matrix.diagonal (fun i : B => valueAtWeight r v z i P) * refinedSMatrix hM (Or.inr hz) 1 := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hB' := fun i : B => (hB i).1 i.2
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  ext i j
  obtain ⟨f, hf, hfe⟩ := hN j
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_chargePoint hL hB' i i.1.card
  have hfs := mem_symmetricLaurent.1 f.2
  have h0 := (invertVars_mem_vanishingSubmodule hL.isPrimitiveRoot_sq.pow_eq_one hL.sq_root hfs).2
    ((mem_evaluationKernel_iff hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE f).1 hf)
    _ hσ
  have hd := sum_eq_of_mem_degreePart (hfe ▸ sub_mem (mul_mem_degreePart
    (mem_degreePart_of_coeff hP.sum_eq_card) (mem_degreePart_of_coeff (hM j).sum_eq_card))
    (sum_mem fun i _ => by
      by_cases h : N i j = 0
      · rw [h, zero_smul]
        exact zero_mem _
      · rw [ha i j h, add_comm]
        exact Submodule.smul_mem _ _ (mul_mem_degreePart (mon_mem_degreePart (by simp))
          (mem_degreePart_of_coeff (hM i).sum_eq_card))))
  rw [evalPoint_comp_perm _ σ (simpleSwap_invertVars hfs),
    evalPoint_chargePoint_of_degree hz hL (by simp) hd, hfe] at h0
  have h1 := (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)
  simp only [map_sub, map_mul, map_sum, map_smul, smul_eq_mul, ← coe_fullPower,
    valueAtWeight_fullPower hz ((hB' i).1.trans n.le_succ), one_mul, sub_eq_zero] at h1
  rw [Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [refinedSMatrix]
  rw [mul_left_comm, h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

include hn in
/-- **Exactly one invariant**, which all strings give, at every level `k ≥ 1` and for every `β ≥ 1`,
every root `q^(1/N)` of the right order, every torus knot and every colour of the level. -/
theorem existsUnique_isRefinedKnotInvariant_iff {m l : ℤ} :
    (∃! x, IsRefinedKnotInvariant n k β z μ m l x) ↔
      0 < k ∧ 0 < β ∧ IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) ∧ IsCoprime m l ∧
        μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k := by
  constructor
  · rintro ⟨x, ⟨hζ, hml, hgap, r, v, hz, B, M, hM, P, o, S, T, O, hL, -, -, -, -, hP, -⟩, -⟩
    exact ⟨hL.level_pos, hL.beta_pos, hζ, hml, hP.length_le, hgap⟩
  · rintro ⟨hk, hβ, hζ, hml, hμ, hgap⟩
    have hL := isRefinedLevel_of_isPrimitiveRoot hk hβ hζ
    have : NeZero (k + β * (n + 1)) := ⟨by omega⟩
    exact hL.existsUnique_isRefinedKnotInvariant rfl hζ hn hμ hgap hml

include hL hz hζ hn in
/-- **The invariant for `SU(N)` and the expectation in the form of `GL_N`**, where the weights of
`GL_N` have an operator `T`, differ by the factor `q^(ml|μ|²/(2N))`. -/
theorem isRefinedKnotInvariant_vacuumExpectation (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    {P : B → Laurent ℂ n} {b : Module.Basis B ℂ (TorusSpace n r v)} {hb : IsTorusBasis k r v B P b}
    {m l : ℤ} (hml : IsCoprime m l) (hμ : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {W : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator hL hb μ m l W) (x : ℂ) :
    IsRefinedKnotInvariant n k β z μ m l x ↔
      x = ((z ^ (m * l * μ.card ^ 2) : ℂˣ) : ℂ) * vacuumExpectation hW := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨S, T, w, Q, A, hS, hT, hm, hl, hQ, hA, rfl⟩ := (isKnotOperator_iff hL hroot hb).1 hW
  obtain ⟨R, V, G, hR, hV, hG, hQG⟩ := id hQ
  obtain ⟨S', T', hS', hT', hact, hrow⟩ := exists_refined_operators hb hL hroot
  obtain rfl : S' = S := Units.ext (hS'.trans hS.symm)
  obtain rfl : T' = T := Units.ext (hT'.trans hT.symm)
  obtain ⟨-, A', hA', hval⟩ := refined_word_value hL hb hS hact hrow hR hV hG hQ hμ hgap
  obtain rfl := actsOnTorusSpace_unique hA hA'
  rw [isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml (Or.inl ⟨hm, hl⟩),
    vacuumExpectation, (hval w).2.unique (isRationalValue_evaluation_tauWord
      (hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
      (hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 1) hQG _)]

include hL hz hζ hn in
/-- **The unknot** `(0, 1)` and the core `(1, 0)` of the other solid torus have the invariant
`P_μ(t^ρ)`. -/
theorem isRefinedKnotInvariant_unknot {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) (x : ℂ) :
    (IsRefinedKnotInvariant n k β z μ 0 1 x ↔ x = evalRho v P) ∧
      (IsRefinedKnotInvariant n k β z μ 1 0 x ↔ x = evalRho v P) := by
  refine ⟨isRefinedKnotInvariant_unknot_iff hL hz hζ hn hP hgap, ?_⟩
  rw [isRefinedKnotInvariant_iff hL hz hζ hn hP hgap isCoprime_one_left (g := 1)
    (Or.inl (by simp)), map_one, mul_zero, zero_mul, zpow_zero, Units.val_one, one_mul]
  simp [scaledEvaluation, polynomialRep_ofLaurent]

include hn in
/-- `(m, l)`, `(l, m)` and `(-m, -l)` have one invariant. -/
theorem isRefinedKnotInvariant_symmetries {m l : ℤ} {x : ℂ} :
    (IsRefinedKnotInvariant n k β z μ l m x ↔ IsRefinedKnotInvariant n k β z μ m l x) ∧
      (IsRefinedKnotInvariant n k β z μ (-m) (-l) x ↔ IsRefinedKnotInvariant n k β z μ m l x) := by
  have key : ∀ {m l : ℤ}, IsRefinedKnotInvariant n k β z μ m l x →
      IsRefinedKnotInvariant n k β z μ l m x ∧ IsRefinedKnotInvariant n k β z μ (-m) (-l) x := by
    intro m l h
    obtain ⟨hζ, hml, hgap, r, v, hz, -, -, -, Q, -, -, -, -, hL, -, -, -, -, hQ, -⟩ := id h
    have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
    have hpe := hQ.isPointEigenvector hL hQ.length_le hgap
    obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hml
    obtain ⟨g', hm', hl'⟩ := exists_sigma_minus_word_column hml.symm
    rw [isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml (Or.inl ⟨hm, hl⟩)] at h
    rw [isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml.symm (Or.inl ⟨hm', hl'⟩),
      isRefinedKnotInvariant_iff hL hz hζ hn hQ hgap hml.neg_neg
        (Or.inr ⟨by rw [neg_neg, hm], by rw [neg_neg, hl]⟩), h, neg_mul_neg, mul_comm l]
    exact ⟨congrArg _ (FurtherTheory.TorusWordValue.evaluation_word_swap (c := r)
      (by rw [mul_one, sq]) hpe.1 (Or.inl ⟨hm, hl⟩) (Or.inl ⟨hm', hl'⟩)), rfl⟩
  exact ⟨⟨fun h => (key h).1, fun h => (key h).1⟩,
    ⟨fun h => by simpa using (key h).2, fun h => (key h).2⟩⟩

include hL in
/-- One box is a colour of every level, and the unknot has an invariant other than zero there. -/
theorem box_level : box.rowLen 0 ≤ box.rowLen n + k ∧ evalRho v (variableSum ℂ n) ≠ 0 ∧
    ((v : ℂ) ^ 2) ^ (n + 1) ≠ 1 := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hP := isMacdonaldSpecialization_box (n := n) r v
  have hgap : box.rowLen 0 ≤ box.rowLen n + k := by
    rw [box_rowLen, if_pos rfl]
    exact hL.level_pos.trans_le (Nat.le_add_left k _)
  refine ⟨hgap, (hP.isPointEigenvector hL hP.length_le hgap).2.1, ?_⟩
  rw [hL.root_eq, Units.val_pow_eq_pow_val, pow_right_comm (r : ℂ), ← pow_mul]
  exact hL.primitive.pow_ne_one_of_pos_of_lt (mul_ne_zero hL.beta_pos.ne' n.succ_ne_zero)
    (Nat.lt_add_of_pos_left hL.level_pos)

include hL hz hζ hn in
/-- In the colour of one box the invariants are the DAHA-Jones polynomials of `GL_N` at `q` and `t`,
times that of the unknot and `q^(ml/(2N))`. -/
theorem isRefinedKnotInvariant_box_iff {m l : ℤ} (hml : IsCoprime m l) (x : ℂ) :
    IsRefinedKnotInvariant n k β z box m l x ↔ IsJonesPolynomial n r v m l box
      (x / (evalRho v (variableSum ℂ n) * (z ^ (m * l) : ℂˣ))) := by
  have hP := isMacdonaldSpecialization_box (n := n) r v
  obtain ⟨hgap, hne, -⟩ := box_level hL
  obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hml
  have hc : box.card = 1 := by decide
  have hz0 : ((z ^ (m * l) : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
  rw [JonesPolynomialSanity.isJonesPolynomial_iff_forall_word]
  have key : ∀ g, IsTorusKnotWord m l g → (IsRefinedKnotInvariant n k β z box m l x ↔
      evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent (variableSum ℂ n))) /
        evalRho v (variableSum ℂ n) = x / (evalRho v (variableSum ℂ n) * (z ^ (m * l) : ℂˣ))) :=
    fun g hg => by
      rw [isRefinedKnotInvariant_iff hL hz hζ hn hP hgap hml hg, hc, Nat.cast_one,
        one_pow, mul_one, div_eq_div_iff hne (mul_ne_zero hne hz0), mul_comm (evalRho v _),
        ← mul_assoc, mul_left_inj' hne, mul_comm, eq_comm]
  refine ⟨fun h => ⟨hml, _, (isMacdonald_box_iff _ _ _).2 rfl, hne, fun g hg => (key g hg).1 h⟩, ?_⟩
  rintro ⟨-, P, hP', -, h⟩
  rw [isMacdonald_box_iff] at hP'
  exact (key _ (Or.inl ⟨hm, hl⟩)).2 (hP' ▸ h _ (Or.inl ⟨hm, hl⟩))

include hL hz hζ hn in
/-- **The knots `(2, 2p + 1)` of one box** have in every rank the invariant of the unknot times
`q^((2p+1)/N) q^(-2p-1) t^((p+1)(1-N)) (∑_{i ≤ p} (qt)^i - q t^N ∑_{i < p} (qt)^i)`. -/
theorem isRefinedKnotInvariant_twoStrands (p : ℕ) (x : ℂ) :
    let q := (r : ℂ) ^ 2
    let t := (v : ℂ) ^ 2
    let N : ℤ := n + 1
    IsRefinedKnotInvariant n k β z box 2 (2 * p + 1) x ↔
      x = (z : ℂ) ^ (2 * (2 * p + 1)) * (q ^ (-(2 * p + 1) : ℤ) * t ^ ((p + 1) * (1 - N)) *
        (∑ i ∈ Finset.range (p + 1), (q * t) ^ i - q * t ^ N * ∑ i ∈ Finset.range p, (q * t) ^ i)) *
          evalRho v (variableSum ℂ n) := by
  intro q t N
  have hq0 : q ≠ 0 := pow_ne_zero 2 r.ne_zero
  have ht0 : t ≠ 0 := pow_ne_zero 2 v.ne_zero
  obtain ⟨hgap, hne, hv⟩ := box_level hL
  have hword : IsTorusKnotWord (2 * p + 1 : ℤ) 2 (twoStrandWord p) :=
    Or.inl (by rw [modularImage_twoStrandWord]; simp)
  have hml : IsCoprime (2 * p + 1 : ℤ) 2 := ⟨1, -p, by ring⟩
  have h2 : ∀ (u : ℂ) (a : ℤ), (u ^ 2) ^ a = u ^ (2 * a) := fun u a => by
    rw [zpow_mul, zpow_ofNat]
  rw [(isRefinedKnotInvariant_symmetries hn).1, isRefinedKnotInvariant_iff hL hz hζ hn
    (isMacdonaldSpecialization_box r v) hgap hml hword]
  refine Eq.congr_right ?_
  have h := evaluation_twoStrands_variableSum (n := n) (q := r ^ 2) (e := 1) (v := v) (c := r)
    (fun h => hv (by rw [h, one_pow])) p
  have e : ((r ^ (2 - 2 * p : ℤ) *
      ((1 * (r ^ 2)⁻¹) ^ (p + 2) * v ^ (-(n * (2 * p + 2) : ℤ))) : ℂˣ) : ℂ) =
        q ^ (-(2 * p + 1) : ℤ) * t ^ ((p + 1) * (1 - N)) := by
    rw [one_mul, ← inv_pow, ← pow_mul, ← zpow_natCast r⁻¹, inv_zpow', ← mul_assoc, ← zpow_add, h2,
      h2, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    congr 2
    · push_cast
      ring
    · simp only [N]
      ring
  have hc : ((2 * p + 1 : ℤ) * 2 * (box.card : ℤ) ^ 2) = (2 * (2 * p + 1) : ℕ) := by
    rw [show box.card = 1 by decide]
    push_cast
    ring
  have ht : t ^ N = t ^ (n + 1) := by rw [← zpow_natCast, Nat.cast_add, Nat.cast_one]
  refine (congrArg _ h).trans ?_
  rw [e, hc, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ht, mul_comm q t,
    mul_comm q]
  ring

include hL hz hζ hn in
/-- **The trefoil of one box has in every rank the invariant of Aganagic and Shakirov**, that of the
unknot times `q^(3/N) (q⁻³ t^(2 - 2N) + q⁻² t^(3 - 2N) - q⁻² t^(2 - N))`. -/
theorem isRefinedKnotInvariant_trefoil (x : ℂ) :
    let q := (r : ℂ) ^ 2
    let t := (v : ℂ) ^ 2
    let N : ℤ := n + 1
    IsRefinedKnotInvariant n k β z box 2 3 x ↔
      x = (z : ℂ) ^ 6 * (q ^ (-3 : ℤ) * t ^ (2 - 2 * N) + q ^ (-2 : ℤ) * t ^ (3 - 2 * N) -
        q ^ (-2 : ℤ) * t ^ (2 - N)) * evalRho v (variableSum ℂ n) := by
  have key : ∀ q t : ℂ, q ≠ 0 → t ≠ 0 → ∀ N : ℤ, q ^ (-(2 * (1 : ℕ) + 1) : ℤ) *
      t ^ (((1 : ℕ) + 1) * (1 - N)) * (∑ i ∈ Finset.range (1 + 1), (q * t) ^ i -
        q * t ^ N * ∑ i ∈ Finset.range 1, (q * t) ^ i) = q ^ (-3 : ℤ) * t ^ (2 - 2 * N) +
          q ^ (-2 : ℤ) * t ^ (3 - 2 * N) - q ^ (-2 : ℤ) * t ^ (2 - N) := fun q t hq ht N => by
    rw [show (-(2 * (1 : ℕ) + 1) : ℤ) = -3 by norm_num, show (-2 : ℤ) = -3 + 1 by norm_num,
      show ((1 : ℕ) + 1) * (1 - N) = 2 - 2 * N by push_cast; ring,
      show 3 - 2 * N = 2 - 2 * N + 1 by ring, show 2 - N = 2 - 2 * N + N by ring,
      zpow_add_one₀ hq, zpow_add_one₀ ht, zpow_add₀ ht]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  exact (isRefinedKnotInvariant_twoStrands hL hz hζ hn 1 x).trans (Eq.congr_right
    (congrArg (fun y => (z : ℂ) ^ 6 * y * evalRho v (variableSum ℂ n))
      (key _ _ (pow_ne_zero 2 r.ne_zero) (pow_ne_zero 2 v.ne_zero) _)))

include hL hz hζ hn in
/-- **The knot `(2, 5)` of one box has in every rank the invariant of Aganagic and Shakirov.** -/
theorem isRefinedKnotInvariant_two_five (x : ℂ) :
    let q := (r : ℂ) ^ 2
    let t := (v : ℂ) ^ 2
    let N : ℤ := n + 1
    IsRefinedKnotInvariant n k β z box 2 5 x ↔
      x = (z : ℂ) ^ 10 * (q ^ (-5 : ℤ) * t ^ (3 - 3 * N) + q ^ (-4 : ℤ) * t ^ (4 - 3 * N) +
        q ^ (-3 : ℤ) * t ^ (5 - 3 * N) - q ^ (-4 : ℤ) * t ^ (3 - 2 * N) -
          q ^ (-3 : ℤ) * t ^ (4 - 2 * N)) * evalRho v (variableSum ℂ n) := by
  have key : ∀ q t : ℂ, q ≠ 0 → t ≠ 0 → ∀ N : ℤ, q ^ (-(2 * (2 : ℕ) + 1) : ℤ) *
      t ^ (((2 : ℕ) + 1) * (1 - N)) * (∑ i ∈ Finset.range (2 + 1), (q * t) ^ i -
        q * t ^ N * ∑ i ∈ Finset.range 2, (q * t) ^ i) = q ^ (-5 : ℤ) * t ^ (3 - 3 * N) +
          q ^ (-4 : ℤ) * t ^ (4 - 3 * N) + q ^ (-3 : ℤ) * t ^ (5 - 3 * N) -
            q ^ (-4 : ℤ) * t ^ (3 - 2 * N) - q ^ (-3 : ℤ) * t ^ (4 - 2 * N) :=
    fun q t hq ht N => by
      rw [show (-(2 * (2 : ℕ) + 1) : ℤ) = -5 by norm_num, show (-3 : ℤ) = -4 + 1 by norm_num,
        show (-4 : ℤ) = -5 + 1 by norm_num,
        show ((2 : ℕ) + 1) * (1 - N) = 3 - 3 * N by push_cast; ring,
        show 5 - 3 * N = 4 - 3 * N + 1 by ring, show 4 - 3 * N = 3 - 3 * N + 1 by ring,
        show 4 - 2 * N = 3 - 2 * N + 1 by ring, show 3 - 2 * N = 3 - 3 * N + N by ring]
      simp only [zpow_add_one₀ hq, zpow_add_one₀ ht, zpow_add₀ ht, Finset.sum_range_succ,
        Finset.sum_range_zero]
      ring
  exact (isRefinedKnotInvariant_twoStrands hL hz hζ hn 2 x).trans (Eq.congr_right
    (congrArg (fun y => (z : ℂ) ^ 10 * y * evalRho v (variableSum ℂ n))
      (key _ _ (pow_ne_zero 2 r.ne_zero) (pow_ne_zero 2 v.ne_zero) _)))

/-- A pair that is not coprime has no invariant. -/
theorem not_isRefinedKnotInvariant (μ : YoungDiagram) (x : ℂ) :
    ¬ IsRefinedKnotInvariant n k β z μ 2 4 x := fun h =>
  absurd (Int.isCoprime_iff_gcd_eq_one.1 h.2.1) (by decide)

include hζ hn in
/-- In the empty colour every torus knot has the invariant `1`. -/
theorem isRefinedKnotInvariant_bot (hk : 0 < k) (hβ : 0 < β) {m l : ℤ} (hml : IsCoprime m l) :
    IsRefinedKnotInvariant n k β z ⊥ m l 1 := by
  obtain ⟨g, hm, hl⟩ := exists_sigma_minus_word_column hml
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  rw [isRefinedKnotInvariant_iff (isRefinedLevel_of_isPrimitiveRoot hk hβ hζ)
    rfl hζ hn (isMacdonaldSpecialization_bot _ _) (by simp [rowLen_bot]) hml (Or.inl ⟨hm, hl⟩), h0,
    map_one, map_one]
  simp [scaledEvaluation]

end Knots

/-- **The full columns of a colour do not matter for `SU(N)`.** -/
theorem isRefinedKnotInvariant_column {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hν : ∀ j : Fin (n + 1), ν.rowLen j = μ.rowLen j + 1) (hν' : ν.colLen 0 ≤ n + 1) {m l : ℤ}
    {x : ℂ} : IsRefinedKnotInvariant n k β z μ m l x ↔ IsRefinedKnotInvariant n k β z ν m l x := by
  have h0 := hν 0
  have hn := hν (Fin.last n)
  rw [Fin.val_zero] at h0
  rw [Fin.val_last] at hn
  have hval : ∀ {r v : ℂˣ} (hz : z ^ (n + 1) = r) {i : YoungDiagram} (hi : i.colLen 0 ≤ n)
      (P : Laurent ℂ n), valueAtWeight r v z i ((fullPower ℂ n 1 : Laurent ℂ n) * P) =
        valueAtWeight r v z i P := fun hz i hi P => by
    rw [map_mul, valueAtWeight_fullPower hz (hi.trans n.le_succ), one_mul]
  constructor
  · rintro ⟨hζ, hml, hgap, r, v, hz, B, M, hM, P, o, S, T, O, hL, hB, ho, hS, hT, hP, hO, hx⟩
    exact ⟨hζ, hml, by omega, r, v, hz, B, M, hM, _, o, S, T, O, hL, hB, ho, hS, hT,
      hP.fullPower_mul hν hν',
      fun i j => (hO i j).trans (by rw [hval hz ((hB i).1 i.2).1]), hx⟩
  · rintro ⟨hζ, hml, hgap, r, v, hz, B, M, hM, P, o, S, T, O, hL, hB, ho, hS, hT, hP, hO, hx⟩
    have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
    obtain ⟨Q, hQ, -⟩ := exists_isMacdonaldSpecialization hL hμ
      (show μ.rowLen 0 ≤ μ.rowLen n + k by omega)
    rw [hP.unique (hQ.fullPower_mul hν hν')] at hO
    exact ⟨hζ, hml, by omega, r, v, hz, B, M, hM, Q, o, S, T, O, hL, hB, ho, hS, hT, hQ,
      fun i j => (hO i j).trans (by rw [hval hz ((hB i).1 i.2).1]), hx⟩

section Normalised

variable (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
  (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n) {μ : YoungDiagram}

include hL hz hζ hn in
/-- The invariant of a knot is the normalised one times that of the unknot, `P_μ(t^ρ)`. -/
theorem isReducedKnotInvariant_iff_mul {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {m l : ℤ} (x : ℂ) :
    IsReducedKnotInvariant n k β z μ m l x ↔
      IsRefinedKnotInvariant n k β z μ m l (x * evalRho v P) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hne := (hP.isPointEigenvector hL hP.length_le hgap).2.1
  have h₀ := fun c => (isRefinedKnotInvariant_unknot hL hz hζ hn hP hgap c).1
  constructor
  · rintro ⟨c, c₀, hc, hc₀, -, rfl⟩
    rwa [(h₀ c₀).1 hc₀, div_mul_cancel₀ _ hne]
  · exact fun h => ⟨_, _, h, (h₀ _).2 rfl, hne, (mul_div_cancel_right₀ _ hne).symm⟩

include hn in
/-- **Exactly one normalised invariant** at every level. -/
theorem existsUnique_isReducedKnotInvariant_iff {m l : ℤ} :
    (∃! x, IsReducedKnotInvariant n k β z μ m l x) ↔
      0 < k ∧ 0 < β ∧ IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) ∧ IsCoprime m l ∧
        μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k := by
  rw [← existsUnique_isRefinedKnotInvariant_iff hn]
  constructor
  · rintro ⟨x, ⟨c, c₀, hc, -⟩, -⟩
    obtain ⟨hζ, hml, hgap, r, v, -, -, -, -, P, -, -, -, -, hL, -, -, -, -, hP, -⟩ := id hc
    exact (existsUnique_isRefinedKnotInvariant_iff hn).2
      ⟨hL.level_pos, hL.beta_pos, hζ, hml, hP.length_le, hgap⟩
  · rintro ⟨c, hc, huniq⟩
    obtain ⟨hζ, -, hgap, r, v, hz, -, -, -, P, -, -, -, -, hL, -, -, -, -, hP, -⟩ := id hc
    have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
    have hne := (hP.isPointEigenvector hL hP.length_le hgap).2.1
    have h := fun x => isReducedKnotInvariant_iff_mul hL hz hζ hn hP hgap (m := m) (l := l) x
    exact ⟨c / evalRho v P, (h _).2 (by rwa [div_mul_cancel₀ _ hne]), fun y hy =>
      (eq_div_iff hne).2 (huniq _ ((h y).1 hy))⟩

include hn in
/-- The unknots `(0, 1)` and `(1, 0)` have the normalised invariant `1` in every colour. -/
theorem isReducedKnotInvariant_unknot (hk : 0 < k) (hβ : 0 < β)
    (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hμ : μ.colLen 0 ≤ n + 1)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) (x : ℂ) :
    (IsReducedKnotInvariant n k β z μ 0 1 x ↔ x = 1) ∧
      (IsReducedKnotInvariant n k β z μ 1 0 x ↔ x = 1) := by
  have hL := isRefinedLevel_of_isPrimitiveRoot hk hβ hζ
  have : NeZero (k + β * (n + 1)) := ⟨by omega⟩
  obtain ⟨Q, hQ, hpe, -⟩ := exists_isMacdonaldSpecialization hL hμ hgap
  obtain ⟨h0, h1⟩ := isRefinedKnotInvariant_unknot hL rfl hζ hn hQ hgap (x * evalRho _ Q)
  rw [isReducedKnotInvariant_iff_mul hL rfl hζ hn hQ hgap,
    isReducedKnotInvariant_iff_mul hL rfl hζ hn hQ hgap, h0, h1, mul_eq_right₀ hpe.2.1]
  exact ⟨Iff.rfl, Iff.rfl⟩

include hn in
/-- `(m, l)`, `(l, m)` and `(-m, -l)` have one normalised invariant. -/
theorem isReducedKnotInvariant_symmetries {m l : ℤ} {x : ℂ} :
    (IsReducedKnotInvariant n k β z μ l m x ↔ IsReducedKnotInvariant n k β z μ m l x) ∧
      (IsReducedKnotInvariant n k β z μ (-m) (-l) x ↔ IsReducedKnotInvariant n k β z μ m l x) := by
  have h := fun c => isRefinedKnotInvariant_symmetries (k := k) (β := β) (z := z) (μ := μ) hn
    (m := m) (l := l) (x := c)
  exact ⟨exists_congr fun c => exists_congr fun _ => and_congr_left' (h c).1,
    exists_congr fun c => exists_congr fun _ => and_congr_left' (h c).2⟩

include hL hz hζ hn in
/-- **The trefoil and the knot `(2, 5)` of one box have in every rank the normalised invariants of
Aganagic and Shakirov.** -/
theorem isReducedKnotInvariant_twoStrands (x : ℂ) :
    let q := (r : ℂ) ^ 2
    let t := (v : ℂ) ^ 2
    let N : ℤ := n + 1
    (IsReducedKnotInvariant n k β z box 2 3 x ↔
      x = (z : ℂ) ^ 6 * (q ^ (-3 : ℤ) * t ^ (2 - 2 * N) + q ^ (-2 : ℤ) * t ^ (3 - 2 * N) -
        q ^ (-2 : ℤ) * t ^ (2 - N))) ∧
    (IsReducedKnotInvariant n k β z box 2 5 x ↔
      x = (z : ℂ) ^ 10 * (q ^ (-5 : ℤ) * t ^ (3 - 3 * N) + q ^ (-4 : ℤ) * t ^ (4 - 3 * N) +
        q ^ (-3 : ℤ) * t ^ (5 - 3 * N) - q ^ (-4 : ℤ) * t ^ (3 - 2 * N) -
          q ^ (-3 : ℤ) * t ^ (4 - 2 * N))) := by
  intro q t N
  obtain ⟨hgap, hne, -⟩ := box_level hL
  have h := fun l => isReducedKnotInvariant_iff_mul hL hz hζ hn (isMacdonaldSpecialization_box r v)
    hgap (m := 2) (l := l) x
  exact ⟨(h 3).trans ((isRefinedKnotInvariant_trefoil hL hz hζ hn _).trans (mul_left_inj' hne)),
    (h 5).trans ((isRefinedKnotInvariant_two_five hL hz hζ hn _).trans (mul_left_inj' hne))⟩

include hL hz hζ hn in
/-- **The superpolynomials of the trefoil and of the knot `(2, 5)`**: with `𝐪 = √t`, `𝐭 = -√(q/t)`
and `A = t^N √(t/q)` the normalised invariants of one box are `A 𝐪⁻² + A 𝐪² 𝐭² + A² 𝐭³` and
`A² 𝐪⁻⁴ + A² 𝐭² + A² 𝐪⁴ 𝐭⁴ + A³ 𝐪⁻² 𝐭³ + A³ 𝐪² 𝐭⁵`, up to powers of `√(q/t)` and of the entry of
`T`. -/
theorem isReducedKnotInvariant_superpolynomial (x : ℂ) :
    let T := (r : ℂ) * v ^ n / z
    let q := (v : ℂ)
    let t := -((r : ℂ) / v)
    let A := ((v : ℂ) ^ 2) ^ (n + 1) * (v / r)
    (IsReducedKnotInvariant n k β z box 2 3 x ↔
      x = r / v * T⁻¹ ^ 6 * (A * q⁻¹ ^ 2 + A * q ^ 2 * t ^ 2 + A ^ 2 * t ^ 3)) ∧
    (IsReducedKnotInvariant n k β z box 2 5 x ↔
      x = (r / v) ^ 2 * T⁻¹ ^ 10 * (A ^ 2 * q⁻¹ ^ 4 + A ^ 2 * t ^ 2 + A ^ 2 * q ^ 4 * t ^ 4 +
        A ^ 3 * q⁻¹ ^ 2 * t ^ 3 + A ^ 3 * q ^ 2 * t ^ 5)) := by
  intro T q t A
  have h := isReducedKnotInvariant_twoStrands hL hz hζ hn x
  have hr0 := r.ne_zero
  have hv0 := v.ne_zero
  have hz0 := z.ne_zero
  have hw0 : (v : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ hv0
  have hT : T = r * ((v : ℂ) ^ (n + 1) / v) / z := by rw [pow_succ, mul_div_cancel_right₀ _ hv0]
  have hA : A = ((v : ℂ) ^ (n + 1)) ^ 2 * (v / r) := by simp only [A]; ring
  have hN : ((v : ℂ) ^ 2) ^ (n + 1 : ℤ) = ((v : ℂ) ^ (n + 1)) ^ 2 := by
    rw [← Nat.cast_succ, zpow_natCast, pow_right_comm]
  have ht : ∀ a b : ℤ, ((v : ℂ) ^ 2) ^ (a - b * (n + 1)) =
      ((v : ℂ) ^ 2) ^ a / (((v : ℂ) ^ (n + 1)) ^ 2) ^ b := fun a b => by
    rw [zpow_sub₀ (pow_ne_zero 2 hv0), mul_comm b, zpow_mul, hN]
  have h1 := ht 2 1
  rw [one_mul] at h1
  simp only [ht, h1] at h
  rw [hT, hA]
  generalize (v : ℂ) ^ (n + 1) = w at hw0 h ⊢
  refine ⟨h.1.trans (Eq.congr_right ?_), h.2.trans (Eq.congr_right ?_)⟩
  · simp only [q, t]
    norm_num [zpow_neg, zpow_ofNat]
    field_simp
    ring
  · simp only [q, t]
    norm_num [zpow_neg, zpow_ofNat]
    field_simp
    ring

include hL hz hζ hn in
/-- **The quotient in the form of `GL_N`**, where its weights have an operator `T`. -/
theorem isReducedKnotInvariant_vacuumExpectation (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    {P : B → Laurent ℂ n} {b : Module.Basis B ℂ (TorusSpace n r v)} {hb : IsTorusBasis k r v B P b}
    {m l : ℤ} (hml : IsCoprime m l) (hμ : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k)
    {W W₀ : Module.End ℂ (TorusSpace n r v)} (hW : IsKnotOperator hL hb μ m l W)
    (hW₀ : IsKnotOperator hL hb μ 0 1 W₀) (x : ℂ) :
    IsReducedKnotInvariant n k β z μ m l x ↔ x = ((z ^ (m * l * μ.card ^ 2) : ℂˣ) : ℂ) *
      (vacuumExpectation hW / vacuumExpectation hW₀) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨Q, hQ, hpe, -⟩ := exists_isMacdonaldSpecialization hL hμ hgap
  have h₀ := (isRefinedKnotInvariant_vacuumExpectation hL hz hζ hn hroot
    (isCoprime_zero_left.2 isUnit_one) hμ hgap hW₀ _).1
      ((isRefinedKnotInvariant_unknot hL hz hζ hn hQ hgap _).1.2 rfl)
  rw [zero_mul, zero_mul, zpow_zero, Units.val_one, one_mul] at h₀
  rw [isReducedKnotInvariant_iff_mul hL hz hζ hn hQ hgap,
    isRefinedKnotInvariant_vacuumExpectation hL hz hζ hn hroot hml hμ hgap hW, h₀,
    ← mul_div_assoc, eq_div_iff (h₀ ▸ hpe.2.1)]

variable {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))

include hL hz hζ hn hR hV in
/-- **The DAHA-Jones polynomial, at every level**: a number is the normalised invariant exactly
when, without the factor `q^(ml|μ|²/(2N))`, it is the value of the DAHA-Jones polynomial there. -/
theorem isReducedKnotInvariant_iff_isRationalValue {m l : ℤ}
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)}
    (hF : IsJonesPolynomial n R V m l μ F) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) (x : ℂ) :
    IsReducedKnotInvariant n k β z μ m l x ↔
      MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] F (x / (z ^ (m * l * μ.card ^ 2) : ℂˣ)) := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨hml, G, hG, -, hF⟩ := JonesPolynomialSanity.isJonesPolynomial_iff_forall_word.1 hF
  obtain ⟨Q, hQ, hpe, -⟩ := exists_isMacdonaldSpecialization hL hG.length_le hgap
  obtain ⟨g, hg⟩ : ∃ g, IsTorusKnotWord m l g :=
    (exists_sigma_minus_word_column hml).elim fun _ h => ⟨_, Or.inl h⟩
  have h := isRationalValue_jonesValue (hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 0)
    (hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 1) (hQ.isRationalValue_coeff hR hV hG)
    hpe.2.1 g
  rw [hF g hg] at h
  rw [isReducedKnotInvariant_iff_mul hL hz hζ hn hQ hgap, isRefinedKnotInvariant_iff hL hz hζ hn hQ
    hgap hml hg, ← eq_div_iff hpe.2.1, mul_div_assoc]
  constructor
  · rintro rfl
    rwa [mul_div_cancel_left₀ _ (Units.ne_zero _)]
  · intro hx
    rw [← hx.unique h, mul_div_cancel₀ _ (Units.ne_zero _)]

include hL hζ hn in
/-- **The framed unknot** `(1, 1)` has the inverse of the entry of `T` as its normalised
invariant. -/
theorem isReducedKnotInvariant_framing
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (i : B)
    (hgap : i.1.rowLen 0 ≤ i.1.rowLen n + k) (x : ℂ) :
    IsReducedKnotInvariant n k β z i 1 1 x ↔ x = (refinedTMatrix hM (Or.inr hz) 1 i i)⁻¹ := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  have hF := (JonesPolynomialSanity.isJonesPolynomial_one_one_iff
    (independentParameters_sq_variables hR hV) (hM i).length_le).2 rfl
  have hr := hR ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 0
  have hv := hV ▸ MvPolynomial.isRationalValue_X ![(r : ℂ), (v : ℂ)] 1
  have h : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
      (((∏ b ∈ i.1.cells, R ^ (-(2 * (b.2 : ℤ) + 1)) * V ^ (2 * (b.1 : ℤ) - n) : _ˣ)) :
        FractionRing (MvPolynomial (Fin 2) ℚ))
      (((∏ b ∈ i.1.cells, r ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ) - n) : ℂˣ)) : ℂ) := by
    push_cast
    exact MvPolynomial.IsRationalValue.prod fun b _ =>
      (hr.zpow r.ne_zero _).mul (hv.zpow v.ne_zero _)
  rw [isReducedKnotInvariant_iff_isRationalValue hL hz hζ hn hR hV hF hgap]
  have e : (refinedTMatrix hM (Or.inr hz) 1 i i)⁻¹ =
      (((∏ b ∈ i.1.cells, r ^ (-(2 * (b.2 : ℤ) + 1)) * v ^ (2 * (b.1 : ℤ) - n) : ℂˣ)) : ℂ) *
        ((z ^ (1 * 1 * (i.1.card : ℤ) ^ 2) : ℂˣ) : ℂ) := by
    rw [refinedTMatrix_cells, ← Units.val_inv_eq_inv_val, ← Units.val_mul, one_mul, inv_div,
      div_eq_inv_mul, ← Finset.prod_inv_distrib]
    congr 2
    · refine Finset.prod_congr rfl fun b _ => ?_
      rw [mul_inv, ← zpow_neg, ← zpow_neg, neg_sub]
    · norm_cast
      simp
  rw [e, ← div_eq_iff (Units.ne_zero _)]
  exact ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩

include hL hζ hn in
/-- The framed unknot has the invariant of the unknot divided by the entry of `T`. -/
theorem isRefinedKnotInvariant_framing
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ n)) (i : B)
    (hgap : i.1.rowLen 0 ≤ i.1.rowLen n + k) (x : ℂ) :
    IsRefinedKnotInvariant n k β z i 1 1 x ↔
      x = evalRho v (M i : Laurent ℂ n) / refinedTMatrix hM (Or.inr hz) 1 i i := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  have hne := ((hM i).isPointEigenvector hL (hM i).length_le hgap).2.1
  rw [← div_mul_cancel₀ x hne, ← isReducedKnotInvariant_iff_mul hL hz hζ hn (hM i) hgap,
    isReducedKnotInvariant_framing hL hz hζ hn hM i hgap, div_mul_cancel₀ _ hne, div_eq_iff hne,
    mul_comm, ← div_eq_mul_inv]

include hL hz hζ hn in
/-- In the colour of one box the normalised invariants are the DAHA-Jones polynomials of `GL_N` at
`q` and `t`, times `q^(ml/(2N))`. -/
theorem isReducedKnotInvariant_box_iff {m l : ℤ} (hml : IsCoprime m l) (x : ℂ) :
    IsReducedKnotInvariant n k β z box m l x ↔
      IsJonesPolynomial n r v m l box (x / (z ^ (m * l) : ℂˣ)) := by
  obtain ⟨hgap, hne, -⟩ := box_level hL
  rw [isReducedKnotInvariant_iff_mul hL hz hζ hn (isMacdonaldSpecialization_box r v) hgap,
    isRefinedKnotInvariant_box_iff hL hz hζ hn hml, mul_comm x, mul_div_mul_left _ _ hne]

/-- A pair that is not coprime has no normalised invariant. -/
theorem not_isReducedKnotInvariant (μ : YoungDiagram) (x : ℂ) :
    ¬ IsReducedKnotInvariant n k β z μ 2 4 x := fun ⟨c, _, h, _⟩ => not_isRefinedKnotInvariant μ c h

end Normalised

/-- The full columns of a colour do not matter for the normalised invariant either. -/
theorem isReducedKnotInvariant_column {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ n + 1)
    (hν : ∀ j : Fin (n + 1), ν.rowLen j = μ.rowLen j + 1) (hν' : ν.colLen 0 ≤ n + 1) {m l : ℤ}
    {x : ℂ} : IsReducedKnotInvariant n k β z μ m l x ↔ IsReducedKnotInvariant n k β z ν m l x :=
  exists_congr fun _ => exists_congr fun _ => and_congr (isRefinedKnotInvariant_column hμ hν hν')
    (and_congr_left' (isRefinedKnotInvariant_column hμ hν hν'))

section Rational

variable {μ : YoungDiagram} {R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hR : (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
  (hV : (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))

include hR hV in
/-- **The rational function of a torus knot is its DAHA-Jones polynomial.** -/
theorem isRefinedInvariant_iff_of_isJonesPolynomial (hn : 1 ≤ n) {m l : ℤ}
    {F : FractionRing (MvPolynomial (Fin 2) ℚ)} (hF : IsJonesPolynomial n R V m l μ F)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) : IsRefinedInvariant n μ m l x ↔ x = F := by
  obtain ⟨hml, G, hG, -, hF⟩ := JonesPolynomialSanity.isJonesPolynomial_iff_forall_word.1 hF
  exact isRefinedInvariant_iff hR hV hn hG hml (fun g hm hl => hF g (Or.inl ⟨hm, hl⟩)) x

/-- **Exactly one rational function** for `N ≥ 2`, every torus knot and every colour. -/
theorem existsUnique_isRefinedInvariant_iff (hn : 1 ≤ n) {m l : ℤ} :
    (∃! x, IsRefinedInvariant n μ m l x) ↔ μ.colLen 0 ≤ n + 1 ∧ IsCoprime m l := by
  refine ⟨fun ⟨x, hx, _⟩ => ⟨hx.1, hx.2.1⟩, fun ⟨hμ, hml⟩ => ?_⟩
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  obtain ⟨F, hF, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
    (independentParameters_sq_variables hR hV) hml hμ
  have h := isRefinedInvariant_iff_of_isJonesPolynomial hR hV hn hF
  exact ⟨F, (h F).2 rfl, fun y hy => (h y).1 hy⟩

/-- **The values at the levels**: wherever the colour occurs, a number is the normalised invariant
exactly when, without the factor `q^(ml|μ|²/(2N))`, it is the value of the rational function. -/
theorem isReducedKnotInvariant_iff_of_isRefinedInvariant (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r) (hζ : IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1)))) (hn : 1 ≤ n)
    {m l : ℤ} {F : FractionRing (MvPolynomial (Fin 2) ℚ)} (hF : IsRefinedInvariant n μ m l F)
    (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) (x : ℂ) : IsReducedKnotInvariant n k β z μ m l x ↔
      MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] F (x / (z ^ (m * l * μ.card ^ 2) : ℂˣ)) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  obtain ⟨G, hG, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
    (independentParameters_sq_variables hR hV) hF.2.1 hF.1
  rw [(isRefinedInvariant_iff_of_isJonesPolynomial hR hV hn hG F).1 hF]
  exact isReducedKnotInvariant_iff_isRationalValue hL hz hζ hn hR hV hG hgap x

/-- The unknots `(0, 1)` and `(1, 0)` have the constant `1` in every colour. -/
theorem isRefinedInvariant_unknot (hn : 1 ≤ n) (hμ : μ.colLen 0 ≤ n + 1)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    (IsRefinedInvariant n μ 0 1 x ↔ x = 1) ∧ (IsRefinedInvariant n μ 1 0 x ↔ x = 1) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  obtain ⟨F, ⟨P, -, hP, hne, -⟩, -⟩ := JonesPolynomialSanity.existsUnique_isJonesPolynomial (n := n)
    (independentParameters_sq_variables hR hV) (isCoprime_one_left (x := (0 : ℤ))) hμ
  have h := JonesPolynomialSanity.isJonesPolynomial_unknot hP hne
  exact ⟨isRefinedInvariant_iff_of_isJonesPolynomial hR hV hn
    (JonesPolynomialSanity.isJonesPolynomial_symmetries.2.2 h) x,
      isRefinedInvariant_iff_of_isJonesPolynomial hR hV hn h x⟩

/-- `(m, l)`, `(l, m)` and `(-m, -l)` have one rational function. -/
theorem isRefinedInvariant_symmetries (hn : 1 ≤ n) {m l : ℤ}
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)} :
    (IsRefinedInvariant n μ l m x ↔ IsRefinedInvariant n μ m l x) ∧
      (IsRefinedInvariant n μ (-m) (-l) x ↔ IsRefinedInvariant n μ m l x) := by
  have h := fun k β z c => isReducedKnotInvariant_symmetries (k := k) (β := β) (z := z) (μ := μ) hn
    (m := m) (l := l) (x := c)
  constructor
  · rw [IsRefinedInvariant, IsRefinedInvariant, isCoprime_comm, mul_comm l]
    exact and_congr_right' (and_congr_right' (forall₄_congr fun k β z c => by rw [(h k β z c).1]))
  · rw [IsRefinedInvariant, IsRefinedInvariant, IsCoprime.neg_neg_iff, neg_mul_neg]
    exact and_congr_right' (and_congr_right' (forall₄_congr fun k β z c => by rw [(h k β z c).2]))

include hR hV in
/-- **The framed unknot** `(1, 1)` has a monomial, with one factor
`q^(-(j + 1/2)) t^(i - (N - 1)/2)` for each box in row `i` and column `j`. -/
theorem isRefinedInvariant_framing (hn : 1 ≤ n) (hμ : μ.colLen 0 ≤ n + 1)
    (x : FractionRing (MvPolynomial (Fin 2) ℚ)) : IsRefinedInvariant n μ 1 1 x ↔
      x = ((∏ b ∈ μ.cells, R ^ (-(2 * (b.2 : ℤ) + 1)) * V ^ (2 * (b.1 : ℤ) - n) : _ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)) :=
  isRefinedInvariant_iff_of_isJonesPolynomial hR hV hn
    ((JonesPolynomialSanity.isJonesPolynomial_one_one_iff
      (independentParameters_sq_variables hR hV) hμ).2 rfl) x

include hR in
/-- **A full column of the colour** multiplies the rational function by `q^(-ml(|μ| + N/2))`: it
changes only the factor of `SU(N)`. -/
theorem isRefinedInvariant_column {ν : YoungDiagram}
    (hν : ∀ j : Fin (n + 1), ν.rowLen j = μ.rowLen j + 1) (hν' : ν.colLen 0 ≤ n + 1) {m l : ℤ}
    {x : FractionRing (MvPolynomial (Fin 2) ℚ)} (h : IsRefinedInvariant n μ m l x) :
    IsRefinedInvariant n ν m l ((R : FractionRing (MvPolynomial (Fin 2) ℚ)) ^
      (-(m * l * (2 * μ.card + (n + 1)))) * x) := by
  refine ⟨hν', h.2.1, fun k β z c hc => ?_⟩
  have hx := h.2.2 k β z c ((isReducedKnotInvariant_column h.1 hν hν').2 hc)
  have hcard : (ν.card : ℤ) = μ.card + (n + 1) := by
    have e := card_eq_sum_fin hν'
    simp_rw [hν, Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, ← card_eq_sum_fin h.1] at e
    simpa using e
  have e : z ^ (m * l * (ν.card : ℤ) ^ 2) =
      (z ^ (n + 1)) ^ (m * l * (2 * μ.card + (n + 1))) * z ^ (m * l * (μ.card : ℤ) ^ 2) := by
    rw [hcard, ← zpow_natCast z, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  have hR' := hR ▸ MvPolynomial.isRationalValue_X ![(z : ℂ) ^ (n + 1), ((z : ℂ) ^ (n + 1)) ^ β] 0
  convert (hR'.zpow (pow_ne_zero _ z.ne_zero) (-(m * l * (2 * μ.card + (n + 1))))).mul hx using 1
  rw [e, Units.val_mul, Units.val_zpow_eq_zpow_val (z ^ (n + 1)), Units.val_pow_eq_pow_val,
    zpow_neg, div_mul_eq_div_div_swap, div_eq_inv_mul _ (((z : ℂ) ^ (n + 1)) ^ (_ : ℤ))]
  rfl

include hR hV in
/-- **The trefoil and the knot `(2, 5)` of one box have in every rank the functions of Aganagic and
Shakirov**, without the factors `q^(3/N)` and `q^(5/N)` of `SU(N)`. -/
theorem isRefinedInvariant_twoStrands (hn : 1 ≤ n) (x : FractionRing (MvPolynomial (Fin 2) ℚ)) :
    let q := (R : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2
    let t := (V : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2
    let N : ℤ := n + 1
    (IsRefinedInvariant n box 2 3 x ↔ x = q ^ (-3 : ℤ) * t ^ (2 - 2 * N) +
      q ^ (-2 : ℤ) * t ^ (3 - 2 * N) - q ^ (-2 : ℤ) * t ^ (2 - N)) ∧
    (IsRefinedInvariant n box 2 5 x ↔
      x = q ^ (-5 : ℤ) * t ^ (3 - 3 * N) + q ^ (-4 : ℤ) * t ^ (4 - 3 * N) +
        q ^ (-3 : ℤ) * t ^ (5 - 3 * N) - q ^ (-4 : ℤ) * t ^ (3 - 2 * N) -
          q ^ (-3 : ℤ) * t ^ (4 - 2 * N)) := by
  intro q t N
  have hbox : box.colLen 0 ≤ n + 1 := (isMacdonaldSpecialization_box (n := n) 1 1).length_le
  have key : ∀ {l : ℤ} (_ : IsCoprime 2 l) {F : FractionRing (MvPolynomial (Fin 2) ℚ)},
      (∀ (k β : ℕ) (r v z : ℂˣ), IsRefinedLevel n k β r v → z ^ (n + 1) = r →
        IsPrimitiveRoot (z ^ 2) ((n + 1) * (k + β * (n + 1))) → ∀ c,
        IsReducedKnotInvariant n k β z box 2 l c →
          MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)] F (c / (z ^ (2 * l) : ℂˣ))) →
      (IsRefinedInvariant n box 2 l x ↔ x = F) := fun {l} hl {F} h => by
    have hF : IsRefinedInvariant n box 2 l F := ⟨hbox, hl, fun k β z c hc => by
      obtain ⟨-, -, ⟨hζ, -, -, r, v, hz, -, -, -, -, -, -, -, -, hL, -⟩, -⟩ := id hc
      have h1 := h k β r v z hL hz hζ c hc
      rwa [hL.root_eq, ← hz, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        ← mul_one (2 * l)] at h1⟩
    exact ⟨fun hx => ((existsUnique_isRefinedInvariant_iff hn).2 ⟨hbox, hl⟩).unique hx hF,
      fun hx => hx ▸ hF⟩
  have hval : ∀ (r v : ℂˣ) (a b : ℤ), MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
      (q ^ a * t ^ b) (((r : ℂ) ^ 2) ^ a * ((v : ℂ) ^ 2) ^ b) := fun r v a b => by
    have hr : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
      (R : FractionRing (MvPolynomial (Fin 2) ℚ)) (r : ℂ) := hR ▸ MvPolynomial.isRationalValue_X _ 0
    have hv : MvPolynomial.IsRationalValue ![(r : ℂ), (v : ℂ)]
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) (v : ℂ) := hV ▸ MvPolynomial.isRationalValue_X _ 1
    exact ((hr.pow 2).zpow (pow_ne_zero 2 r.ne_zero) a).mul
      ((hv.pow 2).zpow (pow_ne_zero 2 v.ne_zero) b)
  constructor
  · refine key ⟨-1, 1, by norm_num⟩ fun k β r v z hL hz hζ c hc => ?_
    rw [((isReducedKnotInvariant_twoStrands hL hz hζ hn c).1).1 hc,
      show ((z ^ (2 * 3 : ℤ) : ℂˣ) : ℂ) = (z : ℂ) ^ 6 from rfl,
      mul_div_cancel_left₀ _ (pow_ne_zero 6 z.ne_zero)]
    exact ((hval r v _ _).add (hval r v _ _)).sub (hval r v _ _)
  · refine key ⟨-2, 1, by norm_num⟩ fun k β r v z hL hz hζ c hc => ?_
    rw [((isReducedKnotInvariant_twoStrands hL hz hζ hn c).2).1 hc,
      show ((z ^ (2 * 5 : ℤ) : ℂˣ) : ℂ) = (z : ℂ) ^ 10 from rfl,
      mul_div_cancel_left₀ _ (pow_ne_zero 10 z.ne_zero)]
    exact ((((hval r v _ _).add (hval r v _ _)).add (hval r v _ _)).sub (hval r v _ _)).sub
      (hval r v _ _)

include hR hV in
/-- **The parameter `λ` of Aganagic and Shakirov**: for every torus knot and colour one polynomial
in `λ = t^N t^(1/2) q^(-1/2)` gives the rational functions of all ranks `N ≥ 2`, up to monomials in
`q^(1/2)` and `t^(1/2)`. -/
theorem exists_polynomial_isRefinedInvariant_iff {m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (hml : m.Coprime l) (μ : YoungDiagram) :
    ∃ F : Polynomial (FractionRing (MvPolynomial (Fin 2) ℚ)), ∀ n, 1 ≤ n → μ.colLen 0 ≤ n + 1 →
      ∃ c d : ℤ, ∀ x, IsRefinedInvariant n μ m l x ↔
        x = ((R ^ c * V ^ d : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
          F.eval ((((V ^ 2) ^ (n + 1) * V * R⁻¹ : _ˣ)) : FractionRing (MvPolynomial (Fin 2) ℚ)) := by
  obtain ⟨HD₀, HD₁, e, h₀, hst⟩ :=
    StatementNotions.RefinedChernSimons.exists_stable_jonesValue hR hV hm hl hml μ
  obtain ⟨x, hx, -, -, HD, -, -, -, -, -, -, h⟩ :=
    exists_refinedInvariant_stable hR hV hml μ HD₀ HD₁ e h₀ hst
  refine ⟨(HD.map (LaurentPolynomial.eval₂ (Polynomial.eval₂RingHom (Int.castRingHom _)
    ((R : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2)) (V ^ 2))).comp
      (Polynomial.C (-((R / V : _ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ))) * Polynomial.X),
    fun n hn hμ => ?_⟩
  obtain ⟨c, d, hcd⟩ := h n hn hμ
  refine ⟨c, d, fun y => ((hx n hn hμ).1 y).trans (Eq.congr_right (hcd.trans ?_))⟩
  rw [Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, neg_mul, ← Units.val_mul]
  congr 3
  rw [mul_comm _ R⁻¹, ← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel]
  simp

end Rational

/-- **For `SU(2)`** the entry of `S` at one box is
`c (t^(1/2) + t^(-1/2)) (q^(1/2) t^(1/2) + q^(-1/2) t^(-1/2))` and that of `T` is
`c q^(1/4) t^(1/2)`. -/
theorem refinedMatrices_two {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ 1}
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ 1)) (hz : z ^ 2 = r) (c : ℂˣ)
    {i : B} (hi : i.1.card = 1) :
    refinedSMatrix hM (Or.inr hz) c i i = c * (v + (v : ℂ)⁻¹) * (r * v + ((r : ℂ) * v)⁻¹) ∧
      refinedTMatrix hM (Or.inr hz) c i i = c * z * v := by
  classical
  have hMi : (M i : Laurent ℂ 1) = variableSum ℂ 1 :=
    (hM i).unique (isMacdonaldSpecialization_variableSum r v hi)
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  constructor
  · rw [refinedSMatrix, hMi, valueAtWeight_eq, valueAtWeight_eq, variableSum,
      Fin.sum_univ_two, map_add, map_add, evalPoint_mon_eps, evalPoint_mon_eps, evalPoint_mon_eps,
      evalPoint_mon_eps]
    simp [weightCoord, rowLen_of_card_eq_one hi, rowLen_bot, hi, h0, ← hz]
    left
    field_simp
  · rw [refinedTMatrix, Matrix.diagonal_apply_eq, hi]
    simp [rowLen_of_card_eq_one hi, ← hz]
    field_simp

open Classical in
/-- **`SU(2)` at level one with `t = q`** has the matrices `S = [[1, 1], [1, -1]]` and
`T = diag(1, i)` of ordinary Chern–Simons theory, and `(S T)³` is `(1 + i) S²`. -/
theorem refinedMatrices_level_one (hL : IsRefinedLevel 1 1 1 r v) (hz : z ^ (1 + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + 1 * (1 + 1)))) {B : Finset YoungDiagram}
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ 1 ∧ i.rowLen 0 ≤ 1) {M : B → symmetricLaurent ℂ 1}
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ 1)) :
    ∃ (o b : B) (i : ℂ), o.1 = ⊥ ∧ b.1 = box ∧ (∀ j, j = o ∨ j = b) ∧ i ^ 2 = -1 ∧
      let S := refinedSMatrix hM (Or.inr hz) 1
      let T := refinedTMatrix hM (Or.inr hz) 1
      S o o = 1 ∧ S o b = 1 ∧ S b o = 1 ∧ S b b = -1 ∧ T o o = 1 ∧ T b b = i ∧
        (S * T) ^ 3 = (1 + i) • S ^ 2 := by
  have h0 : (⊥ : YoungDiagram) ∈ B := (hB ⊥).2
    ⟨by rw [colLen_bot]; exact Nat.zero_le _, by rw [rowLen_bot]; exact Nat.zero_le _⟩
  obtain ⟨b, hb, hob, h⟩ := exists_two_labels hB (o := ⟨⊥, h0⟩) rfl
  have hr := root_mul_sq hL hz hζ
  obtain rfl : v = r := hL.root_eq.trans (pow_one r)
  have ha := add_inv_eq_one hL hz hζ
  have hMo : (M ⟨⊥, h0⟩ : Laurent ℂ 1) = 1 :=
    isMacdonaldSpecialization_unique (hM _) (isMacdonaldSpecialization_bot v v)
  have hMb : evalRho v (M b : Laurent ℂ 1) = 1 := by
    rw [(hM b).unique (isMacdonaldSpecialization_variableSum v v hb),
      FurtherTheory.OneBoxMacdonald.evalRho_variableSum, ← ha]
    have := v.ne_zero
    simp [Finset.sum_range_succ]
    field_simp
    ring
  obtain ⟨e, he⟩ := exists_matrix_equiv_two hob h
  have ho := (refinedSMatrix_vacuum hM (Or.inr hz) 1 (o := ⟨⊥, h0⟩) rfl ⟨⊥, h0⟩).1
  have hbo := refinedSMatrix_vacuum hM (Or.inr hz) 1 (o := ⟨⊥, h0⟩) rfl b
  have hT := refinedTMatrix_vacuum hM (Or.inr hz) 1 (o := ⟨⊥, h0⟩) rfl b
  have hT' : refinedTMatrix hM (Or.inr hz) 1 ⟨⊥, h0⟩ b = 0 := Matrix.diagonal_apply_ne _ hob
  obtain ⟨hSb, hTb⟩ := refinedMatrices_two hM hz 1 hb
  have hr0 := v.ne_zero
  have hw : ((z : ℂ) * v) ^ 2 = -1 := by
    rw [mul_pow, ← hr, ← hz, Units.val_pow_eq_pow_val]
  rw [hMo, map_one, Units.val_one, one_mul] at ho
  rw [hMb, Units.val_one, one_mul] at hbo
  rw [Units.val_one] at hT
  rw [Units.val_one, one_mul, ha, one_mul, show (v : ℂ) * v + ((v : ℂ) * v)⁻¹ = -1 by
    field_simp at ha ⊢
    linear_combination ((v : ℂ) ^ 2 + v + 1) * ha] at hSb
  rw [Units.val_one, one_mul] at hTb
  refine ⟨⟨⊥, h0⟩, b, z * v, rfl, existsUnique_card_eq_one.unique hb (by decide), h, hw, ho, hbo.2,
    hbo.1, hSb, hT.1, hTb, e.injective ?_⟩
  have eS : e (refinedSMatrix hM (Or.inr hz) 1) = !![1, 1; 1, -1] := by
    rw [he, ho, hbo.1, hbo.2, hSb]
  have eT : e (refinedTMatrix hM (Or.inr hz) 1) = !![1, 0; 0, (z : ℂ) * v] := by
    rw [he, hT.1, hT.2 hob.symm, hT', hTb]
  have hsmul : ∀ (c : ℂ) A, e (c • A) = c • e A := fun c A => by
    rw [he, he, Matrix.smul_of]
    simp
  rw [map_pow, map_mul, hsmul, map_pow, eS, eT]
  generalize (z : ℂ) * v = i at hw ⊢
  ext a c
  fin_cases a <;> fin_cases c <;> simp [pow_succ]
  · linear_combination -hw
  · linear_combination i * hw
  · linear_combination hw
  · linear_combination -(i + 2) * hw

/-- **`SU(2)` at level one with `t = q`**: the trefoil of one box has the invariant `-1`. -/
theorem exists_isRefinedKnotInvariant_level_one :
    ∃ z : ℂˣ, ∀ x, IsRefinedKnotInvariant 1 1 1 z box 2 3 x ↔ x = -1 := by
  obtain ⟨z, hζ, hL, -⟩ := exists_isRefinedLevel_one odd_one
  refine ⟨z, fun x => (isRefinedKnotInvariant_trefoil hL rfl hζ le_rfl x).trans ?_⟩
  have h1 := add_inv_eq_one hL rfl hζ
  have h2 := root_mul_sq hL rfl hζ
  have h6 : (z : ℂ) ^ 6 = ((z ^ (1 + 1) : ℂˣ) : ℂ) ^ 3 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
  rw [pow_one] at h1 h2 ⊢
  rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum, h6]
  generalize ((z ^ (1 + 1) : ℂˣ)) = r at h1 h2 ⊢
  have hr0 := r.ne_zero
  have e1 : (r : ℂ)⁻¹ * (1 + r ^ 2) = 1 := by
    field_simp at h1 ⊢
    linear_combination h1
  have e3 : ((r : ℂ) ^ 2) ^ 3 = 1 := by linear_combination ((r : ℂ) ^ 3 - 1) * h2
  refine Eq.congr_right ?_
  norm_num [Finset.sum_range_succ, zpow_ofNat, zpow_neg]
  rw [e1, mul_one, ← mul_inv (((r : ℂ) ^ 2) ^ 2), ← pow_succ, e3]
  linear_combination h2

/-- **`SU(2)` at level two with `t = q`**, where the weights of `GL_2` have no operator `T`: the
trefoil of one box has the invariant `q - 1`, and the normalised one is `q^(3/2)`. -/
theorem isRefinedKnotInvariant_level_two (hζ : IsPrimitiveRoot (z ^ 2) 8) (x : ℂ) :
    (z ^ (1 + 1)) ^ ((2 + 1 * (1 + 1)) * (2 + 1)) ≠ 1 ∧
      (IsRefinedKnotInvariant 1 2 1 z box 2 3 x ↔ x = (z : ℂ) ^ 4 - 1) ∧
      (IsReducedKnotInvariant 1 2 1 z box 2 3 x ↔ x = (z : ℂ) ^ 6) := by
  have hL := isRefinedLevel_of_isPrimitiveRoot (n := 1) (k := 2) (β := 1) (z := z)
    two_pos one_pos hζ
  have h8 : ((z : ℂ) ^ 4) ^ 2 = -1 := by
    have h := ((IsPrimitiveRoot.coe_units_iff.2 hζ).pow (by norm_num)
      (show 8 = 4 * 2 from rfl)).eq_neg_one_of_two_right
    rw [← h]
    push_cast
    ring
  have hsum : (((z : ℂ) ^ 4) ^ 3)⁻¹ * (((z : ℂ) ^ 4) ^ 2)⁻¹ +
      (((z : ℂ) ^ 4) ^ 2)⁻¹ * ((z : ℂ) ^ 4)⁻¹ - (((z : ℂ) ^ 4) ^ 2)⁻¹ = 1 := by
    have h0 : (z : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 z.ne_zero
    generalize (z : ℂ) ^ 4 = q at h8 h0 ⊢
    field_simp
    linear_combination (1 - q ^ 3) * h8
  have e2 : ((z ^ (1 + 1) : ℂˣ) : ℂ) ^ 2 = (z : ℂ) ^ 4 := by push_cast; ring
  have e1 : (((z ^ (1 + 1)) ^ 1 : ℂˣ) : ℂ) ^ 2 = (z : ℂ) ^ 4 := by push_cast; ring
  have h := (isReducedKnotInvariant_twoStrands hL rfl hζ le_rfl x).1
  have h' := isRefinedKnotInvariant_trefoil hL rfl hζ le_rfl x
  have hρ : (z : ℂ) ^ 6 * evalRho (z ^ 2) (variableSum ℂ 1) = (z : ℂ) ^ 4 - 1 := by
    rw [FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
    simp [Finset.sum_range_succ]
    field_simp
    linear_combination h8
  simp only [e1, e2] at h h'
  norm_num [hsum] at h h'
  refine ⟨fun h1 => ?_, hρ ▸ h', h⟩
  have h2 := congrArg Units.val h1
  push_cast at h2
  have h3 : ((z : ℂ) ^ 4) ^ 2 * (((z : ℂ) ^ 4) ^ 2) ^ 2 = 1 := by rw [← h2]; ring
  rw [h8] at h3
  norm_num at h3

/-- **The knot `(2, 5)` of one box for `SU(2)`** has at every level the sum of six powers of
`q^(1/4)` that Aganagic and Shakirov find, where `i` is `q^((k + 2β)/4)`. -/
theorem isRefinedKnotInvariant_two_five_two (hk : 0 < k) (hβ : 0 < β)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (k + β * (1 + 1)))) (x : ℂ) :
    let i := (z : ℂ) ^ (k + 2 * β)
    i ^ 2 = -1 ∧ (IsRefinedKnotInvariant 1 k β z box 2 5 x ↔
      x = i * ((z : ℂ) ^ (7 * k - 10 : ℤ) - (z : ℂ) ^ (5 * k - 10 : ℤ) -
        (z : ℂ) ^ (5 * k - 6 : ℤ) + (z : ℂ) ^ (3 * k - 2 : ℤ) + (z : ℂ) ^ (k - 6 : ℤ) -
          (z : ℂ) ^ (-k - 2 : ℤ))) := by
  intro i
  have hL := isRefinedLevel_of_isPrimitiveRoot (n := 1) hk hβ hζ
  have hi : i ^ 2 = -1 := by
    have h := ((IsPrimitiveRoot.coe_units_iff.2 hζ).pow (Nat.mul_pos two_pos (by omega))
      (mul_comm _ _)).eq_neg_one_of_two_right
    rw [← h]
    push_cast
    ring
  refine ⟨hi, (isRefinedKnotInvariant_two_five hL rfl hζ le_rfl x).trans (Eq.congr_right ?_)⟩
  have hz0 := z.ne_zero
  have hV0 : (z : ℂ) ^ (2 * β) ≠ 0 := pow_ne_zero _ hz0
  have hi0 : i ≠ 0 := pow_ne_zero _ hz0
  have hzk : (z : ℂ) ^ k = i / (z : ℂ) ^ (2 * β) := by
    rw [eq_div_iff hV0, ← pow_add]
  have h1 : ∀ a b : ℕ, (z : ℂ) ^ (a * k - b : ℤ) = (i / (z : ℂ) ^ (2 * β)) ^ a / (z : ℂ) ^ b :=
    fun a b => by
      rw [zpow_sub₀ hz0, zpow_natCast, ← hzk, mul_comm, zpow_mul, zpow_natCast, zpow_natCast]
  have h2 : (z : ℂ) ^ (-k - 2 : ℤ) = (i / (z : ℂ) ^ (2 * β))⁻¹ / (z : ℂ) ^ 2 := by
    rw [zpow_sub₀ hz0, zpow_neg, zpow_natCast, hzk]
    rfl
  have e7 := h1 7 10
  have e5 := h1 5 10
  have e5' := h1 5 6
  have e3 := h1 3 2
  have e1 := h1 1 6
  norm_num at e7 e5 e5' e3 e1
  have hv : (((z ^ (1 + 1)) ^ β : ℂˣ) : ℂ) = (z : ℂ) ^ (2 * β) := by
    push_cast
    rw [pow_mul]
  rw [e7, e5, e5', e3, e1, h2, FurtherTheory.OneBoxMacdonald.evalRho_variableSum]
  simp only [Units.val_zpow_eq_zpow_val, hv]
  push_cast
  generalize (z : ℂ) ^ (2 * β) = V at hV0 ⊢
  norm_num [Finset.sum_range_succ, zpow_neg]
  field_simp
  rw [hi]
  ring

/-- **For `SU(2)` with `t = q`** the normalised invariants of the trefoil and of the knot `(2, 5)`
are their Jones polynomials, times the factor `(-q^(3/4))^(-ml)` of the framing. -/
theorem isReducedKnotInvariant_jones (hk : 0 < k)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (k + 1 * (1 + 1)))) (x : ℂ) :
    let q := (z : ℂ) ^ 4
    (IsReducedKnotInvariant 1 k 1 z box 2 3 x ↔
      x = (-(z : ℂ) ^ 3)⁻¹ ^ (2 * 3) * (q + q ^ 3 - q ^ 4)) ∧
    (IsReducedKnotInvariant 1 k 1 z box 2 5 x ↔
      x = (-(z : ℂ) ^ 3)⁻¹ ^ (2 * 5) * (q ^ 2 + q ^ 4 - q ^ 5 + q ^ 6 - q ^ 7)) := by
  intro q
  have h := isReducedKnotInvariant_twoStrands
    (isRefinedLevel_of_isPrimitiveRoot (n := 1) hk one_pos hζ) rfl hζ le_rfl x
  have hz0 := z.ne_zero
  refine ⟨h.1.trans (Eq.congr_right ?_), h.2.trans (Eq.congr_right ?_)⟩
  · norm_num [zpow_neg, zpow_ofNat, q]
    field_simp
  · norm_num [zpow_neg, zpow_ofNat, q]
    field_simp
    ring

end DAHA.TypeA.RefinedChernSimonsSanity

end
