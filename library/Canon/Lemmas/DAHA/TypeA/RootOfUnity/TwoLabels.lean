/-
The theory of `SU(2)` at level one, which has two labels.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.ChargePoints
import Canon.Lemmas.FurtherTheory.OneBoxMacdonald
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Two labels

The Macdonald polynomials of one box and with a full column, and the matrices of the levels
`(2, 1, β)`, whose only labels are the empty diagram and one box.

## Main results

* `DAHA.TypeA.isMacdonaldSpecialization_variableSum`: the polynomial of one box.
* `DAHA.TypeA.IsMacdonaldSpecialization.fullPower_mul`: a full column multiplies by all variables.
* `DAHA.TypeA.exists_isRefinedLevel_one`: the levels `(2, 1, β)` for odd `β`.
* `DAHA.TypeA.exists_two_matrices`: `S` and `T` for `(2, 1, 1)`.
-/

noncomputable section

open MvPolynomial

namespace DAHA.TypeA

variable {n : ℕ} {r v : ℂˣ}

/-- The specialised Macdonald polynomial of one box is the sum of the variables. -/
theorem isMacdonaldSpecialization_variableSum (r v : ℂˣ) {μ : YoungDiagram} (hμ : μ.card = 1) :
    IsMacdonaldSpecialization r v μ (variableSum ℂ n) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variable_units
  refine ⟨R, V, _, hR, hV,
    (FurtherTheory.OneBoxMacdonald.isMacdonaldPolynomial_iff (R ^ 2) V hμ _).2 rfl, fun a => ?_⟩
  have h : ∀ {K : Type} [Field K], (variableSum K n).coeff a =
      ((∑ j : Fin (n + 1), if eps j = a then 1 else 0 : ℤ) : K) := fun {K} _ => by
    classical
    simp [variableSum, mon, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]
  rw [h, h]
  simpa using isRationalValue_algebraMap ![(r : ℂ), (v : ℂ)]
    ((∑ j : Fin (n + 1), if eps j = a then 1 else 0 : ℤ) : MvPolynomial (Fin 2) ℚ)

/-- A full column multiplies a Macdonald polynomial by the product of all variables. -/
theorem IsMacdonaldSpecialization.fullPower_mul {μ ν : YoungDiagram}
    (hν : ∀ j : Fin (n + 1), ν.rowLen j = μ.rowLen j + 1) (hν' : ν.colLen 0 ≤ n + 1)
    {P : Laurent ℂ n} (hP : IsMacdonaldSpecialization r v μ P) :
    IsMacdonaldSpecialization r v ν ((fullPower ℂ n 1 : Laurent ℂ n) * P) := by
  obtain ⟨R, V, G, hR, hV, hG, hval⟩ := hP
  have hgen := independentParameters_sq_variables hR hV
  refine ⟨R, V, leadingProd _ n (n + 1) * G, hR, hV, isMacdonaldPolynomial_of_eigen hgen hν'
    (fun i => by rw [map_mul, hG.symmetric, simpleSwap_leadingProd_all]) ?_ ?_, fun a => ?_⟩
  · have hpe : partitionExponent n ν = (fun _ => (1 : ℤ)) + partitionExponent n μ := by
      funext j
      simp [partitionExponent, hν, add_comm]
    rw [leadingProd_all_eq_mon, hpe, mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul, hG.monic]
  · rw [macdonaldOperator_leadingProd_mul, hG.eigen, mul_smul_comm, smul_smul,
      macdonaldEigenvalue, macdonaldEigenvalue, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hν, ← Units.val_mul, ← mul_assoc, ← pow_succ']
  · have h : a = (fun _ => (1 : ℤ)) + (a - fun _ => 1) := by abel
    rw [leadingProd_all_eq_mon, coe_fullPower, h, mon, mon, AddMonoidAlgebra.coeff_single_mul_add,
      AddMonoidAlgebra.coeff_single_mul_add, one_mul, one_mul]
    exact hval _

/-- For odd `β` the level `(2, 1, β)` has a compatible root `z²`, where `z²` is primitive of order
`2(1 + 2β)`. -/
theorem exists_isRefinedLevel_one {β : ℕ} (hβ : Odd β) : ∃ z : ℂˣ,
    IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + β * (1 + 1))) ∧
      IsRefinedLevel 1 1 β (z ^ (1 + 1)) ((z ^ (1 + 1)) ^ β) ∧
      (z ^ (1 + 1)) ^ ((1 + β * (1 + 1)) * (1 + β)) = 1 := by
  have hM0 : 2 * ((1 + 1) * (1 + β * (1 + 1))) ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ hM0
  set z : ℂˣ := (hζ.isUnit hM0).unit
  have hz : IsPrimitiveRoot z (2 * ((1 + 1) * (1 + β * (1 + 1)))) :=
    IsPrimitiveRoot.coe_units_iff.1 hζ
  have hr : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + β * (1 + 1))) :=
    hz.pow (Nat.pos_of_ne_zero hM0) rfl
  obtain ⟨j, rfl⟩ := hβ
  refine ⟨z, hr, ⟨one_pos, by omega, ?_, rfl⟩, ?_⟩
  · exact (IsPrimitiveRoot.coe_units_iff.2 hr).pow (by positivity) rfl
  · rw [show (1 + (2 * j + 1) * (1 + 1)) * (1 + (2 * j + 1)) =
      (1 + 1) * (1 + (2 * j + 1) * (1 + 1)) * (j + 1) by ring, pow_mul, hr.pow_eq_one, one_pow]

/-- Matrices whose index takes two values are matrices of size two. -/
theorem exists_matrix_equiv_two {B : Type*} [Fintype B] [DecidableEq B] {o b : B} (hob : o ≠ b)
    (h : ∀ i, i = o ∨ i = b) : ∃ e : Matrix B B ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ,
      ∀ A, e A = !![A o o, A o b; A b o, A b b] := by
  let f : Fin 2 ≃ B := Equiv.ofBijective ![o, b] ⟨fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [hob.symm], fun i => by
    rcases h i with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  refine ⟨(Matrix.reindexAlgEquiv ℂ ℂ f.symm).toRingEquiv, fun A => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The cell of a diagram with one box. -/
theorem mem_iff_of_card_eq_one {μ : YoungDiagram} (hμ : μ.card = 1) (d : ℕ × ℕ) :
    d ∈ μ ↔ d = (0, 0) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hμ
  have hcell : ∀ d, d ∈ μ ↔ d = c := fun d => by
    rw [← YoungDiagram.mem_cells, hc, Finset.mem_singleton]
  rw [hcell, (hcell _).1 (μ.up_left_mem (Nat.zero_le c.1) (Nat.zero_le c.2) ((hcell _).2 rfl))]

/-- There is one diagram with one box. -/
theorem existsUnique_card_eq_one : ∃! μ : YoungDiagram, μ.card = 1 :=
  ⟨⟨{(0, 0)}, fun a b hab h => by
    have h0 : a = (0, 0) := by simpa using h
    have h1 : b ≤ (0, 0) := h0 ▸ hab
    simpa using Prod.ext (Nat.le_zero.1 h1.1) (Nat.le_zero.1 h1.2)⟩, rfl, fun μ hμ =>
      YoungDiagram.ext (Finset.ext fun d => by
        rw [YoungDiagram.mem_cells, mem_iff_of_card_eq_one hμ, Finset.mem_singleton])⟩

/-- The rows of a diagram with one box. -/
theorem rowLen_of_card_eq_one {μ : YoungDiagram} (hμ : μ.card = 1) (j : ℕ) :
    μ.rowLen j = if j = 0 then 1 else 0 := by
  have h := mem_iff_of_card_eq_one hμ
  split_ifs with hj
  · subst hj
    refine le_antisymm (not_lt.1 fun h' => ?_) (YoungDiagram.mem_iff_lt_rowLen.1 ((h _).2 rfl))
    simpa using (h _).1 (YoungDiagram.mem_iff_lt_rowLen.2 h')
  · refine Nat.eq_zero_of_not_pos fun h' => hj ?_
    simpa using (h _).1 (YoungDiagram.mem_iff_lt_rowLen.2 h')

/-- The columns of a diagram with one box. -/
theorem colLen_of_card_eq_one {μ : YoungDiagram} (hμ : μ.card = 1) : μ.colLen 0 ≤ 1 :=
  not_lt.1 fun h => by
    simpa using (mem_iff_of_card_eq_one hμ _).1 (YoungDiagram.mem_iff_lt_colLen.2 h)

/-- The labels with at most one row and one column are the empty diagram and one box. -/
theorem exists_two_labels {B : Finset YoungDiagram}
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ 1 ∧ i.rowLen 0 ≤ 1) {o : B} (ho : o.1 = ⊥) :
    ∃ b : B, b.1.card = 1 ∧ o ≠ b ∧ ∀ i, i = o ∨ i = b := by
  obtain ⟨c, hc1, -⟩ := existsUnique_card_eq_one
  have hc := mem_iff_of_card_eq_one hc1
  have hcell : ∀ i : B, ∀ d ∈ i.1, d = (0, 0) := fun i d hd => by
    have h := (hB i).1 i.2
    have h1 := YoungDiagram.mem_iff_lt_colLen.1 (i.1.up_left_mem le_rfl (Nat.zero_le _) hd)
    have h2 := YoungDiagram.mem_iff_lt_rowLen.1 (i.1.up_left_mem (Nat.zero_le _) le_rfl hd)
    exact Prod.ext (by omega) (by omega)
  have hcB : c ∈ B := (hB c).2 ⟨not_lt.1 fun h => by
    simpa using (hc _).1 (YoungDiagram.mem_iff_lt_colLen.2 h), not_lt.1 fun h => by
    simpa using (hc _).1 (YoungDiagram.mem_iff_lt_rowLen.2 h)⟩
  refine ⟨⟨c, hcB⟩, hc1, fun h => ?_, fun i => ?_⟩
  · have h1 : (0, 0) ∈ o.1 := h ▸ (hc _).2 rfl
    exact YoungDiagram.notMem_bot _ (ho ▸ h1)
  · by_cases h : (0, 0) ∈ i.1
    · exact Or.inr (Subtype.ext (YoungDiagram.ext (Finset.ext fun d => ⟨fun hd =>
        (hc d).2 (hcell i d hd), fun hd => (hc d).1 hd ▸ h⟩)))
    · exact Or.inl (Subtype.ext (ho ▸ YoungDiagram.ext (Finset.ext fun d => ⟨fun hd =>
        absurd (hcell i d hd ▸ hd) h, fun hd => absurd hd (YoungDiagram.notMem_bot d)⟩)))

section Values

variable {β : ℕ} {z : ℂˣ} {B : Finset YoungDiagram} {M : B → symmetricLaurent ℂ 1}

/-- At the level `(2, 1, β)` one has `q^(1/2) t = -1`. -/
theorem root_mul_sq (hL : IsRefinedLevel 1 1 β r v) (hz : z ^ (1 + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + β * (1 + 1)))) : (r : ℂ) * v ^ 2 = -1 := by
  have h := IsPrimitiveRoot.coe_units_iff.2 (hz ▸ hζ : IsPrimitiveRoot r _)
  have h2 : ((r : ℂ) * v ^ 2) ^ 2 = 1 := by
    rw [hL.root_eq, ← h.pow_eq_one, Units.val_pow_eq_pow_val]
    ring
  refine (sq_eq_one_iff.1 h2).resolve_left fun h1 => ?_
  refine h.pow_ne_one_of_pos_of_lt (l := 1 + β * 2) (by omega) (by omega) ?_
  rw [← h1, hL.root_eq, Units.val_pow_eq_pow_val]
  ring

/-- At the level `(2, 1, 1)` one has `t^(1/2) + t^(-1/2) = 1`. -/
theorem add_inv_eq_one (hL : IsRefinedLevel 1 1 1 r v) (hz : z ^ (1 + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + 1 * (1 + 1)))) : (v : ℂ) + (v : ℂ)⁻¹ = 1 := by
  have hr := root_mul_sq hL hz hζ
  have hv : v = r := hL.root_eq.trans (pow_one r)
  have hp := IsPrimitiveRoot.coe_units_iff.2 (hz ▸ hζ : IsPrimitiveRoot r _)
  have h1 : (r : ℂ) + 1 ≠ 0 := fun h => by
    have := hp.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
    rw [eq_neg_of_add_eq_zero_left h] at this
    norm_num at this
  have h2 : ((r : ℂ) + 1) * (r ^ 2 - r + 1) = 0 := by
    rw [hv] at hr
    linear_combination hr
  rw [hv]
  field_simp
  linear_combination (mul_eq_zero.1 h2).resolve_left h1

/-- The matrix `S` of `SU(2)` at level one, before its index is raised. -/
theorem exists_two_values (hL : IsRefinedLevel 1 1 β r v) (hz : z ^ (1 + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + β * (1 + 1))))
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ 1))
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ 1 ∧ i.rowLen 0 ≤ 1) {o : B} (ho : o.1 = ⊥)
    {f : B → ℂ} {S : B → B → ℂ}
    (hf : ∀ i, f i = evalPoint (fun j : Fin (1 + 1) => r ^ (2 * (⊥ : YoungDiagram).rowLen j) *
      v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * (⊥ : YoungDiagram).card)) (M i : Laurent ℂ 1))
    (hS : ∀ i j, S i j = f i * evalPoint (fun j : Fin (1 + 1) => r ^ (2 * i.1.rowLen j) *
      v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * i.1.card)) (M j : Laurent ℂ 1)) :
    ∃ b : B, b.1.card = 1 ∧ o ≠ b ∧ (∀ i, i = o ∨ i = b) ∧ f o = 1 ∧ f b = v + (v : ℂ)⁻¹ ∧
      S o o = 1 ∧ S o b = v + (v : ℂ)⁻¹ ∧ S b o = v + (v : ℂ)⁻¹ ∧
      S b b = -(v + (v : ℂ)⁻¹) ^ 2 := by
  obtain ⟨b, hb, hob, h⟩ := exists_two_labels hB ho
  have : NeZero (1 + β * (1 + 1)) := ⟨by omega⟩
  have hMo : (M o : Laurent ℂ 1) = 1 := by
    obtain ⟨Q, hQ, -, h1, -⟩ := exists_isMacdonaldSpecialization hL (μ := ⊥)
      (by rw [colLen_bot]; exact Nat.zero_le _) (by rw [rowLen_bot]; exact Nat.zero_le _)
    exact ((ho ▸ hM o).unique hQ).trans (h1 rfl)
  have hMb : (M b : Laurent ℂ 1) = variableSum ℂ 1 :=
    (hM b).unique (isMacdonaldSpecialization_variableSum r v hb)
  have hr := root_mul_sq hL hz hζ
  have hz' : (z : ℂ) ^ 2 = r := by rw [← hz, Units.val_pow_eq_pow_val]
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  have hv := v.ne_zero
  have hrz := r.ne_zero
  have e1 : f b = v + (v : ℂ)⁻¹ := by
    rw [hf, hMb, variableSum, map_sum, Fin.sum_univ_two, evalPoint_mon_eps, evalPoint_mon_eps]
    simp [rowLen_bot, h0]
  have e0 : f o = 1 := by rw [hf, hMo, map_one]
  refine ⟨b, hb, hob, h, e0, e1, ?_, ?_, ?_, ?_⟩
  · rw [hS, e0, hMo, map_one, one_mul]
  · rw [hS, e0, one_mul, ← e1, hf, ho]
  · rw [hS, hMo, map_one, mul_one, e1]
  · rw [hS, hMb, variableSum, map_sum, Fin.sum_univ_two, evalPoint_mon_eps, evalPoint_mon_eps, e1]
    simp [rowLen_of_card_eq_one hb, hb, hz']
    field_simp
    linear_combination ((v : ℂ) ^ 2 + 1) * (r + 1) * hr

open Classical in
/-- **The matrices of `SU(2)` at level one with `t = q`**, in terms of a square root `w` of `-1`. -/
theorem exists_two_matrices (hL : IsRefinedLevel 1 1 1 r v) (hz : z ^ (1 + 1) = r)
    (hζ : IsPrimitiveRoot (z ^ 2) ((1 + 1) * (1 + 1 * (1 + 1))))
    (hM : ∀ i : B, IsMacdonaldSpecialization r v i (M i : Laurent ℂ 1))
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ 1 ∧ i.rowLen 0 ≤ 1) {o : B} (ho : o.1 = ⊥)
    {f : B → ℂ} {S T : (Matrix B B ℂ)ˣ}
    (hf : ∀ i, f i = evalPoint (fun j : Fin (1 + 1) => r ^ (2 * (⊥ : YoungDiagram).rowLen j) *
      v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * (⊥ : YoungDiagram).card)) (M i : Laurent ℂ 1))
    (hS : ∀ i j, S.val i j = f i * evalPoint (fun j : Fin (1 + 1) => r ^ (2 * i.1.rowLen j) *
      v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * i.1.card)) (M j : Laurent ℂ 1) /
        macdonaldNormRatio 1 1 (r ^ 2) i)
    (hT : T.val = Matrix.diagonal fun i => ((1 * r ^ (∑ j : Fin (1 + 1), i.1.rowLen j ^ 2) *
      v ^ (∑ j : Fin (1 + 1), (((1 : ℕ) : ℤ) - 2 * j) * i.1.rowLen j) /
        z ^ i.1.card ^ 2 : ℂˣ) : ℂ)) :
    ∃ (b : B) (e : Matrix B B ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ), b.1.card = 1 ∧
      (∀ A, e A = !![A o o, A o b; A b o, A b b]) ∧ w ^ 2 = -1 ∧
      e S = !![1, 1; 1, -1] ∧ e S⁻¹.val = !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] ∧
      e T = !![1, 0; 0, w] ∧ e T⁻¹.val = !![1, 0; 0, -w] ∧
      ∀ D : B → ℂ, (∀ i, D i = evalPoint (fun j : Fin (1 + 1) => r ^ (2 * i.1.rowLen j) *
        v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * i.1.card)) (M b : Laurent ℂ 1)) →
        ∀ O, ((∀ i j, (S.val * O) i j = D i * S.val i j) → e O = !![0, 1; 1, 0]) ∧
          ((∀ i j, (O * S.val) i j = D i * S.val i j) → e O = !![1, 0; 0, -1]) := by
  obtain ⟨b, hb, hob, h, f1, f2, s1, s2, s3, s4⟩ := exists_two_values hL hz hζ hM hB ho hf
    (S := fun i j => f i * evalPoint (fun j : Fin (1 + 1) => r ^ (2 * i.1.rowLen j) *
      v ^ (((1 : ℕ) : ℤ) - 2 * j) / z ^ (2 * i.1.card)) (M j : Laurent ℂ 1)) fun _ _ => rfl
  obtain ⟨e, he⟩ := exists_matrix_equiv_two hob h
  have hr := root_mul_sq hL hz hζ
  have hv : v = r := hL.root_eq.trans (pow_one r)
  have hr0 := r.ne_zero
  have hz' : (z : ℂ) ^ 2 = r := by rw [← hz, Units.val_pow_eq_pow_val]
  have hp := IsPrimitiveRoot.coe_units_iff.2 (hz ▸ hζ : IsPrimitiveRoot r _)
  have ha := add_inv_eq_one hL hz hζ
  have hq : ∀ l : ℕ, 0 < l → l < 3 → (1 : ℂ) - r ^ (2 * l) ≠ 0 := fun l h0 h3 =>
    sub_ne_zero.2 (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)).symm
  have hg : ∀ i : B, macdonaldNormRatio 1 1 (r ^ 2) i.1 = (1 : ℂ) := fun i => by
    have hrow : i.1.rowLen 0 ≤ 1 ∧ i.1.rowLen 1 = 0 := by
      rcases h i with rfl | rfl
      · simp [ho, rowLen_bot]
      · simp [rowLen_of_card_eq_one hb]
    rw [macdonaldNormRatio, Fin.prod_univ_two, show Finset.Ioi (0 : Fin (1 + 1)) = {1} from rfl,
      show Finset.Ioi (1 : Fin (1 + 1)) = ∅ from rfl, Finset.prod_singleton, Finset.prod_empty,
      mul_one, Finset.range_one, Finset.prod_singleton]
    have e1 : ((r ^ 2) ^ ((i.1.rowLen 0 : ℤ) + 1) : ℂˣ) = r ^ (2 * (i.1.rowLen 0 + 1)) := by
      rw [pow_mul]
      norm_cast
    simpa [hrow.2, e1] using And.intro (hq (i.1.rowLen 0 + 1) (by omega) (by omega)) (hq 1 one_pos
      (by omega))
  have hS' : e S = !![1, 1; 1, -1] := by
    rw [he, hS, hS, hS, hS, hg, hg, div_one, div_one, div_one, div_one, s1, s2, s3, s4, ha, one_pow]
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  have hT' : e T = !![1, 0; 0, (z : ℂ) * v] := by
    rw [he, hT, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ hob,
      Matrix.diagonal_apply_ne _ hob.symm, ho, hb]
    simp [rowLen_bot, h0, rowLen_of_card_eq_one hb]
    rw [← hz']
    field_simp
  have hw : ((z : ℂ) * v) ^ 2 = -1 := by rw [mul_pow, hz', hr]
  have hinv : ∀ (U : (Matrix B B ℂ)ˣ) (X : Matrix (Fin 2) (Fin 2) ℂ), e U * X = 1 →
      e U⁻¹.val = X := fun U X hX => by
    have h1 : e U⁻¹.val * e U = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    rw [← mul_one (e U⁻¹.val), ← hX, ← mul_assoc, h1, one_mul]
  have eS : e S⁻¹.val = !![2⁻¹, 2⁻¹; 2⁻¹, -2⁻¹] := hinv S _ (by
    rw [hS', Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num)
  refine ⟨b, e, z * v, hb, he, hw, hS', eS, hT', hinv T _ ?_, fun D hD O => ?_⟩
  · rw [hT', Matrix.mul_fin_two, Matrix.one_fin_two,
      show (0 : ℂ) * 0 + z * v * -(z * v) = 1 by linear_combination -hw]
    norm_num
  · have hDo : D o = 1 := by rw [hD, ← ha, ← s2, f1, one_mul]
    have hDb : D b = -1 := by rw [hD, ← one_mul (evalPoint _ _), ← ha, ← f2, s4, f2, ha, one_pow]
    have hs := (he S).symm.trans hS'
    have key : ∀ A : Matrix B B ℂ, (∀ i j, A i j = D i * S.val i j) → e A = !![1, 1; -1, 1] :=
      fun A hA => by
        rw [he, hA, hA, hA, hA, hDo, hDb]
        simp at hs
        simp [hs]
    constructor
    · intro hO
      rw [← one_mul (e O), ← map_one e, ← Units.inv_mul S, map_mul, mul_assoc, ← map_mul, key _ hO,
        eS, Matrix.mul_fin_two]
      norm_num
    · intro hO
      rw [← mul_one (e O), ← map_one e, ← Units.mul_inv S, map_mul, ← mul_assoc, ← map_mul,
        key _ hO, eS, Matrix.mul_fin_two]
      norm_num

end Values

end DAHA.TypeA

end
