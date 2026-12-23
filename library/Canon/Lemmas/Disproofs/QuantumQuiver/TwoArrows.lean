/-
The exchange relations of two arrows from a line to a plane, and the trace of a loop.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeEntries
import Mathlib.Analysis.Complex.Basic

/-!
# Two arrows from a line to a plane

The quantum differential operators of two arrows `x`, `y` from a line to a plane, with reverses `D`,
`E`, satisfy relations by which every product can be ordered.  By these the trace
`s = x₀ E₀ + x₁ E₁` of the loop made of `x` and the reverse of `y` is a combination, with
coefficients on the left, of the entries of `(1 + c E y) (1 + c D x) - 1`, where `c = q - q⁻¹`; and
at a root of unity of odd order `ℓ` the sum `x₀ ^ ℓ E₀ ^ ℓ + x₁ ^ ℓ E₁ ^ ℓ` is a left multiple of
`s`.

## Main results

* `Disproofs.QuantumQuiver.braid_parallel`, `braid_opposite`: the braided exchange on entries.
* `Disproofs.QuantumQuiver.linePlaneRelations_of_pairs`: the relations.
* `Disproofs.QuantumQuiver.LinePlaneRelations.trace_eq`,
  `LinePlaneRelations.exists_sum_pow_eq`: the two statements on `s`.
-/

noncomputable section

open QuantumGroup QuiverFrobenius Matrix
open scoped Kronecker

namespace Disproofs.QuantumQuiver

section Entries

variable {k V : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] [DecidableEq V]
  {d : V → ℕ} {v w : V}

/-- The entries of the braided exchange between two parallel matrices. -/
theorem braid_parallel (hvw : v ≠ w) {P P' : Matrix (Fin (d v)) (Fin (d w)) B}
    (h : IsBraidPair q d P P') (i j : Fin (d v)) (a b : Fin (d w)) :
    glRDiag q i j • (P' j b * P i a) + glROff q i j • (P' i b * P j a) =
      glRDiag q⁻¹ a b • (P i a * P' j b) + glROff q⁻¹ b a • (P i b * P' j a) := by
  have e := congrFun (congrFun h (i, j)) (a, b)
  rw [vertexRMatrix_self, vertexRMatrix_self, vertexRMatrix_ne _ _ hvw,
    vertexRMatrix_ne _ _ hvw.symm, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
    rMat_mul_apply, ← Matrix.mul_assoc, mul_rMat_apply] at e
  simpa only [legTwo_mul_legOne_apply, legOne_mul_legTwo_apply] using e

/-- The entries of the braided exchange between two opposite matrices. -/
theorem braid_opposite (hvw : v ≠ w) {P : Matrix (Fin (d v)) (Fin (d w)) B}
    {P' : Matrix (Fin (d w)) (Fin (d v)) B}
    (h : IsBraidPair q d P P') (i j : Fin (d v)) (p a : Fin (d w)) :
    glRDiag q⁻¹ i j • (P' p j * P i a) +
        (if i = j then ∑ e, glROff q⁻¹ i e • (P' p e * P e a) else 0) =
      glRDiag q a p • (P i a * P' p j) +
        if a = p then ∑ e, glROff q e a • (P i e * P' e j) else 0 := by
  have e := congrFun (congrFun h (i, p)) (a, j)
  rw [vertexRMatrix_self, vertexRMatrix_self, vertexRMatrix_ne _ _ hvw,
    vertexRMatrix_ne _ _ hvw.symm, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc] at e
  rwa [dx_apply, xd_apply] at e

end Entries

/-- The exchange relations of the coordinates of two arrows `x`, `y` from a line to a plane and of
their reverses `D`, `E`. -/
structure LinePlaneRelations {A : Type*} [Ring A] [Algebra ℂ A] (q : ℂˣ) (x y D E : Fin 2 → A) :
    Prop where
  xx : x 1 * x 0 = (q : ℂ)⁻¹ • (x 0 * x 1)
  EE : E 1 * E 0 = (q : ℂ) • (E 0 * E 1)
  Dx00 : D 0 * x 0 = (q : ℂ) ^ 2 • (x 0 * D 0) + ((q : ℂ) ^ 2 - 1) • (x 1 * D 1) + (q : ℂ) • 1
  Dx01 : D 0 * x 1 = (q : ℂ) • (x 1 * D 0)
  Dx10 : D 1 * x 0 = (q : ℂ) • (x 0 * D 1)
  Dx11 : D 1 * x 1 = (q : ℂ) ^ 2 • (x 1 * D 1) + (q : ℂ) • 1
  Ey00 : E 0 * y 0 = (q : ℂ) ^ 2 • (y 0 * E 0) + ((q : ℂ) ^ 2 - 1) • (y 1 * E 1) + (q : ℂ) • 1
  Ey01 : E 0 * y 1 = (q : ℂ) • (y 1 * E 0)
  Ey10 : E 1 * y 0 = (q : ℂ) • (y 0 * E 1)
  Ey11 : E 1 * y 1 = (q : ℂ) ^ 2 • (y 1 * E 1) + (q : ℂ) • 1
  yx00 : y 0 * x 0 = ((q : ℂ) ^ 2)⁻¹ • (x 0 * y 0)
  yx01 : y 0 * x 1 = (q : ℂ)⁻¹ • (x 1 * y 0)
  yx10 : y 1 * x 0 = (q : ℂ)⁻¹ • (x 0 * y 1) - (1 - ((q : ℂ) ^ 2)⁻¹) • (x 1 * y 0)
  yx11 : y 1 * x 1 = ((q : ℂ) ^ 2)⁻¹ • (x 1 * y 1)
  Ex00 : E 0 * x 0 = (q : ℂ) ^ 2 • (x 0 * E 0) + ((q : ℂ) ^ 2 - 1) • (x 1 * E 1)
  Ex01 : E 0 * x 1 = (q : ℂ) • (x 1 * E 0)
  Ex10 : E 1 * x 0 = (q : ℂ) • (x 0 * E 1)
  Ex11 : E 1 * x 1 = (q : ℂ) ^ 2 • (x 1 * E 1)
  ED00 : E 0 * D 0 = ((q : ℂ) ^ 2)⁻¹ • (D 0 * E 0)
  ED01 : E 0 * D 1 = (q : ℂ)⁻¹ • (D 1 * E 0) - (1 - ((q : ℂ) ^ 2)⁻¹) • (D 0 * E 1)
  ED10 : E 1 * D 0 = (q : ℂ)⁻¹ • (D 0 * E 1)
  ED11 : E 1 * D 1 = ((q : ℂ) ^ 2)⁻¹ • (D 1 * E 1)

section Exchange

variable {q : ℂˣ} {B : Type*} [Ring B] [Algebra ℂ B] {x y : Matrix (Fin 1) (Fin 2) B}
  {D E : Matrix (Fin 2) (Fin 1) B}

/-- The relations of two arrows from a line to a plane, read on entries. -/
theorem linePlaneRelations_of_pairs (hxD : IsEdgePair q x D) (hyE : IsEdgePair q y E)
    (hxy : IsBraidPair q (![1, 2] : Fin 2 → ℕ) (r := 0) (c := 1) (r' := 0) (c' := 1) x y)
    (hxE : IsBraidPair q (![1, 2] : Fin 2 → ℕ) (r := 0) (c := 1) (r' := 1) (c' := 0) x E)
    (hDE : IsBraidPair q (![1, 2] : Fin 2 → ℕ) (r := 1) (c := 0) (r' := 1) (c' := 0) D E) :
    LinePlaneRelations q (x 0) (y 0) (fun i => D i 0) fun i => E i 0 := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have h01 : (0 : Fin 2) ≠ 1 := by simp
  have yx : ∀ (i j : Fin 1) (a b : Fin 2),
      glRDiag q i j • (y j b * x i a) + glROff q i j • (y i b * x j a) =
        glRDiag q⁻¹ a b • (x i a * y j b) + glROff q⁻¹ b a • (x i b * y j a) :=
    braid_parallel h01 hxy
  have Ex : ∀ (i j : Fin 1) (p a : Fin 2), glRDiag q⁻¹ i j • (E p j * x i a) +
        (if i = j then ∑ e, glROff q⁻¹ i e • (E p e * x e a) else 0) =
      glRDiag q a p • (x i a * E p j) +
        if a = p then ∑ e, glROff q e a • (x i e * E e j) else 0 := braid_opposite h01 hxE
  have ED : ∀ (i j : Fin 2) (a b : Fin 1),
      glRDiag q i j • (E j b * D i a) + glROff q i j • (E i b * D j a) =
        glRDiag q⁻¹ a b • (D i a * E j b) + glROff q⁻¹ b a • (D i b * E j a) :=
    braid_parallel h01.symm hDE
  have Dx := hxD.dx_apply
  have Ey := hyE.dx_apply
  have xx := exch_same_row hxD.xx (0 : Fin 1) (a := (0 : Fin 2)) (b := 1) (by simp)
  have e1 : Finset.Iio (0 : Fin 1) = ∅ := by decide
  have e2 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have e3 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  simp only [Fin.forall_fin_two, Fin.forall_fin_one, glRDiag, glROff, Fin.sum_univ_two,
    Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, e1, e2, e3,
    Finset.sum_empty, smul_zero, add_zero, zero_ne_one, one_ne_zero, ↓reduceIte, lt_self_iff_false,
    zero_smul, one_smul, zero_lt_one, not_lt_zero, inv_inv, and_true, and_false] at yx Ex ED Dx Ey
  obtain ⟨⟨yx00, yx10⟩, yx01, yx11⟩ := yx
  obtain ⟨⟨Ex00, Ex01⟩, Ex10, Ex11⟩ := Ex
  obtain ⟨⟨ED00, ED10⟩, ED01, ED11⟩ := ED
  obtain ⟨⟨Dx00, Dx01⟩, Dx10, Dx11⟩ := Dx
  obtain ⟨⟨Ey00, Ey01⟩, Ey10, Ey11⟩ := Ey
  constructor
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(q : ℂ)⁻¹ • xx
  · exact exch_same_col hyE.dd (i := (0 : Fin 2)) (j := 1) (by simp) (0 : Fin 1)
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Dx00
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Dx01
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Dx10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Dx11
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ey00
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ey01
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ey10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ey11
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • yx00
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • yx01
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • yx10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • yx11
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ex00
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ex01
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ex10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ) • Ex11
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • ED00
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ED01 -
      ((q : ℂ) - (q : ℂ)⁻¹) • ED10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) ED10
  · linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (q : ℂ)⁻¹ • ED11

end Exchange

/-- A rule for a product, inside a longer product. -/
theorem mul_rule {A : Type*} [Ring A] {a b c : A} (h : a * b = c) (z : A) :
    a * (b * z) = c * z := by
  rw [← mul_assoc, h]

namespace LinePlaneRelations

variable {A : Type*} [Ring A] [Algebra ℂ A] {q : ℂˣ} {x y D E : Fin 2 → A}
  (h : LinePlaneRelations q x y D E)
include h

/-- **The trace of the loop `x`, `E` as a left combination of the entries of
`(1 + c E y) (1 + c D x) - 1`**, divided by `c = q - q⁻¹`. -/
theorem trace_eq : x 0 * E 0 + x 1 * E 1 =
    (q : ℂ) • ((x 0 * E 0 + x 1 * E 1) * ∑ j, (![1, ((q : ℂ) ^ 2)⁻¹] : Fin 2 → ℂ) j •
      (E j * y j + D j * x j + ((q : ℂ) - (q : ℂ)⁻¹) • (E j * (y 0 * D 0 + y 1 * D 1) * x j))) -
    (q : ℂ)⁻¹ • ∑ j, (![1, ((q : ℂ) ^ 2)⁻¹] : Fin 2 → ℂ) j • (E j * ∑ i, x i *
      (E i * y j + D i * x j + ((q : ℂ) - (q : ℂ)⁻¹) • (E i * (y 0 * D 0 + y 1 * D 1) * x j))) := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, mul_assoc,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, sub_mul, mul_sub, smul_add, smul_sub,
    h.Dx00, h.Dx01, h.Dx10, h.Dx11, mul_rule h.Dx00, mul_rule h.Dx01, mul_rule h.Dx10,
    mul_rule h.Dx11, h.Ey00, h.Ey01, h.Ey10, h.Ey11, mul_rule h.Ey00, mul_rule h.Ey01,
    mul_rule h.Ey10, mul_rule h.Ey11, mul_rule h.yx00,
    mul_rule h.yx01, mul_rule h.yx10, mul_rule h.yx11, h.Ex00, h.Ex01, h.Ex10, h.Ex11,
    mul_rule h.Ex00, mul_rule h.Ex01, mul_rule h.Ex10, mul_rule h.Ex11, h.ED00, h.ED01, h.ED10,
    h.ED11, mul_rule h.ED00, mul_rule h.ED01, mul_rule h.ED10, mul_rule h.ED11, mul_rule h.xx, h.EE,
    one_mul]
  match_scalars <;> field_simp <;> ring

/-- The product of powers `x₀ ^ n E₀ ^ n`, up to left multiples of the trace. -/
theorem exists_pow_mul_pow_eq (n : ℕ) :
    ∃ b, x 0 ^ n * E 0 ^ n = (-(x 1 * E 1)) ^ n + b * (x 0 * E 0 + x 1 * E 1) := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hxu : ∀ r : ℂ, x 0 * (r • (x 0 * E 0 + x 1 * E 1) - x 1 * E 1) =
      ((((q : ℂ) ^ 2)⁻¹ * r) • (x 0 * E 0 + x 1 * E 1) - x 1 * E 1) * x 0 := fun r => by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc,
      h.Ex00, h.Ex10, mul_rule h.xx]
    match_scalars <;> field_simp
    ring
  have hsu : (x 0 * E 0 + x 1 * E 1) * (x 1 * E 1) =
      x 1 * E 1 * (x 0 * E 0 + x 1 * E 1) := by
    simp only [mul_add, add_mul, mul_assoc, mul_rule h.Ex01, mul_rule h.Ex10, mul_smul_comm,
      smul_mul_assoc, mul_rule h.xx, h.EE]
    match_scalars <;> field_simp
  have hpow : ∀ n : ℕ, x 0 ^ n * (x 0 * E 0) =
      ((((q : ℂ) ^ 2)⁻¹ ^ n) • (x 0 * E 0 + x 1 * E 1) - x 1 * E 1) * x 0 ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (x 0), mul_assoc, ih, ← mul_assoc, hxu, pow_succ' ((q ^ 2 : ℂ)⁻¹), mul_assoc]
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨((((q : ℂ) ^ 2)⁻¹ ^ n)) • (-(x 1 * E 1)) ^ n +
      ((((q : ℂ) ^ 2)⁻¹ ^ n) • (x 0 * E 0 + x 1 * E 1) - x 1 * E 1) * b, ?_⟩
    have hsu' : (x 0 * E 0 + x 1 * E 1) * (-(x 1 * E 1)) ^ n =
        (-(x 1 * E 1)) ^ n * (x 0 * E 0 + x 1 * E 1) :=
      (Commute.neg_right (show Commute _ _ from hsu)).pow_right n
    rw [pow_succ, pow_succ' (E 0), mul_assoc, ← mul_assoc (x 0), ← mul_assoc, hpow, mul_assoc, hb,
      mul_add, sub_mul, smul_mul_assoc, hsu', pow_succ' (-(x 1 * E 1)), neg_mul, add_mul,
      smul_mul_assoc, mul_assoc _ b]
    abel

/-- A power of the second summand of the trace. -/
theorem mul_pow_eq (n : ℕ) :
    (x 1 * E 1) ^ n = ((q : ℂ) ^ 2) ^ n.choose 2 • (x 1 ^ n * E 1 ^ n) := by
  have hE : ∀ n : ℕ, E 1 ^ n * x 1 = ((q : ℂ) ^ 2) ^ n • (x 1 * E 1 ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, h.Ex11, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_succ']
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_assoc, ← mul_assoc (E 1 ^ n), hE, smul_mul_assoc,
      mul_smul_comm, smul_smul, ← pow_add, mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ,
      Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm n (n.choose _)]

/-- **At a root of unity of odd order `ℓ` the sum of the `ℓ`-th powers is a left multiple of the
trace.** -/
theorem exists_sum_pow_eq {ℓ : ℕ} (hℓ : Odd ℓ) (hq : (q : ℂ) ^ ℓ = 1) :
    ∃ b, x 0 ^ ℓ * E 0 ^ ℓ + x 1 ^ ℓ * E 1 ^ ℓ = b * (x 0 * E 0 + x 1 * E 1) := by
  obtain ⟨b, hb⟩ := h.exists_pow_mul_pow_eq ℓ
  have h1 : ((q : ℂ) ^ 2) ^ ℓ.choose 2 = 1 := by
    obtain ⟨k, rfl⟩ := hℓ
    rw [← pow_mul, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2 k, ← mul_assoc,
      Nat.mul_div_cancel _ two_pos, mul_comm 2, mul_assoc, mul_comm k 2, pow_mul, hq, one_pow]
  refine ⟨b, ?_⟩
  rw [hb, hℓ.neg_pow, h.mul_pow_eq, h1, one_smul]
  abel

end LinePlaneRelations

end Disproofs.QuantumQuiver

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
