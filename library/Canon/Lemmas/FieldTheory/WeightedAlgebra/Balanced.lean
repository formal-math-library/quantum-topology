/-
The theory of a doubled weighted algebra has no loops.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Balanced
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Double
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing

/-!
# No loops in the theory of a doubled weighted algebra

Let `B` be a weighted algebra with one element `θ` of degree one more than there are coordinates.
In the theory without the last coordinate it does not matter in which place of the interaction, of
the inverse of the pairing and of the propagators `θ` is put.  The derivation with respect to `θ`
contracts the multiplication with `θ`, so there are no loops (`BV.Quantum.Balanced`).

## Main results

* `BVTheory.WeightedAlgebra.isBalanced_interaction`: the interaction.
* `BVTheory.WeightedAlgebra.applyAt_coevaluation`, `BVTheory.WeightedAlgebra.applyAt_propagator`:
  the kernels of the Laplacian and of the propagators.
* `BVTheory.WeightedAlgebra.TranslationGhosts.genMatrix_mul_derMatrix`: the contraction.
-/

open scoped Manifold ContDiff Matrix
open Function MeasureTheory FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables
open FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

section

variable {n k : ℕ} {E : FieldBundle n (Rn n)} {θ : Matrix (Fin E.size) (Fin E.size) ℝ}

/-- Constant matrices commute with derivatives. -/
theorem slotDeriv_applyAt_matrixOp {s : Kernel E k} (hs : ContDiff ℝ ∞ s) (i j : Fin k) (v : Rn n) :
    slotDeriv i v (applyAt 1 (matrixOp θ) j s) = applyAt 1 (matrixOp θ) j (slotDeriv i v s) := by
  funext y α
  let F (c : Fin E.size) : Kernel E k := fun y γ => s y (update γ j c)
  have hF c : ContDiff ℝ ∞ (F c) := contDiff_pi.2 fun γ => contDiff_pi.1 hs _
  have e : applyAt 1 (matrixOp θ) j s = fun y γ => ∑ c,
      ((-1) ^ (∑ l ∈ Finset.univ.filter (· < j), E.degree (γ l)) * θ (γ j) c) * F c y γ := by
    funext y γ
    rw [applyAt_matrixOp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (mul_assoc ..).symm
  rw [e, applyAt_matrixOp, Finset.mul_sum]
  refine (slotDeriv_sum_mul hF i v y α).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [slotDeriv_apply _ _ (hF c), slotDeriv_apply _ _ hs, mul_assoc]

end

namespace WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The element `e_i` in the second factor of a product. -/
theorem sum_linearConst_mul_mul_right (i : Fin n) (b c a : Fin A.size) :
    ∑ g, A.linearConst i c g * A.mul b g a = A.parity b * A.derivConst i b c a := by
  have e : A.parity b * A.derivConst i b c a =
      (-1) ^ (A.degree b * (A.degree c + 1)) * A.derivConst i c b a := by
    rw [A.derivConst_swap i b c, mul_add, zpow_add₀ (by norm_num), mul_one, parity]
    linear_combination -(-1) ^ A.degree b * A.derivConst i b c a *
      neg_one_zpow_mul_self (A.degree b * A.degree c)
  rw [e, ← sum_linearConst_mul_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hg : A.linearConst i c g = 0
  · simp [hg]
  · rw [A.mul_swap g b, ← A.degree_of_linearConst hg, mul_comm (A.degree c + 1)]
    ring

/-- The elements `e_i` may be moved from the first factor of a product to the second. -/
theorem sum_linearConst_mul_tripleForm (i : Fin n) (b c d : Fin A.size) :
    ∑ g, A.linearConst i b g * A.tripleForm g c d =
      -(A.parity b * ∑ g, A.linearConst i c g * A.tripleForm b g d) := by
  have hl : ∑ g, A.linearConst i b g * A.tripleForm g c d =
      ∑ a, A.parity c * A.derivConst i b c a * ∑ e, A.mul a d e * A.counit e := by
    simp only [tripleForm, tripleCounit, ← sum_linearConst_mul_mul]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun g _ => by ring)
  have hr : ∑ g, A.linearConst i c g * A.tripleForm b g d =
      ∑ a, -(A.parity c * (A.parity b * A.derivConst i b c a)) *
        ∑ e, A.mul a d e * A.counit e := by
    simp only [tripleForm, tripleCounit, ← sum_linearConst_mul_mul_right]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun g _ => ?_)
    by_cases hg : A.linearConst i c g = 0
    · simp [hg]
    · rw [A.parity_of_linearConst hg]
      ring
  rw [hl, hr, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  linear_combination -A.parity c * A.derivConst i b c a * (∑ e, A.mul a d e * A.counit e) *
    A.parity_mul_parity b

/-- The multiplication with `e_i` and the pairing. -/
theorem transpose_genMatrix_mul_pairing (i : Fin n) : (A.genMatrix i)ᵀ * .of A.pairingConst =
    .of A.pairingConst * A.genMatrix i * .diagonal fun a => (-1) ^ (A.degree a - 1) := by
  ext b c
  have hl : ∑ a, A.linearConst i b a * A.pairingConst a c =
      -(A.parity b * ∑ e, A.derivConst i b c e * A.counit e) := by
    simp only [pairingConst, ← sum_linearConst_mul_mul, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun a _ => ?_)
    by_cases ha : A.linearConst i b a = 0
    · simp [ha]
    · rw [A.parity_of_linearConst ha]
      ring
  have hr : ∑ a, A.pairingConst b a * A.linearConst i c a =
      ∑ e, A.derivConst i b c e * A.counit e := by
    have h e : A.derivConst i b c e = A.parity b * ∑ g, A.linearConst i c g * A.mul b g e := by
      rw [sum_linearConst_mul_mul_right, ← _root_.mul_assoc, parity_mul_parity, _root_.one_mul]
    simp only [pairingConst, h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by
      ring)
  have hs : A.parity b * ∑ e, A.derivConst i b c e * A.counit e =
      A.parity c * ∑ e, A.derivConst i b c e * A.counit e := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h0 : A.derivConst i b c e * A.counit e = 0
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul h0)
      have h1 := A.degree_mul b c g (left_ne_zero_of_mul hg)
      have h2 := A.degree_of_linearConst (right_ne_zero_of_mul hg)
      have h3 := A.degree_counit e (right_ne_zero_of_mul h0)
      rw [parity, parity, show A.degree b = A.degree c + 2 * (1 - A.degree c) by omega,
        zpow_add₀ (by norm_num), (even_two_mul _).neg_one_zpow, mul_one]
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Matrix.mul_apply]
  refine hl.trans ((congrArg Neg.neg hs).trans ?_)
  rw [← hr, zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one, mul_neg, mul_comm, parity]
  rfl

/-- The elements `e_i` may be moved from the first factor to the second in the terms of the pairing
with the bracket of densities. -/
theorem sum_tripleForm_mul (i : Fin n) (X Y : Fin A.size → Fin A.size → Fin A.size → ℝ) :
    ∑ b, ∑ c, ∑ d, A.tripleForm b c d * (A.weight c * ∑ g, A.linearConst i g b * X g c d -
      A.weight b * ∑ g, A.linearConst i g b * Y g c d) =
    ∑ b, ∑ c, ∑ d, A.tripleForm b c d *
      (A.weight c * -(A.parity b * ∑ g, A.linearConst i g c * X b g d) -
        A.weight b * -(A.parity b * ∑ g, A.linearConst i g c * Y b g d)) := by
  let Z (b c d : Fin A.size) : ℝ := A.weight c * X b c d - A.weight b * Y b c d
  have h0 : ∑ b, ∑ c, ∑ d, A.tripleForm b c d * ∑ g, A.linearConst i g b * Z g c d =
      ∑ b, ∑ c, ∑ d, (∑ g, A.linearConst i b g * A.tripleForm g c d) * Z b c d := by
    have rot (f : Fin A.size → Fin A.size → Fin A.size → ℝ) :
        ∑ b, ∑ c, ∑ d, f b c d = ∑ c, ∑ d, ∑ b, f b c d :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_comm)
    refine (rot _).trans (Eq.trans (Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_) (rot _).symm)
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun g _ => by
      ring)
  have h1 : ∑ b, ∑ c, ∑ d, A.tripleForm b c d * -(A.parity b * ∑ g, A.linearConst i g c * Z b g d) =
      ∑ b, ∑ c, ∑ d, (∑ g, A.linearConst i b g * A.tripleForm g c d) * Z b c d := by
    simp only [sum_linearConst_mul_tripleForm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_comm.trans (Eq.trans
      (Finset.sum_congr rfl fun d _ => ?_) Finset.sum_comm)
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by
      ring)
  refine Eq.trans ?_ (h0.trans (h1.symm.trans ?_)) <;>
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => congrArg _ ?_
  · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : A.linearConst i g b = 0
    · simp [hg]
    · rw [A.weight_of_linearConst hg]
      ring
  · simp only [Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : A.linearConst i g c = 0
    · simp [hg]
    · rw [A.weight_of_linearConst hg]
      ring

/-- The integral over the diagonal of the derivative of an array with a matrix in one place. -/
theorem integral_slotDeriv_applyAt {k : ℕ} {E : FieldBundle n (Rn n)}
    {θ : Matrix (Fin E.size) (Fin E.size) ℝ} {s : Kernel E k} (hs : IsTestKernel s) (i j : Fin k)
    (v : Rn n) (α : Fin k → Fin E.size) :
    ∫ x, slotDeriv i v (applyAt 1 (matrixOp θ) j s) (fun _ => x) α =
      (-1) ^ (∑ l ∈ Finset.univ.filter (· < j), E.degree (α l)) *
        ∑ c, θ (α j) c * ∫ x, slotDeriv i v s (fun _ => x) (update α j c) := by
  rw [slotDeriv_applyAt_matrixOp (isSmoothKernel_iff_contDiff.1 hs.1)]
  simp only [applyAt_matrixOp, integral_const_mul]
  rw [integral_finsetSum _ fun c _ => (integrable_slotDeriv hs i v _).const_mul _]
  simp only [integral_const_mul]

/-- The signs of the degrees of fields. -/
abbrev signMatrix : Matrix (Fin A.size) (Fin A.size) ℝ := .diagonal fun a => (-1) ^ (A.degree a - 1)

theorem signMatrix_mul_signMatrix : A.signMatrix * A.signMatrix = 1 := by
  simp [signMatrix, neg_one_zpow_mul_self]

/-- The inverse of the pairing, times the pairing, is the matrix of the signs. -/
theorem coevaluation_mul_pairing (x : Rn n) :
    A.pairedFields.coevaluation x * .of A.pairingConst = A.signMatrix := by
  have h : A.signMatrix * (A.pairedFields.coevaluation x * .of A.pairingConst) = 1 := by
    ext a c
    refine Eq.trans ?_ (A.pairedFields.coevaluation_pairing x a c)
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (_root_.mul_assoc _ _ _).symm
  rw [← Matrix.one_mul (_ * _), ← A.signMatrix_mul_signMatrix, Matrix.mul_assoc, h, Matrix.mul_one]

/-- A matrix that may be moved from one side of the pairing to the other, up to a factor, may be
moved in its inverse too. -/
theorem signMatrix_mul_coevaluation {N : Matrix (Fin A.size) (Fin A.size) ℝ} {c : ℝ}
    (hN : Nᵀ * .of A.pairingConst = c • (.of A.pairingConst * N * A.signMatrix)) (x : Rn n) :
    A.signMatrix * (A.pairedFields.coevaluation x * Nᵀ) =
      c • (N * A.pairedFields.coevaluation x) := by
  set C : Matrix (Fin A.size) (Fin A.size) ℝ := A.pairedFields.coevaluation x
  have hD := A.signMatrix_mul_signMatrix
  have h : A.signMatrix * C * .of A.pairingConst = 1 := by
    rw [Matrix.mul_assoc, coevaluation_mul_pairing, hD]
  calc A.signMatrix * (C * Nᵀ) =
        A.signMatrix * C * (Nᵀ * .of A.pairingConst) * (A.signMatrix * C) := by
        rw [Matrix.mul_assoc _ (Nᵀ * _), Matrix.mul_assoc Nᵀ, mul_eq_one_comm.1 h, Matrix.mul_one,
          Matrix.mul_assoc]
    _ = c • (A.signMatrix * C * .of A.pairingConst * N * (A.signMatrix * A.signMatrix) * C) := by
        simp only [hN, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h, hD, Matrix.one_mul, Matrix.mul_one]

/-- The place of `e_i` in the inverse of the pairing does not matter. -/
theorem genMatrix_mul_coevaluation (i : Fin n) (x : Rn n) :
    A.genMatrix i * A.pairedFields.coevaluation x =
      A.signMatrix * (A.pairedFields.coevaluation x * (A.genMatrix i)ᵀ) := by
  rw [A.signMatrix_mul_coevaluation (c := 1)
    (by rw [one_smul, transpose_genMatrix_mul_pairing]), one_smul]

/-- Linear maps of degree minus one that anticommute with `e_i` may be applied to the inverse of the
pairing. -/
theorem genMatrix_mul_mul_coevaluation {i : Fin n} {κ : Matrix (Fin A.size) (Fin A.size) ℝ}
    (h0 : ∀ a b, κ a b ≠ 0 → A.degree a + 1 = A.degree b)
    (hκ : A.genMatrix i * κ + κ * A.genMatrix i = 0) (x : Rn n) :
    A.genMatrix i * (κ * A.pairedFields.coevaluation x) =
      A.signMatrix * (κ * A.pairedFields.coevaluation x * (A.genMatrix i)ᵀ) := by
  have hD : κ * A.signMatrix = -(A.signMatrix * κ) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.neg_apply, Matrix.diagonal_mul]
    by_cases h : κ a b = 0
    · simp [h]
    · rw [← h0 a b h, add_sub_right_comm, zpow_add₀ (by norm_num) (A.degree a - 1)]
      ring
  rw [← Matrix.mul_assoc, eq_neg_of_add_eq_zero_left hκ, Matrix.neg_mul, Matrix.mul_assoc,
    genMatrix_mul_coevaluation, ← Matrix.mul_assoc, hD]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_assoc]

/-- The matrix of a derivation. -/
def TranslationGhosts.derMatrix {n : ℕ} {A : WeightedAlgebra (n + 1)} (G : A.TranslationGhosts)
    (i : Fin (n + 1)) : Matrix (Fin A.size) (Fin A.size) ℝ :=
  .of fun a b => G.der i b a

variable {n : ℕ} (B : WeightedAlgebra (n + 2)) (G : B.TranslationGhosts)

/-- The multiplication with the last element of degree one. -/
abbrev lastOp : FieldOp B.forgetLast.fields := matrixOp (B.genMatrix (Fin.last _))

theorem isFieldOperator_lastOp : IsFieldOperator 1 B.lastOp :=
  isFieldOperator_matrixOp fun a b h => by_contra fun h0 => h <| by
    rw [← B.degree_of_linearConst h0]
    ring

variable {B} in
theorem TranslationGhosts.isFieldOperator_derMatrix (i : Fin (n + 2)) :
    IsFieldOperator (-1) (matrixOp (G.derMatrix i) : FieldOp B.forgetLast.fields) :=
  isFieldOperator_matrixOp fun a b h => by_contra fun h0 => h <| by
    rw [← G.degree_der i b a h0]
    ring

variable {B} in
/-- The derivation that belongs to the last element contracts the multiplication with it, and the
others anticommute with it. -/
theorem TranslationGhosts.genMatrix_mul_derMatrix (i : Fin (n + 2)) :
    B.genMatrix (Fin.last _) * G.derMatrix i + G.derMatrix i * B.genMatrix (Fin.last _) =
      if i = Fin.last _ then 1 else 0 := by
  ext a b
  have h : ∑ g, B.gen (Fin.last _) g * ∑ e, B.mul g b e * G.der i e a =
      ∑ g, B.gen (Fin.last _) g * ∑ e, G.der i g e * B.mul e b a -
        ∑ g, B.gen (Fin.last _) g * ∑ e, G.der i b e * B.mul g e a := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hg : B.gen (Fin.last _) g = 0
    · simp [hg]
    · rw [G.der_mul, parity, B.degree_gen _ _ hg]
      ring
  have h1 : ∑ g, B.gen (Fin.last _) g * ∑ e, B.mul g b e * G.der i e a =
      ∑ c, G.der i c a * B.linearConst (Fin.last _) b c := by
    simp only [linearConst, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by
      ring)
  have h2 : ∑ g, B.gen (Fin.last _) g * ∑ e, G.der i b e * B.mul g e a =
      ∑ c, B.linearConst (Fin.last _) c a * G.der i b c := by
    simp only [linearConst, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun g _ => by
      ring)
  have h3 : ∑ g, B.gen (Fin.last _) g * ∑ e, G.der i g e * B.mul e b a =
      if i = Fin.last _ then if a = b then 1 else 0 else 0 := by
    have hg e : ∑ g, B.gen (Fin.last _) g * G.der i g e =
        if i = Fin.last _ then B.one e else 0 := by
      simpa using G.ghost_add_der i (Fin.last _) e
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← _root_.mul_assoc, ← Finset.sum_mul, hg]
    split_ifs <;> simp [B.one_mul, *]
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine (congrArg₂ (· + ·) h2.symm h1.symm).trans ?_
  rw [h, add_sub_cancel, h3]
  split_ifs <;> simp [Matrix.one_apply, *]

/-- **The interaction is balanced** for the last element. -/
theorem isBalanced_interaction (k : ℕ) : IsBalanced (E := B.forgetLast.fields)
    (B.genMatrix (Fin.last _)) (interaction B.forgetLast.theory k) := by
  rcases lt_or_ge k 3 with hk | hk
  · rw [interaction_eq_zero _ hk]
    exact fun _ _ _ _ => rfl
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have hθ {k} (i : Fin k) {s : Kernel B.forgetLast.fields k} (hs : IsTestKernel s) :
      IsTestKernel (applyAt 1 B.lastOp i s) := B.isFieldOperator_lastOp.isTestKernel_applyAt 1 i hs
  rcases k with _ | k
  · refine (isSymmetric_interaction _ 3).isBalanced B.isFieldOperator_lastOp (i := 0) (j := 1)
      (by decide) fun s hs => ?_
    let X (i : Fin 3) (b c d : Fin B.size) : ℝ :=
      ∫ x, slotDeriv (E := B.forgetLast.fields) i (firstVector n) s (fun _ => x) ![b, c, d]
    have e0 (i : Fin 3) (b c d : Fin B.size) : ∫ x, slotDeriv (E := B.forgetLast.fields) i
        (firstVector n) (applyAt 1 B.lastOp 0 s) (fun _ => x) ![b, c, d] =
          ∑ g, B.linearConst (Fin.last _) g b * X i g c d := by
      refine (integral_slotDeriv_applyAt hs i 0 _ _).trans ?_
      have h : ∑ l ∈ Finset.univ.filter (· < (0 : Fin 3)),
        B.forgetLast.fields.degree (![b, c, d] l) = 0 := by simp
      rw [h, zpow_zero, _root_.one_mul]
      refine Finset.sum_congr rfl fun g _ => congrArg _ ?_
      rw [show update ![b, c, d] 0 g = ![g, c, d] from funext fun l => by fin_cases l <;> rfl]
    have e1 (i : Fin 3) (b c d : Fin B.size) : ∫ x, slotDeriv (E := B.forgetLast.fields) i
        (firstVector n) (applyAt 1 B.lastOp 1 s) (fun _ => x) ![b, c, d] =
          -(B.parity b * ∑ g, B.linearConst (Fin.last _) g c * X i b g d) := by
      refine (integral_slotDeriv_applyAt hs i 1 _ _).trans ?_
      have h : ∑ l ∈ Finset.univ.filter (· < (1 : Fin 3)),
          B.forgetLast.fields.degree (![b, c, d] l) = B.degree b - 1 := by
        rw [Finset.sum_filter, Fin.sum_univ_three]
        simp
      rw [h, zpow_sub₀ (by norm_num), zpow_one, div_neg, div_one, neg_mul]
      refine congrArg (fun z => -(B.parity b * z)) (Finset.sum_congr rfl fun g _ => congrArg _ ?_)
      rw [show update ![b, c, d] 1 g = ![b, g, d] from funext fun l => by fin_cases l <;> rfl]
    rw [interaction_apply _ le_rfl (hθ 0 hs), interaction_apply _ le_rfl (hθ 1 hs)]
    refine congrArg Neg.neg ((B.forgetLast.pairingFunctional_two (hθ 0 hs)).trans (Eq.trans ?_
      ((B.sum_tripleForm_mul (Fin.last _) (X 0) (X 1)).trans (Eq.trans ?_
        (B.forgetLast.pairingFunctional_two (hθ 1 hs)).symm)))) <;>
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => congrArg _ ?_
    · exact congrArg₂ _ (congrArg _ (e0 0 b c d)) (congrArg _ (e0 1 b c d))
    · exact congrArg₂ _ (congrArg _ (e1 0 b c d).symm) (congrArg _ (e1 1 b c d).symm)
  · intro i j s hs
    rw [interaction_apply _ (by omega) (hθ i hs), interaction_apply _ (by omega) (hθ j hs)]
    simp [actionTerm, pairingFunctional, applyFirst, bracket]

/-- **The kernels of the Laplacians are balanced.** -/
theorem applyAt_coevaluation (g : (Fin 2 → Rn (n + 1)) → ℝ) (y : Rn (n + 1)) :
    applyAt 1 B.lastOp 0
        (fun x α => g x * B.forgetLast.pairedFields.coevaluation y (α 0) (α 1)) =
      applyAt 1 B.lastOp 1
        fun x α => g x * B.forgetLast.pairedFields.coevaluation y (α 0) (α 1) := by
  simpa using applyAt_matrixOp_sum (E := B.forgetLast.fields) (fun _ : Unit => g)
    (M := fun _ => B.forgetLast.pairedFields.coevaluation y)
    fun _ => B.genMatrix_mul_coevaluation (Fin.last _) 0

/-- **The kernels of the propagators are balanced**, for a gauge fixing that anticommutes with the
last element. -/
theorem applyAt_propagator {ι : Type*} [Fintype ι] (g : ι → (Fin 2 → Rn (n + 1)) → ℝ)
    {κ : ι → Matrix (Fin B.size) (Fin B.size) ℝ}
    (h0 : ∀ i a b, κ i a b ≠ 0 → B.degree a + 1 = B.degree b)
    (hκ : ∀ i, B.genMatrix (Fin.last _) * κ i + κ i * B.genMatrix (Fin.last _) = 0)
    (y : Rn (n + 1)) :
    applyAt 1 B.lastOp 0 (fun x α => ∑ i, g i x *
        (κ i * B.forgetLast.pairedFields.coevaluation y) (α 0) (α 1)) =
      applyAt 1 B.lastOp 1 fun x α => ∑ i, g i x *
        (κ i * B.forgetLast.pairedFields.coevaluation y) (α 0) (α 1) :=
  applyAt_matrixOp_sum (E := B.forgetLast.fields) g fun i =>
    B.genMatrix_mul_mul_coevaluation (h0 i) (hκ i) 0

end WeightedAlgebra

end BVTheory
