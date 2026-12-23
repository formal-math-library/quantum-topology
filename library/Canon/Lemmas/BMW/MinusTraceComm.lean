import Canon.Lemmas.BMW.MinusSpan
import Canon.BMW.MinusTrace
import Mathlib.Tactic.LinearCombination

/-!
# The rules of the Markov trace force the trace property

A family of linear forms on the Birman–Wenzl–Murakami algebras `BWMAlgebra R lam δ z n` which
takes the value `1` at `1`, fixed values `tg` and `te` at the generators `g i` and `e i`, and
satisfies the product rule `tr (A χ B) = tr (A B) * tr χ` along the tower, is a family of traces,
as soon as `tg = lam * te` and `te * (1 - δ * te) = 0` (`BWMAlgebra.MarkovRules.tr_mul_comm`).
For the values `r / d` and `1 / d` of Tuba and Wenzl this gives the trace property of the Markov
trace from its rules (i) to (iv) (`BWMAlgebra.map_mul_comm_of_rules`), for all parameters.

The proof follows the last strand.  The algebra on `n + 2` strands is spanned by the products
`u * c * v` of `BWMAlgebra.induction_last`, so the trace property has to be checked for the last
crossing generator only; decomposing `u` and `v` once more, the relations between the last two
indices reduce it to the algebra on `n + 1` strands, where it becomes a symmetry of the forms
`tr (D * a * C * b)` for `a`, `b` among `1` and the last two generators.
-/

namespace BWMAlgebra

variable {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R}

/-- The rules of a Markov trace for a family `tr` of linear forms on the Birman–Wenzl–Murakami
algebras, with the values `tg` and `te` at the generators: the value `1` at `1`, the value `tg`
at every `g i` and `te` at every `e i`, and `tr (A χ B) = tr (A B) * tr χ` for `A`, `B` on one
strand less and `χ` the last `g`, the last `e` or `1`; the values are tied by `tg = lam * te`
and `te * (1 - δ * te) = 0`.  The trace property is not among the rules. -/
structure MarkovRules (tg te : R) (tr : ∀ n : ℕ, BWMAlgebra R lam δ z n →ₗ[R] R) : Prop where
  tr_one : ∀ n : ℕ, tr n 1 = 1
  tr_g : ∀ (n : ℕ) (i : Fin (n - 1)), tr n (g lam δ z i : BWMAlgebra R lam δ z n) = tg
  tr_e : ∀ (n : ℕ) (i : Fin (n - 1)), tr n (e lam δ z i) = te
  tr_mul_mul : ∀ (n : ℕ) (A B : BWMAlgebra R lam δ z (n + 1)) (χ : BWMAlgebra R lam δ z (n + 2)),
    χ = gLast lam δ z n ∨ χ = eLast lam δ z n ∨ χ = 1 →
      tr (n + 2) (ι A * χ * ι B) = tr (n + 1) (A * B) * tr (n + 2) χ
  tg_eq : tg = lam * te
  te_mul : te * (1 - δ * te) = 0

namespace MarkovRules

variable {tg te : R} {tr : ∀ n : ℕ, BWMAlgebra R lam δ z n →ₗ[R] R}

section Rules

variable (h : MarkovRules tg te tr) (n : ℕ) (A B : BWMAlgebra R lam δ z (n + 1))
include h

/-- The product rule for the last crossing generator. -/
theorem tr_mul_g_mul : tr (n + 2) (ι A * gLast lam δ z n * ι B) = tr (n + 1) (A * B) * tg := by
  rw [h.tr_mul_mul n A B _ (Or.inl rfl), h.tr_g]

/-- The product rule for the last cup over a cap. -/
theorem tr_mul_e_mul : tr (n + 2) (ι A * eLast lam δ z n * ι B) = tr (n + 1) (A * B) * te := by
  rw [h.tr_mul_mul n A B _ (Or.inr (Or.inl rfl)), h.tr_e]

/-- The product rule for `1`. -/
theorem tr_mul : tr (n + 2) (ι A * ι B) = tr (n + 1) (A * B) := by
  have h1 := h.tr_mul_mul n A B 1 (Or.inr (Or.inr rfl))
  rwa [mul_one, h.tr_one, mul_one] at h1

/-- The product rule for the inverse of the last crossing generator. -/
theorem tr_mul_gInv_mul :
    tr (n + 2) (ι A * gLastInv lam δ z n * ι B) = tr (n + 1) (A * B) * (tg - z * (te - 1)) := by
  rw [gLastInv_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one,
    map_sub, map_smul, map_sub, h.tr_mul_g_mul, h.tr_mul_e_mul, h.tr_mul, smul_eq_mul]
  ring

/-- The form does not change under the standard map of the tower. -/
theorem tr_incl : tr (n + 2) (ι A) = tr (n + 1) A := by
  have h1 := h.tr_mul n A 1
  rwa [_root_.map_one, mul_one, mul_one] at h1

/-- The Markov property for the last crossing generator. -/
theorem tr_incl_mul_g : tr (n + 2) (ι A * gLast lam δ z n) = tr (n + 1) A * tg := by
  have h1 := h.tr_mul_g_mul n A 1
  rwa [_root_.map_one, mul_one, mul_one] at h1

/-- The Markov property for the last cup over a cap. -/
theorem tr_incl_mul_e : tr (n + 2) (ι A * eLast lam δ z n) = tr (n + 1) A * te := by
  have h1 := h.tr_mul_e_mul n A 1
  rwa [_root_.map_one, mul_one, mul_one] at h1

/-- The element `lam⁻¹ - lam - z (δ - 1)`, which kills every `e i`, kills the value `te`. -/
theorem defect_mul_te : (((lam⁻¹ : Rˣ) : R) - lam - z * (δ - 1)) * te = 0 := by
  have h0 := congrArg (tr 2) (smul_e_eq_zero lam δ z (n := 2) ⟨0, Nat.zero_lt_one⟩)
  rwa [map_smul, h.tr_e, map_zero, smul_eq_mul] at h0

end Rules

/-- The three middle factors of the products that span the algebra along its last strand. -/
private inductive Mid
  | one
  | g
  | e

/-- The middle factor in the algebra on `n + 2` strands: `1`, the last crossing generator or the
last cup over a cap. -/
private def Mid.val (lam : Rˣ) (δ z : R) (n : ℕ) : Mid → BWMAlgebra R lam δ z (n + 2)
  | .one => 1
  | .g => gLast lam δ z n
  | .e => eLast lam δ z n

/-- Induction along the last strand, with the middle factor as a parameter. -/
private theorem induction_mid {n : ℕ} {C : BWMAlgebra R lam δ z (n + 2) → Prop}
    (hmid : ∀ (u v : BWMAlgebra R lam δ z (n + 1)) (c : Mid), C (ι u * c.val lam δ z n * ι v))
    (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (r : R) x, C x → C (r • x))
    (x : BWMAlgebra R lam δ z (n + 2)) : C x := by
  refine induction_last lam δ z (fun u v => ?_) (fun u v => hmid u v .g) (fun u v => hmid u v .e)
    hadd hsmul x
  have h1 := hmid u v .one
  rwa [Mid.val, mul_one] at h1

section Symmetry

variable (h : MarkovRules tg te tr)
include h

/-- Between the images of the algebra on `m + 1` strands, the last crossing generator and the
last cup over a cap can be exchanged under the form. -/
theorem tr_g_mul_e_comm (m : ℕ) (C D : BWMAlgebra R lam δ z (m + 1)) :
    tr (m + 2) (ι D * gLast lam δ z m * ι C * eLast lam δ z m) =
      tr (m + 2) (ι D * eLast lam δ z m * ι C * gLast lam δ z m) := by
  cases m with
  | zero =>
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one lam δ z (le_refl 1) C
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one]
    rw [mul_assoc, (relations lam δ z).g_mul_e, mul_assoc, (relations lam δ z).e_mul_g]
  | succ k =>
    induction C using induction_mid with
    | hmid u v c =>
      rw [mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D),
        mul_incl_mul_mul (incl_incl_mul_gLast lam δ z (k + 1))
          (incl_incl_mul_eLast lam δ z (k + 1)),
        mul_incl_mul_mul (incl_incl_mul_eLast lam δ z (k + 1))
          (incl_incl_mul_gLast lam δ z (k + 1))]
      cases c with
      | one =>
        rw [Mid.val, map_one, mul_one, mul_one, (relations lam δ z).g_mul_e,
          (relations lam δ z).e_mul_g]
      | g =>
        rw [Mid.val, gLast_mul_incl_gLast_mul_eLast, eLast_mul_incl_gLast_mul_gLast]
        have e1 : ι D * (ι (ι u) * (ι (eLast lam δ z k) * eLast lam δ z (k + 1)) * ι (ι v)) =
            ι (D * ι u * eLast lam δ z k) * eLast lam δ z (k + 1) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * (eLast lam δ z (k + 1) * ι (eLast lam δ z k)) * ι (ι v)) =
            ι (D * ι u) * eLast lam δ z (k + 1) * ι (eLast lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        rw [e1, e2, h.tr_mul_e_mul, h.tr_mul_e_mul]
        simp only [mul_assoc]
      | e =>
        rw [Mid.val, gLast_mul_incl_eLast_mul_eLast, eLast_mul_incl_eLast_mul_gLast]
        have e1 : ι D * (ι (ι u) * (ι (gLastInv lam δ z k) * eLast lam δ z (k + 1)) * ι (ι v)) =
            ι (D * ι u * gLastInv lam δ z k) * eLast lam δ z (k + 1) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * (eLast lam δ z (k + 1) * ι (gLastInv lam δ z k)) * ι (ι v)) =
            ι (D * ι u) * eLast lam δ z (k + 1) * ι (gLastInv lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        rw [e1, e2, h.tr_mul_e_mul, h.tr_mul_e_mul]
        simp only [mul_assoc]
    | hadd x y hx hy =>
      simp only [map_add, mul_add, add_mul]
      rw [hx, hy]
    | hsmul r x hx =>
      simp only [map_smul, mul_smul_comm, smul_mul_assoc]
      rw [hx]

/-- Between the images of the algebra on `m + 1` strands, conjugation by the last crossing
generator has the same effect under the form as the last cup over a cap on both sides, up to the
factor `te`. -/
theorem te_mul_tr_g_mul_gInv (m : ℕ) (C D : BWMAlgebra R lam δ z (m + 1)) :
    te * tr (m + 2) (ι D * gLast lam δ z m * ι C * gLastInv lam δ z m) =
      te * tr (m + 2) (ι D * eLast lam δ z m * ι C * eLast lam δ z m) := by
  cases m with
  | zero =>
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one lam δ z (le_refl 1) C
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul]
    rw [mul_assoc (ι D), Units.mul_inv, mul_one, mul_assoc (ι D), (relations lam δ z).e_mul_e,
      mul_smul_comm, map_smul, smul_eq_mul, h.tr_incl, h.tr_incl_mul_e]
    linear_combination (c * tr (0 + 1) D) * h.te_mul
  | succ k =>
    induction C using induction_mid with
    | hmid u v c =>
      rw [mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D),
        mul_incl_mul_mul (incl_incl_mul_gLast lam δ z (k + 1))
          (incl_incl_mul_gLastInv lam δ z (k + 1)),
        mul_incl_mul_mul (incl_incl_mul_eLast lam δ z (k + 1))
          (incl_incl_mul_eLast lam δ z (k + 1))]
      cases c with
      | one =>
        rw [Mid.val, _root_.map_one, mul_one, mul_one, Units.mul_inv,
          (relations lam δ z).e_mul_e]
        have e1 : ι D * (ι (ι u) * 1 * ι (ι v)) = ι (D * ι u) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc, one_mul]
        have e2 : ι D * (ι (ι u) * δ • eLast lam δ z (k + 1) * ι (ι v)) =
            δ • (ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v)) := by
          simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
        rw [e1, e2, map_smul, h.tr_mul, h.tr_mul_e_mul, smul_eq_mul]
        linear_combination (tr (k + 1 + 1) (D * ι u * ι v)) * h.te_mul
      | g =>
        rw [Mid.val, gLast_mul_incl_gLast_mul_gLastInv, eLast_mul_incl_gLast_mul_eLast]
        have e1 : ι D * (ι (ι u) * (ι (gLastInv lam δ z k) * gLast lam δ z (k + 1) *
            ι (gLast lam δ z k)) * ι (ι v)) =
            ι (D * ι u * gLastInv lam δ z k) * gLast lam δ z (k + 1) *
              ι (gLast lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * (lam : R) • eLast lam δ z (k + 1) * ι (ι v)) =
            (lam : R) • (ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v)) := by
          simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
        have e3 : D * ι u * gLastInv lam δ z k * (gLast lam δ z k * ι v) = D * ι u * ι v := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
        rw [e1, e2, map_smul, h.tr_mul_g_mul, h.tr_mul_e_mul, smul_eq_mul, e3, h.tg_eq]
        ring
      | e =>
        rw [Mid.val, gLast_mul_incl_eLast_mul_gLastInv, eLast_mul_incl_eLast_mul_eLast]
        have e1 : ι D * (ι (ι u) * (ι (gLastInv lam δ z k) * eLast lam δ z (k + 1) *
            ι (gLast lam δ z k)) * ι (ι v)) =
            ι (D * ι u * gLastInv lam δ z k) * eLast lam δ z (k + 1) *
              ι (gLast lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * eLast lam δ z (k + 1) * ι (ι v)) =
            ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e3 : D * ι u * gLastInv lam δ z k * (gLast lam δ z k * ι v) = D * ι u * ι v := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
        rw [e1, e2, h.tr_mul_e_mul, h.tr_mul_e_mul, e3]
    | hadd x y hx hy =>
      simp only [map_add, mul_add, add_mul]
      rw [hx, hy]
    | hsmul r x hx =>
      simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_eq_mul]
      linear_combination r * hx

/-- Between the images of the algebra on `m + 1` strands, conjugation by the inverse of the last
crossing generator has the same effect under the form as the last cup over a cap on both sides,
up to the factor `te`. -/
theorem te_mul_tr_gInv_mul_g (m : ℕ) (C D : BWMAlgebra R lam δ z (m + 1)) :
    te * tr (m + 2) (ι D * gLastInv lam δ z m * ι C * gLast lam δ z m) =
      te * tr (m + 2) (ι D * eLast lam δ z m * ι C * eLast lam δ z m) := by
  cases m with
  | zero =>
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one lam δ z (le_refl 1) C
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul]
    rw [mul_assoc (ι D), Units.inv_mul, mul_one, mul_assoc (ι D), (relations lam δ z).e_mul_e,
      mul_smul_comm, map_smul, smul_eq_mul, h.tr_incl, h.tr_incl_mul_e]
    linear_combination (c * tr (0 + 1) D) * h.te_mul
  | succ k =>
    induction C using induction_mid with
    | hmid u v c =>
      rw [mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D), mul_assoc (ι D),
        mul_incl_mul_mul (incl_incl_mul_gLastInv lam δ z (k + 1))
          (incl_incl_mul_gLast lam δ z (k + 1)),
        mul_incl_mul_mul (incl_incl_mul_eLast lam δ z (k + 1))
          (incl_incl_mul_eLast lam δ z (k + 1))]
      cases c with
      | one =>
        rw [Mid.val, _root_.map_one, mul_one, mul_one, Units.inv_mul,
          (relations lam δ z).e_mul_e]
        have e1 : ι D * (ι (ι u) * 1 * ι (ι v)) = ι (D * ι u) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc, one_mul]
        have e2 : ι D * (ι (ι u) * δ • eLast lam δ z (k + 1) * ι (ι v)) =
            δ • (ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v)) := by
          simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
        rw [e1, e2, map_smul, h.tr_mul, h.tr_mul_e_mul, smul_eq_mul]
        linear_combination (tr (k + 1 + 1) (D * ι u * ι v)) * h.te_mul
      | g =>
        rw [Mid.val, gLastInv_mul_incl_gLast_mul_gLast, eLast_mul_incl_gLast_mul_eLast]
        have e1 : ι D * (ι (ι u) * (ι (gLast lam δ z k) * gLast lam δ z (k + 1) *
            ι (gLastInv lam δ z k)) * ι (ι v)) =
            ι (D * ι u * gLast lam δ z k) * gLast lam δ z (k + 1) *
              ι (gLastInv lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * (lam : R) • eLast lam δ z (k + 1) * ι (ι v)) =
            (lam : R) • (ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v)) := by
          simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
        have e3 : D * ι u * gLast lam δ z k * (gLastInv lam δ z k * ι v) = D * ι u * ι v := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [e1, e2, map_smul, h.tr_mul_g_mul, h.tr_mul_e_mul, smul_eq_mul, e3, h.tg_eq]
        ring
      | e =>
        rw [Mid.val, gLastInv_mul_incl_eLast_mul_gLast, eLast_mul_incl_eLast_mul_eLast]
        have e1 : ι D * (ι (ι u) * (ι (gLast lam δ z k) * eLast lam δ z (k + 1) *
            ι (gLastInv lam δ z k)) * ι (ι v)) =
            ι (D * ι u * gLast lam δ z k) * eLast lam δ z (k + 1) *
              ι (gLastInv lam δ z k * ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e2 : ι D * (ι (ι u) * eLast lam δ z (k + 1) * ι (ι v)) =
            ι (D * ι u) * eLast lam δ z (k + 1) * ι (ι v) := by
          simp only [_root_.map_mul, mul_assoc]
        have e3 : D * ι u * gLast lam δ z k * (gLastInv lam δ z k * ι v) = D * ι u * ι v := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [e1, e2, h.tr_mul_e_mul, h.tr_mul_e_mul, e3]
    | hadd x y hx hy =>
      simp only [map_add, mul_add, add_mul]
      rw [hx, hy]
    | hsmul r x hx =>
      simp only [map_smul, mul_smul_comm, smul_mul_assoc, smul_eq_mul]
      linear_combination r * hx

end Symmetry

/-- What is left, on `m + 2` strands, of a middle factor between two copies of the last crossing
generator on `m + 3` strands, after the form has removed that generator. -/
private def phiG (lam : Rˣ) (δ z tg te : R) (m : ℕ) : Mid → BWMAlgebra R lam δ z (m + 2)
  | .one => (1 - z * tg + z * ((lam⁻¹ : Rˣ) : R) * te) • (1 : BWMAlgebra R lam δ z (m + 2))
  | .g => tg • (gLast lam δ z m * gLast lam δ z m)
  | .e => te • (gLastInv lam δ z m * gLastInv lam δ z m)

/-- What is left, on `m + 2` strands, of a middle factor between the last cup over a cap and the
last crossing generator on `m + 3` strands, after the form has removed them. -/
private def phiE (lam : Rˣ) (δ z te : R) (m : ℕ) : Mid → BWMAlgebra R lam δ z (m + 2)
  | .one => (((lam⁻¹ : Rˣ) : R) * te) • (1 : BWMAlgebra R lam δ z (m + 2))
  | .g => te • eLast lam δ z m
  | .e => te • gLastInv lam δ z m

section Reduce

variable (h : MarkovRules tg te tr) (m : ℕ)
include h

/-- The form removes the last crossing generator from `u * g * (v₁ * c * v₂) * g`. -/
private theorem tr_mul_g_mul_mid_mul_g (u : BWMAlgebra R lam δ z (m + 2))
    (v₁ v₂ : BWMAlgebra R lam δ z (m + 1)) (c : Mid) :
    tr (m + 1 + 2) (ι u * gLast lam δ z (m + 1) * ι (ι v₁ * c.val lam δ z m * ι v₂) *
        gLast lam δ z (m + 1)) =
      tr (m + 2) (u * ι v₁ * phiG lam δ z tg te m c * ι v₂) := by
  rw [mul_assoc (ι u), mul_assoc (ι u), mul_incl_mul_mul (incl_incl_mul_gLast lam δ z (m + 1))
    (incl_incl_mul_gLast lam δ z (m + 1))]
  cases c with
  | one =>
    rw [Mid.val, _root_.map_one, mul_one, g_mul_g]
    have e1 : ι u * (ι (ι v₁) * (1 - z • gLast lam δ z (m + 1) +
        (z * ((lam⁻¹ : Rˣ) : R)) • eLast lam δ z (m + 1)) * ι (ι v₂)) =
        ι (u * ι v₁) * ι (ι v₂) - z • (ι (u * ι v₁) * gLast lam δ z (m + 1) * ι (ι v₂)) +
          (z * ((lam⁻¹ : Rˣ) : R)) • (ι (u * ι v₁) * eLast lam δ z (m + 1) * ι (ι v₂)) := by
      simp only [_root_.map_mul, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
        smul_mul_assoc, one_mul]
    rw [e1, map_add, map_sub, map_smul, map_smul, h.tr_mul, h.tr_mul_g_mul, h.tr_mul_e_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul]
    ring
  | g =>
    rw [Mid.val, gLast_mul_incl_gLast_mul_gLast]
    have e1 : ι u * (ι (ι v₁) * (ι (gLast lam δ z m) * gLast lam δ z (m + 1) *
        ι (gLast lam δ z m)) * ι (ι v₂)) =
        ι (u * ι v₁ * gLast lam δ z m) * gLast lam δ z (m + 1) * ι (gLast lam δ z m * ι v₂) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_g_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring
  | e =>
    rw [Mid.val, gLast_mul_incl_eLast_mul_gLast]
    have e1 : ι u * (ι (ι v₁) * (ι (gLastInv lam δ z m) * eLast lam δ z (m + 1) *
        ι (gLastInv lam δ z m)) * ι (ι v₂)) =
        ι (u * ι v₁ * gLastInv lam δ z m) * eLast lam δ z (m + 1) *
          ι (gLastInv lam δ z m * ι v₂) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring

/-- The form removes the last crossing generator from `g * (u₁ * c * u₂) * g * v`. -/
private theorem tr_g_mul_mid_mul_g_mul (u₁ u₂ : BWMAlgebra R lam δ z (m + 1)) (c : Mid)
    (v : BWMAlgebra R lam δ z (m + 2)) :
    tr (m + 1 + 2) (gLast lam δ z (m + 1) * ι (ι u₁ * c.val lam δ z m * ι u₂) *
        gLast lam δ z (m + 1) * ι v) =
      tr (m + 2) (ι u₁ * phiG lam δ z tg te m c * ι u₂ * v) := by
  rw [mul_incl_mul_mul (incl_incl_mul_gLast lam δ z (m + 1))
    (incl_incl_mul_gLast lam δ z (m + 1))]
  cases c with
  | one =>
    rw [Mid.val, _root_.map_one, mul_one, g_mul_g]
    have e1 : ι (ι u₁) * (1 - z • gLast lam δ z (m + 1) +
        (z * ((lam⁻¹ : Rˣ) : R)) • eLast lam δ z (m + 1)) * ι (ι u₂) * ι v =
        ι (ι u₁) * ι (ι u₂ * v) - z • (ι (ι u₁) * gLast lam δ z (m + 1) * ι (ι u₂ * v)) +
          (z * ((lam⁻¹ : Rˣ) : R)) • (ι (ι u₁) * eLast lam δ z (m + 1) * ι (ι u₂ * v)) := by
      simp only [_root_.map_mul, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
        smul_mul_assoc, one_mul]
    rw [e1, map_add, map_sub, map_smul, map_smul, h.tr_mul, h.tr_mul_g_mul, h.tr_mul_e_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul, mul_assoc]
    ring
  | g =>
    rw [Mid.val, gLast_mul_incl_gLast_mul_gLast]
    have e1 : ι (ι u₁) * (ι (gLast lam δ z m) * gLast lam δ z (m + 1) * ι (gLast lam δ z m)) *
        ι (ι u₂) * ι v =
        ι (ι u₁ * gLast lam δ z m) * gLast lam δ z (m + 1) * ι (gLast lam δ z m * ι u₂ * v) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_g_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring
  | e =>
    rw [Mid.val, gLast_mul_incl_eLast_mul_gLast]
    have e1 : ι (ι u₁) * (ι (gLastInv lam δ z m) * eLast lam δ z (m + 1) *
        ι (gLastInv lam δ z m)) * ι (ι u₂) * ι v =
        ι (ι u₁ * gLastInv lam δ z m) * eLast lam δ z (m + 1) *
          ι (gLastInv lam δ z m * ι u₂ * v) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiG, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring

/-- The form removes the last generators from `u * e * (v₁ * c * v₂) * g`. -/
private theorem tr_mul_e_mul_mid_mul_g (u : BWMAlgebra R lam δ z (m + 2))
    (v₁ v₂ : BWMAlgebra R lam δ z (m + 1)) (c : Mid) :
    tr (m + 1 + 2) (ι u * eLast lam δ z (m + 1) * ι (ι v₁ * c.val lam δ z m * ι v₂) *
        gLast lam δ z (m + 1)) =
      tr (m + 2) (u * ι v₁ * phiE lam δ z te m c * ι v₂) := by
  rw [mul_assoc (ι u), mul_assoc (ι u), mul_incl_mul_mul (incl_incl_mul_eLast lam δ z (m + 1))
    (incl_incl_mul_gLast lam δ z (m + 1))]
  cases c with
  | one =>
    rw [Mid.val, _root_.map_one, mul_one, (relations lam δ z).e_mul_g]
    have e1 : ι u * (ι (ι v₁) * ((lam⁻¹ : Rˣ) : R) • eLast lam δ z (m + 1) * ι (ι v₂)) =
        ((lam⁻¹ : Rˣ) : R) • (ι (u * ι v₁) * eLast lam δ z (m + 1) * ι (ι v₂)) := by
      simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
    rw [e1, map_smul, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul]
    ring
  | g =>
    rw [Mid.val, eLast_mul_incl_gLast_mul_gLast]
    have e1 : ι u * (ι (ι v₁) * (eLast lam δ z (m + 1) * ι (eLast lam δ z m)) * ι (ι v₂)) =
        ι (u * ι v₁) * eLast lam δ z (m + 1) * ι (eLast lam δ z m * ι v₂) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring
  | e =>
    rw [Mid.val, eLast_mul_incl_eLast_mul_gLast]
    have e1 : ι u * (ι (ι v₁) * (eLast lam δ z (m + 1) * ι (gLastInv lam δ z m)) * ι (ι v₂)) =
        ι (u * ι v₁) * eLast lam δ z (m + 1) * ι (gLastInv lam δ z m * ι v₂) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring

/-- The form removes the last generators from `g * (u₁ * c * u₂) * e * v`. -/
private theorem tr_g_mul_mid_mul_e_mul (u₁ u₂ : BWMAlgebra R lam δ z (m + 1)) (c : Mid)
    (v : BWMAlgebra R lam δ z (m + 2)) :
    tr (m + 1 + 2) (gLast lam δ z (m + 1) * ι (ι u₁ * c.val lam δ z m * ι u₂) *
        eLast lam δ z (m + 1) * ι v) =
      tr (m + 2) (ι u₁ * phiE lam δ z te m c * ι u₂ * v) := by
  rw [mul_incl_mul_mul (incl_incl_mul_gLast lam δ z (m + 1))
    (incl_incl_mul_eLast lam δ z (m + 1))]
  cases c with
  | one =>
    rw [Mid.val, _root_.map_one, mul_one, (relations lam δ z).g_mul_e]
    have e1 : ι (ι u₁) * ((lam⁻¹ : Rˣ) : R) • eLast lam δ z (m + 1) * ι (ι u₂) * ι v =
        ((lam⁻¹ : Rˣ) : R) • (ι (ι u₁) * eLast lam δ z (m + 1) * ι (ι u₂ * v)) := by
      simp only [_root_.map_mul, mul_assoc, mul_smul_comm, smul_mul_assoc]
    rw [e1, map_smul, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, mul_one, map_smul, smul_eq_mul, mul_assoc]
    ring
  | g =>
    rw [Mid.val, gLast_mul_incl_gLast_mul_eLast]
    have e1 : ι (ι u₁) * (ι (eLast lam δ z m) * eLast lam δ z (m + 1)) * ι (ι u₂) * ι v =
        ι (ι u₁ * eLast lam δ z m) * eLast lam δ z (m + 1) * ι (ι u₂ * v) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring
  | e =>
    rw [Mid.val, gLast_mul_incl_eLast_mul_eLast]
    have e1 : ι (ι u₁) * (ι (gLastInv lam δ z m) * eLast lam δ z (m + 1)) * ι (ι u₂) * ι v =
        ι (ι u₁ * gLastInv lam δ z m) * eLast lam δ z (m + 1) * ι (ι u₂ * v) := by
      simp only [_root_.map_mul, mul_assoc]
    rw [e1, h.tr_mul_e_mul]
    simp only [phiE, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
    ring

end Reduce

section Forms

variable (h : MarkovRules tg te tr) (m : ℕ) (C D : BWMAlgebra R lam δ z (m + 1))
include h

/-- The symmetry of the forms `tr (D * a * C * b)` that the last crossing generator needs. -/
private theorem tr_mid_mul_phiG (a b : Mid) :
    tr (m + 2) (ι D * a.val lam δ z m * ι C * phiG lam δ z tg te m b) =
      tr (m + 2) (ι D * phiG lam δ z tg te m a * ι C * b.val lam δ z m) := by
  have hl : (lam : R) * ((lam⁻¹ : Rˣ) : R) = 1 := Units.mul_inv lam
  have hgg := g_mul_g lam δ z (n := m + 2) (Fin.last m)
  have hii := gLastInv_mul_gLastInv lam δ z m
  have f11 := h.tr_mul m D C
  have fg1 := h.tr_mul_g_mul m D C
  have fe1 := h.tr_mul_e_mul m D C
  have f1g : tr (m + 2) (ι D * ι C * gLast lam δ z m) = tr (m + 1) (D * C) * tg := by
    rw [← _root_.map_mul, h.tr_incl_mul_g]
  have f1e : tr (m + 2) (ι D * ι C * eLast lam δ z m) = tr (m + 1) (D * C) * te := by
    rw [← _root_.map_mul, h.tr_incl_mul_e]
  have R1 := h.tr_g_mul_e_comm m C D
  have R2 := h.te_mul_tr_g_mul_gInv m C D
  rw [gLastInv_eq] at R2
  simp only [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul] at R2
  rw [fg1] at R2
  have H0 := h.tg_eq
  have H4 := h.te_mul
  have HD := h.defect_mul_te
  obtain ⟨T, hT⟩ : ∃ T, T = tr (m + 1) (D * C) := ⟨_, rfl⟩
  obtain ⟨bgg, hbgg⟩ : ∃ x, x = tr (m + 2) (ι D * gLast lam δ z m * ι C * gLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨bge, hbge⟩ : ∃ x, x = tr (m + 2) (ι D * gLast lam δ z m * ι C * eLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨beg, hbeg⟩ : ∃ x, x = tr (m + 2) (ι D * eLast lam δ z m * ι C * gLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨bee, hbee⟩ : ∃ x, x = tr (m + 2) (ι D * eLast lam δ z m * ι C * eLast lam δ z m) :=
    ⟨_, rfl⟩
  rw [← hT] at f11 fg1 fe1 f1g f1e R2
  rw [← hbge, ← hbeg] at R1
  rw [← hbgg, ← hbge, ← hbee] at R2
  cases a <;> cases b <;>
    simp only [Mid.val, phiG, hgg, hii, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul, map_add, map_sub, map_smul, smul_eq_mul, f11, fg1, fe1,
      f1g, f1e, ← hbgg, ← hbge, ← hbeg, ← hbee]
  · ring
  · linear_combination (2 * T * z * te) * H0 + (T * z * z) * H4 - (T * z * te) * HD
  · ring
  · linear_combination (tg * z * ((lam⁻¹ : Rˣ) : R)) * R1
  · linear_combination z * R2 + (z * bge - z * bee * ((lam⁻¹ : Rˣ) : R)) * H0 -
      (z * bee * te) * hl
  · linear_combination -(2 * T * z * te) * H0 - (T * z * z) * H4 + (T * z * te) * HD
  · linear_combination (-z) * R2 - (z * z * te) * R1 +
      (z * bee * ((lam⁻¹ : Rˣ) : R) - z * beg) * H0 + (z * bee * te) * hl
  · linear_combination (-z * te) * R1

/-- The symmetry of the forms `tr (D * a * C * b)` that the last cup over a cap needs. -/
private theorem tr_mid_mul_phiE (a b : Mid) :
    tr (m + 2) (ι D * a.val lam δ z m * ι C * phiE lam δ z te m b) =
      tr (m + 2) (ι D * phiE lam δ z te m a * ι C * b.val lam δ z m) := by
  have hl : (lam : R) * ((lam⁻¹ : Rˣ) : R) = 1 := Units.mul_inv lam
  have f11 := h.tr_mul m D C
  have fg1 := h.tr_mul_g_mul m D C
  have fe1 := h.tr_mul_e_mul m D C
  have f1g : tr (m + 2) (ι D * ι C * gLast lam δ z m) = tr (m + 1) (D * C) * tg := by
    rw [← _root_.map_mul, h.tr_incl_mul_g]
  have f1e : tr (m + 2) (ι D * ι C * eLast lam δ z m) = tr (m + 1) (D * C) * te := by
    rw [← _root_.map_mul, h.tr_incl_mul_e]
  have R1 := h.tr_g_mul_e_comm m C D
  have R2 := h.te_mul_tr_g_mul_gInv m C D
  rw [gLastInv_eq] at R2
  simp only [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul] at R2
  rw [fg1] at R2
  have H0 := h.tg_eq
  have H4 := h.te_mul
  have HD := h.defect_mul_te
  obtain ⟨T, hT⟩ : ∃ T, T = tr (m + 1) (D * C) := ⟨_, rfl⟩
  obtain ⟨bgg, hbgg⟩ : ∃ x, x = tr (m + 2) (ι D * gLast lam δ z m * ι C * gLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨bge, hbge⟩ : ∃ x, x = tr (m + 2) (ι D * gLast lam δ z m * ι C * eLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨beg, hbeg⟩ : ∃ x, x = tr (m + 2) (ι D * eLast lam δ z m * ι C * gLast lam δ z m) :=
    ⟨_, rfl⟩
  obtain ⟨bee, hbee⟩ : ∃ x, x = tr (m + 2) (ι D * eLast lam δ z m * ι C * eLast lam δ z m) :=
    ⟨_, rfl⟩
  rw [← hT] at f11 fg1 fe1 f1g f1e R2
  rw [← hbge, ← hbeg] at R1
  rw [← hbgg, ← hbge, ← hbee] at R2
  cases a <;> cases b <;>
    simp only [Mid.val, phiE, gLastInv_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, map_sub, map_smul, smul_eq_mul, f11, fg1, fe1, f1g, f1e, ← hbgg, ← hbge, ← hbeg,
      ← hbee]
  · linear_combination (-T * te * ((lam⁻¹ : Rˣ) : R)) * H0 - (T * te * te) * hl
  · linear_combination (T * te) * H0 - (T * te) * HD + (T * z) * H4
  · linear_combination (T * te * ((lam⁻¹ : Rˣ) : R)) * H0 + (T * te * te) * hl
  · linear_combination te * R1
  · linear_combination R2
  · linear_combination -(T * te) * H0 + (T * te) * HD - (T * z) * H4
  · linear_combination (-1 : R) * R2 - (z * te) * R1
  · linear_combination (-te) * R1

end Forms

section Main

variable (h : MarkovRules tg te tr)
include h

/-- The product rule, with the middle factor as a parameter. -/
private theorem tr_mul_mid_mul (n : ℕ) (A B : BWMAlgebra R lam δ z (n + 1)) (c : Mid) :
    tr (n + 2) (ι A * c.val lam δ z n * ι B) =
      tr (n + 1) (A * B) * tr (n + 2) (c.val lam δ z n) := by
  cases c with
  | one => exact h.tr_mul_mul n A B _ (Or.inr (Or.inr rfl))
  | g => exact h.tr_mul_mul n A B _ (Or.inl rfl)
  | e => exact h.tr_mul_mul n A B _ (Or.inr (Or.inl rfl))

/-- If the form on `n + 1` strands is a trace, the form on `n + 2` strands takes the same value
on the two products of an element with the image of an element on `n + 1` strands. -/
private theorem tr_mul_incl_comm (n : ℕ)
    (ih : ∀ a b : BWMAlgebra R lam δ z (n + 1), tr (n + 1) (a * b) = tr (n + 1) (b * a))
    (y : BWMAlgebra R lam δ z (n + 1)) (x : BWMAlgebra R lam δ z (n + 2)) :
    tr (n + 2) (x * ι y) = tr (n + 2) (ι y * x) := by
  induction x using induction_mid with
  | hmid u v c =>
    have e1 : ι u * c.val lam δ z n * ι v * ι y = ι u * c.val lam δ z n * ι (v * y) := by
      rw [_root_.map_mul, mul_assoc]
    have e2 : ι y * (ι u * c.val lam δ z n * ι v) = ι (y * u) * c.val lam δ z n * ι v := by
      rw [_root_.map_mul, mul_assoc, mul_assoc, mul_assoc]
    rw [e1, e2, tr_mul_mid_mul h, tr_mul_mid_mul h, ← mul_assoc, ih (u * v) y, mul_assoc]
  | hadd x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]

/-- If the form on `n + 1` strands is a trace, the form on `n + 2` strands takes the same value
on the two products of an element with the last crossing generator. -/
private theorem tr_mul_gLast_comm (n : ℕ)
    (ih : ∀ a b : BWMAlgebra R lam δ z (n + 1), tr (n + 1) (a * b) = tr (n + 1) (b * a))
    (x : BWMAlgebra R lam δ z (n + 2)) :
    tr (n + 2) (x * gLast lam δ z n) = tr (n + 2) (gLast lam δ z n * x) := by
  cases n with
  | zero =>
    obtain ⟨a, b, c, rfl⟩ := exists_eq_of_two lam δ z (Fin.last 0) x
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      (relations lam δ z).g_mul_e, (relations lam δ z).e_mul_g]
  | succ m =>
    -- the symmetry on `m + 2` strands in the shape the two reductions produce
    have cyc : ∀ (u₁ u₂ v₁ v₂ : BWMAlgebra R lam δ z (m + 1))
        (α β : BWMAlgebra R lam δ z (m + 2)),
        tr (m + 2) (ι u₁ * α * ι u₂ * ι v₁ * β * ι v₂) =
          tr (m + 2) (ι (v₂ * u₁) * α * ι (u₂ * v₁) * β) := by
      intro u₁ u₂ v₁ v₂ α β
      rw [ih]
      simp only [_root_.map_mul, mul_assoc]
    induction x using induction_mid with
    | hmid u v c =>
      cases c with
      | one =>
        have e1 : ι u * Mid.val lam δ z (m + 1) Mid.one * ι v * gLast lam δ z (m + 1) =
            ι (u * v) * gLast lam δ z (m + 1) * ι 1 := by
          rw [Mid.val, mul_one, _root_.map_mul, _root_.map_one, mul_one]
        have e2 : gLast lam δ z (m + 1) * (ι u * Mid.val lam δ z (m + 1) Mid.one * ι v) =
            ι 1 * gLast lam δ z (m + 1) * ι (u * v) := by
          rw [Mid.val, mul_one, _root_.map_mul, _root_.map_one, one_mul]
        rw [e1, e2, h.tr_mul_g_mul, h.tr_mul_g_mul, mul_one, one_mul]
      | g =>
        rw [Mid.val, ← mul_assoc, ← mul_assoc]
        induction v using induction_mid generalizing u with
        | hmid v₁ v₂ b =>
          induction u using induction_mid with
          | hmid u₁ u₂ a =>
            rw [tr_mul_g_mul_mid_mul_g h, tr_g_mul_mid_mul_g_mul h, ← mul_assoc, ← mul_assoc,
              cyc, cyc]
            exact tr_mid_mul_phiG h m (u₂ * v₁) (v₂ * u₁) a b
          | hadd x y hx hy =>
            simp only [map_add, mul_add, add_mul]
            rw [hx, hy]
          | hsmul r x hx =>
            simp only [map_smul, mul_smul_comm, smul_mul_assoc]
            rw [hx]
        | hadd x y hx hy =>
          simp only [map_add, mul_add, add_mul]
          rw [hx, hy]
        | hsmul r x hx =>
          simp only [map_smul, mul_smul_comm, smul_mul_assoc]
          rw [hx]
      | e =>
        rw [Mid.val, ← mul_assoc, ← mul_assoc]
        induction v using induction_mid generalizing u with
        | hmid v₁ v₂ b =>
          induction u using induction_mid with
          | hmid u₁ u₂ a =>
            rw [tr_mul_e_mul_mid_mul_g h, tr_g_mul_mid_mul_e_mul h, ← mul_assoc, ← mul_assoc,
              cyc, cyc]
            exact tr_mid_mul_phiE h m (u₂ * v₁) (v₂ * u₁) a b
          | hadd x y hx hy =>
            simp only [map_add, mul_add, add_mul]
            rw [hx, hy]
          | hsmul r x hx =>
            simp only [map_smul, mul_smul_comm, smul_mul_assoc]
            rw [hx]
        | hadd x y hx hy =>
          simp only [map_add, mul_add, add_mul]
          rw [hx, hy]
        | hsmul r x hx =>
          simp only [map_smul, mul_smul_comm, smul_mul_assoc]
          rw [hx]
    | hadd x y hx hy => rw [add_mul, mul_add, map_add, map_add, hx, hy]
    | hsmul r x hx => rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, hx]

/-- If the form on `n + 1` strands is a trace, so is the form on `n + 2` strands. -/
private theorem tr_mul_comm_succ (n : ℕ)
    (ih : ∀ a b : BWMAlgebra R lam δ z (n + 1), tr (n + 1) (a * b) = tr (n + 1) (b * a))
    (a b : BWMAlgebra R lam δ z (n + 2)) : tr (n + 2) (a * b) = tr (n + 2) (b * a) := by
  -- the elements `p` with `tr (x * p) = tr (p * x)` for all `x` are closed under products
  have hmul : ∀ p q : BWMAlgebra R lam δ z (n + 2),
      (∀ x, tr (n + 2) (x * p) = tr (n + 2) (p * x)) →
      (∀ x, tr (n + 2) (x * q) = tr (n + 2) (q * x)) →
      ∀ x, tr (n + 2) (x * (p * q)) = tr (n + 2) (p * q * x) := by
    intro p q hp hq x
    rw [← mul_assoc, hq, ← mul_assoc, hp, mul_assoc]
  have hι := tr_mul_incl_comm h n ih
  have hg := tr_mul_gLast_comm h n ih
  have hgi : ∀ x, tr (n + 2) (x * gLastInv lam δ z n) = tr (n + 2) (gLastInv lam δ z n * x) := by
    intro x
    have h1 := hg (gLastInv lam δ z n * x * gLastInv lam δ z n)
    rw [Units.inv_mul_cancel_right, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at h1
    exact h1.symm
  have he : ∀ x, tr (n + 2) (x * eLast lam δ z n) = tr (n + 2) (eLast lam δ z n * x) := by
    cases n with
    | zero =>
      intro x
      obtain ⟨a, b, c, rfl⟩ := exists_eq_of_two lam δ z (Fin.last 0) x
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        (relations lam δ z).g_mul_e, (relations lam δ z).e_mul_g]
    | succ m =>
      rw [eLast_eq_conj]
      exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (fun x => hι _ x) hg) fun x => hι _ x) hgi)
        fun x => hι _ x
  -- every generator on `n + 2` strands is a last generator or comes from `n + 1` strands
  have hgen : ∀ i : Fin (n + 2 - 1), i = Fin.last n ∨
      ∃ j : Fin (n + 1 - 1), i = Fin.castLE (Nat.sub_le_sub_right (Nat.le_succ (n + 1)) 1) j := by
    intro i
    rcases Nat.lt_or_ge i.val n with hi | hi
    · exact Or.inr ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · refine Or.inl (Fin.ext ?_)
      have := i.2
      simp only [Fin.val_last]
      omega
  induction b using induction generalizing a with
  | halg r => rw [Algebra.commutes]
  | hg i =>
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hg a
    · rw [← incl_g lam δ z (Nat.le_succ (n + 1)) j]
      exact hι _ a
  | hginv i =>
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact hgi a
    · rw [← incl_g_inv lam δ z (Nat.le_succ (n + 1)) j]
      exact hι _ a
  | he i =>
    rcases hgen i with rfl | ⟨j, rfl⟩
    · exact he a
    · rw [← incl_e lam δ z (Nat.le_succ (n + 1)) j]
      exact hι _ a
  | hadd x y hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy]
  | hmul x y hx hy => exact hmul x y (fun a => hx a) (fun a => hy a) a

/-- A family of linear forms on the Birman–Wenzl–Murakami algebras that satisfies the rules of a
Markov trace is a family of traces. -/
theorem tr_mul_comm (n : ℕ) (a b : BWMAlgebra R lam δ z n) : tr n (a * b) = tr n (b * a) := by
  have hscal : ∀ k : ℕ, k ≤ 1 → ∀ a b : BWMAlgebra R lam δ z k, tr k (a * b) = tr k (b * a) := by
    intro k hk a b
    obtain ⟨r, rfl⟩ := algebraMap_surjective_of_le_one lam δ z hk a
    rw [Algebra.commutes]
  induction n with
  | zero => exact hscal 0 (Nat.zero_le 1) a b
  | succ n ih =>
    cases n with
    | zero => exact hscal 1 (le_refl 1) a b
    | succ k => exact tr_mul_comm_succ h k ih a b

end Main

/-- The rules of a Markov trace determine the family: two families with the same values `tg` and
`te` are equal. -/
theorem tr_eq {tr' : ∀ n : ℕ, BWMAlgebra R lam δ z n →ₗ[R] R} (h : MarkovRules tg te tr)
    (h' : MarkovRules tg te tr') (n : ℕ) : tr n = tr' n := by
  have hscal : ∀ k : ℕ, k ≤ 1 → tr k = tr' k := by
    intro k hk
    refine LinearMap.ext fun x => ?_
    obtain ⟨c, rfl⟩ := algebraMap_surjective_of_le_one lam δ z hk x
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, h.tr_one, h'.tr_one]
  induction n with
  | zero => exact hscal 0 (Nat.zero_le 1)
  | succ n ih =>
    cases n with
    | zero => exact hscal 1 (le_refl 1)
    | succ k =>
      refine LinearMap.ext fun x => ?_
      induction x using induction_mid with
      | hmid u v c =>
        rw [tr_mul_mid_mul h, tr_mul_mid_mul h', ih]
        cases c with
        | one => rw [Mid.val, h.tr_one, h'.tr_one]
        | g => rw [Mid.val, h.tr_g, h'.tr_g]
        | e => rw [Mid.val, h.tr_e, h'.tr_e]
      | hadd x y hx hy => rw [map_add, map_add, hx, hy]
      | hsmul r x hx => rw [map_smul, map_smul, hx]

end MarkovRules

section Wenzl

variable {K : Type*} [Field K] {r q : Kˣ}
  {tr tr' : ∀ n : ℕ, BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n →ₗ[K] K}

/-- The rules (i) to (iv) of the Markov trace on the algebras `D_n(r, q)` of Tuba and Wenzl, with
the values `r / d` and `1 / d` at the generators, are rules of a Markov trace in the sense of
`BWMAlgebra.MarkovRules`: the two conditions on the values hold for all `r` and `q`. -/
theorem markovRules_of_rules (map_one : ∀ n : ℕ, tr n 1 = 1)
    (map_g : ∀ (n : ℕ) (i : Fin (n - 1)),
      tr n (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
        BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) = r / loopValue (r : K) q)
    (map_e : ∀ (n : ℕ) (i : Fin (n - 1)),
      tr n (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) = 1 / loopValue (r : K) q)
    (map_mul_mul : ∀ (n : ℕ) (A B : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1))
      (χ : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)),
      χ = (g (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)) ∨
        χ = e (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) ∨ χ = 1 →
      tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A * χ *
          incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) B) =
        tr (n + 1) (A * B) * tr (n + 2) χ) :
    MarkovRules ((r : K) / loopValue (r : K) q) (1 / loopValue (r : K) q) tr where
  tr_one := map_one
  tr_g := map_g
  tr_e := map_e
  tr_mul_mul := map_mul_mul
  tg_eq := by rw [mul_one_div]
  te_mul := by
    rcases eq_or_ne (loopValue (r : K) q) 0 with hd | hd
    · rw [hd, div_zero, zero_mul]
    · rw [mul_one_div_cancel hd, sub_self, mul_zero]

variable (r q tr) in
/-- The rules (i) to (iv) of the Markov trace on the algebras `D_n(r, q)` of Tuba and Wenzl
force the trace property, for all `r` and `q`: a family of linear forms with the values `1`,
`r / d` and `1 / d` at `1`, the `T_i` and the `E_i`, and with the product rule along the tower, is
a family of traces. -/
theorem map_mul_comm_of_rules (map_one : ∀ n : ℕ, tr n 1 = 1)
    (map_g : ∀ (n : ℕ) (i : Fin (n - 1)),
      tr n (g r (loopValue (r : K) q) ((q : K)⁻¹ - q) i :
        BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) = r / loopValue (r : K) q)
    (map_e : ∀ (n : ℕ) (i : Fin (n - 1)),
      tr n (e r (loopValue (r : K) q) ((q : K)⁻¹ - q) i) = 1 / loopValue (r : K) q)
    (map_mul_mul : ∀ (n : ℕ) (A B : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 1))
      (χ : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)),
      χ = (g (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) :
          BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) (n + 2)) ∨
        χ = e (n := n + 2) r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Fin.last n) ∨ χ = 1 →
      tr (n + 2) (incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) A * χ *
          incl r (loopValue (r : K) q) ((q : K)⁻¹ - q) (Nat.le_succ (n + 1)) B) =
        tr (n + 1) (A * B) * tr (n + 2) χ)
    (n : ℕ) (a b : BWMAlgebra K r (loopValue (r : K) q) ((q : K)⁻¹ - q) n) :
    tr n (a * b) = tr n (b * a) :=
  (markovRules_of_rules map_one map_g map_e map_mul_mul).tr_mul_comm n a b

/-- The Markov trace on the algebras `D_n(r, q)` of Tuba and Wenzl is unique: two families that
are Markov traces for the same `r` and `q` are equal. -/
theorem IsMarkovTrace.eq (h : IsMarkovTrace r q tr) (h' : IsMarkovTrace r q tr') : tr = tr' :=
  funext fun n =>
    (markovRules_of_rules h.map_one h.map_g h.map_e h.map_mul_mul).tr_eq
      (markovRules_of_rules h'.map_one h'.map_g h'.map_e h'.map_mul_mul) n

end Wenzl

end BWMAlgebra
