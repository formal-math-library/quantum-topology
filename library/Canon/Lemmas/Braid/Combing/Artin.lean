import Canon.Braid.Pure
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.Braid.Stabilisation
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Artin's action of the braid group on the free group

This file has five parts: word identities for elements of a group that satisfy the braid
relations, the Artin automorphisms of a free group with a criterion for the equality of
conjugates of a letter, the Artin generators as a family indexed by the natural numbers, Artin's
action of the braid group on `n` strands on the free group on `n` letters, and the values of
this action on the pure braids `A_{k, m}`.
-/

/-!
## Word identities for braid generators

Let `t 0, t 1, …` be elements of a group such that `t i` and `t j` commute for `i + 2 ≤ j` and
`t i`, `t (i + 1)` satisfy the braid relation for `i + 1 < N`. This part proves the identities
between the descending products `t (k + d - 1) ⋯ t k` and the conjugates
`pureGen t k d = (t (k + d) ⋯ t (k + 1)) (t k)² (t (k + d) ⋯ t (k + 1))⁻¹` that are used to comb
pure braids: in the braid group, `pureGen t k d` is the pure braid generator `A_{k, k + d + 1}`.
-/

namespace Braid

namespace Combing

variable {G : Type*} [Group G]

/-- From the braid relation: `a b⁻¹ a⁻¹ = b⁻¹ a⁻¹ b`. -/
theorem braid_inv {a b : G} (h : a * b * a = b * a * b) : a * b⁻¹ * a⁻¹ = b⁻¹ * a⁻¹ * b := by
  have e : b * a * (b⁻¹ * a⁻¹ * b) * (a * b) = b * a * (a * b⁻¹ * a⁻¹) * (a * b) := by
    calc b * a * (b⁻¹ * a⁻¹ * b) * (a * b) = b * a * b⁻¹ * a⁻¹ * (b * a * b) := by group
      _ = b * a * b⁻¹ * a⁻¹ * (a * b * a) := by rw [h]
      _ = b * a * (a * b⁻¹ * a⁻¹) * (a * b) := by group
  exact (mul_left_cancel (mul_right_cancel e)).symm

/-- From the braid relation: `a b a⁻¹ = b⁻¹ a b`. -/
theorem braid_conj {a b : G} (h : a * b * a = b * a * b) : a * b * a⁻¹ = b⁻¹ * a * b := by
  calc a * b * a⁻¹ = b⁻¹ * (b * a * b) * a⁻¹ := by group
    _ = b⁻¹ * (a * b * a) * a⁻¹ := by rw [h]
    _ = b⁻¹ * a * b := by group

/-- In the braid group on three strands: `σ₁ (σ₂ σ₁² σ₂⁻¹) σ₁⁻¹ = σ₂²`. -/
theorem braid_conj_sq {a b : G} (h : a * b * a = b * a * b) :
    a * (b * (a * a) * b⁻¹) * a⁻¹ = b * b := by
  calc a * (b * (a * a) * b⁻¹) * a⁻¹ = (a * b * a) * (a * b⁻¹ * a⁻¹) := by group
    _ = (b * a * b) * (b⁻¹ * a⁻¹ * b) := by rw [h, braid_inv h]
    _ = b * b := by group

/-- In the braid group on three strands: `σ₁ σ₂² σ₁⁻¹ = σ₂⁻² (σ₂ σ₁² σ₂⁻¹) σ₂²`. -/
theorem braid_conj_sq' {a b : G} (h : a * b * a = b * a * b) :
    a * (b * b) * a⁻¹ = (b * b)⁻¹ * (b * (a * a) * b⁻¹) * (b * b) := by
  calc a * (b * b) * a⁻¹ = (a * b * a⁻¹) * (a * b * a⁻¹) := by group
    _ = (b⁻¹ * a * b) * (b⁻¹ * a * b) := by rw [braid_conj h]
    _ = (b * b)⁻¹ * (b * (a * a) * b⁻¹) * (b * b) := by group

variable (t : ℕ → G)

/-- The descending product `t (k + d - 1) ⋯ t (k + 1) t k` of `d` consecutive generators. -/
def descProd (k : ℕ) : ℕ → G
  | 0 => 1
  | d + 1 => t (k + d) * descProd k d

/-- The conjugate `(t (k + d) ⋯ t (k + 1)) (t k)² (t (k + d) ⋯ t (k + 1))⁻¹`, defined by
recursion on `d`. In the braid group it is the pure braid generator `A_{k, k + d + 1}`. -/
def pureGen (k : ℕ) : ℕ → G
  | 0 => t k * t k
  | d + 1 => t (k + d + 1) * pureGen k d * (t (k + d + 1))⁻¹

/-- The descending product of no generators is `1`. -/
@[simp]
theorem descProd_zero (k : ℕ) : descProd t k 0 = 1 :=
  rfl

/-- The descending product of `d + 1` generators starts with `t (k + d)`. -/
theorem descProd_succ (k d : ℕ) : descProd t k (d + 1) = t (k + d) * descProd t k d :=
  rfl

/-- The first conjugate in the family `pureGen` is the square `(t k)²`. -/
@[simp]
theorem pureGen_zero (k : ℕ) : pureGen t k 0 = t k * t k :=
  rfl

/-- The recursion for `pureGen`: conjugation by the next generator. -/
theorem pureGen_succ (k d : ℕ) :
    pureGen t k (d + 1) = t (k + d + 1) * pureGen t k d * (t (k + d + 1))⁻¹ :=
  rfl

/-- Splitting off the last factor of a descending product. -/
theorem descProd_succ' (k d : ℕ) : descProd t k (d + 1) = descProd t (k + 1) d * t k := by
  induction d with
  | zero => simp [descProd_succ]
  | succ d ih =>
    rw [descProd_succ, ih, descProd_succ, mul_assoc]
    congr 2
    ring_nf

/-- `pureGen` is the conjugate of a square by a descending product. -/
theorem pureGen_eq (k d : ℕ) :
    pureGen t k d = descProd t (k + 1) d * (t k * t k) * (descProd t (k + 1) d)⁻¹ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pureGen_succ, ih, descProd_succ]
    have : k + 1 + d = k + d + 1 := by ring
    rw [this]
    group

/-- A descending product times its last generator, in terms of `pureGen`. -/
theorem descProd_succ_mul_gen (k d : ℕ) :
    descProd t k (d + 1) * t k = pureGen t k d * descProd t (k + 1) d := by
  rw [descProd_succ', pureGen_eq]
  group

/-- A descending product times the inverse of the next generator, in terms of `pureGen`. -/
theorem descProd_mul_gen_inv (k d : ℕ) :
    descProd t (k + 1) d * (t k)⁻¹ = (pureGen t k d)⁻¹ * descProd t k (d + 1) := by
  rw [descProd_succ', pureGen_eq]
  group

variable {t}

section

variable (hc : ∀ i j, i + 2 ≤ j → Commute (t i) (t j))
include hc

/-- A generator commutes with a descending product of generators of much larger index. -/
theorem commute_descProd_of_lt {j k : ℕ} (h : j + 2 ≤ k) (d : ℕ) :
    Commute (t j) (descProd t k d) := by
  induction d with
  | zero => simp
  | succ d ih => exact (hc j (k + d) (by omega)).mul_right ih

/-- A generator commutes with a descending product of generators of much smaller index. -/
theorem commute_descProd_of_gt {j k : ℕ} (d : ℕ) (h : k + d + 1 ≤ j) :
    Commute (t j) (descProd t k d) := by
  induction d with
  | zero => simp
  | succ d ih => exact (hc (k + d) j (by omega)).symm.mul_right (ih (by omega))

/-- A generator commutes with `pureGen t k d` when its index is much smaller than `k`. -/
theorem commute_pureGen_of_lt {j k : ℕ} (h : j + 2 ≤ k) (d : ℕ) :
    Commute (t j) (pureGen t k d) := by
  rw [pureGen_eq]
  have h1 := commute_descProd_of_lt hc (show j + 2 ≤ k + 1 by omega) d
  have h2 := hc j k h
  exact (h1.mul_right (h2.mul_right h2)).mul_right h1.inv_right

/-- A generator commutes with `pureGen t k d` when its index is much larger than `k + d`. -/
theorem commute_pureGen_of_gt {j k : ℕ} (d : ℕ) (h : k + d + 2 ≤ j) :
    Commute (t j) (pureGen t k d) := by
  rw [pureGen_eq]
  have h1 := commute_descProd_of_gt hc (j := j) (k := k + 1) d (by omega)
  have h2 := (hc k j (by omega)).symm
  exact (h1.mul_right (h2.mul_right h2)).mul_right h1.inv_right

end

section

variable {N : ℕ} (hc : ∀ i j, i + 2 ≤ j → Commute (t i) (t j))
  (hb : ∀ i, i + 1 < N → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
include hc hb

/-- Moving a generator through a descending product lowers its index by one. -/
theorem descProd_mul_gen {k d i : ℕ} (hi : i + 1 < d) (hN : k + d ≤ N) :
    descProd t k d * t (k + i + 1) = t (k + i) * descProd t k d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_or_ge (i + 1) d with h | h
    · rw [descProd_succ, mul_assoc, ih h (by omega), ← mul_assoc, ← mul_assoc,
        (hc (k + i) (k + d) (by omega)).eq]
    · obtain rfl : d = i + 1 := by omega
      have h1 : Commute (t (k + i + 1)) (descProd t k i) :=
        commute_descProd_of_gt hc i (by omega)
      have h2 := hb (k + i) (by omega)
      rw [descProd_succ, descProd_succ]
      calc t (k + (i + 1)) * (t (k + i) * descProd t k i) * t (k + i + 1)
          = t (k + i + 1) * t (k + i) * (descProd t k i * t (k + i + 1)) := by
            rw [show k + (i + 1) = k + i + 1 from rfl]; group
        _ = t (k + i + 1) * t (k + i) * (t (k + i + 1) * descProd t k i) := by rw [h1.eq]
        _ = t (k + i + 1) * t (k + i) * t (k + i + 1) * descProd t k i := by group
        _ = t (k + i) * t (k + i + 1) * t (k + i) * descProd t k i := by rw [h2]
        _ = t (k + i) * (t (k + (i + 1)) * (t (k + i) * descProd t k i)) := by
            rw [show k + (i + 1) = k + i + 1 from rfl]; group

/-- A generator whose index lies strictly between `k` and `k + d` commutes with `pureGen t k d`. -/
theorem commute_pureGen_mid {k d j : ℕ} (h1 : k < j) (h2 : j < k + d) (hN : k + d < N) :
    Commute (t j) (pureGen t k d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_or_ge j (k + d) with h | h
    · rw [pureGen_succ]
      have hjc : Commute (t j) (t (k + d + 1)) := hc j (k + d + 1) (by omega)
      exact (hjc.mul_right (ih h (by omega))).mul_right hjc.inv_right
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      obtain rfl : j = k + e + 1 := by omega
      have hbP : Commute (t (k + e + 2)) (pureGen t k e) :=
        commute_pureGen_of_gt hc e (by omega)
      have hbr := hb (k + e + 1) (by omega)
      have hbr' : t (k + e + 2) * (t (k + e + 1))⁻¹ * (t (k + e + 2))⁻¹ =
          (t (k + e + 1))⁻¹ * (t (k + e + 2))⁻¹ * t (k + e + 1) := braid_inv hbr.symm
      rw [pureGen_succ, pureGen_succ]
      change t (k + e + 1) * (t (k + e + 2) * (t (k + e + 1) * pureGen t k e *
        (t (k + e + 1))⁻¹) * (t (k + e + 2))⁻¹) = t (k + e + 2) * (t (k + e + 1) * pureGen t k e *
        (t (k + e + 1))⁻¹) * (t (k + e + 2))⁻¹ * t (k + e + 1)
      calc t (k + e + 1) * (t (k + e + 2) * (t (k + e + 1) * pureGen t k e *
            (t (k + e + 1))⁻¹) * (t (k + e + 2))⁻¹)
          = (t (k + e + 1) * t (k + e + 2) * t (k + e + 1)) * pureGen t k e *
            (t (k + e + 1))⁻¹ * (t (k + e + 2))⁻¹ := by group
        _ = t (k + e + 2) * t (k + e + 1) * (t (k + e + 2) * pureGen t k e) *
            (t (k + e + 1))⁻¹ * (t (k + e + 2))⁻¹ := by rw [hbr]; group
        _ = t (k + e + 2) * t (k + e + 1) * pureGen t k e *
            (t (k + e + 2) * (t (k + e + 1))⁻¹ * (t (k + e + 2))⁻¹) := by rw [hbP.eq]; group
        _ = t (k + e + 2) * (t (k + e + 1) * pureGen t k e *
            (t (k + e + 1))⁻¹) * (t (k + e + 2))⁻¹ * t (k + e + 1) := by rw [hbr']; group

/-- Conjugation by `t k` turns `A_{k, m}` into `A_{k + 1, m}`. -/
theorem conj_pureGen_self {k e : ℕ} (hN : k + e + 1 < N) :
    t k * pureGen t k (e + 1) * (t k)⁻¹ = pureGen t (k + 1) e := by
  induction e with
  | zero => exact braid_conj_sq (hb k (by omega))
  | succ e ih =>
    have hkc : Commute (t k) (t (k + (e + 1) + 1)) := hc k _ (by omega)
    rw [pureGen_succ t k (e + 1), pureGen_succ t (k + 1) e, ← ih (by omega),
      show k + 1 + e + 1 = k + (e + 1) + 1 by omega]
    calc t k * (t (k + (e + 1) + 1) * pureGen t k (e + 1) * (t (k + (e + 1) + 1))⁻¹) * (t k)⁻¹
        = (t k * t (k + (e + 1) + 1)) * pureGen t k (e + 1) *
          (t k * t (k + (e + 1) + 1))⁻¹ := by group
      _ = (t (k + (e + 1) + 1) * t k) * pureGen t k (e + 1) *
          (t (k + (e + 1) + 1) * t k)⁻¹ := by rw [hkc.eq]
      _ = t (k + (e + 1) + 1) * (t k * pureGen t k (e + 1) * (t k)⁻¹) *
          (t (k + (e + 1) + 1))⁻¹ := by group

/-- Conjugation by `t k` turns `A_{k + 1, m}` into `A_{k + 1, m}⁻¹ A_{k, m} A_{k + 1, m}`. -/
theorem conj_pureGen_succ {k e : ℕ} (hN : k + e + 1 < N) :
    t k * pureGen t (k + 1) e * (t k)⁻¹ =
      (pureGen t (k + 1) e)⁻¹ * pureGen t k (e + 1) * pureGen t (k + 1) e := by
  induction e with
  | zero => exact braid_conj_sq' (hb k (by omega))
  | succ e ih =>
    have hkc : Commute (t k) (t (k + (e + 1) + 1)) := hc k _ (by omega)
    rw [pureGen_succ t k (e + 1), pureGen_succ t (k + 1) e,
      show k + 1 + e + 1 = k + (e + 1) + 1 by omega]
    calc t k * (t (k + (e + 1) + 1) * pureGen t (k + 1) e * (t (k + (e + 1) + 1))⁻¹) * (t k)⁻¹
        = (t k * t (k + (e + 1) + 1)) * pureGen t (k + 1) e *
          (t k * t (k + (e + 1) + 1))⁻¹ := by group
      _ = (t (k + (e + 1) + 1) * t k) * pureGen t (k + 1) e *
          (t (k + (e + 1) + 1) * t k)⁻¹ := by rw [hkc.eq]
      _ = t (k + (e + 1) + 1) * (t k * pureGen t (k + 1) e * (t k)⁻¹) *
          (t (k + (e + 1) + 1))⁻¹ := by group
      _ = t (k + (e + 1) + 1) * ((pureGen t (k + 1) e)⁻¹ * pureGen t k (e + 1) *
          pureGen t (k + 1) e) * (t (k + (e + 1) + 1))⁻¹ := by rw [ih (by omega)]
      _ = _ := by group

end

end Combing

end Braid

/-!
## Automorphisms and conjugates in free groups

This part has two halves: the Artin automorphisms of a free group, and a criterion for the
equality of conjugates of a letter.
-/

/-!
### The Artin automorphisms of a free group

For two letters `a ≠ b` of a free group the substitution `x_a ↦ x_b`, `x_b ↦ x_b⁻¹ x_a x_b`
(all other letters fixed) is an automorphism. Automorphisms of disjoint pairs of letters commute,
and those of two pairs `(a, b)`, `(b, c)` satisfy the braid relation. These are the images of the
Artin generators under Artin's action of the braid group on the free group.
-/

namespace Braid

namespace Combing

variable {α : Type*} [DecidableEq α]

/-- The substitution `x_a ↦ x_b`, `x_b ↦ x_b⁻¹ x_a x_b`, other letters fixed. -/
def swapFun (a b : α) (c : α) : FreeGroup α :=
  if c = a then FreeGroup.of b
  else if c = b then (FreeGroup.of b)⁻¹ * FreeGroup.of a * FreeGroup.of b
  else FreeGroup.of c

/-- The substitution `x_a ↦ x_a x_b x_a⁻¹`, `x_b ↦ x_a`, other letters fixed. -/
def swapInvFun (a b : α) (c : α) : FreeGroup α :=
  if c = a then FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹
  else if c = b then FreeGroup.of a
  else FreeGroup.of c

/-- The endomorphism of the free group given by `swapFun`. -/
def swapHom (a b : α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift (swapFun a b)

/-- The endomorphism of the free group given by `swapInvFun`. -/
def swapInvHom (a b : α) : FreeGroup α →* FreeGroup α :=
  FreeGroup.lift (swapInvFun a b)

/-- The endomorphism `swapHom a b` sends a letter to its image under `swapFun a b`. -/
@[simp]
theorem swapHom_of (a b c : α) : swapHom a b (FreeGroup.of c) = swapFun a b c := by
  simp [swapHom]

/-- The endomorphism `swapInvHom a b` sends a letter to its image under `swapInvFun a b`. -/
@[simp]
theorem swapInvHom_of (a b c : α) : swapInvHom a b (FreeGroup.of c) = swapInvFun a b c := by
  simp [swapInvHom]

/-- The substitution `swapFun a b` sends `x_a` to `x_b`. -/
theorem swapFun_left (a b : α) : swapFun a b a = FreeGroup.of b := by
  simp [swapFun]

/-- The substitution `swapFun a b` sends `x_b` to `x_b⁻¹ x_a x_b`. -/
theorem swapFun_right {a b : α} (h : a ≠ b) :
    swapFun a b b = (FreeGroup.of b)⁻¹ * FreeGroup.of a * FreeGroup.of b := by
  simp [swapFun, h.symm]

/-- The substitution `swapFun a b` fixes the letters other than `x_a` and `x_b`. -/
theorem swapFun_of_ne {a b c : α} (ha : c ≠ a) (hb : c ≠ b) : swapFun a b c = FreeGroup.of c := by
  simp [swapFun, ha, hb]

/-- The substitution `swapInvFun a b` sends `x_a` to `x_a x_b x_a⁻¹`. -/
theorem swapInvFun_left (a b : α) :
    swapInvFun a b a = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of a)⁻¹ := by
  simp [swapInvFun]

/-- The substitution `swapInvFun a b` sends `x_b` to `x_a`. -/
theorem swapInvFun_right {a b : α} (h : a ≠ b) : swapInvFun a b b = FreeGroup.of a := by
  simp [swapInvFun, h.symm]

/-- The substitution `swapInvFun a b` fixes the letters other than `x_a` and `x_b`. -/
theorem swapInvFun_of_ne {a b c : α} (ha : c ≠ a) (hb : c ≠ b) :
    swapInvFun a b c = FreeGroup.of c := by
  simp [swapInvFun, ha, hb]

/-- For distinct letters, `swapInvHom a b` is a right inverse of `swapHom a b`. -/
theorem swapHom_comp_swapInvHom {a b : α} (h : a ≠ b) :
    (swapHom a b).comp (swapInvHom a b) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun c => ?_
  by_cases hca : c = a
  · subst hca
    simp only [MonoidHom.comp_apply, swapInvHom_of, swapInvFun_left, map_mul, map_inv, swapHom_of,
      swapFun_left, swapFun_right h, MonoidHom.id_apply]
    group
  · by_cases hcb : c = b
    · subst hcb
      simp [swapInvFun_right h, swapFun_left]
    · simp [swapInvFun_of_ne hca hcb, swapFun_of_ne hca hcb]

/-- For distinct letters, `swapInvHom a b` is a left inverse of `swapHom a b`. -/
theorem swapInvHom_comp_swapHom {a b : α} (h : a ≠ b) :
    (swapInvHom a b).comp (swapHom a b) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun c => ?_
  by_cases hca : c = a
  · subst hca
    simp [swapInvFun_right h, swapFun_left]
  · by_cases hcb : c = b
    · subst hcb
      simp only [MonoidHom.comp_apply, swapHom_of, swapFun_right h, map_mul, map_inv,
        swapInvHom_of, swapInvFun_right h, swapInvFun_left, MonoidHom.id_apply]
      group
    · simp [swapInvFun_of_ne hca hcb, swapFun_of_ne hca hcb]

/-- The Artin automorphism of a pair of letters: `x_a ↦ x_b`, `x_b ↦ x_b⁻¹ x_a x_b`, other letters
fixed. For `a = b` it is the identity. -/
def swapAut (a b : α) : MulAut (FreeGroup α) :=
  if h : a = b then 1 else
    { toFun := swapHom a b
      invFun := swapInvHom a b
      left_inv := fun x => by
        have := DFunLike.congr_fun (swapInvHom_comp_swapHom h) x
        simpa using this
      right_inv := fun x => by
        have := DFunLike.congr_fun (swapHom_comp_swapInvHom h) x
        simpa using this
      map_mul' := map_mul _ }

/-- For distinct letters the automorphism `swapAut a b` is the endomorphism `swapHom a b`. -/
theorem swapAut_apply {a b : α} (h : a ≠ b) (x : FreeGroup α) :
    swapAut a b x = swapHom a b x := by
  simp only [swapAut, dif_neg h]
  rfl

/-- The value of the automorphism `swapAut a b` on a letter, for distinct `a` and `b`. -/
theorem swapAut_of {a b : α} (h : a ≠ b) (c : α) :
    swapAut a b (FreeGroup.of c) = swapFun a b c := by
  rw [swapAut_apply h, swapHom_of]

/-- For distinct letters the inverse of `swapAut a b` is the endomorphism `swapInvHom a b`. -/
theorem swapAut_inv_apply {a b : α} (h : a ≠ b) (x : FreeGroup α) :
    (swapAut a b)⁻¹ x = swapInvHom a b x := by
  simp only [swapAut, dif_neg h]
  rfl

/-- The value of the inverse of `swapAut a b` on a letter, for distinct `a` and `b`. -/
theorem swapAut_inv_of {a b : α} (h : a ≠ b) (c : α) :
    (swapAut a b)⁻¹ (FreeGroup.of c) = swapInvFun a b c := by
  rw [swapAut_inv_apply h, swapInvHom_of]

omit [DecidableEq α] in
/-- Two automorphisms of the free group that agree on the letters are equal. -/
theorem mulAut_ext {f g : MulAut (FreeGroup α)} (h : ∀ c, f (FreeGroup.of c) = g (FreeGroup.of c)) :
    f = g := by
  apply MulEquiv.toMonoidHom_injective
  exact FreeGroup.ext_hom _ _ h

/-- Artin automorphisms of two disjoint pairs of letters commute. -/
theorem swapAut_comm {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : swapAut a b * swapAut c d = swapAut c d * swapAut a b := by
  refine mulAut_ext fun e => ?_
  simp only [MulAut.mul_apply, swapAut_of hab, swapAut_of hcd]
  by_cases hea : e = a
  · subst hea
    simp [swapFun, swapAut_of hab, swapAut_of hcd, hac, had, hbc, hbd]
  by_cases heb : e = b
  · subst heb
    simp [swapFun, swapAut_of hab, swapAut_of hcd, hab.symm, hac, had, hbc, hbd]
  by_cases hec : e = c
  · subst hec
    simp [swapFun, swapAut_of hab, swapAut_of hcd, hac.symm, had.symm, hbc.symm, hbd.symm]
  by_cases hed : e = d
  · subst hed
    simp [swapFun, swapAut_of hab, swapAut_of hcd, hcd.symm, hac.symm, had.symm, hbc.symm,
      hbd.symm]
  simp [swapFun, swapAut_of hab, swapAut_of hcd, hea, heb, hec, hed]

/-- The braid relation between the Artin automorphisms of the pairs `(a, b)` and `(b, c)`. -/
theorem swapAut_braid {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    swapAut a b * swapAut b c * swapAut a b = swapAut b c * swapAut a b * swapAut b c := by
  refine mulAut_ext fun e => ?_
  simp only [MulAut.mul_apply, swapAut_of hab, swapAut_of hbc]
  by_cases hea : e = a
  · subst hea
    simp [swapFun, swapAut_of hab, swapAut_of hbc, hab, hac, hac.symm, hbc.symm]
  by_cases heb : e = b
  · subst heb
    simp [swapFun, swapAut_of hab, swapAut_of hbc, hab, hab.symm, hac, hac.symm, hbc.symm]
  by_cases hec : e = c
  · subst hec
    simp only [swapFun, swapAut_of hab, swapAut_of hbc, hab, hab.symm, hac, hac.symm, hbc,
      hbc.symm, map_mul, map_inv, if_true, if_false]
    group
  simp [swapFun, swapAut_of hab, swapAut_of hbc, hea, heb, hec]

/-- Artin automorphisms are compatible with injective renamings of the letters. -/
theorem map_swapAut {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (a b : α) (x : FreeGroup α) :
    FreeGroup.map f (swapAut a b x) = swapAut (f a) (f b) (FreeGroup.map f x) := by
  by_cases hab : a = b
  · subst hab
    simp [swapAut]
  have hab' : f a ≠ f b := fun h => hab (hf h)
  have key : (FreeGroup.map f).comp (swapAut a b).toMonoidHom =
      (swapAut (f a) (f b)).toMonoidHom.comp (FreeGroup.map f) := by
    refine FreeGroup.ext_hom _ _ fun c => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, swapAut_of hab, FreeGroup.map.of,
      swapAut_of hab']
    by_cases hca : c = a
    · subst hca
      simp [swapFun]
    by_cases hcb : c = b
    · subst hcb
      simp [swapFun, Ne.symm hab, Ne.symm hab']
    · have h1 : f c ≠ f a := fun h => hca (hf h)
      have h2 : f c ≠ f b := fun h => hcb (hf h)
      simp [swapFun, hca, hcb, h1, h2]
  exact DFunLike.congr_fun key x

end Combing

end Braid

/-!
### Conjugates of a letter in a free group

If two conjugates `w x_m w⁻¹` and `w' x_m w'⁻¹` of a letter of a free group are equal, then `w`
and `w'` have the same image in the quotient in which the letter `x_m` is killed. The proof lets
the free group act on its integral group ring by affine maps, `x_m` by `v ↦ v + 1` and every
other letter by left multiplication; the image of `0` under `w x_m w⁻¹` is then the image of `w`
in the quotient (this is the derivative of Fox with respect to `x_m`).
-/

namespace Braid

namespace Combing

/-- The endomorphism of the free group on the natural numbers that kills the letter `x_m` and
fixes the other letters. -/
def killHom (m : ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i = m then 1 else FreeGroup.of i

/-- The endomorphism `killHom m` kills the letter `x_m`. -/
@[simp]
theorem killHom_of_self (m : ℕ) : killHom m (FreeGroup.of m) = 1 := by
  simp [killHom]

/-- The endomorphism `killHom m` fixes the letters other than `x_m`. -/
theorem killHom_of_ne {m i : ℕ} (h : i ≠ m) : killHom m (FreeGroup.of i) = FreeGroup.of i := by
  simp [killHom, h]

/-- The action of the free group on its integral group ring by affine maps in which the letter
`x_m` acts by `v ↦ v + 1` and every other letter by left multiplication. -/
noncomputable def foxPerm (m : ℕ) :
    FreeGroup ℕ →* Equiv.Perm (MonoidAlgebra ℤ (FreeGroup ℕ)) :=
  FreeGroup.lift fun i =>
    if i = m then Equiv.addRight 1
    else Units.mulLeft (Units.map (MonoidAlgebra.of ℤ (FreeGroup ℕ)) (toUnits (FreeGroup.of i)))

/-- The maps of `foxPerm m` are affine, with linear part the left multiplication by the image of
the group element in the quotient by `x_m`. -/
theorem foxPerm_add (m : ℕ) (g : FreeGroup ℕ) (v u : MonoidAlgebra ℤ (FreeGroup ℕ)) :
    foxPerm m g (v + u) = foxPerm m g v + MonoidAlgebra.of ℤ (FreeGroup ℕ) (killHom m g) * u := by
  induction g using FreeGroup.induction_on generalizing v u with
  | C1 => simp only [map_one, Equiv.Perm.one_apply, one_mul]
  | of i =>
    by_cases h : i = m
    · subst h
      simp only [killHom_of_self, map_one, one_mul]
      simp [foxPerm, add_right_comm]
    · simp [foxPerm, h, killHom_of_ne h, mul_add]
  | inv_of i _ =>
    by_cases h : i = m
    · subst h
      simp only [map_inv, killHom_of_self, inv_one, map_one, one_mul]
      simp [foxPerm, add_right_comm]
    · simp [foxPerm, h, killHom_of_ne h, mul_add]
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx, map_mul, map_mul, mul_assoc]

/-- The image of `0` under the affine map of a conjugate `w x_m w⁻¹` is the image of `w` in the
quotient by `x_m`. -/
theorem foxPerm_conj (m : ℕ) (w : FreeGroup ℕ) :
    foxPerm m (w * FreeGroup.of m * w⁻¹) 0 = MonoidAlgebra.of ℤ (FreeGroup ℕ) (killHom m w) := by
  have h1 : foxPerm m (FreeGroup.of m) (foxPerm m w⁻¹ 0) = foxPerm m w⁻¹ 0 + 1 := by
    simp [foxPerm]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, foxPerm_add,
    ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, zero_add,
    mul_one]

/-- Equal conjugates of the letter `x_m` have conjugating elements with the same image in the
quotient by `x_m`. -/
theorem killHom_eq_of_conj_eq {m : ℕ} {w w' : FreeGroup ℕ}
    (h : w * FreeGroup.of m * w⁻¹ = w' * FreeGroup.of m * w'⁻¹) : killHom m w = killHom m w' := by
  have h1 := foxPerm_conj m w
  rw [h, foxPerm_conj] at h1
  exact (MonoidAlgebra.of_injective h1).symm

end Combing

end Braid

/-!
## The Artin generators as a family indexed by the natural numbers

To avoid arithmetic in `Fin (n - 1)`, the Artin generators of the braid group on `n` strands are
extended to a family `Braid.Combing.gen n : ℕ → BraidGroup n` that is `1` outside the range of
the indices. The family satisfies far commutation everywhere and the braid relation inside the
range, so the word identities of the first part apply to it. The conjugates
`pureGen (gen n) k d` are the pure braids `Braid.PureBraidGroup.A k (k + d + 1)`.
-/

namespace Braid

namespace Combing

open BraidGroup

/-- The Artin generator `σ i` of the braid group on `n` strands for `i < n - 1`, and `1` for the
other natural numbers `i`. -/
def gen (n i : ℕ) : BraidGroup n :=
  if h : i < n - 1 then σ ⟨i, h⟩ else 1

/-- For `i < n - 1` the element `gen n i` is the Artin generator `σ i`. -/
theorem gen_of_lt {n i : ℕ} (h : i < n - 1) : gen n i = σ ⟨i, h⟩ :=
  dif_pos h

/-- For `i ≥ n - 1` the element `gen n i` is `1`. -/
theorem gen_of_not_lt {n i : ℕ} (h : ¬i < n - 1) : gen n i = 1 :=
  dif_neg h

/-- The element `gen n i` at the value of an index `i : Fin (n - 1)` is `σ i`. -/
@[simp]
theorem gen_val {n : ℕ} (i : Fin (n - 1)) : gen n i.val = σ i :=
  gen_of_lt i.isLt

/-- Far commutation for the family `gen n`. -/
theorem gen_commute (n : ℕ) (i j : ℕ) (h : i + 2 ≤ j) : Commute (gen n i) (gen n j) := by
  by_cases hj : j < n - 1
  · have hi : i < n - 1 := by omega
    rw [gen_of_lt hi, gen_of_lt hj]
    exact σ_comm (by simpa using h)
  · rw [gen_of_not_lt hj]
    exact Commute.one_right _

/-- The braid relation for the family `gen n`, inside the range of the indices. -/
theorem gen_braid (n : ℕ) (i : ℕ) (h : i + 1 < n - 1) :
    gen n i * gen n (i + 1) * gen n i = gen n (i + 1) * gen n i * gen n (i + 1) := by
  rw [gen_of_lt (show i < n - 1 by omega), gen_of_lt h]
  exact σ_braid rfl

/-- The inclusion `B_n → B_{n+1}` preserves the generators. -/
theorem inclSucc_gen {n i : ℕ} (h : i < n - 1) : inclSucc n (gen n i) = gen (n + 1) i := by
  rw [gen_of_lt h, inclSucc_σ, gen_of_lt (show i < n + 1 - 1 by omega)]

/-- Induction on braids: a property that holds for `1` and is preserved by right multiplication
with the generators and their inverses holds for all braids. -/
theorem gen_induction {n : ℕ} {C : BraidGroup n → Prop} (one : C 1)
    (mul_gen : ∀ g i, i < n - 1 → C g → C (g * gen n i))
    (mul_gen_inv : ∀ g i, i < n - 1 → C g → C (g * (gen n i)⁻¹)) (g : BraidGroup n) : C g := by
  have hg : g ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact one
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    rw [← gen_val]
    exact mul_gen x i.val i.isLt ih
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    rw [← gen_val]
    exact mul_gen_inv x i.val i.isLt ih

/-- The permutation of a generator inside the range is a transposition of neighbours. -/
theorem toPerm_gen {n i : ℕ} (h : i < n - 1) :
    toPerm n (gen n i) = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [gen_of_lt h, toPerm_σ_eq_swap]

/-- The pure braid `A k (k + d + 1)` is the conjugate `pureGen (gen n) k d`. -/
theorem pureGen_gen_eq_A {n : ℕ} (k d : ℕ) (h : k + d + 1 < n) :
    pureGen (gen n) k d = PureBraidGroup.A (⟨k, by omega⟩ : Fin n) ⟨k + d + 1, h⟩ := by
  induction d with
  | zero =>
    have h1 := PureBraidGroup.A_adjacent (n := n) ⟨k, by omega⟩
    simp only at h1
    rw [pureGen_zero, gen_of_lt (show k < n - 1 by omega), ← pow_two, ← h1]
  | succ d ih =>
    have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + d + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have h2 := PureBraidGroup.A_succ_right hlt (show k + d + 1 + 1 < n by omega)
    simp only at h2
    rw [pureGen_succ, ih (by omega), gen_of_lt (show k + d + 1 < n - 1 by omega)]
    exact h2.symm

end Combing

end Braid

/-!
## Artin's action of the braid group on the free group

The braid group on `n` strands acts on the free group on `n` letters: the generator `σ i` acts by
`x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}` and fixes the other letters. With this
convention, conjugation of the pure braids `A_{k, n}` of `B_{n+1}` by a braid of `B_n` is Artin's
action on the letters `x_k`.

For computations the same action is also defined on the free group on the natural numbers
(`Braid.Combing.artinNat`), where it is compatible with the inclusions `B_n → B_{n+1}`; the two
versions correspond under the inclusion of the letters `Fin n → ℕ`.
-/

namespace Braid

open BraidGroup

namespace Combing

/-- Artin's action of the braid group on `n` strands on the free group on the natural numbers:
`σ i` acts by `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`. -/
def artinNat (n : ℕ) : BraidGroup n →* MulAut (FreeGroup ℕ) :=
  lift (fun i => swapAut i.val (i.val + 1))
    (fun i j h => swapAut_comm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun i j h => by
      rw [← h]
      exact swapAut_braid (by omega) (by omega) (by omega))

/-- Under Artin's action on the free group on the natural numbers, `σ i` acts by the
automorphism `swapAut i (i + 1)`. -/
@[simp]
theorem artinNat_σ {n : ℕ} (i : Fin (n - 1)) : artinNat n (σ i) = swapAut i.val (i.val + 1) :=
  lift_σ _ _ _ i

/-- Under Artin's action on the free group on the natural numbers, `gen n i` acts by the
automorphism `swapAut i (i + 1)`, for `i < n - 1`. -/
theorem artinNat_gen {n i : ℕ} (h : i < n - 1) : artinNat n (gen n i) = swapAut i (i + 1) := by
  rw [gen_of_lt h, artinNat_σ]

/-- The action on the free group on the natural numbers is compatible with the inclusion
`B_n → B_{n+1}`. -/
theorem artinNat_inclSucc (n : ℕ) (β : BraidGroup n) :
    artinNat (n + 1) (inclSucc n β) = artinNat n β := by
  have h : (artinNat (n + 1)).comp (inclSucc n) = artinNat n := by
    ext i : 1
    simp
  exact DFunLike.congr_fun h β

/-- A braid on `n` strands fixes the letters `x_k` with `n ≤ k`. -/
theorem artinNat_of_ge {n : ℕ} (β : BraidGroup n) {k : ℕ} (hk : n ≤ k) :
    artinNat n β (FreeGroup.of k) = FreeGroup.of k := by
  induction β using gen_induction with
  | one => simp
  | mul_gen g i hi ih =>
    rw [map_mul, MulAut.mul_apply, artinNat_gen hi, swapAut_of (by omega),
      swapFun_of_ne (by omega) (by omega), ih]
  | mul_gen_inv g i hi ih =>
    rw [map_mul, map_inv, MulAut.mul_apply, artinNat_gen hi, swapAut_inv_of (by omega),
      swapInvFun_of_ne (by omega) (by omega), ih]

end Combing

namespace BraidGroup

open Combing

/-- Artin's action of the braid group on `n` strands on the free group on `n` letters: the
generator `σ i` acts by `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}` and fixes the other
letters. -/
def artin (n : ℕ) : BraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  lift (fun i => swapAut (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)
    (fun i j h => swapAut_comm (by simp) (by simp)
      (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega))
    (fun i j h => by
      have hj : (⟨j.val, by omega⟩ : Fin n) = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
      rw [hj]
      exact swapAut_braid (by simp) (by simp only [ne_eq, Fin.mk.injEq]; omega)
        (by simp only [ne_eq, Fin.mk.injEq]; omega))

/-- Under Artin's action on the free group on `n` letters, `σ i` acts by the automorphism
`swapAut i (i + 1)`. -/
@[simp]
theorem artin_σ {n : ℕ} (i : Fin (n - 1)) :
    artin n (σ i) = swapAut (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ :=
  lift_σ _ _ _ i

/-- The two versions of Artin's action correspond under the inclusion of the letters. -/
theorem map_val_artin {n : ℕ} (β : BraidGroup n) (x : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (artin n β x) = artinNat n β (FreeGroup.map Fin.val x) := by
  induction β using gen_induction generalizing x with
  | one => simp
  | mul_gen g i hi ih =>
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ih, gen_of_lt hi, artin_σ,
      artinNat_σ, map_swapAut Fin.val_injective]
  | mul_gen_inv g i hi ih =>
    rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ih, gen_of_lt hi, map_inv, map_inv,
      artin_σ, artinNat_σ]
    congr 1
    rw [MulAut.inv_apply, MulAut.inv_apply, MulEquiv.eq_symm_apply]
    have := map_swapAut Fin.val_injective (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩
      ((swapAut (⟨i, by omega⟩ : Fin n) ⟨i + 1, by omega⟩).symm x)
    rw [MulEquiv.apply_symm_apply] at this
    exact this.symm

end BraidGroup

end Braid

/-!
## Artin's action of the pure braid generators

The value of Artin's action of the pure braid `A_{k, m}` on every letter of the free group, and
its consequence: modulo the letter `x_m`, the braid `A_{k, m}` acts trivially.
-/

namespace Braid

open BraidGroup

namespace Combing

/-- The image of the letter `x_i` under Artin's action of the pure braid `A_{k, m}`, `k < m`:
`x_k ↦ x_m⁻¹ x_k x_m`, `x_m ↦ (x_k x_m)⁻¹ x_m (x_k x_m)`, the letters strictly between `k` and
`m` are conjugated by `x_m⁻¹ x_k⁻¹ x_m x_k`, and the other letters are fixed. -/
def pureFun (k m i : ℕ) : FreeGroup ℕ :=
  if i < k then FreeGroup.of i
  else if i = k then (FreeGroup.of m)⁻¹ * FreeGroup.of k * FreeGroup.of m
  else if i < m then
    ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k) * FreeGroup.of i *
      ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k)⁻¹
  else if i = m then
    (FreeGroup.of k * FreeGroup.of m)⁻¹ * FreeGroup.of m * (FreeGroup.of k * FreeGroup.of m)
  else FreeGroup.of i

/-- The substitution `pureFun k m` fixes the letters before `x_k`. -/
theorem pureFun_of_lt {k m i : ℕ} (h : i < k) : pureFun k m i = FreeGroup.of i := by
  simp [pureFun, h]

/-- The substitution `pureFun k m` sends `x_k` to `x_m⁻¹ x_k x_m`. -/
theorem pureFun_left (k m : ℕ) :
    pureFun k m k = (FreeGroup.of m)⁻¹ * FreeGroup.of k * FreeGroup.of m := by
  simp [pureFun]

/-- The substitution `pureFun k m` conjugates the letters strictly between `x_k` and `x_m` by
`x_m⁻¹ x_k⁻¹ x_m x_k`. -/
theorem pureFun_mid {k m i : ℕ} (h1 : k < i) (h2 : i < m) :
    pureFun k m i =
      ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k) *
        FreeGroup.of i *
        ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k)⁻¹ := by
  simp [pureFun, h2, Nat.not_lt.2 h1.le, h1.ne']

/-- The substitution `pureFun k m` sends `x_m` to `(x_k x_m)⁻¹ x_m (x_k x_m)`, for `k < m`. -/
theorem pureFun_right {k m : ℕ} (h : k < m) :
    pureFun k m m =
      (FreeGroup.of k * FreeGroup.of m)⁻¹ * FreeGroup.of m *
        (FreeGroup.of k * FreeGroup.of m) := by
  simp [pureFun, Nat.not_lt.2 h.le, h.ne']

/-- The substitution `pureFun k m` fixes the letters after `x_m`, for `k < m`. -/
theorem pureFun_of_gt {k m i : ℕ} (hk : k < m) (h : m < i) : pureFun k m i = FreeGroup.of i := by
  have h1 : ¬i < k := by omega
  have h2 : i ≠ k := by omega
  have h3 : ¬i < m := by omega
  have h4 : i ≠ m := by omega
  simp [pureFun, h1, h2, h3, h4]

/-- Artin's action of the pure braid `A_{k, k + d + 1}` on the letters of the free group. -/
theorem artinNat_pureGen {n k d : ℕ} (h : k + d + 1 < n) (i : ℕ) :
    artinNat n (pureGen (gen n) k d) (FreeGroup.of i) = pureFun k (k + d + 1) i := by
  induction d generalizing i with
  | zero =>
    have hk : k < n - 1 := by omega
    have hne : k ≠ k + 1 := by omega
    rw [pureGen_zero, map_mul, MulAut.mul_apply, artinNat_gen hk, swapAut_of hne]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [swapFun_of_ne (by omega) (by omega), swapAut_of hne,
        swapFun_of_ne (by omega) (by omega), pureFun_of_lt hi]
    · rw [swapFun_left, swapAut_of hne, swapFun_right hne, pureFun_left]
    · rcases Nat.lt_or_ge (i + 0) (k + 0 + 2) with hi2 | hi2
      · obtain rfl : i = k + 1 := by omega
        rw [swapFun_right hne, map_mul, map_mul, map_inv, swapAut_of hne, swapAut_of hne,
          swapFun_right hne, swapFun_left, pureFun_right (by omega)]
        group
      · rw [swapFun_of_ne (by omega) (by omega), swapAut_of hne,
          swapFun_of_ne (by omega) (by omega), pureFun_of_gt (by omega) (by omega)]
  | succ d ih =>
    have hm : k + d + 1 < n - 1 := by omega
    have hne : k + d + 1 ≠ k + d + 1 + 1 := by omega
    have ih' := ih (by omega)
    have hk1 : k ≠ k + d + 1 := by omega
    have hk2 : k ≠ k + d + 1 + 1 := by omega
    show artinNat n (pureGen (gen n) k (d + 1)) (FreeGroup.of i) = pureFun k (k + d + 1 + 1) i
    rw [pureGen_succ, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
      artinNat_gen hm, swapAut_inv_of hne]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [swapInvFun_of_ne (by omega) (by omega), ih', pureFun_of_lt hi, swapAut_of hne,
        swapFun_of_ne (by omega) (by omega), pureFun_of_lt hi]
    · rw [swapInvFun_of_ne (by omega) (by omega), ih', pureFun_left, pureFun_left]
      simp only [map_mul, map_inv, swapAut_of hne, swapFun_left, swapFun_of_ne hk1 hk2]
    · rcases lt_trichotomy i (k + d + 1) with hi2 | rfl | hi2
      · rw [swapInvFun_of_ne (by omega) (by omega), ih', pureFun_mid hi hi2,
          pureFun_mid hi (by omega)]
        simp only [map_mul, map_inv, swapAut_of hne, swapFun_left, swapFun_of_ne hk1 hk2,
          swapFun_of_ne (show i ≠ k + d + 1 by omega) (show i ≠ k + d + 1 + 1 by omega)]
      · rw [swapInvFun_left, pureFun_mid (by omega) (by omega)]
        simp only [map_mul, map_inv, ih', pureFun_right hi,
          pureFun_of_gt hi (show k + d + 1 < k + d + 1 + 1 by omega), swapAut_of hne,
          swapFun_left, swapFun_right hne, swapFun_of_ne hk1 hk2]
        group
      · rcases Nat.lt_or_ge i (k + d + 1 + 2) with hi3 | hi3
        · obtain rfl : i = k + d + 1 + 1 := by omega
          rw [swapInvFun_right hne, ih', pureFun_right (by omega),
            pureFun_right (by omega)]
          simp only [map_mul, map_inv, swapAut_of hne, swapFun_left, swapFun_of_ne hk1 hk2]
        · rw [swapInvFun_of_ne (by omega) (by omega), ih', pureFun_of_gt (by omega) (by omega),
            swapAut_of hne, swapFun_of_ne (by omega) (by omega),
            pureFun_of_gt (by omega) (by omega)]

end Combing

end Braid
