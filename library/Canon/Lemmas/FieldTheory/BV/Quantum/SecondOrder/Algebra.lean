/-
Two commuting operators of second order and the brackets by which they fail to be derivations.
-/
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Commuting operators of second order

Let `R` act on `V` and let `dP`, `dQ` be commuting operators on both whose failures to be
derivations are the brackets `bP`, `bQ`.  The expression `dQ (bP a x) + bQ (dP a) x + bQ a (dP x)`
is then symmetric in `P` and `Q`; if the brackets are derivations in the first argument, so is the
sum over the three ways of nesting one bracket in the other.

## Main results

* `BVTheory.contract_bracket_symm`
* `BVTheory.bracket_bracket_symm`
* `BVTheory.mixed_derivative_symm`: the mixed derivatives of the linearised flow commute.
-/

open Finset

noncomputable section

namespace BVTheory

variable {R V : Type*} [AddCommGroup R] [AddCommGroup V]

/-- **The first order identity** of two commuting operators. -/
theorem contract_bracket_symm (mul bP bQ : R →+ V →+ V) (dP₀ dQ₀ : R →+ R) (dP dQ : V →+ V)
    (hP : ∀ a x, dP (mul a x) = mul (dP₀ a) x + mul a (dP x) + bP a x)
    (hQ : ∀ a x, dQ (mul a x) = mul (dQ₀ a) x + mul a (dQ x) + bQ a x)
    (h₀ : ∀ a, dP₀ (dQ₀ a) = dQ₀ (dP₀ a)) (h : ∀ x, dP (dQ x) = dQ (dP x)) (a : R) (x : V) :
    dQ (bP a x) + bQ (dP₀ a) x + bQ a (dP x) = dP (bQ a x) + bP (dQ₀ a) x + bP a (dQ x) := by
  have eP : bP a x = dP (mul a x) - mul (dP₀ a) x - mul a (dP x) := by rw [hP]; abel
  have eQ : bQ a x = dQ (mul a x) - mul (dQ₀ a) x - mul a (dQ x) := by rw [hQ]; abel
  rw [eP, eQ]
  simp only [map_sub, hQ (dP₀ a) x, hQ a (dP x), hP (dQ₀ a) x, hP a (dQ x), h₀, h]
  abel

/-- **The identity of nested brackets** of two commuting operators whose brackets are derivations
in the first argument. -/
theorem bracket_bracket_symm (mul bP bQ : R →+ V →+ V) (mul₀ bP₀ bQ₀ : R →+ R →+ R)
    (dP₀ dQ₀ : R →+ R) (dP dQ : V →+ V)
    (hP : ∀ a x, dP (mul a x) = mul (dP₀ a) x + mul a (dP x) + bP a x)
    (hQ : ∀ a x, dQ (mul a x) = mul (dQ₀ a) x + mul a (dQ x) + bQ a x)
    (hP₀ : ∀ a b, dP₀ (mul₀ a b) = mul₀ (dP₀ a) b + mul₀ a (dP₀ b) + bP₀ a b)
    (hQ₀ : ∀ a b, dQ₀ (mul₀ a b) = mul₀ (dQ₀ a) b + mul₀ a (dQ₀ b) + bQ₀ a b)
    (hbP : ∀ a b x, bP (mul₀ a b) x = mul a (bP b x) + mul b (bP a x))
    (hbQ : ∀ a b x, bQ (mul₀ a b) x = mul a (bQ b x) + mul b (bQ a x))
    (h₀ : ∀ a, dP₀ (dQ₀ a) = dQ₀ (dP₀ a)) (h : ∀ x, dP (dQ x) = dQ (dP x)) (a b : R) (x : V) :
    bQ a (bP b x) + bQ b (bP a x) + bQ (bP₀ a b) x =
      bP a (bQ b x) + bP b (bQ a x) + bP (bQ₀ a b) x := by
  have s := contract_bracket_symm mul bP bQ dP₀ dQ₀ dP dQ hP hQ h₀ h
  have e := s (mul₀ a b) x
  simp only [hbP, hbQ, map_add, hP, hQ, hP₀, hQ₀, AddMonoidHom.add_apply] at e
  have ea : ∀ (a b : R), mul a (dQ (bP b x)) + mul a (bQ (dP₀ b) x) + mul a (bQ b (dP x)) =
      mul a (dP (bQ b x)) + mul a (bP (dQ₀ b) x) + mul a (bP b (dQ x)) := fun a b => by
    simp only [← map_add, s b x]
  linear_combination (norm := abel) e - ea a b - ea b a

/-- The shift of a sequence by an operator: the term at `i + 1` is the image of that at `i`. -/
def shiftSeq {X Y : Type*} [Zero Y] (f : X → Y) (S : ℕ → X) : ℕ → Y
  | 0 => 0
  | i + 1 => f (S i)

/-- Sums over splittings into three parts, grouped in front or at the end. -/
theorem sum_antidiagonal_triple {G : Type*} [AddCommMonoid G] (i : ℕ) (f : ℕ → ℕ → ℕ → G) :
    ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1, f r.1 r.2 c.2 =
      ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.2, f c.1 r.1 r.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩)
    (fun x => ⟨(x.1.1 + x.2.1, x.2.2), (x.1.1, x.2.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h ⊢
    obtain ⟨h₁, h₂⟩ := h
    subst h₂ h₁
    exact ⟨by abel, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ h
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨p, q⟩⟩ _
    rfl

/-- **The mixed derivatives of the linearised flow commute.**  The flow of the sequence `A` is
driven by `XP`, twice which is twice the shift of `dP₀ A` and the brackets of `A` with itself, that
of `O` by the shift of `dP O` and the brackets with `A`. -/
theorem mixed_derivative_symm [Module ℝ V] (bP bQ : R →+ V →+ V) (bP₀ bQ₀ : R →+ R →+ R)
    (dP₀ dQ₀ : R →+ R) (dP dQ : V →+ V) (h : ∀ x, dP (dQ x) = dQ (dP x))
    (h₁ : ∀ a x, dQ (bP a x) + bQ (dP₀ a) x + bQ a (dP x) =
      dP (bQ a x) + bP (dQ₀ a) x + bP a (dQ x))
    (h₂ : ∀ a b x, bQ a (bP b x) + bQ b (bP a x) + bQ (bP₀ a b) x =
      bP a (bQ b x) + bP b (bQ a x) + bP (bQ₀ a b) x)
    (A : ℕ → R) (O : ℕ → V) (XP XQ : ℕ → R) (YP YQ : ℕ → V)
    (hXP : ∀ i, XP i + XP i = shiftSeq dP₀ A i + shiftSeq dP₀ A i +
      ∑ p ∈ antidiagonal i, bP₀ (A p.1) (A p.2))
    (hXQ : ∀ i, XQ i + XQ i = shiftSeq dQ₀ A i + shiftSeq dQ₀ A i +
      ∑ p ∈ antidiagonal i, bQ₀ (A p.1) (A p.2))
    (hYP : ∀ i, YP i = shiftSeq dP O i + ∑ p ∈ antidiagonal i, bP (A p.1) (O p.2))
    (hYQ : ∀ i, YQ i = shiftSeq dQ O i + ∑ p ∈ antidiagonal i, bQ (A p.1) (O p.2)) (i : ℕ) :
    (∑ p ∈ antidiagonal i, bQ (XP p.1) (O p.2)) + shiftSeq dQ YP i +
        ∑ p ∈ antidiagonal i, bQ (A p.1) (YP p.2) =
      (∑ p ∈ antidiagonal i, bP (XQ p.1) (O p.2)) + shiftSeq dP YQ i +
        ∑ p ∈ antidiagonal i, bP (A p.1) (YQ p.2) := by
  -- the terms without, with one and with two brackets
  have expand : ∀ (bP bQ : R →+ V →+ V) (bP₀ : R →+ R →+ R) (dP₀ : R →+ R) (dP dQ : V →+ V)
      (XP : ℕ → R) (YP : ℕ → V),
      (∀ i, XP i + XP i = shiftSeq dP₀ A i + shiftSeq dP₀ A i +
        ∑ p ∈ antidiagonal i, bP₀ (A p.1) (A p.2)) →
      (∀ i, YP i = shiftSeq dP O i + ∑ p ∈ antidiagonal i, bP (A p.1) (O p.2)) →
      (2 : ℕ) • ((∑ p ∈ antidiagonal i, bQ (XP p.1) (O p.2)) + shiftSeq dQ YP i +
        ∑ p ∈ antidiagonal i, bQ (A p.1) (YP p.2)) =
      (2 : ℕ) • shiftSeq dQ (shiftSeq dP O) i +
        (2 : ℕ) • shiftSeq id (fun j => ∑ p ∈ antidiagonal j,
          (dQ (bP (A p.1) (O p.2)) + bQ (dP₀ (A p.1)) (O p.2) + bQ (A p.1) (dP (O p.2)))) i +
        ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1, (bQ (A r.1) (bP (A r.2) (O c.2)) +
          bQ (A r.2) (bP (A r.1) (O c.2)) + bQ (bP₀ (A r.1) (A r.2)) (O c.2)) := by
    intro bP bQ bP₀ dP₀ dP dQ XP YP hX hY
    have eX : ∀ p : ℕ × ℕ, (2 : ℕ) • bQ (XP p.1) (O p.2) = (2 : ℕ) • bQ (shiftSeq dP₀ A p.1)
        (O p.2) + ∑ r ∈ antidiagonal p.1, bQ (bP₀ (A r.1) (A r.2)) (O p.2) := fun p => by
      rw [two_nsmul, two_nsmul, ← AddMonoidHom.add_apply, ← map_add, hX]
      simp [map_add, map_sum]
    have nested : ∑ p ∈ antidiagonal i, ∑ r ∈ antidiagonal p.2,
        bQ (A p.1) (bP (A r.1) (O r.2)) =
        ∑ c ∈ antidiagonal i, ∑ r ∈ antidiagonal c.1, bQ (A r.1) (bP (A r.2) (O c.2)) :=
      (sum_antidiagonal_triple i fun a b c => bQ (A a) (bP (A b) (O c))).symm
    have swap : ∀ c : ℕ × ℕ, ∑ r ∈ antidiagonal c.1, bQ (A r.2) (bP (A r.1) (O c.2)) =
        ∑ r ∈ antidiagonal c.1, bQ (A r.1) (bP (A r.2) (O c.2)) := fun c => by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      rfl
    have one : (∑ p ∈ antidiagonal i, bQ (shiftSeq dP₀ A p.1) (O p.2)) + shiftSeq dQ YP i +
        ∑ p ∈ antidiagonal i, bQ (A p.1) (shiftSeq dP O p.2) =
        shiftSeq dQ (shiftSeq dP O) i + shiftSeq id (fun j => ∑ p ∈ antidiagonal j,
          (dQ (bP (A p.1) (O p.2)) + bQ (dP₀ (A p.1)) (O p.2) + bQ (A p.1) (dP (O p.2)))) i := by
      rcases i with _ | j
      · simp [shiftSeq]
      · rw [Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ' (f := fun p => bQ (A p.1) (shiftSeq dP O p.2))]
        show bQ 0 (O (j + 1)) + (∑ p ∈ antidiagonal j, bQ (dP₀ (A p.1)) (O p.2)) + dQ (YP j) +
          (bQ (A (j + 1)) 0 + ∑ p ∈ antidiagonal j, bQ (A p.1) (dP (O p.2))) = _
        simp only [map_zero, AddMonoidHom.zero_apply, zero_add, hY, map_add, map_sum,
          Finset.sum_add_distrib, shiftSeq, id_eq]
        abel
    calc _ = (2 : ℕ) • ((∑ p ∈ antidiagonal i, bQ (shiftSeq dP₀ A p.1) (O p.2)) +
          shiftSeq dQ YP i + ∑ p ∈ antidiagonal i, bQ (A p.1) (shiftSeq dP O p.2)) +
        ((∑ p ∈ antidiagonal i, ∑ r ∈ antidiagonal p.1, bQ (bP₀ (A r.1) (A r.2)) (O p.2)) +
          (2 : ℕ) • ∑ p ∈ antidiagonal i, ∑ r ∈ antidiagonal p.2,
            bQ (A p.1) (bP (A r.1) (O r.2))) := by
          have e₁ : ∀ p : ℕ × ℕ, bQ (A p.1) (YP p.2) = bQ (A p.1) (shiftSeq dP O p.2) +
              ∑ r ∈ antidiagonal p.2, bQ (A p.1) (bP (A r.1) (O r.2)) := fun p => by
            rw [hY, map_add, map_sum]
          have e₂ : (2 : ℕ) • ∑ p ∈ antidiagonal i, bQ (XP p.1) (O p.2) =
              (2 : ℕ) • ∑ p ∈ antidiagonal i, bQ (shiftSeq dP₀ A p.1) (O p.2) +
                ∑ p ∈ antidiagonal i, ∑ r ∈ antidiagonal p.1,
                  bQ (bP₀ (A r.1) (A r.2)) (O p.2) := by
            rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun p _ => eX p
          simp only [nsmul_add, e₂, e₁, Finset.sum_add_distrib]
          abel
      _ = _ := by
          rw [one, nested, nsmul_add, two_nsmul (∑ c ∈ antidiagonal i, _)]
          simp only [Finset.sum_add_distrib, swap]
          abel
  suffices e : ∀ {x y : V}, (2 : ℕ) • x = (2 : ℕ) • y → x = y from e ?_
  swap
  · intro x y e
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at e
    simpa [smul_smul] using congrArg (fun z => (2 : ℝ)⁻¹ • z) e
  have e := expand bP bQ bP₀ dP₀ dP dQ XP YP hXP hYP
  rw [Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ =>
    h₂ (A r.1) (A r.2) (O c.2)] at e
  have e' := expand bQ bP bQ₀ dQ₀ dQ dP XQ YQ hXQ hYQ
  have hs : shiftSeq dQ (shiftSeq dP O) i = shiftSeq dP (shiftSeq dQ O) i := by
    rcases i with _ | _ | j <;> simp [shiftSeq, h]
  rw [hs, funext fun j => Finset.sum_congr rfl fun p _ => h₁ (A p.1) (O p.2), ← e'] at e
  exact e

end BVTheory
