/-
Abelian 3-cocycles on cyclic groups.
-/
import Canon.Lemmas.AbelianCocycle.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# The abelian 3-cocycles of the cyclic groups

For an element `ξ` of an abelian group `A` with `ξ ^ (2 * n) = 1` and `ξ ^ (n * n) = 1`, the
pair

* `ω(a, b, c) = ξ ^ (n * a * ⌊(b + c) / n⌋)`,
* `c(a, b) = ξ ^ (a * b)`,

computed on the representatives `0, …, n - 1` of the residues, is an abelian 3-cocycle on the
cyclic group of order `n` (`groupCohomology.mulAbelianCocycles₃.cyclic`).  Its twist scalars are
`c(a, a) = ξ ^ (a * a)`, the general quadratic function on the cyclic group, and its double
braiding scalars are `c(a, b) c(b, a) = (ξ ^ 2) ^ (a * b)`; no element other than the identity
pairs trivially with the whole group exactly when `ξ ^ 2` has order `n`.

For `n = 2` the four choices `ξ = 1, -1, i, -i` give the trivial pair, the fermion (trivial
associator, `c(1, 1) = -1`) and the two semions (associator `-1` and `c(1, 1) = ± i`).  The
associator is trivial when `ξ ^ n = 1`, in particular for odd `n`.

The abelian 3-cocycle with trivial associator of a bicharacter is
`groupCohomology.mulAbelianCocycles₃.ofBicharacter`.
-/

namespace groupCohomology

section Bicharacter

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The abelian 3-cocycle `(1, c)` of a bicharacter `c`. -/
def mulAbelianCocycles₃.ofBicharacter (c : G → G → A)
    (hl : ∀ a b d : G, c (a * b) d = c a d * c b d)
    (hr : ∀ a b d : G, c a (b * d) = c a b * c a d) : mulAbelianCocycles₃ G A :=
  ⟨(1, c), (isAbelianMulCocycle₃_one_left_iff c).2 ⟨hl, hr⟩⟩

end Bicharacter

variable {A : Type*} [CommGroup A]

section Cyclic

variable {n : ℕ} [NeZero n]

/-- The associator scalars of the cyclic abelian 3-cocycle of `ξ` on the cyclic group of order
`n`: `ω(a, b, c) = ξ ^ (n * a * ⌊(b + c) / n⌋)`, computed on the representatives of `a`, `b`,
`c` in `0, …, n - 1`. -/
def cyclicAssoc (ξ : A) (a b c : Multiplicative (ZMod n)) : A :=
  ξ ^ (n * (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n)))

/-- The braiding scalars of the cyclic abelian 3-cocycle of `ξ` on the cyclic group of order
`n`: `c(a, b) = ξ ^ (a * b)`, computed on the representatives of `a`, `b` in `0, …, n - 1`. -/
def cyclicBraid (ξ : A) (a b : Multiplicative (ZMod n)) : A :=
  ξ ^ (a.toAdd.val * b.toAdd.val)

theorem val_toAdd_mul (a b : Multiplicative (ZMod n)) :
    (a * b).toAdd.val + n * ((a.toAdd.val + b.toAdd.val) / n) = a.toAdd.val + b.toAdd.val := by
  rw [toAdd_mul, ZMod.val_add]
  exact Nat.mod_add_div _ _

theorem pow_eq_pow_of_eq_add {ξ : A} {m : ℕ} (h : ξ ^ m = 1) {L R : ℕ} (t : ℕ)
    (hLR : L = R + m * t) : ξ ^ L = ξ ^ R := by
  rw [hLR, pow_add, pow_mul, h, one_pow, mul_one]

/-- The carries of the addition of three residues do not depend on the bracketing. -/
theorem carry_add_carry (b c d : Multiplicative (ZMod n)) :
    (b.toAdd.val + c.toAdd.val) / n + ((b * c).toAdd.val + d.toAdd.val) / n =
      (c.toAdd.val + d.toAdd.val) / n + (b.toAdd.val + (c * d).toAdd.val) / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hbc := val_toAdd_mul b c
  have hcd := val_toAdd_mul c d
  have h1 : ((b * c).toAdd.val + d.toAdd.val) / n + (b.toAdd.val + c.toAdd.val) / n =
      (b.toAdd.val + c.toAdd.val + d.toAdd.val) / n := by
    rw [← Nat.add_mul_div_left _ _ hn]
    congr 1
    linear_combination hbc
  have h2 : (b.toAdd.val + (c * d).toAdd.val) / n + (c.toAdd.val + d.toAdd.val) / n =
      (b.toAdd.val + c.toAdd.val + d.toAdd.val) / n := by
    rw [← Nat.add_mul_div_left _ _ hn]
    congr 1
    linear_combination hcd
  exact (Nat.add_comm _ _).trans (h1.trans (h2.symm.trans (Nat.add_comm _ _)))

/-- For `ξ` with `ξ ^ (2 * n) = 1` and `ξ ^ (n * n) = 1`, the pair `(ω, c)` with
`ω(a, b, c) = ξ ^ (n * a * ⌊(b + c) / n⌋)` and `c(a, b) = ξ ^ (a * b)` is an abelian
3-cocycle on the cyclic group of order `n`. -/
theorem isAbelianMulCocycle₃_cyclic (ξ : A) (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1) :
    IsAbelianMulCocycle₃ (cyclicAssoc (n := n) ξ) (cyclicBraid ξ) := by
  refine ⟨fun a b c d => ?_, fun a b c => ?_, fun a b c => ?_⟩
  · simp only [cyclicAssoc, ← pow_add]
    have hab := val_toAdd_mul a b
    have hcarry := carry_add_carry b c d
    refine (pow_eq_pow_of_eq_add h₂
      (((a.toAdd.val + b.toAdd.val) / n) * ((c.toAdd.val + d.toAdd.val) / n)) ?_).symm
    linear_combination (n * a.toAdd.val) * hcarry +
      (n * ((c.toAdd.val + d.toAdd.val) / n)) * hab.symm
  · simp only [cyclicAssoc, cyclicBraid, ← pow_add]
    congr 1
    have hbc := val_toAdd_mul b c
    rw [Nat.add_comm c.toAdd.val a.toAdd.val]
    linear_combination a.toAdd.val * hbc
  · have hab := val_toAdd_mul a b
    have h : cyclicBraid ξ (a * b) c * cyclicAssoc ξ a c b =
        cyclicBraid ξ a c * cyclicBraid ξ b c *
          (cyclicAssoc ξ c a b * cyclicAssoc ξ a b c) := by
      simp only [cyclicAssoc, cyclicBraid, ← pow_add]
      rw [Nat.add_comm c.toAdd.val b.toAdd.val]
      refine (pow_eq_pow_of_eq_add h₁
        (c.toAdd.val * ((a.toAdd.val + b.toAdd.val) / n)) ?_).symm
      linear_combination c.toAdd.val * hab.symm
    apply Additive.ofMul.injective
    have h := congrArg Additive.ofMul h
    simp only [ofMul_mul, ofMul_inv] at h ⊢
    linear_combination (norm := abel1) h

/-- The cyclic abelian 3-cocycle of `ξ` on the cyclic group of order `n`:
`ω(a, b, c) = ξ ^ (n * a * ⌊(b + c) / n⌋)` and `c(a, b) = ξ ^ (a * b)`. -/
def mulAbelianCocycles₃.cyclic (ξ : A) (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1) :
    mulAbelianCocycles₃ (Multiplicative (ZMod n)) A :=
  ⟨(cyclicAssoc ξ, cyclicBraid ξ), isAbelianMulCocycle₃_cyclic ξ h₁ h₂⟩

omit [NeZero n] in
/-- The double braiding scalars of the cyclic abelian 3-cocycle:
`c(a, b) c(b, a) = (ξ ^ 2) ^ (a * b)`. -/
theorem cyclicBraid_mul_cyclicBraid (ξ : A) (a b : Multiplicative (ZMod n)) :
    cyclicBraid ξ a b * cyclicBraid ξ b a = (ξ ^ 2) ^ (a.toAdd.val * b.toAdd.val) := by
  rw [cyclicBraid, cyclicBraid, ← pow_add, ← pow_mul, Nat.mul_comm b.toAdd.val, two_mul]

omit [NeZero n] in
/-- The associator of the cyclic abelian 3-cocycle is trivial when `ξ ^ n = 1`. -/
theorem cyclicAssoc_eq_one (ξ : A) (h : ξ ^ n = 1) (a b c : Multiplicative (ZMod n)) :
    cyclicAssoc ξ a b c = 1 := by
  rw [cyclicAssoc, pow_mul, h, one_pow]

/-- No element other than the identity has trivial double braiding scalar with every element
exactly when `ξ ^ 2` has order `n`. -/
theorem cyclicBraid_radical_trivial_iff (ξ : A) (h₁ : ξ ^ (2 * n) = 1) :
    (∀ g : Multiplicative (ZMod n),
      (∀ h, cyclicBraid ξ g h * cyclicBraid ξ h g = 1) → g = 1) ↔ orderOf (ξ ^ 2) = n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hdvd : orderOf (ξ ^ 2) ∣ n := orderOf_dvd_of_pow_eq_one (by rw [← pow_mul]; exact h₁)
  constructor
  · intro hrad
    by_contra hne
    have hlt : orderOf (ξ ^ 2) < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne
    have hpos : 0 < orderOf (ξ ^ 2) := Nat.pos_of_dvd_of_pos hdvd hn
    have hg := hrad (Multiplicative.ofAdd ((orderOf (ξ ^ 2) : ℕ) : ZMod n)) (fun h => by
      rw [cyclicBraid_mul_cyclicBraid, toAdd_ofAdd, ZMod.val_natCast_of_lt hlt, pow_mul,
        pow_orderOf_eq_one, one_pow])
    have h0 : ((orderOf (ξ ^ 2) : ℕ) : ZMod n) = 0 := hg
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hpos h0) (not_le.mpr hlt)
  · intro hord g hg
    rcases Nat.lt_or_ge 1 n with h1n | h1n
    · have : Fact (1 < n) := ⟨h1n⟩
      have h := hg (Multiplicative.ofAdd 1)
      rw [cyclicBraid_mul_cyclicBraid, toAdd_ofAdd, ZMod.val_one, mul_one] at h
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [hord] at hd
      have hval : g.toAdd.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
      exact (ZMod.val_eq_zero _).mp hval
    · have h1 : n = 1 := le_antisymm h1n hn
      subst h1
      exact Subsingleton.elim _ _

end Cyclic

end groupCohomology
