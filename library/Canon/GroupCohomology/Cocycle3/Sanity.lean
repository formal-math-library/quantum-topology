/-
Tests for 3-cocycles of a group with values in a commutative group with trivial action.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Order.Units
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.PUnit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for 3-cocycles

Examples: the trivial cocycle, coboundaries of 2-cochains, the sign cocycle of the group with
two elements, the cocycles `ζ ^ (a * ⌊(b + c) / n⌋)` of a cyclic group of order `n`, and
characters read as functions of the first or of the last argument.  The sign cocycle and the
cyclic cocycles with `ζ ≠ 1` are shown not to be coboundaries.  Non-examples: a constant
function other than `1`, a 2-cocycle read as a function of three arguments, a non-trivial
character read as a function of the middle argument.

For normalized cocycles: the two forms of the condition agree, a normalized cocycle is trivial
as soon as any argument is the identity, and every cocycle becomes normalized after
multiplication by an explicit coboundary.

With an action of the group on the coefficients: the trivial action gives back the 3-cocycles
without action; coboundaries of 2-cochains are cocycles; a function of the first argument is
a cocycle exactly when it is a 1-cocycle of Mathlib for the action; and for the group of two
elements acting by inversion on a cyclic group of order three there is a cocycle that is not
a cocycle for the trivial action, and a cocycle for the trivial action that is not a cocycle
for the action by inversion.

Link with Mathlib: the 3-cocycle equation is the vanishing of the differential in degree three
of Mathlib's complex of inhomogeneous cochains for the trivial representation; with an action,
that complex of the representation on `M` gives the same group of 3-cocycles.
-/

namespace groupCohomology

namespace CocycleSanity

section Fixtures

/-- The coboundary of a 2-cochain `f` with values in a commutative group with trivial action:
`(a, b, c) ↦ f b c * (f (a * b) c)⁻¹ * f a (b * c) * (f a b)⁻¹`. -/
def coboundary₂ {G M : Type*} [Group G] [CommGroup M] (f : G → G → M) (a b c : G) : M :=
  f b c * (f (a * b) c)⁻¹ * f a (b * c) * (f a b)⁻¹

/-- The function on triples of elements of the group with two elements that is `-1` at the
triple of the non-trivial element and `1` elsewhere. -/
def signCocycle (a b c : Multiplicative (ZMod 2)) : ℤˣ :=
  if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
  then -1 else 1

/-- The function `(a, b, c) ↦ ζ ^ (a * ⌊(b + c) / n⌋)` on the cyclic group of order `n`, with
`a`, `b`, `c` read as integers in `[0, n)`. -/
def cyclicCocycle (n : ℕ) {M : Type*} [Monoid M] (ζ : M) (a b c : Multiplicative (ZMod n)) : M :=
  ζ ^ (a.toAdd.val * ((b.toAdd.val + c.toAdd.val) / n))

/-- The coboundary of a 2-cochain `f` with values in a commutative group on which `G` acts
through `ρ`: `(a, b, c) ↦ ρ a (f b c) * (f (a * b) c)⁻¹ * f a (b * c) * (f a b)⁻¹`. -/
def actCoboundary₂ {G M : Type*} [Group G] [CommGroup M] (ρ : G →* MulAut M) (f : G → G → M)
    (a b c : G) : M :=
  ρ a (f b c) * (f (a * b) c)⁻¹ * f a (b * c) * (f a b)⁻¹

/-- The action of the group with two elements on a commutative group in which the non-trivial
element acts by inversion. -/
def invAction (M : Type*) [CommGroup M] : Multiplicative (ZMod 2) →* MulAut M where
  toFun g := if g = 1 then 1 else MulEquiv.inv M
  map_one' := if_pos rfl
  map_mul' := by
    have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
    have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
    intro a b
    rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
    · simp
    · simp [h1]
    · simp [h1]
    · rw [h2, if_pos rfl, if_neg h1]
      ext m
      simp

end Fixtures

section Cocycle

theorem isMulCocycle₃_const_one : ∀ (G M : Type*) [Group G] [CommGroup M],
    IsMulCocycle₃B (fun _ _ _ : G => (1 : M)) := by
  intro G M _ _ g₁ g₂ g₃ g₄
  simp

theorem isMulCocycle₃_coboundary₂ : ∀ (G M : Type*) [Group G] [CommGroup M] (f : G → G → M),
    IsMulCocycle₃B (coboundary₂ f) := by
  intro G M _ _ f g₁ g₂ g₃ g₄
  simp only [coboundary₂, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem isMulCocycle₃_signCocycle : IsMulCocycle₃B signCocycle := by
  unfold IsMulCocycle₃B signCocycle
  decide

/-- The sign cocycle is not a coboundary: on a coboundary the product of the values at
`(g, g, g)` and `(g, 1, g)` is `1`. -/
theorem signCocycle_ne_coboundary₂ :
    ∀ f : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℤˣ,
      signCocycle ≠ coboundary₂ f := by
  intro f h
  have h1 := congrFun (congrFun (congrFun h (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1))
    (Multiplicative.ofAdd 1)
  have h2 := congrFun (congrFun (congrFun h (Multiplicative.ofAdd 1)) 1) (Multiplicative.ofAdd 1)
  have e : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  have e1 : signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      = -1 := by decide
  have e2 : signCocycle (Multiplicative.ofAdd 1) 1 (Multiplicative.ofAdd 1) = 1 := by decide
  rw [e1] at h1
  rw [e2] at h2
  simp only [coboundary₂, e, mul_one, one_mul] at h1 h2
  have key : ∀ x y z : ℤˣ, (x * y⁻¹ * z * x⁻¹) * (y * x⁻¹ * x * z⁻¹) = 1 := by
    intro x y z
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  have h3 := key (f (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))
    (f 1 (Multiplicative.ofAdd 1)) (f (Multiplicative.ofAdd 1) 1)
  rw [← h1, ← h2] at h3
  revert h3
  decide

/-- The standard 3-cocycle of a cyclic group of order `n` attached to an `n`-th root of unity. -/
theorem isMulCocycle₃_cyclicCocycle : ∀ (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] (ζ : M),
    ζ ^ n = 1 → IsMulCocycle₃B (cyclicCocycle n ζ) := by
  intro n _ M _ ζ hζ g₁ g₂ g₃ g₄
  have hn : 0 < n := NeZero.pos n
  simp only [cyclicCocycle, toAdd_mul, ZMod.val_add, ← pow_add]
  generalize g₁.toAdd.val = A
  generalize g₂.toAdd.val = B
  generalize g₃.toAdd.val = C
  generalize g₄.toAdd.val = D
  have k12 : (C + D) / n + (B + (C + D) % n) / n = (B + C + D) / n := by
    have h : B + C + D = (B + (C + D) % n) + n * ((C + D) / n) := by
      have := Nat.mod_add_div (C + D) n
      omega
    rw [h, Nat.add_mul_div_left _ _ hn, add_comm]
  have k34 : (B + C) / n + ((B + C) % n + D) / n = (B + C + D) / n := by
    have h : B + C + D = ((B + C) % n + D) + n * ((B + C) / n) := by
      have := Nat.mod_add_div (B + C) n
      omega
    rw [h, Nat.add_mul_div_left _ _ hn, add_comm]
  have e := k12.trans k34.symm
  have key : ((A + B) % n * ((C + D) / n) + A * ((B + (C + D) % n) / n)) % n =
      (A * ((B + C) / n) + A * (((B + C) % n + D) / n) + B * ((C + D) / n)) % n := by
    have h1 : ((A + B) % n * ((C + D) / n) + A * ((B + (C + D) % n) / n)) % n =
        ((A + B) * ((C + D) / n) + A * ((B + (C + D) % n) / n)) % n :=
      Nat.ModEq.add_right _ (Nat.ModEq.mul_right _ (Nat.mod_modEq _ _))
    rw [h1]
    congr 1
    calc (A + B) * ((C + D) / n) + A * ((B + (C + D) % n) / n)
        = A * ((C + D) / n + (B + (C + D) % n) / n) + B * ((C + D) / n) := by ring
      _ = A * ((B + C) / n + ((B + C) % n + D) / n) + B * ((C + D) / n) := by rw [e]
      _ = _ := by ring
  rw [pow_eq_pow_mod _ hζ, key, ← pow_eq_pow_mod _ hζ]

/-- A cyclic cocycle with `ζ ≠ 1` is not a coboundary: the product of the values of a
coboundary at the triples `(g, g ^ i, g)`, `0 ≤ i < n`, is `1`, and for the cyclic cocycle it
is `ζ`. -/
theorem cyclicCocycle_ne_coboundary₂ :
    ∀ (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] (ζ : M), 2 ≤ n → ζ ≠ 1 →
      ∀ f : Multiplicative (ZMod n) → Multiplicative (ZMod n) → M,
        cyclicCocycle n ζ ≠ coboundary₂ f := by
  intro n _ M _ ζ hn hζ f h
  have hfact : Fact (1 < n) := ⟨hn⟩
  let g : ℕ → Multiplicative (ZMod n) := fun i => Multiplicative.ofAdd ((i : ℕ) : ZMod n)
  have hg : ∀ i, g 1 * g i = g (i + 1) := by
    intro i
    apply Multiplicative.toAdd.injective
    simp [g, add_comm]
  have hg' : ∀ i, g i * g 1 = g (i + 1) := by
    intro i
    apply Multiplicative.toAdd.injective
    simp [g]
  have hgn : g n = g 0 := by
    simp [g]
  have h1 : ∏ i ∈ Finset.range n, coboundary₂ f (g 1) (g i) (g 1) = 1 := by
    have e : ∀ i, coboundary₂ f (g 1) (g i) (g 1) =
        (f (g i) (g 1) / f (g (i + 1)) (g 1)) * (f (g 1) (g (i + 1)) / f (g 1) (g i)) := by
      intro i
      simp only [coboundary₂, hg, hg', div_eq_mul_inv, mul_assoc]
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_range_div' (fun i => f (g i) (g 1)),
      Finset.prod_range_div (fun i => f (g 1) (g i)), hgn, div_self', div_self', one_mul]
  have h2 : ∏ i ∈ Finset.range n, cyclicCocycle n ζ (g 1) (g i) (g 1) = ζ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ∀ i ∈ Finset.range (m + 1), cyclicCocycle (m + 1) ζ (g 1) (g i) (g 1) =
        ζ ^ ((i + 1) / (m + 1)) := by
      intro i hi
      have hi' : i < m + 1 := Finset.mem_range.mp hi
      simp only [cyclicCocycle, g, toAdd_ofAdd, Nat.cast_one, ZMod.val_one, one_mul,
        ZMod.val_natCast_of_lt hi']
    rw [Finset.prod_congr rfl e, Finset.prod_range_succ, Nat.div_self (Nat.succ_pos m), pow_one]
    rw [Finset.prod_eq_one, one_mul]
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    rw [Nat.div_eq_of_lt (by omega), pow_zero]
  rw [h] at h2
  exact hζ (h2.symm.trans h1)

/-- A character, read as a function of the first argument, is a 3-cocycle. -/
theorem isMulCocycle₃_character_fst : ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
    IsMulCocycle₃B (fun a _ _ => χ a) := by
  intro G M _ _ χ g₁ g₂ g₃ g₄
  simp only [map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- A character, read as a function of the last argument, is a 3-cocycle. -/
theorem isMulCocycle₃_character_thd : ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
    IsMulCocycle₃B (fun _ _ c => χ c) := by
  intro G M _ _ χ g₁ g₂ g₃ g₄
  simp only [map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- A character, read as a function of the middle argument, is a 3-cocycle only when it is
trivial. -/
theorem isMulCocycle₃_character_snd_iff : ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
    IsMulCocycle₃B (fun _ b _ => χ b) ↔ χ = 1 := by
  intro G M _ _ χ
  constructor
  · intro h
    ext g
    have h1 := h 1 g 1 1
    simp only [mul_one, map_one, one_mul] at h1
    have h2 : χ g * 1 = χ g * χ g := by rw [mul_one]; exact h1
    exact (mul_left_cancel h2).symm
  · rintro rfl g₁ g₂ g₃ g₄
    simp

/-- A constant function is a 3-cocycle only when its value is `1`. -/
theorem isMulCocycle₃_const_iff : ∀ (G M : Type*) [Group G] [CommGroup M] (c : M),
    IsMulCocycle₃B (fun _ _ _ : G => c) ↔ c = 1 := by
  intro G M _ _ c
  constructor
  · intro h
    have h1 : c * c = c * c * c := h 1 1 1 1
    exact mul_left_cancel (a := c * c) (h1.symm.trans (mul_one (c * c)).symm)
  · rintro rfl g₁ g₂ g₃ g₄
    simp

/-- The 2-cocycle of the group with two elements that records the carry of the addition,
read as a function of three arguments, is not a 3-cocycle. -/
theorem not_isMulCocycle₃_carry :
    ∀ ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℤˣ,
      (∀ a b c, ω a b c =
        if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 then -1 else 1) →
      ¬ IsMulCocycle₃B ω := by
  intro ω hω h
  have h1 := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)
  simp only [hω] at h1
  revert h1
  decide

theorem IsMulCocycle₃B.apply_one_one_one : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω : G → G → G → M), IsMulCocycle₃B ω → ω 1 1 1 = 1 := by
  intro G M _ _ ω h
  exact h.map_one_one_one

/-- The relation that the triangle axiom imposes follows from the cocycle equation. -/
theorem IsMulCocycle₃B.apply_one_mid : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω : G → G → G → M), IsMulCocycle₃B ω → ∀ g h : G, ω g 1 h = ω g 1 1 * ω 1 1 h := by
  intro G M _ _ ω h
  exact h.map_one_mid

/-- On the trivial group the only 3-cocycle is the trivial one. -/
theorem isMulCocycle₃_punit_iff : ∀ (M : Type*) [CommGroup M] (ω : Unit → Unit → Unit → M),
    IsMulCocycle₃B ω ↔ ω () () () = 1 := by
  intro M _ ω
  constructor
  · intro h
    exact h.map_one_one_one
  · intro h g₁ g₂ g₃ g₄
    simp [h]

/-- 3-cocycles pull back along group homomorphisms. -/
theorem IsMulCocycle₃B.comp_hom : ∀ (G H M : Type*) [Group G] [Group H] [CommGroup M]
    (φ : H →* G) (ω : G → G → G → M), IsMulCocycle₃B ω →
      IsMulCocycle₃B (fun a b c => ω (φ a) (φ b) (φ c)) := by
  intro G H M _ _ _ φ ω h g₁ g₂ g₃ g₄
  simpa only [map_mul] using h (φ g₁) (φ g₂) (φ g₃) (φ g₄)

/-- 3-cocycles push forward along homomorphisms of the coefficient groups. -/
theorem IsMulCocycle₃B.map_hom : ∀ (G M N : Type*) [Group G] [CommGroup M] [CommGroup N]
    (ψ : M →* N) (ω : G → G → G → M), IsMulCocycle₃B ω →
      IsMulCocycle₃B (fun a b c => ψ (ω a b c)) := by
  intro G M N _ _ _ ψ ω h g₁ g₂ g₃ g₄
  simpa only [map_mul] using congrArg ψ (h g₁ g₂ g₃ g₄)

/-- 3-cocycles are closed under pointwise products and inverses. -/
theorem IsMulCocycle₃B.mul_inv : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω ω' : G → G → G → M), IsMulCocycle₃B ω → IsMulCocycle₃B ω' →
      IsMulCocycle₃B (fun a b c => ω a b c * (ω' a b c)⁻¹) := by
  intro G M _ _ ω ω' h h'
  exact h.mul h'.inv

end Cocycle

section Normalized

theorem isNormalizedMulCocycle₃_const_one : ∀ (G M : Type*) [Group G] [CommGroup M],
    IsNormalizedMulCocycle₃ (fun _ _ _ : G => (1 : M)) := by
  intro G M _ _
  exact ⟨isMulCocycle₃_const_one G M, fun _ _ => rfl⟩

theorem isNormalizedMulCocycle₃_signCocycle : IsNormalizedMulCocycle₃ signCocycle := by
  refine ⟨isMulCocycle₃_signCocycle, ?_⟩
  unfold signCocycle
  decide

theorem isNormalizedMulCocycle₃_cyclicCocycle :
    ∀ (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] (ζ : M),
      ζ ^ n = 1 → IsNormalizedMulCocycle₃ (cyclicCocycle n ζ) := by
  intro n _ M _ ζ hζ
  refine ⟨isMulCocycle₃_cyclicCocycle n M ζ hζ, fun g h => ?_⟩
  simp only [cyclicCocycle, toAdd_one, ZMod.val_zero, zero_add]
  rw [Nat.div_eq_of_lt (ZMod.val_lt _), mul_zero, pow_zero]

/-- A character read as a function of the first argument is a cocycle with `ω 1 g h = 1`, and
it is normalized only when it is trivial. -/
theorem isNormalizedMulCocycle₃_character_fst_iff :
    ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
      IsNormalizedMulCocycle₃ (fun a _ _ => χ a) ↔ χ = 1 := by
  intro G M _ _ χ
  constructor
  · intro h
    ext g
    exact h.2 g 1
  · rintro rfl
    exact isNormalizedMulCocycle₃_const_one G M

/-- A character read as a function of the last argument is a cocycle with `ω g h 1 = 1` and
`ω g 1 1 = 1`, and it is normalized only when it is trivial. -/
theorem isNormalizedMulCocycle₃_character_thd_iff :
    ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
      IsNormalizedMulCocycle₃ (fun _ _ c => χ c) ↔ χ = 1 := by
  intro G M _ _ χ
  constructor
  · intro h
    ext g
    exact h.2 1 g
  · rintro rfl
    exact isNormalizedMulCocycle₃_const_one G M

/-- The two forms of the normalization condition agree: triviality at `(g, 1, h)` for all `g`
and `h` is the same as triviality at `(g, 1, 1)` and at `(1, 1, g)` for all `g`. -/
theorem isNormalizedMulCocycle₃_iff_outer : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω : G → G → G → M),
      IsNormalizedMulCocycle₃ ω ↔ IsMulCocycle₃B ω ∧ ∀ g : G, ω g 1 1 = 1 ∧ ω 1 1 g = 1 := by
  intro G M _ _ ω
  constructor
  · intro h
    exact ⟨h.1, fun g => ⟨h.2 g 1, h.2 1 g⟩⟩
  · intro h
    refine ⟨h.1, fun g g' => ?_⟩
    rw [h.1.map_one_mid, (h.2 g).1, (h.2 g').2, one_mul]

/-- A normalized 3-cocycle is trivial as soon as its first or its last argument is the
identity. -/
theorem IsNormalizedMulCocycle₃.apply_one_outer : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω : G → G → G → M), IsNormalizedMulCocycle₃ ω → ∀ g h : G, ω 1 g h = 1 ∧ ω g h 1 = 1 := by
  intro G M _ _ ω hω g h
  constructor
  · have h1 := hω.1 1 1 g h
    simp only [mul_one, one_mul, hω.2] at h1
    have h2 : ω 1 g h * 1 = ω 1 g h * ω 1 g h := by rw [mul_one]; exact h1
    exact (mul_left_cancel h2).symm
  · have h1 := hω.1 g h 1 1
    simp only [mul_one, one_mul, hω.2] at h1
    have h2 : ω g h 1 * 1 = ω g h 1 * ω g h 1 := by rw [mul_one]; exact h1
    exact (mul_left_cancel h2).symm

/-- Every 3-cocycle becomes normalized after multiplication by the coboundary of the 2-cochain
`(x, y) ↦ ω x 1 1 * (ω 1 1 y)⁻¹`. -/
theorem IsMulCocycle₃B.mul_coboundary₂_isNormalized : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω : G → G → G → M), IsMulCocycle₃B ω →
      IsNormalizedMulCocycle₃
        (fun a b c => ω a b c * coboundary₂ (fun x y => ω x 1 1 * (ω 1 1 y)⁻¹) a b c) := by
  intro G M _ _ ω hω
  refine ⟨hω.mul (isMulCocycle₃_coboundary₂ G M _), fun g h => ?_⟩
  simp only [coboundary₂, mul_one, one_mul, hω.map_one_mid g h, hω.map_one_one_one, inv_one]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

/-- Normalized 3-cocycles are closed under pointwise products and inverses. -/
theorem IsNormalizedMulCocycle₃.mul_inv : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ω ω' : G → G → G → M), IsNormalizedMulCocycle₃ ω → IsNormalizedMulCocycle₃ ω' →
      IsNormalizedMulCocycle₃ (fun a b c => ω a b c * (ω' a b c)⁻¹) := by
  intro G M _ _ ω ω' h h'
  refine ⟨h.1.mul h'.1.inv, fun g g' => ?_⟩
  change ω g 1 g' * (ω' g 1 g')⁻¹ = 1
  rw [h.2, h'.2, inv_one, mul_one]

end Normalized

section Group

/-- The sign cocycle is an element of order two of the group of 3-cocycles. -/
theorem orderOf_signCocycle : ∀ x : mulCocycles₃ (Multiplicative (ZMod 2)) ℤˣ,
    (x : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℤˣ) =
      signCocycle → orderOf x = 2 := by
  rintro ⟨x, hx⟩ rfl
  refine orderOf_eq_prime ?_ ?_
  · apply Subtype.ext
    funext a b c
    simp only [Subgroup.coe_pow, Pi.pow_apply, OneMemClass.coe_one, Pi.one_apply]
    exact Int.units_sq _
  · intro h
    have h1 : signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) = 1 :=
      congrFun (congrFun (congrFun (congrArg Subtype.val h) (Multiplicative.ofAdd 1))
        (Multiplicative.ofAdd 1)) (Multiplicative.ofAdd 1)
    revert h1
    decide

/-- The group of 3-cocycles of the trivial group is trivial. -/
theorem mulCocycles₃_punit : ∀ (M : Type*) [CommGroup M], mulCocycles₃ Unit M = ⊥ := by
  intro M _
  refine (Subgroup.eq_bot_iff_forall _).mpr fun ω hω => ?_
  funext a b c
  exact (mem_mulCocycles₃.1 hω).map_one_one_one

/-- Cocycles that are not normalized belong to the group of 3-cocycles. -/
theorem character_fst_mem_mulCocycles₃ : ∀ (G M : Type*) [Group G] [CommGroup M] (χ : G →* M),
    (fun a _ _ => χ a) ∈ mulCocycles₃ G M := by
  intro G M _ _ χ
  exact isMulCocycle₃_character_fst G M χ

theorem coboundary₂_mem_mulCocycles₃ : ∀ (G M : Type*) [Group G] [CommGroup M] (f : G → G → M),
    coboundary₂ f ∈ mulCocycles₃ G M := by
  intro G M _ _ f
  exact isMulCocycle₃_coboundary₂ G M f

theorem const_neg_one_notMem_mulCocycles₃ : ∀ (G : Type*) [Group G],
    (fun _ _ _ : G => (-1 : ℤˣ)) ∉ mulCocycles₃ G ℤˣ := by
  intro G _ h
  exact absurd ((isMulCocycle₃_const_iff G ℤˣ (-1)).mp h) (by decide)

/-- The cyclic cocycles give a homomorphism from the `n`-th roots of unity to the group of
3-cocycles of the cyclic group of order `n`; two roots of unity with cohomologous cocycles
are equal. -/
theorem cyclicCocycle_injective_mod_coboundary₂ :
    ∀ (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] (ζ ζ' : M), 2 ≤ n →
      (∃ f : Multiplicative (ZMod n) → Multiplicative (ZMod n) → M,
        cyclicCocycle n ζ = cyclicCocycle n ζ' * coboundary₂ f) → ζ = ζ' := by
  intro n _ M _ ζ ζ' hn ⟨f, hf⟩
  by_contra hne
  refine cyclicCocycle_ne_coboundary₂ n M (ζ * ζ'⁻¹) hn (fun h => hne (mul_inv_eq_one.mp h)) f ?_
  funext a b c
  have h := congrFun (congrFun (congrFun hf a) b) c
  simp only [Pi.mul_apply] at h
  simp only [cyclicCocycle] at h ⊢
  rw [mul_pow, inv_pow, h, mul_comm, inv_mul_cancel_left]

/-- The sign cocycle is an element of the group of 3-cocycles of the group with two elements. -/
theorem signCocycle_mem_mulCocycles₃ :
    signCocycle ∈ mulCocycles₃ (Multiplicative (ZMod 2)) ℤˣ :=
  mem_mulCocycles₃.2 isMulCocycle₃_signCocycle

/-- The standard 3-cocycle of a cyclic group of order `n` attached to an `n`-th root of unity
is an element of the group of 3-cocycles. -/
theorem cyclicCocycle_mem_mulCocycles₃ : ∀ (n : ℕ) [NeZero n] (M : Type*) [CommGroup M] (ζ : M),
    ζ ^ n = 1 → cyclicCocycle n ζ ∈ mulCocycles₃ (Multiplicative (ZMod n)) M := by
  intro n _ M _ ζ hζ
  exact mem_mulCocycles₃.2 (isMulCocycle₃_cyclicCocycle n M ζ hζ)

/-- The third cohomology of the group with two elements with coefficients `±1` has order two:
every 3-cocycle is a coboundary, or the product of the sign cocycle and a coboundary; the sign
cocycle itself is not a coboundary (`signCocycle_ne_coboundary₂`). -/
theorem mulCocycles₃_zmod_two_units : ∀ ω ∈ mulCocycles₃ (Multiplicative (ZMod 2)) ℤˣ,
    ∃ f : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℤˣ,
      ω = coboundary₂ f ∨ ω = signCocycle * coboundary₂ f := by
  intro ω hω
  have hc : IsMulCocycle₃B ω := mem_mulCocycles₃.1 hω
  have hn := IsMulCocycle₃B.mul_coboundary₂_isNormalized _ _ ω hc
  have houter := IsNormalizedMulCocycle₃.apply_one_outer _ _ _ hn
  have key : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have hs1 : ∀ b c : Multiplicative (ZMod 2), signCocycle 1 b c = 1 := by
    unfold signCocycle
    decide
  have hs2 : ∀ a c : Multiplicative (ZMod 2), signCocycle a 1 c = 1 := by
    unfold signCocycle
    decide
  have hs3 : ∀ a b : Multiplicative (ZMod 2), signCocycle a b 1 = 1 := by
    unfold signCocycle
    decide
  have hs4 : signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) = -1 := by decide
  refine ⟨fun x y => ω x 1 1 * (ω 1 1 y)⁻¹, ?_⟩
  rcases Int.units_eq_one_or (ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) * coboundary₂ (fun x y => ω x 1 1 * (ω 1 1 y)⁻¹)
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) with h1 | h1
  · left
    funext a b c
    have h : ω a b c * coboundary₂ (fun x y => ω x 1 1 * (ω 1 1 y)⁻¹) a b c = 1 := by
      rcases key a with rfl | rfl
      · exact (houter b c).1
      rcases key b with rfl | rfl
      · exact hn.2 _ c
      rcases key c with rfl | rfl
      · exact (houter _ _).2
      exact h1
    rw [mul_eq_one_iff_eq_inv.mp h, Int.units_inv_eq_self]
  · right
    funext a b c
    have h : ω a b c * coboundary₂ (fun x y => ω x 1 1 * (ω 1 1 y)⁻¹) a b c =
        signCocycle a b c := by
      rcases key a with rfl | rfl
      · rw [hs1]
        exact (houter b c).1
      rcases key b with rfl | rfl
      · rw [hs2]
        exact hn.2 _ c
      rcases key c with rfl | rfl
      · rw [hs3]
        exact (houter _ _).2
      rw [hs4]
      exact h1
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ← h, mul_assoc, Int.units_mul_self, mul_one]

end Group

section Action

/-- For the trivial action the group of 3-cocycles with coefficients in a module is the group
of 3-cocycles: its elements are the solutions of the 3-cocycle equation without action. -/
theorem mulCocyclesOf₃_one : ∀ (G M : Type*) [Group G] [CommGroup M],
    mulCocyclesOf₃ (1 : G →* MulAut M) = mulCocycles₃ G M ∧
      ∀ ω : G → G → G → M, ω ∈ mulCocyclesOf₃ (1 : G →* MulAut M) ↔ IsMulCocycle₃B ω :=
  fun _ _ _ _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The coboundary of a 2-cochain is a 3-cocycle, for every action. -/
theorem actCoboundary₂_mem_mulCocyclesOf₃ : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (f : G → G → M), actCoboundary₂ ρ f ∈ mulCocyclesOf₃ ρ := by
  intro G M _ _ ρ f g₁ g₂ g₃ g₄
  simp only [actCoboundary₂, map_mul, map_inv, MulAut.mul_apply, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- A function of the first argument alone is a 3-cocycle exactly when it is a crossed
homomorphism: a 1-cocycle, in the sense of Mathlib, for the action of `G` on `M` through
`ρ`. -/
theorem fst_mem_mulCocyclesOf₃_iff : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (φ : G → M),
    (fun a _ _ => φ a) ∈ mulCocyclesOf₃ ρ ↔
      @IsMulCocycle₁ G M _ _ ⟨fun g m => ρ g m⟩ φ := by
  intro G M _ _ ρ φ
  constructor
  · intro h g₁ g₂
    have h1 := h g₁ g₂ 1 1
    simp only at h1
    change φ (g₁ * g₂) = ρ g₁ (φ g₂) * φ g₁
    rw [mul_assoc] at h1
    rw [mul_comm] at h1
    exact (mul_left_cancel h1).trans (mul_comm _ _)
  · intro h g₁ g₂ g₃ g₄
    have h1 : φ (g₁ * g₂) = ρ g₁ (φ g₂) * φ g₁ := h g₁ g₂
    simp only
    rw [h1, mul_assoc, mul_comm]

/-- For every action and every `m` in `M` the function `(a, b, c) ↦ ρ a m * m⁻¹` is a
3-cocycle. -/
theorem principal_mem_mulCocyclesOf₃ : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (m : M), (fun a _ _ => ρ a m * m⁻¹) ∈ mulCocyclesOf₃ ρ := by
  intro G M _ _ ρ m
  refine (fst_mem_mulCocyclesOf₃_iff G M ρ _).2 ?_
  intro g h
  change ρ (g * h) m * m⁻¹ = ρ g (ρ h m * m⁻¹) * (ρ g m * m⁻¹)
  rw [map_mul, MulAut.mul_apply, map_mul, map_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The action matters: for the cyclic group of order three with the group of two elements
acting by inversion, the cocycle `(a, b, c) ↦ ρ a m * m⁻¹` of a generator `m` is not a
3-cocycle for the trivial action. -/
theorem principal_invAction_notMem_mulCocycles₃ :
    (fun a _ _ => invAction (Multiplicative (ZMod 3)) a (Multiplicative.ofAdd 1) *
        (Multiplicative.ofAdd (1 : ZMod 3))⁻¹) ∉
      mulCocycles₃ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) := by
  intro h
  have h1 := mem_mulCocycles₃.1 h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1 1
  revert h1
  simp only [invAction]
  decide

/-- The action matters in the other direction as well: for the cyclic group of order three with
the group of two elements acting by inversion, the coboundary for the trivial action of the
2-cochain with value a generator at `(s, 1)`, `s` the non-trivial element, and `1` elsewhere
is a 3-cocycle for the trivial action and not for the action by inversion. -/
theorem coboundary₂_notMem_mulCocyclesOf₃_invAction :
    coboundary₂ (fun a b : Multiplicative (ZMod 2) =>
        if a = Multiplicative.ofAdd 1 ∧ b = 1 then Multiplicative.ofAdd (1 : ZMod 3) else 1) ∉
      mulCocyclesOf₃ (invAction (Multiplicative (ZMod 3))) := by
  intro h
  have h1 := h (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) 1 1
  revert h1
  simp only [invAction, coboundary₂]
  decide

/-- Membership in the group of 3-cocycles is the vanishing of the differential of the standard
complex from 3-cochains to 4-cochains, written multiplicatively:
`g (ω (h, k, l)) * ω (g h, k, l)⁻¹ * ω (g, h k, l) * ω (g, h, k l)⁻¹ * ω (g, h, k) = 1`. -/
theorem mem_mulCocyclesOf₃_iff_d₄ : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (ω : G → G → G → M),
    ω ∈ mulCocyclesOf₃ ρ ↔ ∀ g h k l : G,
      ρ g (ω h k l) * (ω (g * h) k l)⁻¹ * ω g (h * k) l * (ω g h (k * l))⁻¹ * ω g h k = 1 := by
  intro G M _ _ ρ ω
  have key : ∀ a b c d e : M, a * b⁻¹ * c * d⁻¹ * e = 1 ↔ b * d = e * c * a := by
    intro a b c d e
    rw [show a * b⁻¹ * c * d⁻¹ * e = e * c * a * (b * d)⁻¹ by
      rw [mul_inv]; ac_rfl, mul_inv_eq_one, eq_comm]
  rw [mem_mulCocyclesOf₃]
  exact forall₄_congr fun g h k l => (key _ _ _ _ _).symm

/-- For every action, a constant function is a 3-cocycle only when its value is `1`. -/
theorem const_mem_mulCocyclesOf₃_iff : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (c : M), (fun _ _ _ : G => c) ∈ mulCocyclesOf₃ ρ ↔ c = 1 := by
  intro G M _ _ ρ c
  constructor
  · intro h
    have h1 : c * c = c * c * ρ 1 c := h 1 1 1 1
    rw [map_one, MulAut.one_apply] at h1
    exact mul_left_cancel (a := c * c) (h1.symm.trans (mul_one (c * c)).symm)
  · rintro rfl
    exact (mulCocyclesOf₃ ρ).one_mem

/-- 3-cocycles pull back along a homomorphism of groups, to 3-cocycles for the action pulled
back along it; in particular the automorphisms of the group act on the 3-cocycles of a trivial
action. -/
theorem comp_hom_mem_mulCocyclesOf₃ : ∀ (G H M : Type*) [Group G] [Group H] [CommGroup M]
    (ρ : G →* MulAut M) (φ : H →* G) (ω : G → G → G → M), ω ∈ mulCocyclesOf₃ ρ →
      (fun a b c => ω (φ a) (φ b) (φ c)) ∈ mulCocyclesOf₃ (ρ.comp φ) := by
  intro G H M _ _ _ ρ φ ω h g₁ g₂ g₃ g₄
  simpa only [map_mul, MonoidHom.comp_apply] using h (φ g₁) (φ g₂) (φ g₃) (φ g₄)

/-- The action enters only through the values of the cocycle: when it fixes every value of
`ω`, being a 3-cocycle for the action is the same as being a 3-cocycle for the trivial
action. -/
theorem mem_mulCocyclesOf₃_iff_of_fixed : ∀ (G M : Type*) [Group G] [CommGroup M]
    (ρ : G →* MulAut M) (ω : G → G → G → M), (∀ g a b c : G, ρ g (ω a b c) = ω a b c) →
      (ω ∈ mulCocyclesOf₃ ρ ↔ ω ∈ mulCocycles₃ G M) := by
  intro G M _ _ ρ ω hfix
  rw [mem_mulCocyclesOf₃, mem_mulCocycles₃]
  exact forall₄_congr fun g₁ g₂ g₃ g₄ => by rw [hfix]

end Action

section MathlibLink

/-- A function of three group elements with values in a multiplicative commutative group `M`,
as a 3-cochain of Mathlib's complex of inhomogeneous cochains of the trivial representation of
`G` on `M` written additively. -/
def toCochain₃ {G M : Type} [Group G] [CommGroup M] (ω : G → G → G → M) :
    (Fin 3 → G) → (Rep.trivial ℤ G (Additive M)) :=
  fun g => Additive.ofMul (ω (g 0) (g 1) (g 2))

/-- The differential from 3-cochains to 4-cochains of Mathlib's complex of inhomogeneous
cochains, on a function of three group elements. -/
theorem d_toCochain₃ : ∀ {G M : Type} [Group G] [CommGroup M] (ω : G → G → G → M)
    (g : Fin 4 → G),
    (inhomogeneousCochains.d (Rep.trivial ℤ G (Additive M)) 3).hom (toCochain₃ ω) g =
      Additive.ofMul (ω (g 1) (g 2) (g 3) * (ω (g 0 * g 1) (g 2) (g 3))⁻¹ *
        ω (g 0) (g 1 * g 2) (g 3) * (ω (g 0) (g 1) (g 2 * g 3))⁻¹ * ω (g 0) (g 1) (g 2)) := by
  intro G M _ _ ω g
  rw [inhomogeneousCochains.d_hom_apply]
  simp [Fin.sum_univ_four, Fin.contractNth, pow_succ, toCochain₃]
  abel

/-- The 3-cocycle equation is the vanishing of the differential from 3-cochains to 4-cochains
of Mathlib's complex of inhomogeneous cochains, which computes group cohomology, for the
trivial representation of `G` on `M` written additively. -/
theorem isMulCocycle₃_iff_d_eq_zero : ∀ {G M : Type} [Group G] [CommGroup M]
    (ω : G → G → G → M),
    IsMulCocycle₃B ω ↔
      (inhomogeneousCochains.d (Rep.trivial ℤ G (Additive M)) 3).hom (toCochain₃ ω) = 0 := by
  intro G M _ _ ω
  have h : ∀ a b c d e : M, a * b⁻¹ * c * d⁻¹ * e = 1 ↔ b * d = e * c * a := by
    intro a b c d e
    rw [show a * b⁻¹ * c * d⁻¹ * e = e * c * a * (b * d)⁻¹ by
      rw [mul_inv]; ac_rfl, mul_inv_eq_one, eq_comm]
  constructor
  · intro hω
    funext g
    rw [d_toCochain₃]
    exact congrArg Additive.ofMul ((h _ _ _ _ _).2 (hω (g 0) (g 1) (g 2) (g 3)))
  · intro hd g₁ g₂ g₃ g₄
    have := congrFun hd ![g₁, g₂, g₃, g₄]
    rw [d_toCochain₃] at this
    exact (h _ _ _ _ _).1 (Additive.ofMul.injective this)

/-- A function of three group elements as a 3-cochain of the representation of `G` on `M`
written additively. -/
def cochainOfAction {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]
    (ω : G → G → G → M) : (Fin 3 → G) → (Rep.ofMulDistribMulAction G M) :=
  fun g => Additive.ofMul (ω (g 0) (g 1) (g 2))

/-- For any action, membership in the group of 3-cocycles is the vanishing of the differential of
Mathlib's complex of inhomogeneous cochains of `M` written additively. -/
theorem mem_mulCocyclesOf₃_iff_d_eq_zero : ∀ {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] (ω : G → G → G → M),
    ω ∈ mulCocyclesOf₃ (MulDistribMulAction.toMulAut G M) ↔
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G M) 3).hom (cochainOfAction ω) = 0 := by
  intro G M _ _ _ ω
  have h : ∀ a b c d e : M, a * b⁻¹ * c * d⁻¹ * e = 1 ↔ b * d = e * c * a := by
    intro a b c d e
    rw [show a * b⁻¹ * c * d⁻¹ * e = e * c * a * (b * d)⁻¹ by
      rw [mul_inv]; ac_rfl, mul_inv_eq_one, eq_comm]
  have hd : ∀ g : Fin 4 → G,
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G M) 3).hom (cochainOfAction ω) g =
      Additive.ofMul ((g 0 • ω (g 1) (g 2) (g 3)) * (ω (g 0 * g 1) (g 2) (g 3))⁻¹ *
        ω (g 0) (g 1 * g 2) (g 3) * (ω (g 0) (g 1) (g 2 * g 3))⁻¹ * ω (g 0) (g 1) (g 2)) := by
    intro g
    rw [inhomogeneousCochains.d_hom_apply]
    simp [Fin.sum_univ_four, Fin.contractNth, pow_succ, cochainOfAction]
    abel
  constructor
  · intro hω
    funext g
    rw [hd]
    exact congrArg Additive.ofMul ((h _ _ _ _ _).2 (hω (g 0) (g 1) (g 2) (g 3)))
  · intro hd' g₁ g₂ g₃ g₄
    have := congrFun hd' ![g₁, g₂, g₃, g₄]
    rw [hd] at this
    exact (h _ _ _ _ _).1 (Additive.ofMul.injective this)

end MathlibLink

end CocycleSanity

end groupCohomology
