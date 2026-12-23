import Canon.Algebra.Magma.Free
import Mathlib.Algebra.Free
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.ExistsUnique

/-!
# Tests for the free magma graded by length

* `Magma.Level X 0` is empty, `Magma.Level X 1` is a copy of `X`, and `Magma.Level X n` is in
  bijection with the elements of length `n` of Mathlib's `FreeMagma X`.
* `Magma.Free X` is isomorphic, as a magma, to Mathlib's `FreeMagma X`, and the isomorphism
  preserves lengths.
* The free magma is the disjoint union of the levels: `Magma.Level X n` is the fibre of the
  length over `n`.
* Every element of length `> 1` is a product of exactly one pair, lengths add under products,
  and the universal property holds, for maps into a type with a multiplication and in the
  category of magmas: a map from `X` to a magma extends to exactly one magma homomorphism.
* On one generator there are exactly two words of length `3`, and they differ: the free magma
  is not associative.
-/

namespace Magma

universe u v

variable {X : Type u}

/-! ### The levels -/

/-- Every level that holds a word has positive index. -/
theorem Level.pos : ∀ {n : ℕ}, Level X n → 0 < n
  | _, .gen _ => Nat.one_pos
  | _, .pair a _ => Nat.add_pos_left (Level.pos a) _

/-- There is no word of length `0`. -/
theorem level_zero_isEmpty (X : Type u) : IsEmpty (Level X 0) :=
  ⟨fun a => Nat.lt_irrefl 0 (Level.pos a)⟩

/-- The value of a word under a map `f` from `X` to a magma `N`: generators go to their images
and pairs to products. -/
def Level.eval {N : Type v} [Mul N] (f : X → N) : ∀ {n : ℕ}, Level X n → N
  | _, .gen x => f x
  | _, .pair a b => Level.eval f a * Level.eval f b

namespace Free

/-- The word `x * y` on two generators `x` and `y` evaluates, in Mathlib's free magma, to the
tree with left leaf `x` and right leaf `y`: the first factor of a product is its left part. -/
theorem eval_of_mul_of :
    Level.eval FreeMagma.of (of (0 : Fin 2) * of 1).2 = FreeMagma.of 0 * FreeMagma.of 1 := by
  decide

/-! ### Induction, lengths -/

/-- Induction on the free magma: a property of the generators that passes to products holds
everywhere. -/
theorem induction {P : Free X → Prop} (hof : ∀ x, P (of x))
    (hmul : ∀ a b, P a → P b → P (a * b)) (w : Free X) : P w := by
  obtain ⟨n, a⟩ := w
  induction a with
  | gen x => exact hof x
  | pair a b iha ihb => exact hmul ⟨_, a⟩ ⟨_, b⟩ iha ihb

/-- A generator has length `1`. -/
theorem length_of (x : X) : length (of x) = 1 := rfl

/-- Lengths add under products. -/
theorem length_mul (a b : Free X) : length (a * b) = length a + length b := rfl

/-- Every element has positive length. -/
theorem length_pos (w : Free X) : 0 < length w := Level.pos w.2

/-- A computed length in the free magma on two generators. -/
theorem length_example :
    length ((of (0 : Fin 2) * of 1) * (of 1 * (of 0 * of 0))) = 5 := by decide

/-- A generator of the free magma on two generators has length `1`, and a product of two
generators has length `2`. -/
theorem length_generators :
    length (of (0 : Fin 2)) = 1 ∧ length (of (0 : Fin 2) * of 1) = 2 := by decide

/-! ### The universal property -/

/-- The extension of a map `f : X → N` into a magma to a magma homomorphism on `Free X`. -/
def lift {N : Type v} [Mul N] (f : X → N) : Free X →ₙ* N where
  toFun w := Level.eval f w.2
  map_mul' _ _ := rfl

/-- The extension restricts to `f` on the generators. -/
theorem lift_of {N : Type v} [Mul N] (f : X → N) (x : X) : lift f (of x) = f x := rfl

/-- Two magma homomorphisms on the free magma that agree on the generators are equal. -/
theorem hom_ext {N : Type v} [Mul N] {φ ψ : Free X →ₙ* N} (h : ∀ x, φ (of x) = ψ (of x)) :
    φ = ψ := by
  refine MulHom.ext fun w => ?_
  induction w using induction with
  | hof x => exact h x
  | hmul a b iha ihb => rw [map_mul, map_mul, iha, ihb]

/-- **The universal property of the free magma**: every map from `X` into a magma `N` is the
restriction to the generators of exactly one magma homomorphism `Free X → N`. -/
theorem existsUnique_hom {N : Type v} [Mul N] (f : X → N) :
    ∃! φ : Free X →ₙ* N, ∀ x, φ (of x) = f x :=
  ⟨lift f, lift_of f, fun _ hφ => hom_ext fun x => (hφ x).trans (lift_of f x).symm⟩

/-- The universal property in the category of magmas: every map from `X` into a magma `N` is the
restriction to the generators of exactly one morphism `Free X ⟶ N`. -/
theorem existsUnique_magmaCat_hom (N : MagmaCat.{u}) (f : X → N) :
    ∃! φ : Free X ⟶ N, ∀ x, φ (of x) = f x :=
  ⟨MagmaCat.ofHom (X := Free X) (Y := N) (lift f), lift_of f, fun _ hφ =>
    MagmaCat.hom_ext (hom_ext fun x => (hφ x).trans (lift_of f x).symm)⟩

/-- The length is the magma homomorphism to the additive magma of natural numbers that sends
every generator to `1`. -/
theorem lift_one_eq_length (w : Free X) :
    Multiplicative.toAdd (lift (fun _ : X => Multiplicative.ofAdd 1) w) = length w := by
  induction w using induction with
  | hof x => rfl
  | hmul a b iha ihb => rw [map_mul, toAdd_mul, iha, ihb, length_mul]

/-! ### Comparison with Mathlib's free magma -/

/-- The isomorphism of magmas between `Free X` and Mathlib's `FreeMagma X`, the binary trees
with leaves in `X`: it sends generators to generators. -/
def equivFreeMagma (X : Type u) : Free X ≃* FreeMagma X where
  toFun := lift FreeMagma.of
  invFun := FreeMagma.lift of
  left_inv w := by
    induction w using induction with
    | hof x => rfl
    | hmul a b iha ihb => rw [map_mul, map_mul, iha, ihb]
  right_inv t := by
    induction t using FreeMagma.recOnMul with
    | ih1 x => rfl
    | ih2 a b iha ihb => rw [map_mul, map_mul, iha, ihb]
  map_mul' := map_mul _

/-- The comparison sends generators to generators. -/
theorem equivFreeMagma_of (x : X) : equivFreeMagma X (of x) = FreeMagma.of x := rfl

/-- The comparison with Mathlib's free magma preserves lengths. -/
theorem length_equivFreeMagma (w : Free X) : (equivFreeMagma X w).length = length w := by
  induction w using induction with
  | hof x => rfl
  | hmul a b iha ihb => simp only [map_mul, FreeMagma.length, iha, ihb, length_mul]

/-- In the free magma on two generators, the product of the first generator by the second goes
to the tree with left leaf the first generator and right leaf the second. -/
theorem equivFreeMagma_example :
    equivFreeMagma (Fin 2) (of 0 * of 1) = FreeMagma.of 0 * FreeMagma.of 1 := by decide

/-! ### Unique factorisation -/

/-- The inclusion of the generators is injective. -/
theorem of_injective : Function.Injective (of : X → Free X) := fun x y h => by
  have h' := (equivFreeMagma X).congr_arg h
  rw [equivFreeMagma_of, equivFreeMagma_of] at h'
  injection h'

/-- A product determines its two factors. -/
theorem mul_eq_mul_iff {a b c d : Free X} : a * b = c * d ↔ a = c ∧ b = d := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h' := (equivFreeMagma X).congr_arg h
  rw [map_mul, map_mul, ← FreeMagma.mul_eq, ← FreeMagma.mul_eq] at h'
  injection h' with h1 h2
  exact ⟨(equivFreeMagma X).injective h1, (equivFreeMagma X).injective h2⟩

/-- A generator is not a product. -/
theorem of_ne_mul (x : X) (a b : Free X) : of x ≠ a * b := fun h => by
  have h1 := congrArg length h
  have ha := length_pos a
  have hb := length_pos b
  rw [length_of, length_mul] at h1
  omega

/-- An element of length `1` is a generator. -/
theorem eq_of_of_length_eq_one (w : Free X) (h : length w = 1) : ∃ x, w = of x := by
  induction w using induction with
  | hof x => exact ⟨x, rfl⟩
  | hmul a b _ _ =>
    have ha := length_pos a
    have hb := length_pos b
    rw [length_mul] at h
    omega

/-- **Unique factorisation**: an element of length greater than `1` is the product of exactly
one pair of elements. -/
theorem existsUnique_mul_eq (w : Free X) (h : 1 < length w) :
    ∃! ab : Free X × Free X, ab.1 * ab.2 = w := by
  induction w using induction with
  | hof x => exact absurd h (by rw [length_of]; exact Nat.lt_irrefl 1)
  | hmul a b _ _ =>
    exact ⟨(a, b), rfl, fun ab hab => Prod.ext (mul_eq_mul_iff.mp hab).1 (mul_eq_mul_iff.mp hab).2⟩

/-! ### The free magma is the disjoint union of the levels -/

/-- The level `n` is the set of elements of length `n` of the free magma. -/
def levelEquivFiber (X : Type u) (n : ℕ) : Level X n ≃ {w : Free X // length w = n} where
  toFun a := ⟨⟨n, a⟩, rfl⟩
  invFun w := w.2 ▸ w.1.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨m, a⟩, rfl⟩
    rfl

/-- The level `n` is in bijection with the elements of length `n` of Mathlib's free magma. -/
def levelEquivFreeMagma (X : Type u) (n : ℕ) : Level X n ≃ {t : FreeMagma X // t.length = n} :=
  (levelEquivFiber X n).trans
    ((equivFreeMagma X).toEquiv.subtypeEquiv fun w => by
      rw [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, length_equivFreeMagma])

/-- The level `1` is a copy of `X`. -/
noncomputable def levelOneEquiv (X : Type u) : X ≃ Level X 1 :=
  (Equiv.ofBijective (fun x => (⟨of x, length_of x⟩ : {w : Free X // length w = 1}))
    ⟨fun _ _ h => of_injective (congrArg Subtype.val h), fun w => by
      obtain ⟨x, hx⟩ := eq_of_of_length_eq_one w.1 w.2
      exact ⟨x, Subtype.ext hx.symm⟩⟩).trans (levelEquivFiber X 1).symm

/-- The copy of `x` in the level `1` is the generator `Level.gen x`. -/
theorem levelOneEquiv_apply (x : X) : levelOneEquiv X x = Level.gen x := rfl

/-! ### Words on one generator -/

/-- The free magma is not associative: on one generator the two bracketings of a word of
length `3` differ. -/
theorem mul_mul_ne (x : X) : (of x * of x) * of x ≠ of x * (of x * of x) := fun h =>
  of_ne_mul x (of x) (of x) (mul_eq_mul_iff.mp h).1.symm

/-- On one generator `x` the only word of length `2` is `x * x`. -/
theorem eq_of_length_eq_two (w : Free PUnit) (h : length w = 2) :
    w = of PUnit.unit * of PUnit.unit := by
  induction w using induction with
  | hof x => exact absurd h (by rw [length_of]; decide)
  | hmul a b _ _ =>
    have ha := length_pos a
    have hb := length_pos b
    rw [length_mul] at h
    obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one a (by omega)
    obtain ⟨y, rfl⟩ := eq_of_of_length_eq_one b (by omega)
    rfl

/-- On one generator `x` there are exactly two words of length `3`: `(x * x) * x` and
`x * (x * x)`. -/
theorem eq_of_length_eq_three (w : Free PUnit) (h : length w = 3) :
    w = (of PUnit.unit * of PUnit.unit) * of PUnit.unit ∨
      w = of PUnit.unit * (of PUnit.unit * of PUnit.unit) := by
  induction w using induction with
  | hof x => exact absurd h (by rw [length_of]; decide)
  | hmul a b _ _ =>
    have ha := length_pos a
    have hb := length_pos b
    rw [length_mul] at h
    rcases Nat.lt_or_ge (length a) 2 with h1 | h1
    · obtain ⟨x, rfl⟩ := eq_of_of_length_eq_one a (by omega)
      rw [eq_of_length_eq_two b (by rw [length_of] at h; omega)]
      exact Or.inr rfl
    · obtain ⟨y, rfl⟩ := eq_of_of_length_eq_one b (by omega)
      rw [eq_of_length_eq_two a (by rw [length_of] at h; omega)]
      exact Or.inl rfl

/-- The free magma on the empty set is empty. -/
theorem isEmpty_of_isEmpty [IsEmpty X] : IsEmpty (Free X) :=
  ⟨fun w => induction (P := fun _ => False) (fun x => isEmptyElim x) (fun _ _ h _ => h) w⟩

end Free

end Magma
