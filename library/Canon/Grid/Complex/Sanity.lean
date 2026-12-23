/-
Tests for the grid complex of a grid diagram.
-/
import Canon.Grid.Complex
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.Diagram
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Grid.StateSumDet
import Canon.Lemmas.Grid.TwoGrid
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.Grid.UnknotTwo
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic

/-!
# Tests for the grid complex

The examples are the `2 × 2` grid diagram of the unknot, `Grid.ComplexSanity.unknot`, with its two
grid states, the identity and the transposition, and its four empty rectangles
`Grid.ComplexSanity.rect x a b`, and the `4 × 4` grid diagram of the Hopf link,
`Grid.ComplexSanity.hopf`, whose link has two components.

* The signed count of rectangles: the coefficient of a state `y` in the count from a state `x` is
  the sum over the empty rectangles from `x` to `y`; over the field with two elements the signs
  play no role; the count is computed on both states of the unknot diagram, over any ring and for
  any signs, and on the identity state of the Hopf diagram, where eight of the twelve rectangles
  are not empty; it squares to zero for a sign assignment, and over the field with two elements
  for any signs, but not over the integers when all signs are `1`.
* The differential: it is this count for the signs of a sign assignment and, when `2 = 0` in the
  ring, for any signs; its values on the unknot diagram over the field with two elements, where
  the identity state is sent to `U_0 + U_1` times the other state and the other state to zero,
  and over the integers with the sign assignment `Grid.TwoGrid.lowerRowSign`, where the identity
  state is sent to `U_0 - U_1` times the other state; for every sign assignment the other state
  is sent to zero and the identity state to `U_0 - U_1` times the other state, up to sign, so
  that over an integral domain the homology of the unknot diagram is the quotient of the
  polynomial ring by `U_0 - U_1`; its value on the identity state of the Hopf diagram; it
  squares to zero, lowers the Maslov grading by one and preserves the Alexander filtration; for
  the signs that are all `1`, over the integers, it is zero, these signs not being those of a
  sign assignment.
* The Maslov pieces: a generator `U^m · x` lies in a piece exactly when its Maslov grading says
  so; the values in the examples, and the grading `1 - n` of the state at the corners of the
  `O`s for every grid number `n`; the pieces decompose the complex; a variable lowers the grading
  by two, the term of a rectangle in the differential of a state lies exactly one below the
  state, and the differential lowers the grading by one.
* The Alexander filtration: a generator `U^m · x` lies in a level exactly when its filtration
  level says so; the values in the examples, with two different coordinates on the Hopf diagram;
  the filtration is increasing and exhaustive; the variable of a column lowers the level by the
  basis vector of its component; the term of a rectangle in the differential of a state lies
  below the level of the state by the numbers of `X`s in the rectangle, and the differential
  preserves every level.
-/

namespace Grid

namespace ComplexSanity

open Equiv

/-! ### The examples -/

/-- The `2 × 2` grid diagram of the unknot: the `O`s on the diagonal, the `X`s off it. -/
def unknot : Diagram 2 := ⟨1, swap 0 1, by decide⟩

/-- The rectangle on the grid of size `2` that starts at the state `x`, with its left side on
the vertical circle `a` and its right side on the other vertical circle `b`. Its lower side is
on the horizontal circle `x a`, its upper side on `x b`, and it ends at the state `x * swap a b`.
No vertical circle lies strictly between its two sides, so it is empty. -/
def rect (x : Perm (Fin 2)) (a b : Fin 2) (hab : a ≠ b) : EmptyRectB 2 where
  src := x
  tgt := x * swap a b
  rect := ⟨a, b, x a, x b, hab, fun e => hab (x.injective e)⟩
  src_left := rfl
  src_right := rfl
  tgt_left := by simp
  tgt_right := by simp
  agree := fun i h1 h2 => by simp [swap_apply_of_ne_of_ne h1 h2]
  empty := fun i hi => absurd hi ((by decide : ∀ a b i : Fin 2, ¬ InOpenArc a b i) a b i)

/-- The `4 × 4` grid diagram of the Hopf link: the `O`s on the diagonal, the `X`s two rows
higher. Its link has two components, one through the columns `0` and `2` and one through the
columns `1` and `3`. -/
def hopf : Diagram 4 := ⟨1, finRotate 4 ^ 2, by decide⟩

/-- The unknot example is the diagram `Grid.Diagram.unknotTwo` of the lemma files. -/
theorem unknot_eq : unknot = Diagram.unknotTwo := rfl

/-- The rectangles of the unknot example are the rectangles `Grid.TwoGrid.rect` of the lemma
files. -/
theorem rect_eq (x : Perm (Fin 2)) (a b : Fin 2) (hab : a ≠ b) :
    rect x a b hab = TwoGrid.rect x a b hab := rfl

/-- The Hopf diagram has two components: the one through the column `0` and the one through the
column `1`. -/
theorem hopf_forall_component {p : hopf.Component → Prop} :
    (∀ c, p c) ↔ p (hopf.comp 0) ∧ p (hopf.comp 1) := by
  have h : ∀ c : hopf.Component, c = hopf.comp 0 ∨ c = hopf.comp 1 := by decide
  constructor
  · intro hp
    exact ⟨hp _, hp _⟩
  · rintro ⟨h0, h1⟩ c
    rcases h c with rfl | rfl
    · exact h0
    · exact h1

/-! ### The signed count of rectangles -/

/-- The coefficient of the state `y` in the signed count from the state `x` is the sum, over the
empty rectangles from `x` to `y`, of the sign of the rectangle times the monomial recording the
`O`s in the rectangle. -/
theorem differential_single_apply {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (x y : Perm (Fin n)) :
    G.differential k S (Finsupp.single x 1) y =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y),
        (((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
            (r.rect.chain (i, G.O i)).toNat := by
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, one_smul, Finsupp.finsetSum_apply, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finsupp.single_apply]
  by_cases h1 : r.src = x <;> by_cases h2 : r.tgt = y <;> simp [h1, h2]

/-- Over the field with two elements the signs play no role: every choice of signs gives the
signed count with all signs `1`. -/
theorem differential_zmod_two {n : ℕ} (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    G.differential (ZMod 2) S = G.differential (ZMod 2) (fun _ => 1) := by
  have h2 : ((-1 : ℤ) : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    have : (-1 : ZMod 2) = 1 := by decide
    rw [Int.cast_neg, Int.cast_one, ← map_one (MvPolynomial.C (σ := Fin n) (R := ZMod 2)),
      ← map_neg, this]
  unfold Diagram.differential
  congr 1
  funext x
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases Int.units_eq_one_or (S r) with h | h <;> rw [h]
  rw [Units.val_neg, Units.val_one, h2, Int.cast_one]

/-- In the unknot diagram, the signed count from the identity state, which lies on the diagonal
with the `O`s: the two empty rectangles from it lead to the other state and contain one `O`
each. -/
theorem unknot_differential_one (k : Type) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    unknot.differential k S (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1)
        ((((S (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            MvPolynomial.X 0 +
          (((S (rect (Equiv.refl (Fin 2)) 1 0 (by decide)) : ℤˣ) : ℤ) :
              MvPolynomial (Fin 2) k) *
            MvPolynomial.X 1) := by
  have c1 : (rect (Equiv.refl (Fin 2)) 0 1 (by decide)).rect.chain (0, unknot.O 0) = 1 := by
    decide
  have c2 : (rect (Equiv.refl (Fin 2)) 0 1 (by decide)).rect.chain (1, unknot.O 1) = 0 := by
    decide
  have c3 : (rect (Equiv.refl (Fin 2)) 1 0 (by decide)).rect.chain (0, unknot.O 0) = 0 := by
    decide
  have c4 : (rect (Equiv.refl (Fin 2)) 1 0 (by decide)).rect.chain (1, unknot.O 1) = 1 := by
    decide
  have t1 : (rect (Equiv.refl (Fin 2)) 0 1 (by decide)).tgt = swap 0 1 := by decide
  have t2 : (rect (Equiv.refl (Fin 2)) 1 0 (by decide)).tgt = swap 0 1 := by decide
  simp only [rect_eq] at c1 c2 c3 c4 t1 t2 ⊢
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, one_smul, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne (Equiv.refl (Fin 2))), Fin.prod_univ_two,
    Fin.prod_univ_two, c1, c2, c3, c4, t1, t2, ← Finsupp.single_add]
  simp

/-- In the unknot diagram, the signed count from the other state: the two empty rectangles from
it lead back to the identity state and contain no `O`. -/
theorem unknot_differential_swap (k : Type) [CommRing k] (S : EmptyRectB 2 → ℤˣ) :
    unknot.differential k S (Finsupp.single (swap 0 1) 1) =
      Finsupp.single (Equiv.refl (Fin 2))
        ((((S (rect (swap 0 1) 0 1 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) +
          (((S (rect (swap 0 1) 1 0 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k)) := by
  have c1 : (rect (swap 0 1) 0 1 (by decide)).rect.chain (0, unknot.O 0) = 0 := by decide
  have c2 : (rect (swap 0 1) 0 1 (by decide)).rect.chain (1, unknot.O 1) = 0 := by decide
  have c3 : (rect (swap 0 1) 1 0 (by decide)).rect.chain (0, unknot.O 0) = 0 := by decide
  have c4 : (rect (swap 0 1) 1 0 (by decide)).rect.chain (1, unknot.O 1) = 0 := by decide
  have t1 : (rect (swap 0 1) 0 1 (by decide)).tgt = Equiv.refl (Fin 2) := by decide
  have t2 : (rect (swap 0 1) 1 0 (by decide)).tgt = Equiv.refl (Fin 2) := by decide
  simp only [rect_eq] at c1 c2 c3 c4 t1 t2 ⊢
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, one_smul, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne (swap 0 1)), Fin.prod_univ_two, Fin.prod_univ_two, c1, c2,
    c3, c4, t1, t2, ← Finsupp.single_add]
  simp

/-- Over the field with two elements, in the unknot diagram: the signed count from the identity
state is `U_0 + U_1` times the other state. -/
theorem unknot_differential_one_zmod_two :
    unknot.differential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [unknot_differential_one]
  simp

/-- Over the field with two elements, in the unknot diagram: the signed count from the other
state vanishes, the two rectangles cancelling. -/
theorem unknot_differential_swap_zmod_two :
    unknot.differential (ZMod 2) (fun _ => 1) (Finsupp.single (swap 0 1) 1) = 0 := by
  have h2 : (1 : MvPolynomial (Fin 2) (ZMod 2)) + 1 = 0 := by
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [← map_one (MvPolynomial.C (σ := Fin 2) (R := ZMod 2)), ← map_add, this, map_zero]
  rw [unknot_differential_swap]
  simp [h2]

/-- Over the field with two elements, in the Hopf diagram: the signed count from the identity
state, which lies at the lower left corners of the squares of the `O`s. Of the twelve rectangles
from it only the four squares of the `O`s are empty; the square of the `O` of column `a` leads
to the transposition of `a` and the next column and carries the variable of column `a`. -/
theorem hopf_differential_refl :
    hopf.differential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.refl (Fin 4)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0) +
        Finsupp.single (swap 1 2) (MvPolynomial.X 1) +
        Finsupp.single (swap 2 3) (MvPolynomial.X 2) +
        Finsupp.single (swap 3 0) (MvPolynomial.X 3) := by
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, one_smul]
  have h := EmptyRectB.sum_filter_src (Equiv.refl (Fin 4)) (fun _ => True)
    (fun r : EmptyRectB 4 => Finsupp.single r.tgt
        ((((1 : ℤˣ) : ℤ) : MvPolynomial (Fin 4) (ZMod 2)) *
          ∏ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 2)) ^
            (r.rect.chain (i, hopf.O i)).toNat))
    (fun _ _ => True)
    (fun a b => Finsupp.single (Equiv.refl (Fin 4) * swap a b)
        ((((1 : ℤˣ) : ℤ) : MvPolynomial (Fin 4) (ZMod 2)) *
          ∏ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 2)) ^
            (if InArc a b i ∧ InArc (Equiv.refl (Fin 4) a) (Equiv.refl (Fin 4) b) (hopf.O i)
              then (1 : ℤ) else 0).toNat))
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => rfl)
  simp only [and_true] at h
  rw [h]
  have hc : ∀ a b : Fin 4, (a ≠ b ∧ ∀ i, InOpenArc a b i →
      ¬ InOpenArc (Equiv.refl (Fin 4) a) (Equiv.refl (Fin 4) b) (Equiv.refl (Fin 4) i)) ↔
      a + 1 = b := by decide
  have hp : ∀ a i : Fin 4, (InArc a (a + 1) i ∧
      InArc (Equiv.refl (Fin 4) a) (Equiv.refl (Fin 4) (a + 1)) (hopf.O i)) ↔ i = a := by decide
  have hprod : ∀ a : Fin 4, ∏ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) (ZMod 2)) ^
      (if i = a then (1 : ℤ) else 0).toNat = MvPolynomial.X a := by
    intro a
    rw [Finset.prod_eq_single a]
    · simp
    · intro i _ hi
      simp [hi]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp only [hc, Finset.sum_ite_eq, Finset.mem_univ, if_true, hp, hprod]
  rw [Fin.sum_univ_four]
  simp
  rfl

/-- The signed count of rectangles squares to zero when the signs form a sign assignment, over
any ring. -/
theorem differential_comp_differential {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : SignAssignment n) : G.differential k S.sign ∘ₗ G.differential k S.sign = 0 :=
  G.differential_comp_differential k S

/-- Over the field with two elements the signed count of rectangles squares to zero for any
signs. -/
theorem differential_comp_differential_zmod_two {n : ℕ} (G : Diagram n)
    (S : EmptyRectB n → ℤˣ) : G.differential (ZMod 2) S ∘ₗ G.differential (ZMod 2) S = 0 :=
  G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) S

/-- Over the integers the signs are needed: in the unknot diagram, with all signs `1`, the
signed count applied twice sends the identity state to `2 (U_0 + U_1)` times itself. -/
theorem unknot_differential_differential_one :
    unknot.differential ℤ (fun _ => 1) (unknot.differential ℤ (fun _ => 1)
      (Finsupp.single (Equiv.refl (Fin 2)) 1)) =
      Finsupp.single (Equiv.refl (Fin 2)) (2 * (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
  have h : ∀ p : MvPolynomial (Fin 2) ℤ, Finsupp.single (swap (0 : Fin 2) 1) p =
      p • Finsupp.single (swap (0 : Fin 2) 1) (1 : MvPolynomial (Fin 2) ℤ) := by
    intro p
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [unknot_differential_one, h, map_smul, unknot_differential_swap, Finsupp.smul_single]
  congr 1
  simp
  ring

/-- Over the integers, in the unknot diagram, the map with all signs `1` does not square to
zero. -/
theorem unknot_differential_comp_differential_ne_zero :
    unknot.differential ℤ (fun _ => 1) ∘ₗ unknot.differential ℤ (fun _ => 1) ≠ 0 := by
  intro h
  have h1 := unknot_differential_differential_one
  rw [← LinearMap.comp_apply, h, LinearMap.zero_apply] at h1
  have h2 := congrArg
    (fun c => MvPolynomial.eval (fun _ => (1 : ℤ)) (c (Equiv.refl (Fin 2)))) h1
  simp at h2

/-! ### The differential -/

/-- For the signs of a sign assignment, and for any signs when `2 = 0` in `k`, the coefficient of
the state `y` in the differential of the state `x` is the sum, over the empty rectangles from `x`
to `y`, of the sign of the rectangle times the monomial recording the `O`s in the rectangle. -/
theorem gridDifferential_single_apply {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (hS : (2 : k) = 0 ∨ ∃ T : SignAssignment n, T.sign = S)
    (x y : Perm (Fin n)) :
    G.gridDifferential k S (Finsupp.single x 1) y =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x ∧ r.tgt = y),
        (((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) *
          ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
            (r.rect.chain (i, G.O i)).toNat := by
  rw [G.gridDifferential_eq k S hS]
  exact differential_single_apply G k S x y

/-- Over the field with two elements the signs play no role: every choice of signs gives the
differential with all signs `1`. -/
theorem gridDifferential_zmod_two {n : ℕ} (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    G.gridDifferential (ZMod 2) S = G.gridDifferential (ZMod 2) (fun _ => 1) := by
  rw [G.gridDifferential_of_two_eq_zero (ZMod 2) S (by decide),
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact differential_zmod_two G S

/-- Over the field with two elements, in the unknot diagram: the differential of the identity
state is `U_0 + U_1` times the other state. -/
theorem unknot_gridDifferential_one_zmod_two :
    unknot.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0 + MvPolynomial.X 1) := by
  rw [unknot.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact unknot_differential_one_zmod_two

/-- Over the field with two elements, in the unknot diagram: the differential of the other state
vanishes, the two rectangles cancelling. -/
theorem unknot_gridDifferential_swap_zmod_two :
    unknot.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single (swap 0 1) 1) = 0 := by
  rw [unknot.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact unknot_differential_swap_zmod_two

/-- Over the integers, in the unknot diagram, with the sign assignment that gives `+1` to the
cells of the lower row and `-1` to those of the upper row: the differential of the identity state
is `U_0 - U_1` times the other state, the rectangle with the `O` of column `0` lying in the lower
row and the rectangle with the `O` of column `1` in the upper row. -/
theorem unknot_gridDifferential_one_int :
    unknot.gridDifferential ℤ TwoGrid.lowerRowSign.sign
        (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0 - MvPolynomial.X 1) := by
  rw [unknot.gridDifferential_sign ℤ TwoGrid.lowerRowSign, unknot_differential_one, rect_eq,
    rect_eq, TwoGrid.lowerRowSign_sign_rect, TwoGrid.lowerRowSign_sign_rect]
  simp [sub_eq_add_neg]

/-- In the unknot diagram, for every sign assignment and every ring: the differential of the
other state vanishes, the two rectangles from it having opposite signs. -/
theorem unknot_gridDifferential_swap_sign (k : Type) [CommRing k] (T : SignAssignment 2) :
    unknot.gridDifferential k T.sign (Finsupp.single (swap 0 1) 1) = 0 := by
  rw [unknot.gridDifferential_sign k T, unknot_differential_swap, rect_eq, rect_eq,
    ← Int.cast_add, TwoGrid.sign_rect_swap_add, Int.cast_zero, Finsupp.single_zero]

/-- In the unknot diagram, for every sign assignment and every ring: the two rectangles from the
identity state have opposite signs, and the differential of the identity state is `U_0 - U_1`
times the other state, times the sign of the rectangle with the `O` of column `0`. -/
theorem unknot_gridDifferential_one_sign (k : Type) [CommRing k] (T : SignAssignment 2) :
    unknot.gridDifferential k T.sign (Finsupp.single (Equiv.refl (Fin 2)) 1) =
      Finsupp.single (swap 0 1)
        ((((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k) * (MvPolynomial.X 0 - MvPolynomial.X 1)) := by
  have h : ((T.sign (TwoGrid.rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) +
      ((T.sign (TwoGrid.rect (Equiv.refl (Fin 2)) 1 0 (by decide)) : ℤˣ) : ℤ) = 0 :=
    TwoGrid.sign_rect_one_add T
  rw [unknot.gridDifferential_sign k T, unknot_differential_one, rect_eq, rect_eq,
    eq_neg_of_add_eq_zero_right h]
  congr 1
  push_cast
  ring

/-- In the unknot diagram, for every sign assignment and every ring: the differential of a chain
is the other state times the coefficient of the identity state in the chain times
`± (U_0 - U_1)`. -/
theorem unknot_gridDifferential_apply (k : Type) [CommRing k] (T : SignAssignment 2)
    (c : Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) :
    unknot.gridDifferential k T.sign c =
      Finsupp.single (swap 0 1)
        (c (Equiv.refl (Fin 2)) *
          ((((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k) * (MvPolynomial.X 0 - MvPolynomial.X 1))) := by
  have hc : c = c (Equiv.refl (Fin 2)) • Finsupp.single (Equiv.refl (Fin 2)) 1 +
      c (swap 0 1) • Finsupp.single (swap 0 1) 1 := by
    have hσ : ∀ σ : Perm (Fin 2), σ = Equiv.refl (Fin 2) ∨ σ = swap 0 1 := by decide
    have hne : (Equiv.refl (Fin 2) : Perm (Fin 2)) ≠ swap 0 1 := by decide
    ext1 σ
    rcases hσ σ with rfl | rfl
    · simp [hne.symm]
    · simp
  conv_lhs => rw [hc]
  rw [map_add, map_smul, map_smul, unknot_gridDifferential_one_sign,
    unknot_gridDifferential_swap_sign, smul_zero, add_zero, Finsupp.smul_single, smul_eq_mul]

/-- The homology of the grid complex of the `2 × 2` grid diagram of the unknot, over an integral
domain `k` (the integers, the field with two elements) and for any sign assignment: there is a
linear map from the cycles onto `k[U_0, U_1] / (U_0 - U_1)` whose kernel is formed by the
boundaries, so that the homology is this quotient, in which `U_0` and `U_1` are the same
variable. -/
theorem unknot_homology (k : Type) [CommRing k] [IsDomain k] (T : SignAssignment 2) :
    ∃ f : LinearMap.ker (unknot.gridDifferential k T.sign) →ₗ[MvPolynomial (Fin 2) k]
        MvPolynomial (Fin 2) k ⧸
          Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k)},
      Function.Surjective f ∧
        LinearMap.ker f = (LinearMap.range (unknot.gridDifferential k T.sign)).submoduleOf
          (LinearMap.ker (unknot.gridDifferential k T.sign)) := by
  have hεε : ((((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
      MvPolynomial (Fin 2) k)) *
      (((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
        MvPolynomial (Fin 2) k) = 1 := by
    rcases Int.units_eq_one_or (T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide))) with h | h <;>
      simp [h]
  have hp0 : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ≠ 0 :=
    sub_ne_zero.2 fun h => absurd (MvPolynomial.X_injective h) (by decide)
  have hdc := unknot_gridDifferential_apply k T
  have hne : (Equiv.refl (Fin 2) : Perm (Fin 2)) ≠ swap 0 1 := by decide
  -- the coefficient of the second state, on the cycles, modulo `U_0 - U_1`
  refine ⟨(Submodule.mkQ (Ideal.span {(MvPolynomial.X 0 - MvPolynomial.X 1 :
      MvPolynomial (Fin 2) k)})) ∘ₗ Finsupp.lapply (swap 0 1) ∘ₗ
      (LinearMap.ker (unknot.gridDifferential k T.sign)).subtype, ?_, ?_⟩
  · intro q
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ q
    refine ⟨⟨Finsupp.single (swap 0 1) r, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, hdc, Finsupp.single_eq_of_ne hne, zero_mul, Finsupp.single_zero]
    · simp
  · ext ⟨c, hc⟩
    change Submodule.mkQ _ (c (swap 0 1)) = 0 ↔
      c ∈ LinearMap.range (unknot.gridDifferential k T.sign)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨r, hr⟩
      have h0 : c (Equiv.refl (Fin 2)) = 0 := by
        have h1 := LinearMap.mem_ker.1 hc
        rw [hdc, Finsupp.single_eq_zero] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact h2
        · rcases mul_eq_zero.1 h2 with h3 | h3
          · rw [h3, mul_zero] at hεε
            exact absurd hεε zero_ne_one
          · exact absurd h3 hp0
      refine ⟨Finsupp.single (Equiv.refl (Fin 2))
        ((((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
          MvPolynomial (Fin 2) k) * r), ?_⟩
      have hσ : ∀ σ : Perm (Fin 2), σ = Equiv.refl (Fin 2) ∨ σ = swap 0 1 := by decide
      rw [hdc, Finsupp.single_eq_same]
      ext1 σ
      rcases hσ σ with rfl | rfl
      · rw [Finsupp.single_eq_of_ne hne, h0]
      · rw [Finsupp.single_eq_same, hr]
        linear_combination ((MvPolynomial.X 0 - MvPolynomial.X 1) * r) * hεε
    · rintro ⟨c', rfl⟩
      rw [hdc, Finsupp.single_eq_same]
      exact ⟨c' (Equiv.refl (Fin 2)) *
        (((T.sign (rect (Equiv.refl (Fin 2)) 0 1 (by decide)) : ℤˣ) : ℤ) :
          MvPolynomial (Fin 2) k), by ring⟩

/-- Over the field with two elements, in the Hopf diagram: the differential of the identity
state is the sum of the four terms `U_a` times the transposition of the column `a` and the next
one, one for the square of each `O`. -/
theorem hopf_gridDifferential_refl :
    hopf.gridDifferential (ZMod 2) (fun _ => 1) (Finsupp.single (Equiv.refl (Fin 4)) 1) =
      Finsupp.single (swap 0 1) (MvPolynomial.X 0) +
        Finsupp.single (swap 1 2) (MvPolynomial.X 1) +
        Finsupp.single (swap 2 3) (MvPolynomial.X 2) +
        Finsupp.single (swap 3 0) (MvPolynomial.X 3) := by
  rw [hopf.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)]
  exact hopf_differential_refl

/-- The differential squares to zero, for any signs and any ring. -/
theorem gridDifferential_comp_gridDifferential {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) : G.gridDifferential k S ∘ₗ G.gridDifferential k S = 0 := by
  by_cases hS : IsSignFunction k S
  · rw [G.gridDifferential_eq k S hS]
    rcases hS with h2 | ⟨T, rfl⟩
    · exact G.differential_comp_differential_of_two_eq_zero k h2 S
    · exact G.differential_comp_differential k T
  · rw [G.gridDifferential_eq_zero k S hS, LinearMap.zero_comp]

/-- The differential lowers the Maslov grading by one, for any signs. -/
theorem gridDifferential_mem_maslovPiece {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (d : ℤ) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k)
    (hc : c ∈ G.maslovPiece k d) : G.gridDifferential k S c ∈ G.maslovPiece k (d - 1) := by
  by_cases hS : IsSignFunction k S
  · rw [G.gridDifferential_eq k S hS]
    exact G.differential_mem_maslovPiece k S hc
  · rw [G.gridDifferential_eq_zero k S hS]
    exact zero_mem _

/-- The differential preserves every level of the Alexander filtration, for any signs. -/
theorem gridDifferential_mem_alexanderFiltration {n : ℕ} (G : Diagram n) (k : Type)
    [CommRing k] (S : EmptyRectB n → ℤˣ) (s : G.Component → ℚ)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) (hc : c ∈ G.alexanderFiltration k s) :
    G.gridDifferential k S c ∈ G.alexanderFiltration k s := by
  by_cases hS : IsSignFunction k S
  · rw [G.gridDifferential_eq k S hS]
    exact G.differential_mem_alexanderFiltration k S hc
  · rw [G.gridDifferential_eq_zero k S hS]
    exact zero_mem _

/-- The signs that are all `1` are not those of a sign assignment on the grid of size `2`, and
`2 ≠ 0` in the integers: over the integers, with these signs, the differential of the unknot
diagram is zero, although the signed count of rectangles is not. -/
theorem unknot_gridDifferential_ones_int :
    unknot.gridDifferential ℤ (fun _ => 1) = 0 ∧ unknot.differential ℤ (fun _ => 1) ≠ 0 := by
  refine ⟨unknot.gridDifferential_eq_zero ℤ _ ?_, fun h => ?_⟩
  · rintro (h | ⟨T, hT⟩)
    · exact absurd h (by decide)
    · exact TwoGrid.sign_ne_one T hT
  · exact unknot_differential_comp_differential_ne_zero (by rw [h, LinearMap.zero_comp])

/-! ### The Maslov pieces -/

/-- A generator `U^m · x` of the grid complex lies in the piece of Maslov grading `d` exactly
when `M(x) - 2 (m_1 + ⋯ + m_n) = d`. -/
theorem single_monomial_mem_maslovPiece_iff {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    [Nontrivial k] (x : Perm (Fin n)) (m : Fin n →₀ ℕ) (d : ℤ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : k)) ∈ G.maslovPiece k d ↔
      G.maslov x - 2 * ∑ i, (m i : ℤ) = d := by
  classical
  constructor
  · intro h
    by_contra hne
    have hφ : G.maslovPiece k d ≤
        LinearMap.ker ((MvPolynomial.lcoeff k m).comp (Finsupp.lapply x)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨y, m', hd, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lapply_apply,
        MvPolynomial.lcoeff_apply]
      by_cases hy : y = x
      · subst hy
        rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_neg]
        rintro rfl
        exact hne hd
      · rw [Finsupp.single_eq_of_ne' hy, MvPolynomial.coeff_zero]
    have h1 := hφ h
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Finsupp.lapply_apply,
      MvPolynomial.lcoeff_apply, Finsupp.single_eq_same, MvPolynomial.coeff_monomial,
      if_pos rfl] at h1
    exact one_ne_zero h1
  · intro h
    exact Submodule.subset_span ⟨x, m, h, rfl⟩

/-- A grid state lies in the piece of its Maslov grading. -/
theorem single_one_mem_maslovPiece {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (x : Perm (Fin n)) : Finsupp.single x 1 ∈ G.maslovPiece k (G.maslov x) :=
  Submodule.subset_span ⟨x, 0, by simp, by simp⟩

/-- Every variable has Maslov grading `-2`: the product of a variable and a grid state `x` lies
in the piece of grading `M(x) - 2`. -/
theorem single_X_mem_maslovPiece {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (x : Perm (Fin n)) (i : Fin n) :
    Finsupp.single x (MvPolynomial.X i) ∈ G.maslovPiece k (G.maslov x - 2) :=
  Submodule.subset_span ⟨x, Finsupp.single i 1, by simp [Finsupp.single_apply], rfl⟩

/-- In the unknot diagram the identity state, at the lower left corners of the squares of the
`O`s, has Maslov grading `-1`, and only this one. -/
theorem unknot_single_one_mem_maslovPiece_iff (d : ℤ) :
    Finsupp.single (Equiv.refl (Fin 2)) 1 ∈ unknot.maslovPiece (ZMod 2) d ↔ d = -1 := by
  have h := single_monomial_mem_maslovPiece_iff unknot (ZMod 2) (Equiv.refl (Fin 2)) 0 d
  have hM : unknot.maslov (Equiv.refl (Fin 2)) = -1 := Diagram.unknotTwo_maslov_one
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hM]
  simp [eq_comm]

/-- In the unknot diagram the other state has Maslov grading `0`, and only this one. -/
theorem unknot_single_swap_mem_maslovPiece_iff (d : ℤ) :
    Finsupp.single (swap 0 1) 1 ∈ unknot.maslovPiece (ZMod 2) d ↔ d = 0 := by
  have h := single_monomial_mem_maslovPiece_iff unknot (ZMod 2) (swap 0 1) 0 d
  have hM : unknot.maslov (swap 0 1) = 0 := Diagram.unknotTwo_maslov_swap
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hM]
  simp [eq_comm]

/-- In the unknot diagram the product of a variable and the identity state has Maslov grading
`-1 - 2 = -3`, and only this one. -/
theorem unknot_single_X_mem_maslovPiece_iff (i : Fin 2) (d : ℤ) :
    Finsupp.single (Equiv.refl (Fin 2)) (MvPolynomial.X i) ∈ unknot.maslovPiece (ZMod 2) d ↔
      d = -3 := by
  have h := single_monomial_mem_maslovPiece_iff unknot (ZMod 2) (Equiv.refl (Fin 2))
    (Finsupp.single i 1) d
  have hM : unknot.maslov (Equiv.refl (Fin 2)) = -1 := Diagram.unknotTwo_maslov_one
  rw [show (MvPolynomial.X i : MvPolynomial (Fin 2) (ZMod 2)) =
    MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl, h, hM]
  have h1 : ∑ j : Fin 2, ((Finsupp.single i 1 : Fin 2 →₀ ℕ) j : ℤ) = 1 := by
    simp [Finsupp.single_apply]
  rw [h1]
  constructor <;> intro h2 <;> linarith

/-- In the Hopf diagram the identity state, at the lower left corners of the squares of the
`O`s, has Maslov grading `1 - 4 = -3`, and only this one. -/
theorem hopf_single_refl_mem_maslovPiece_iff (d : ℤ) :
    Finsupp.single (Equiv.refl (Fin 4)) 1 ∈ hopf.maslovPiece (ZMod 2) d ↔ d = -3 := by
  have h := single_monomial_mem_maslovPiece_iff hopf (ZMod 2) (Equiv.refl (Fin 4)) 0 d
  have hM : hopf.maslov (Equiv.refl (Fin 4)) = -3 := by decide
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hM]
  simp [eq_comm]

/-- In the Hopf diagram the term `U_0 · (0 1)` of the differential of the identity state has
Maslov grading `-4`, one less than the grading `-3` of the identity state: the transposition of
the columns `0` and `1` has Maslov grading `-2`, and the variable lowers it by two. -/
theorem hopf_single_X_swap_mem_maslovPiece_iff (d : ℤ) :
    Finsupp.single (swap 0 1) (MvPolynomial.X 0) ∈ hopf.maslovPiece (ZMod 2) d ↔ d = -4 := by
  have h := single_monomial_mem_maslovPiece_iff hopf (ZMod 2) (swap 0 1) (Finsupp.single 0 1) d
  have hM : hopf.maslov (swap 0 1) = -2 := by decide
  rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 4) (ZMod 2)) =
    MvPolynomial.monomial (Finsupp.single 0 1) 1 from rfl, h, hM]
  have h1 : ∑ j : Fin 4, ((Finsupp.single 0 1 : Fin 4 →₀ ℕ) j : ℤ) = 1 := by
    simp [Finsupp.single_apply]
  rw [h1]
  constructor <;> intro h2 <;> linarith

/-- For every grid diagram, of any grid number `n`, the state at the lower left corners of the
squares of the `O`s lies in the piece of Maslov grading `1 - n`, and in no other piece. -/
theorem single_O_mem_maslovPiece_iff {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    [Nontrivial k] (d : ℤ) : Finsupp.single G.O 1 ∈ G.maslovPiece k d ↔ d = 1 - n := by
  have h := single_monomial_mem_maslovPiece_iff G k G.O 0 d
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, G.maslov_O_eq_one_sub]
  simp [eq_comm]

/-- The exact change of the Maslov grading across a rectangle: for an empty rectangle `r` from
`x` to `y`, the term `U_1^{O_1(r)} ⋯ U_n^{O_n(r)} · y` of the differential of `x` lies in the
piece of grading `M(x) - 1`, and in no other piece. -/
theorem single_tgt_mem_maslovPiece_iff {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    [Nontrivial k] (r : EmptyRectB n) (d : ℤ) :
    Finsupp.single r.tgt (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
        (r.rect.chain (i, G.O i)).toNat) ∈ G.maslovPiece k d ↔ d = G.maslov r.src - 1 := by
  have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
      (r.rect.chain (i, G.O i)).toNat) = MvPolynomial.monomial (G.oExponent r.rect) 1 :=
    G.chainMonomial_chain k r.rect
  have h1 : ∑ i, ((G.oExponent r.rect) i : ℤ) = ∑ i, r.rect.chain (i, G.O i) :=
    Finset.sum_congr rfl fun i _ => G.coe_oExponent r.rect i
  have h := G.maslov_src r
  rw [hmon, single_monomial_mem_maslovPiece_iff, h1]
  constructor <;> intro h2 <;> linarith

/-- The Maslov pieces decompose the grid complex: it is the direct sum of its pieces. -/
theorem maslovPiece_isInternal {n : ℕ} (G : Diagram n) (k : Type) [CommRing k] :
    DirectSum.IsInternal fun d : ℤ => (G.maslovPiece k d).toAddSubgroup :=
  G.maslovPiece_isInternal k

/-- Multiplication by a variable lowers the Maslov grading by two. -/
theorem X_smul_mem_maslovPiece {n : ℕ} (G : Diagram n) (k : Type) [CommRing k] (i : Fin n)
    (d : ℤ) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) (hc : c ∈ G.maslovPiece k d) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • c ∈ G.maslovPiece k (d - 2) :=
  G.X_smul_mem_maslovPiece k i hc

/-- The signed count of rectangles lowers the Maslov grading by one, for any signs. -/
theorem differential_mem_maslovPiece {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (d : ℤ) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k)
    (hc : c ∈ G.maslovPiece k d) : G.differential k S c ∈ G.maslovPiece k (d - 1) :=
  G.differential_mem_maslovPiece k S hc

/-! ### The Alexander filtration -/

/-- A generator `U^m · x` of the grid complex lies in the level `s` of the Alexander filtration
exactly when its filtration level `A(x) - ∑ m_i g(i)` is at most `s`. -/
theorem single_monomial_mem_alexanderFiltration_iff {n : ℕ} (G : Diagram n) (k : Type)
    [CommRing k] [Nontrivial k] (x : Perm (Fin n)) (m : Fin n →₀ ℕ) (s : G.Component → ℚ) :
    Finsupp.single x (MvPolynomial.monomial m (1 : k)) ∈ G.alexanderFiltration k s ↔
      ∀ comp : G.Component, G.alexander x comp - ∑ i ∈ G.columns comp, (m i : ℚ) ≤ s comp := by
  classical
  constructor
  · intro h
    by_contra hne
    have key : ∀ c ∈ G.alexanderFiltration k s, ∀ (y : Perm (Fin n)) (m' : Fin n →₀ ℕ),
        ¬ (∀ comp : G.Component,
          G.alexander y comp - ∑ i ∈ G.columns comp, (m' i : ℚ) ≤ s comp) →
        MvPolynomial.coeff m' (c y) = 0 := by
      intro c hc
      unfold Diagram.alexanderFiltration at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨y₀, m₀, h₀, rfl⟩ := hc
        intro y m' hy
        by_cases e1 : y₀ = y
        · subst e1
          rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_neg]
          rintro rfl
          exact hy h₀
        · rw [Finsupp.single_eq_of_ne' e1, MvPolynomial.coeff_zero]
      | zero => intro y m' _; rw [Finsupp.zero_apply, MvPolynomial.coeff_zero]
      | add a b _ _ ha hb =>
        intro y m' hy
        rw [Finsupp.add_apply, MvPolynomial.coeff_add, ha y m' hy, hb y m' hy, add_zero]
      | smul p c _ hc =>
        intro y m' hy
        rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.mem_antidiagonal] at hab
        rw [hc y ab.2 ?_, mul_zero]
        intro hb
        refine hy fun comp => le_trans ?_ (hb comp)
        have : ∑ i ∈ G.columns comp, (ab.2 i : ℚ) ≤ ∑ i ∈ G.columns comp, (m' i : ℚ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hab, Finsupp.add_apply]
          exact_mod_cast Nat.le_add_left _ _
        linarith
    have h1 := key _ h x m hne
    rw [Finsupp.single_eq_same, MvPolynomial.coeff_monomial, if_pos rfl] at h1
    exact one_ne_zero h1
  · intro h
    exact Submodule.subset_span ⟨x, m, h, rfl⟩

/-- The Alexander filtration is increasing. -/
theorem alexanderFiltration_mono {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (s t : G.Component → ℚ) (h : s ≤ t) :
    G.alexanderFiltration k s ≤ G.alexanderFiltration k t :=
  G.alexanderFiltration_mono k h

/-- The Alexander filtration is exhaustive: every level that is high enough is the whole
complex. -/
theorem exists_alexanderFiltration_eq_top {n : ℕ} (G : Diagram n) (k : Type) [CommRing k] :
    ∃ s₀ : G.Component → ℚ, ∀ s, s₀ ≤ s → G.alexanderFiltration k s = ⊤ :=
  G.exists_alexanderFiltration_eq_top k

/-- The variable of column `i` lowers the filtration level by the basis vector of the component
through the `O` of column `i`, and leaves the other coordinates alone: the product of this
variable and a grid state `x` lies in the level `s` exactly when `A(x)`, lowered by `1` at that
component, is at most `s`. -/
theorem single_X_mem_alexanderFiltration_iff {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    [Nontrivial k] (x : Perm (Fin n)) (i : Fin n) (s : G.Component → ℚ) :
    Finsupp.single x (MvPolynomial.X i : MvPolynomial (Fin n) k) ∈ G.alexanderFiltration k s ↔
      ∀ comp : G.Component,
        G.alexander x comp - (if G.comp i = comp then 1 else 0) ≤ s comp := by
  have h := single_monomial_mem_alexanderFiltration_iff G k x (Finsupp.single i 1) s
  rw [show (MvPolynomial.X i : MvPolynomial (Fin n) k) =
    MvPolynomial.monomial (Finsupp.single i 1) 1 from rfl, h]
  refine forall_congr' fun comp => ?_
  have h1 : ∑ j ∈ G.columns comp, ((Finsupp.single i 1 : Fin n →₀ ℕ) j : ℚ) =
      if G.comp i = comp then 1 else 0 := by
    simp only [Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_ite_eq, G.mem_columns]
  rw [h1]

/-- Multiplication by the variable of column `i` carries the level `s` into the level obtained
by lowering `s` by `1` at the component of column `i`. -/
theorem X_smul_mem_alexanderFiltration {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (i : Fin n) (s : G.Component → ℚ) (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k)
    (hc : c ∈ G.alexanderFiltration k s) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • c ∈
      G.alexanderFiltration k (s - Pi.single (G.comp i) 1) :=
  G.X_smul_mem_alexanderFiltration k i hc

/-- The signed count of rectangles preserves every level of the Alexander filtration, for any
signs. -/
theorem differential_mem_alexanderFiltration {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (s : G.Component → ℚ)
    (c : Perm (Fin n) →₀ MvPolynomial (Fin n) k) (hc : c ∈ G.alexanderFiltration k s) :
    G.differential k S c ∈ G.alexanderFiltration k s :=
  G.differential_mem_alexanderFiltration k S hc

/-- The exact change of the filtration level across a rectangle: for an empty rectangle `r` from
`x` to `y`, the term `U_1^{O_1(r)} ⋯ U_n^{O_n(r)} · y` of the differential of `x` lies in the
level `s` exactly when `A(x)`, lowered at every component by the number of `X`s of that component
in `r`, is at most `s`. -/
theorem single_tgt_mem_alexanderFiltration_iff {n : ℕ} (G : Diagram n) (k : Type) [CommRing k]
    [Nontrivial k] (r : EmptyRectB n) (s : G.Component → ℚ) :
    Finsupp.single r.tgt (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
        (r.rect.chain (i, G.O i)).toNat) ∈ G.alexanderFiltration k s ↔
      ∀ c : G.Component,
        G.alexander r.src c - ∑ i ∈ G.columns c, (r.rect.chain (i, G.X i) : ℚ) ≤ s c := by
  have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^
      (r.rect.chain (i, G.O i)).toNat) = MvPolynomial.monomial (G.oExponent r.rect) 1 :=
    G.chainMonomial_chain k r.rect
  rw [hmon, single_monomial_mem_alexanderFiltration_iff]
  refine forall_congr' fun c => ?_
  have h := G.alexander_src_sub_tgt r c
  have h1 : ∑ i ∈ G.columns c, ((G.oExponent r.rect) i : ℚ) =
      ∑ i ∈ G.columns c, (r.rect.chain (i, G.O i) : ℚ) :=
    Finset.sum_congr rfl fun i _ => by rw [← G.coe_oExponent, Int.cast_natCast]
  rw [h1]
  push_cast at h
  rw [Finset.sum_sub_distrib] at h
  constructor <;> intro h2 <;> linarith

/-- In the unknot diagram the identity state has Alexander grading `-1`: it lies in the level
`s` exactly when `-1 ≤ s`. -/
theorem unknot_single_one_mem_alexanderFiltration_iff (s : unknot.Component → ℚ) :
    Finsupp.single (Equiv.refl (Fin 2)) 1 ∈ unknot.alexanderFiltration (ZMod 2) s ↔
      ∀ c, -1 ≤ s c := by
  have h := single_monomial_mem_alexanderFiltration_iff unknot (ZMod 2) (Equiv.refl (Fin 2)) 0 s
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h]
  refine forall_congr' fun c => ?_
  rw [show unknot.alexander (Equiv.refl (Fin 2)) c = -1 from Diagram.unknotTwo_alexander_one c]
  simp

/-- In the unknot diagram the other state has Alexander grading `0`: it lies in the level `s`
exactly when `0 ≤ s`. -/
theorem unknot_single_swap_mem_alexanderFiltration_iff (s : unknot.Component → ℚ) :
    Finsupp.single (swap 0 1) 1 ∈ unknot.alexanderFiltration (ZMod 2) s ↔ ∀ c, 0 ≤ s c := by
  have h := single_monomial_mem_alexanderFiltration_iff unknot (ZMod 2) (swap 0 1) 0 s
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h]
  refine forall_congr' fun c => ?_
  rw [show unknot.alexander (swap 0 1) c = 0 from Diagram.unknotTwo_alexander_swap c]
  simp

/-- In the Hopf diagram the state `(1, 0, 3, 2)` has Alexander grading `1/2` for the component
through the column `0` and `-3/2` for the component through the column `1`: it lies in the level
`s` exactly when `s` is at least `1/2` at the first and at least `-3/2` at the second. -/
theorem hopf_single_mem_alexanderFiltration_iff (s : hopf.Component → ℚ) :
    Finsupp.single (swap 0 1 * swap 2 3) 1 ∈ hopf.alexanderFiltration (ZMod 2) s ↔
      1 / 2 ≤ s (hopf.comp 0) ∧ -3 / 2 ≤ s (hopf.comp 1) := by
  have h := single_monomial_mem_alexanderFiltration_iff hopf (ZMod 2) (swap 0 1 * swap 2 3) 0 s
  have h0 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = 1 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = mkRat 1 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  have h1 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = -3 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = mkRat (-3) 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  rw [MvPolynomial.monomial_zero', map_one] at h
  rw [h, hopf_forall_component, h0, h1]
  simp

/-- In the Hopf diagram the variable of column `0` lowers the first coordinate of the filtration
level only, and the variable of column `1` the second one only: the products of these variables
and the state `(1, 0, 3, 2)` have levels `(-1/2, -3/2)` and `(1/2, -5/2)`. -/
theorem hopf_single_X_mem_alexanderFiltration_iff (s : hopf.Component → ℚ) :
    (Finsupp.single (swap 0 1 * swap 2 3) (MvPolynomial.X 0) ∈
        hopf.alexanderFiltration (ZMod 2) s ↔
      -1 / 2 ≤ s (hopf.comp 0) ∧ -3 / 2 ≤ s (hopf.comp 1)) ∧
    (Finsupp.single (swap 0 1 * swap 2 3) (MvPolynomial.X 1) ∈
        hopf.alexanderFiltration (ZMod 2) s ↔
      1 / 2 ≤ s (hopf.comp 0) ∧ -5 / 2 ≤ s (hopf.comp 1)) := by
  have h0 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = 1 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 0) = mkRat 1 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  have h1 : hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = -3 / 2 := by
    rw [show hopf.alexander (swap 0 1 * swap 2 3) (hopf.comp 1) = mkRat (-3) 2 by decide]
    norm_num [Rat.mkRat_eq_div]
  have hne : hopf.comp 0 ≠ hopf.comp 1 := by decide
  constructor
  · rw [single_X_mem_alexanderFiltration_iff, hopf_forall_component, h0, h1, if_pos rfl,
      if_neg hne]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · rw [single_X_mem_alexanderFiltration_iff, hopf_forall_component, h0, h1, if_pos rfl,
      if_neg hne.symm]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end ComplexSanity

end Grid
