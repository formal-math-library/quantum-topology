/-
A homotopy between the square of the product and the product of the squares.
-/
import Canon.Lemmas.AlgebraicTopology.CupI.FourFaces
import Canon.Lemmas.AlgebraicTopology.CupI.SignedBoundary
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# The Cartan homotopy

Modulo 2 the cup-`i` products come from the Steenrod diagonals of a simplex
(`AlgebraicTopology.CupI.diagSum`).  For two cochains `a`, `b` there are two ways to form a product
of two copies of each: the square of the product, and the product of the squares.  Both are values
at the function `(A, B, C, D) ↦ a(A) b(B) a(C) b(D)` of functionals on the functions of four faces,
here `AlgebraicTopology.CupI.productSquare` and `AlgebraicTopology.CupI.squareProduct`, and both
functionals satisfy the same boundary formula.  As the functions of four faces can be contracted,
a natural homotopy between them can be built by recursion on the simplex.

The number `k` of cut vertices is one more than the index of the cup-`i` product.

## Main definitions

* `AlgebraicTopology.CupI.productSquare k s`, `AlgebraicTopology.CupI.squareProduct k s`: the two
  functionals, for the simplex with vertex set `s`.
* `AlgebraicTopology.CupI.cartanHomotopy k s`: the homotopy.

## Main results

* `AlgebraicTopology.CupI.cartanHomotopy_fourBoundary`: its boundary.
* `AlgebraicTopology.CupI.cartanHomotopy_map`: it is natural for strictly increasing maps.
-/

namespace AlgebraicTopology

namespace CupI

open Finset

variable {α : Type*} [LinearOrder α]

/-- The sum over the Steenrod diagonal with `k` cut vertices vanishes if `F` does on the pairs of
faces that together have `|s| + k` vertices. -/
theorem diagSum_eq_zero {M : Type*} [AddCommMonoid M] {k : ℕ} {F : Finset α → Finset α → M}
    {s : Finset α} (h : ∀ L R, L.card + R.card = s.card + k → F L R = 0) : diagSum k F s = 0 := by
  refine sum_eq_zero fun J hJ => h _ _ ?_
  obtain ⟨hJs, hk⟩ := mem_powersetCard.1 hJ
  rw [card_cupIFront_add_card_cupIBack hJs, hk]

/-- Naturality of the Steenrod diagonals under strictly increasing maps. -/
theorem diagSum_map {M : Type*} [AddCommMonoid M] {β : Type*} [LinearOrder β] (e : α ↪o β)
    (k : ℕ) (F : Finset β → Finset β → M) (s : Finset α) :
    diagSum k F (s.map e.toEmbedding) =
      diagSum k (fun L R => F (L.map e.toEmbedding) (R.map e.toEmbedding)) s := by
  unfold diagSum
  rw [powersetCard_map, sum_map]
  refine sum_congr rfl fun J _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, cupIFront_map, cupIBack_map]

/-- The sum over the Steenrod diagonal is additive. -/
theorem diagSum_add {M : Type*} [AddCommMonoid M] (k : ℕ) (F G : Finset α → Finset α → M)
    (s : Finset α) :
    diagSum k (fun L R => F L R + G L R) s = diagSum k F s + diagSum k G s :=
  sum_add_distrib

/-- The sum over the Steenrod diagonal commutes with finite sums. -/
theorem diagSum_sum {M : Type*} [AddCommMonoid M] {ι : Type*} (k : ℕ) (t : Finset ι)
    (F : ι → Finset α → Finset α → M) (s : Finset α) :
    diagSum k (fun L R => ∑ x ∈ t, F x L R) s = ∑ x ∈ t, diagSum k (F x) s :=
  sum_comm

/-- The boundary formula for the Steenrod diagonals modulo 2. -/
theorem diagSum_boundary (k : ℕ) (F : Finset α → Finset α → ZMod 2) (s : Finset α) :
    diagSum (k + 1) (fun L R => ∑ x ∈ L, F (L.erase x) R + ∑ x ∈ R, F L (R.erase x)) s =
      diagSum k F s + diagSum k (fun L R => F R L) s + ∑ x ∈ s, diagSum (k + 1) F (s.erase x) := by
  have h := signedSum_boundary k F s
  simp only [signedSum, signedFaceBoundary, swapFaces, CharTwo.neg_eq, one_pow, one_mul] at h
  have key : ∀ x y z : ZMod 2, x = y + z → y = z + x := by decide
  exact key _ _ _ h

/-- The sum of a function of four faces over a pair of Steenrod diagonals: that of `L` for the
first two faces and that of `R` for the last two. -/
def pairSum (p q : ℕ) (L R : Finset α) : FourFaces α →+ ZMod 2 where
  toFun F := diagSum p (fun A A' => diagSum q (fun B B' => F A A' B B') R) L
  map_zero' := by simp [diagSum]
  map_add' F G := by simp [diagSum, sum_add_distrib]

/-- The sum over a pair of diagonals, written out. -/
theorem pairSum_apply (p q : ℕ) (L R : Finset α) (F : FourFaces α) : pairSum p q L R F =
    diagSum p (fun A A' => diagSum q (fun B B' => F A A' B B') R) L := rfl

/-- The exchange of the first two faces. -/
def swapFirst : FourFaces α →+ FourFaces α where
  toFun F A A' B B' := F A' A B B'
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The exchange of the last two faces. -/
def swapLast : FourFaces α →+ FourFaces α where
  toFun F A A' B B' := F A A' B' B
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The exchange of the two middle faces. -/
def swapMiddle : FourFaces α →+ FourFaces α where
  toFun F A A' B B' := F A B A' B'
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The boundary formula for a pair of diagonals. -/
theorem pairSum_fourBoundary (p q : ℕ) (L R : Finset α) (F : FourFaces α) :
    pairSum (p + 1) (q + 1) L R (fourBoundary F) =
      pairSum p (q + 1) L R (F + swapFirst F) + pairSum (p + 1) q L R (F + swapLast F) +
        (∑ x ∈ L, pairSum (p + 1) (q + 1) (L.erase x) R F +
          ∑ x ∈ R, pairSum (p + 1) (q + 1) L (R.erase x) F) := by
  have h1 := diagSum_boundary p (fun A A' => diagSum (q + 1) (fun B B' => F A A' B B') R) L
  have h2 := fun A A' => diagSum_boundary q (fun B B' => F A A' B B') R
  have h3 : pairSum (p + 1) (q + 1) L R (fourBoundary F) =
      diagSum (p + 1) (fun A A' => ∑ x ∈ A, diagSum (q + 1) (fun B B' => F (A.erase x) A' B B') R +
        ∑ x ∈ A', diagSum (q + 1) (fun B B' => F A (A'.erase x) B B') R) L +
      diagSum (p + 1) (fun A A' => diagSum (q + 1) (fun B B' => ∑ x ∈ B, F A A' (B.erase x) B' +
        ∑ x ∈ B', F A A' B (B'.erase x)) R) L := by
    simp only [pairSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourBoundary_apply, diagSum_add,
      diagSum_sum, add_assoc]
  rw [h3, h1]
  simp only [h2, diagSum_add, diagSum_sum, map_add]
  simp only [pairSum, swapFirst, swapLast, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  abel

/-- With no cut vertex the only pair is `(s, ∅)`. -/
theorem diagSum_zero {M : Type*} [AddCommMonoid M] (F : Finset α → Finset α → M) (s : Finset α) :
    diagSum 0 F s = F s ∅ := by
  simp [diagSum, cupIFront_empty, cupIBack_empty]

/-- Without a cut vertex for the first two faces the sum of a reduced function is zero. -/
theorem pairSum_zero_left (q : ℕ) (L R : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    pairSum 0 q L R F = 0 := by
  simp only [pairSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, diagSum_zero, hF.second]
  exact sum_const_zero

/-- Without a cut vertex for the last two faces the sum of a reduced function is zero. -/
theorem pairSum_zero_right (p : ℕ) (L R : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    pairSum p 0 L R F = 0 := by
  simp only [pairSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, diagSum_zero, hF.fourth]
  exact sum_const_zero

omit [LinearOrder α] in
/-- The exchange of the first two faces keeps reduced functions. -/
theorem IsReduced.swapFirst {F : FourFaces α} (hF : IsReduced F) : IsReduced (swapFirst F) where
  first := by funext A B C; exact congrFun (congrFun (hF.second A) B) C
  second A := by funext B C; exact congrFun (congrFun (congrFun hF.first A) B) C
  third A B := hF.third B A
  fourth A B C := hF.fourth B A C

omit [LinearOrder α] in
/-- The exchange of the last two faces keeps reduced functions. -/
theorem IsReduced.swapLast {F : FourFaces α} (hF : IsReduced F) : IsReduced (swapLast F) where
  first := by funext A B C; exact congrFun (congrFun (congrFun hF.first A) C) B
  second A := by funext B C; exact congrFun (congrFun (hF.second A) C) B
  third A B := by funext C; exact hF.fourth A B C
  fourth A B C := congrFun (hF.third A B) C

omit [LinearOrder α] in
/-- The exchange of the two middle faces keeps reduced functions. -/
theorem IsReduced.swapMiddle {F : FourFaces α} (hF : IsReduced F) : IsReduced (swapMiddle F) where
  first := by funext A B C; exact congrFun (congrFun (congrFun hF.first B) A) C
  second A := by funext B C; exact congrFun (hF.third A B) C
  third A B := by funext C; exact congrFun (congrFun (hF.second A) B) C
  fourth A B C := hF.fourth A C B

/-- The value of a function of four faces on the square, with `k` cut vertices, of the product:
the pair of faces cut out of `s` by `k` vertices, each of them cut once. -/
def productSquare (k : ℕ) (s : Finset α) : FourFaces α →+ ZMod 2 where
  toFun F := diagSum k (fun L R => pairSum 1 1 L R F) s
  map_zero' := by simp [diagSum]
  map_add' F G := by simp [diagSum, sum_add_distrib]

/-- The square of the product, written out. -/
theorem productSquare_apply (k : ℕ) (s : Finset α) (F : FourFaces α) :
    productSquare k s F = diagSum k (fun L R => pairSum 1 1 L R F) s := rfl

/-- The boundary formula for the square of the product. -/
theorem productSquare_fourBoundary (k : ℕ) (s : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    productSquare (k + 1) s (fourBoundary F) = productSquare k s (F + fourExchange F) +
      ∑ x ∈ s, productSquare (k + 1) (s.erase x) F := by
  have h : ∀ L R : Finset α, pairSum 1 1 R L F = pairSum 1 1 L R (fourExchange F) := fun L R =>
    sum_comm
  simp only [productSquare, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pairSum_fourBoundary 0 0,
    pairSum_zero_left _ _ _ (hF.add hF.swapFirst), pairSum_zero_right _ _ _ (hF.add hF.swapLast),
    zero_add]
  rw [diagSum_boundary k (fun L R => pairSum 1 1 L R F)]
  simp only [h, map_add, diagSum_add]

/-- The value of a function of four faces on the diagonal, with `k` extra cut vertices, of a
product of two simplices. -/
def tensorSum (k : ℕ) (L R : Finset α) : FourFaces α →+ ZMod 2 where
  toFun F := ∑ p ∈ antidiagonal k, pairSum (p.1 + 1) (p.2 + 1) L R (swapLast^[p.1] F)
  map_zero' := by simp [iterate_map_zero]
  map_add' F G := by simp [iterate_map_add, sum_add_distrib]

/-- The diagonal of a product of two simplices, written out. -/
theorem tensorSum_apply (k : ℕ) (L R : Finset α) (F : FourFaces α) : tensorSum k L R F =
    ∑ p ∈ antidiagonal k, pairSum (p.1 + 1) (p.2 + 1) L R (swapLast^[p.1] F) := rfl

omit [LinearOrder α] in
/-- Repeated exchanges of the last two faces keep reduced functions. -/
theorem IsReduced.iterate_swapLast {F : FourFaces α} (hF : IsReduced F) (i : ℕ) :
    IsReduced (CupI.swapLast^[i] F) := by
  induction i with
  | zero => exact hF
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.swapLast

/-- The exchange of the last two faces commutes with the boundary. -/
theorem iterate_swapLast_fourBoundary (i : ℕ) (F : FourFaces α) :
    swapLast^[i] (fourBoundary F) = fourBoundary (swapLast^[i] F) := by
  have h : Function.Commute (swapLast : FourFaces α → FourFaces α) fourBoundary := fun F => by
    funext A B C D
    simp only [swapLast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourBoundary_apply]
    abel
  exact h.iterate_left i F

/-- The boundary formula for the diagonal of a product, without extra cut vertices. -/
theorem tensorSum_zero_fourBoundary (L R : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    tensorSum 0 L R (fourBoundary F) =
      ∑ x ∈ L, tensorSum 0 (L.erase x) R F + ∑ x ∈ R, tensorSum 0 L (R.erase x) F := by
  simp only [tensorSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Nat.antidiagonal_zero, sum_singleton,
    Function.iterate_zero, id_eq, pairSum_fourBoundary,
    pairSum_zero_left _ _ _ (hF.add hF.swapFirst), pairSum_zero_right _ _ _ (hF.add hF.swapLast),
    zero_add]

/-- The boundary formula for the diagonal of a product, with extra cut vertices. -/
theorem tensorSum_succ_fourBoundary (k : ℕ) (L R : Finset α) {F : FourFaces α}
    (hF : IsReduced F) :
    tensorSum (k + 1) L R (fourBoundary F) = tensorSum k L R (F + swapFirst (swapLast F)) +
      (∑ x ∈ L, tensorSum (k + 1) (L.erase x) R F +
        ∑ x ∈ R, tensorSum (k + 1) L (R.erase x) F) := by
  have hr := hF.iterate_swapLast
  have h1 : ∑ p ∈ antidiagonal (k + 1), pairSum p.1 (p.2 + 1) L R
      (swapLast^[p.1] F + swapFirst (swapLast^[p.1] F)) = ∑ p ∈ antidiagonal k,
        pairSum (p.1 + 1) (p.2 + 1) L R
          (swapLast^[p.1 + 1] F + swapFirst (swapLast^[p.1 + 1] F)) := by
    rw [Nat.sum_antidiagonal_succ, pairSum_zero_left _ _ _ ((hr 0).add (hr 0).swapFirst),
      zero_add]
  have h2 : ∑ p ∈ antidiagonal (k + 1), pairSum (p.1 + 1) p.2 L R
      (swapLast^[p.1] F + swapLast (swapLast^[p.1] F)) = ∑ p ∈ antidiagonal k,
        pairSum (p.1 + 1) (p.2 + 1) L R (swapLast^[p.1] F + swapLast^[p.1 + 1] F) := by
    rw [Nat.sum_antidiagonal_succ', pairSum_zero_right _ _ _ ((hr _).add (hr _).swapLast),
      zero_add]
    simp only [Function.iterate_succ_apply']
  have h3 : ∀ i : ℕ, swapLast^[i] (F + swapFirst (swapLast F)) =
      swapLast^[i] F + swapFirst (swapLast^[i + 1] F) := by
    intro i
    have h : Function.Commute (swapLast : FourFaces α → FourFaces α) swapFirst := fun F => rfl
    rw [iterate_map_add, h.iterate_left i, Function.iterate_succ_apply]
  have h4 : ∀ x y z : ZMod 2, x + y + (z + x) = z + y := by decide
  simp only [tensorSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, iterate_swapLast_fourBoundary,
    pairSum_fourBoundary, sum_add_distrib, h1, h2, h3]
  rw [← sum_add_distrib]
  simp only [map_add, h4]
  rw [sum_comm (t := L), sum_comm (t := R)]

/-- The value of a function of four faces on the product of the squares: `s` is cut once, and the
product diagonal with `k - 1` extra cut vertices is applied to the two parts. -/
def squareProduct : ℕ → Finset α → (FourFaces α →+ ZMod 2)
  | 0, _ => 0
  | k + 1, s =>
    { toFun F := diagSum 1 (fun L R => tensorSum k L R (swapMiddle F)) s
      map_zero' := by simp [diagSum]
      map_add' F G := by simp [diagSum, sum_add_distrib] }

/-- The product of the squares, written out. -/
theorem squareProduct_succ (k : ℕ) (s : Finset α) (F : FourFaces α) :
    squareProduct (k + 1) s F = diagSum 1 (fun L R => tensorSum k L R (swapMiddle F)) s := rfl

/-- The empty set has no cut vertex for the first two faces. -/
theorem pairSum_empty_left (p q : ℕ) (R : Finset α) (F : FourFaces α) :
    pairSum (p + 1) q ∅ R F = 0 := by
  rw [pairSum_apply]
  exact diagSum_of_card_lt (by simp) _

/-- The empty set has no cut vertex for the last two faces. -/
theorem pairSum_empty_right (p q : ℕ) (L : Finset α) (F : FourFaces α) :
    pairSum p (q + 1) L ∅ F = 0 := by
  rw [pairSum_apply]
  exact sum_eq_zero fun _ _ => diagSum_of_card_lt (by simp) _

/-- The boundary formula for the product of the squares. -/
theorem squareProduct_fourBoundary (k : ℕ) (s : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    squareProduct (k + 1) s (fourBoundary F) = squareProduct k s (F + fourExchange F) +
      ∑ x ∈ s, squareProduct (k + 1) (s.erase x) F := by
  have h1 := diagSum_boundary 0 (fun L R => tensorSum k L R (swapMiddle F)) s
  have h2 : tensorSum k s ∅ (swapMiddle F) = 0 := by
    rw [tensorSum_apply]
    exact sum_eq_zero fun _ _ => pairSum_empty_right _ _ _ _
  have h3 : tensorSum k ∅ s (swapMiddle F) = 0 := by
    rw [tensorSum_apply]
    exact sum_eq_zero fun _ _ => pairSum_empty_left _ _ _ _
  have h4 : swapMiddle (fourBoundary F) = fourBoundary (swapMiddle F) := by
    funext A B C D
    simp only [swapMiddle, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourBoundary_apply]
    abel
  rw [diagSum_zero, diagSum_zero, h2, h3, zero_add, zero_add, zero_add] at h1
  cases k with
  | zero =>
    simp only [squareProduct_succ, h4, tensorSum_zero_fourBoundary _ _ hF.swapMiddle]
    rw [h1]
    simp [squareProduct]
  | succ k =>
    simp only [squareProduct_succ, h4, tensorSum_succ_fourBoundary _ _ _ hF.swapMiddle]
    rw [diagSum_add, h1]
    rfl

/-- A function concentrated on the vertices has sum zero unless there are four vertices in all. -/
theorem pairSum_fourVertex {p q : ℕ} {L R : Finset α} (c : ZMod 2)
    (h : L.card + R.card + p + q ≠ 4) : pairSum p q L R (fourVertex c) = 0 := by
  rw [pairSum_apply]
  refine diagSum_eq_zero fun A A' hA => diagSum_eq_zero fun B B' hB => ?_
  simp only [fourVertex, extVertex, ite_apply, Pi.zero_apply]
  split_ifs
  · omega
  all_goals rfl

/-- The difference of the square of the product and of the product of the squares. -/
def cartanSum (k : ℕ) (s : Finset α) : FourFaces α →+ ZMod 2 :=
  productSquare k s + squareProduct k s

/-- The boundary formula for the difference. -/
theorem cartanSum_fourBoundary (k : ℕ) (s : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    cartanSum (k + 1) s (fourBoundary F) = cartanSum k s (F + fourExchange F) +
      ∑ x ∈ s, cartanSum (k + 1) (s.erase x) F := by
  simp only [cartanSum, AddMonoidHom.add_apply, productSquare_fourBoundary k s hF,
    squareProduct_fourBoundary k s hF, sum_add_distrib]
  abel

/-- Without a cut vertex the difference is zero. -/
theorem cartanSum_zero (s : Finset α) (F : FourFaces α) : cartanSum 0 s F = 0 := by
  rw [cartanSum, AddMonoidHom.add_apply, productSquare_apply, diagSum_zero, pairSum_empty_right,
    zero_add]
  rfl

/-- With one vertex and one cut vertex the only pair of faces is that vertex twice. -/
theorem diagSum_one_singleton {M : Type*} [AddCommMonoid M] (F : Finset α → Finset α → M) (v : α) :
    diagSum 1 F {v} = F {v} {v} := by
  simpa using diagSum_card {v} F

/-- The square of the product has no quadruple of single vertices, except for one vertex and one
cut. -/
theorem productSquare_fourVertex {k : ℕ} {s : Finset α} (h : s.card + k ≠ 2) (c : ZMod 2) :
    productSquare k s (fourVertex c) = 0 := by
  rw [productSquare_apply]
  exact diagSum_eq_zero fun L R hLR => pairSum_fourVertex c (by omega)

/-- The product of the squares has no quadruple of single vertices, except for one vertex and one
cut. -/
theorem squareProduct_fourVertex {k : ℕ} {s : Finset α} (h : s.card + k ≠ 2) (c : ZMod 2) :
    squareProduct k s (fourVertex c) = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    have h2 : swapMiddle (fourVertex c) = (fourVertex c : FourFaces α) := by
      funext A B C D
      simp only [swapMiddle, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourVertex, extVertex, ite_apply]
      by_cases hB : B.card = 1 <;> by_cases hC : C.card = 1 <;> simp [hB, hC]
    have h3 : swapLast (fourVertex c) = (fourVertex c : FourFaces α) := by
      funext A B C D
      simp only [swapLast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fourVertex, extVertex, ite_apply]
      by_cases hC : C.card = 1 <;> by_cases hD : D.card = 1 <;> simp [hC, hD]
    rw [squareProduct_succ]
    refine diagSum_eq_zero fun L R hLR => ?_
    rw [tensorSum_apply]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    rw [h2, Function.iterate_fixed h3]
    exact pairSum_fourVertex c (by omega)

/-- The difference vanishes on the functions concentrated on the vertices. -/
theorem cartanSum_fourVertex (k : ℕ) (s : Finset α) (c : ZMod 2) :
    cartanSum k s (fourVertex c) = 0 := by
  rw [cartanSum, AddMonoidHom.add_apply]
  by_cases h : s.card + k = 2
  · rcases k with _ | _ | k
    · exact cartanSum_zero s _
    · obtain ⟨v, rfl⟩ := card_eq_one.1 (show s.card = 1 by omega)
      simp [productSquare, squareProduct_succ, tensorSum_apply, pairSum, diagSum_one_singleton,
        swapMiddle, CharTwo.add_self_eq_zero]
    · have : s = ∅ := card_eq_zero.1 (by omega)
      subst this
      rw [productSquare_apply, diagSum_of_card_lt (by simp), squareProduct_succ,
        diagSum_of_card_lt (by simp), add_zero]
  · rw [productSquare_fourVertex h, squareProduct_fourVertex h, add_zero]

/-- The sum over a pair of diagonals is natural. -/
theorem pairSum_map {β : Type*} [LinearOrder β] (e : α ↪o β) (p q : ℕ) (L R : Finset α)
    (F : FourFaces β) :
    pairSum p q (L.map e.toEmbedding) (R.map e.toEmbedding) F =
      pairSum p q L R (fourPullback e F) := by
  simp only [pairSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, diagSum_map, fourPullback]

/-- The difference is natural. -/
theorem cartanSum_map {β : Type*} [LinearOrder β] (e : α ↪o β) (k : ℕ) (s : Finset α)
    (F : FourFaces β) :
    cartanSum k (s.map e.toEmbedding) F = cartanSum k s (fourPullback e F) := by
  have h : ∀ i : ℕ, fourPullback e (swapLast^[i] (swapMiddle F)) =
      swapLast^[i] (swapMiddle (fourPullback e F)) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  simp only [cartanSum, AddMonoidHom.add_apply, productSquare, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    diagSum_map, pairSum_map]
  cases k with
  | zero => rfl
  | succ k => simp only [squareProduct_succ, diagSum_map, tensorSum_apply, pairSum_map, h]

/-- **The Cartan homotopy**, built by recursion on the number of cut vertices and on the vertex
set: the cone over what the boundary should be. -/
def cartanHomotopy (k : ℕ) (s : Finset α) : FourFaces α →+ ZMod 2 :=
  match k with
  | 0 => 0
  | k + 1 =>
    if h : s.Nonempty then
      (cartanSum (k + 1) s + (cartanHomotopy k s).comp (AddMonoidHom.id _ + fourExchange) +
        ∑ x : s, cartanHomotopy (k + 1) (s.erase x)).comp (fourCone (s.min' h))
    else 0
termination_by (k, s.card)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self k)
  · exact Prod.Lex.right _ (card_erase_lt_of_mem x.2)

/-- Without a cut vertex the homotopy is zero. -/
theorem cartanHomotopy_zero (s : Finset α) : cartanHomotopy 0 s = 0 := by rw [cartanHomotopy]

/-- The homotopy of the empty simplex is zero. -/
theorem cartanHomotopy_empty (k : ℕ) : cartanHomotopy k (∅ : Finset α) = 0 := by
  cases k with
  | zero => exact cartanHomotopy_zero ∅
  | succ k => rw [cartanHomotopy, dif_neg Finset.not_nonempty_empty]

/-- What the Cartan homotopy takes on a boundary. -/
def cartanCycle (k : ℕ) (s : Finset α) : FourFaces α →+ ZMod 2 :=
  cartanSum (k + 1) s + (cartanHomotopy k s).comp (AddMonoidHom.id _ + fourExchange) +
    ∑ x ∈ s, cartanHomotopy (k + 1) (s.erase x)

/-- The cycle, written out. -/
theorem cartanCycle_apply (k : ℕ) (s : Finset α) (F : FourFaces α) :
    cartanCycle k s F = cartanSum (k + 1) s F + cartanHomotopy k s (F + fourExchange F) +
      ∑ x ∈ s, cartanHomotopy (k + 1) (s.erase x) F := by
  simp [cartanCycle]

/-- The recursion for the homotopy. -/
theorem cartanHomotopy_succ (k : ℕ) {s : Finset α} (hs : s.Nonempty) (F : FourFaces α) :
    cartanHomotopy (k + 1) s F = cartanCycle k s (fourCone (s.min' hs) F) := by
  rw [cartanHomotopy, dif_pos hs, cartanCycle, ← sum_coe_sort s]
  rfl

/-- The homotopy vanishes on the functions concentrated on the vertices. -/
theorem cartanHomotopy_fourVertex (k : ℕ) (s : Finset α) (c : ZMod 2) :
    cartanHomotopy k s (fourVertex c) = 0 := by
  cases k with
  | zero => rw [cartanHomotopy_zero]; rfl
  | succ k =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [cartanHomotopy_empty]; rfl
    · rw [cartanHomotopy_succ k hs, fourCone_fourVertex, map_zero]

/-- A sum over the ways to take away two vertices in turn is zero: each pair comes twice. -/
theorem sum_erase_erase (s : Finset α) (f : Finset α → ZMod 2) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, f ((s.erase x).erase y) = 0 := by
  rw [sum_sigma']
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p _
    rw [erase_right_comm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨x, y⟩ hp - h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    simp [h.1] at hp
  · rintro ⟨x, y⟩ hp
    simp only [mem_sigma, mem_erase, ne_eq] at hp ⊢
    exact ⟨hp.2.2, fun h => hp.2.1 h.symm, hp.1⟩
  · intro p _
    rfl

omit [LinearOrder α] in
/-- Functions of four faces have values modulo 2. -/
theorem fourFaces_add_self (F : FourFaces α) : F + F = 0 := by
  funext A B C D
  exact CharTwo.add_self_eq_zero _

/-- The induction step on the number of cut vertices. -/
theorem cartanHomotopy_fourBoundary_aux {k : ℕ}
    (hk : ∀ (s : Finset α) {G : FourFaces α}, IsReduced G → fourExchange G = G →
      cartanHomotopy k s (fourBoundary G) =
        cartanSum k s G + ∑ x ∈ s, cartanHomotopy k (s.erase x) G)
    (s : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    cartanHomotopy (k + 1) s (fourBoundary F) = cartanCycle k s F := by
  induction s using Finset.strongInduction generalizing F with
  | H s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [cartanCycle_apply, cartanHomotopy_empty, cartanHomotopy_empty, sum_empty, cartanSum,
        AddMonoidHom.add_apply, productSquare_apply, squareProduct_succ,
        diagSum_of_card_lt (by simp), diagSum_of_card_lt (by simp)]
      rfl
    set v := s.min' hs
    have hG := hF.cone v
    set G := fourCone v F with hGdef
    -- the cycle condition
    have hcycle : cartanCycle k s (fourBoundary G) = 0 := by
      have hsym : fourExchange (G + fourExchange G) = G + fourExchange G := by
        rw [map_add, fourExchange_fourExchange, add_comm]
      have h1 : ∑ x ∈ s, cartanHomotopy (k + 1) (s.erase x) (fourBoundary G) =
          ∑ x ∈ s, cartanCycle k (s.erase x) G :=
        sum_congr rfl fun x hx => ih _ (erase_ssubset hx) hG
      rw [cartanCycle_apply, cartanSum_fourBoundary _ _ hG, fourExchange_fourBoundary, ← map_add,
        hk s (hG.add hG.exchange) hsym, h1]
      have h2 : ∀ x y z : ZMod 2, x + y + (x + z) + (y + z + 0) = 0 := by decide
      simp only [cartanCycle_apply, sum_add_distrib]
      rw [sum_erase_erase s fun t => cartanHomotopy (k + 1) t G]
      exact h2 _ _ _
    have hcone : fourCone v (fourBoundary F) =
        F + fourVertex (F {v} {v} {v} {v}) + fourBoundary G := by
      rw [← fourCone_fourBoundary v hF, add_assoc, fourFaces_add_self, add_zero]
    have hvertex : cartanCycle k s (fourVertex (F {v} {v} {v} {v})) = 0 := by
      rw [cartanCycle_apply, cartanSum_fourVertex, fourExchange_fourVertex, fourFaces_add_self,
        map_zero]
      simp [cartanHomotopy_fourVertex]
    rw [cartanHomotopy_succ k hs, hcone, map_add, map_add, hcycle, hvertex, add_zero, add_zero]

/-- **The boundary of the Cartan homotopy** is the difference of the square of the product and of
the product of the squares, up to terms that vanish on symmetric functions. -/
theorem cartanHomotopy_fourBoundary (k : ℕ) (s : Finset α) {F : FourFaces α} (hF : IsReduced F) :
    cartanHomotopy (k + 1) s (fourBoundary F) = cartanCycle k s F := by
  induction k generalizing s F with
  | zero =>
    refine cartanHomotopy_fourBoundary_aux (fun s G hG hsym => ?_) s hF
    simp [cartanHomotopy_zero, cartanSum_zero]
  | succ k ih =>
    refine cartanHomotopy_fourBoundary_aux (fun s G hG hsym => ?_) s hF
    rw [ih s hG, cartanCycle_apply, hsym, fourFaces_add_self, map_zero, add_zero]

/-- The Cartan homotopy is natural. -/
theorem cartanHomotopy_map {β : Type*} [LinearOrder β] (e : α ↪o β) (k : ℕ) (s : Finset α)
    (F : FourFaces β) :
    cartanHomotopy k (s.map e.toEmbedding) F = cartanHomotopy k s (fourPullback e F) := by
  induction k generalizing s F with
  | zero => rw [cartanHomotopy_zero, cartanHomotopy_zero]; rfl
  | succ k ihk =>
    induction s using Finset.strongInduction generalizing F with
    | H s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · rw [map_empty, cartanHomotopy_empty, cartanHomotopy_empty]; rfl
      have hmin : (s.map e.toEmbedding).min' hs.map = e (s.min' hs) := by
        refine le_antisymm (min'_le _ _ (mem_map_of_mem _ (min'_mem s hs)))
          (le_min' _ _ _ fun y hy => ?_)
        obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
        exact e.monotone (min'_le s x hx)
      have h : ∀ G : FourFaces β, cartanCycle k (s.map e.toEmbedding) G =
          cartanCycle k s (fourPullback e G) := by
        intro G
        rw [cartanCycle_apply, cartanCycle_apply, cartanSum_map, ihk, map_add, sum_map]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        rw [← map_erase, ih _ (erase_ssubset hx)]
      rw [cartanHomotopy_succ k hs.map, cartanHomotopy_succ k hs, hmin, h, fourPullback_fourCone]

end CupI

end AlgebraicTopology
