import Canon.KLR.OrientedDatum
import Canon.Lemmas.KLR.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tests for the matrix `Q` of a quiver

For a quiver with finitely many arrows: the formula `Q i j = (-1) ^ d_ij * (u - v) ^ (d_ij + d_ji)`
of the sources and the product formula `Q i j = (v - u) ^ d_ij * (u - v) ^ d_ji`; the values for
the Kronecker quiver and for quivers with several arrows in both directions; the symmetry
`Q j i (u, v) = Q i j (v, u)`; the effect of reversing the arrows; the degree `d_ij + d_ji` and
homogeneity for the form `i · j = -(d_ij + d_ji)` of the quiver; the values outside the domain of
the sources, for loops and for infinitely many arrows.

For a directed graph, read as a quiver with at most one arrow in each direction: the values in
the four cases; for an orientation of a simple graph, the number `d_ij + d_ji = -(i · j)` of
arrows, the antisymmetry `Q j i = -Q i j` on the edges and the change of sign when all arrows
are reversed; the comparison with the matrix `KLRAlgebra.graphDatum` of the graph without
orientation, which is the same in characteristic `2` and different otherwise; homogeneity for
the form of the graph; the degrees and the double crossings in the graded algebra `R(ν)`; the
linear quiver of type `A`, and the existence of an orientation of every graph.
-/

namespace KLRAlgebra.OrientedDatumSanity

universe u v w w'

open MvPolynomial

variable {I : Type u} {k : Type v} [CommRing k]

/-! ### The formula of the sources -/

/-- `Q i i = 0`, for every quiver. -/
theorem orientedDatum_self (Γ : Quiver.{w} I) (i : I) : orientedDatum (k := k) Γ i i = 0 := by
  simp [orientedDatum]

/-- For a quiver with finitely many arrows, `Q i j = (-1) ^ d_ij * (u - v) ^ (d_ij + d_ji)` for
`i ≠ j`, where `d_ij` is the number of arrows from `i` to `j`. -/
theorem orientedDatum_eq_pow (Γ : Quiver.{w} I) [∀ a b, Fintype (Γ.Hom a b)] {i j : I}
    (hij : i ≠ j) :
    orientedDatum (k := k) Γ i j =
      (-1) ^ Fintype.card (Γ.Hom i j) *
        (X 0 - X 1) ^ (Fintype.card (Γ.Hom i j) + Fintype.card (Γ.Hom j i)) := by
  simp [orientedDatum, hij, Nat.card_eq_fintype_card]

/-- The product formula: for `i ≠ j`, every arrow from `i` to `j` contributes a factor `v - u`
to `Q i j` and every arrow from `j` to `i` a factor `u - v`. -/
theorem orientedDatum_eq_mul (Γ : Quiver.{w} I) [∀ a b, Fintype (Γ.Hom a b)] {i j : I}
    (hij : i ≠ j) :
    orientedDatum (k := k) Γ i j =
      (X 1 - X 0) ^ Fintype.card (Γ.Hom i j) * (X 0 - X 1) ^ Fintype.card (Γ.Hom j i) := by
  rw [orientedDatum_eq_pow Γ hij, pow_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_sub]

/-- The quiver with `d a b` arrows from `a` to `b`, for a matrix `d` of natural numbers, has
`Q i j = (-1) ^ d i j * (u - v) ^ (d i j + d j i)` for `i ≠ j`. -/
theorem orientedDatum_fin (d : I → I → ℕ) {i j : I} (hij : i ≠ j) :
    orientedDatum (k := k) ⟨fun a b => Fin (d a b)⟩ i j =
      (-1) ^ d i j * (X 0 - X 1) ^ (d i j + d j i) := by
  simp [orientedDatum, hij]

/-! ### Quivers with several arrows -/

/-- The Kronecker quiver, with two arrows from `0` to `1`: `Q 0 1 = Q 1 0 = (u - v) ^ 2`. Its
Cartan matrix has the entries `a_01 = a_10 = -2`. -/
theorem orientedDatum_kronecker :
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩ 0 1 =
      (X 0 - X 1) ^ 2 ∧
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩ 1 0 =
      (X 0 - X 1) ^ 2 ∧
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩ 0 0 = 0 := by
  refine ⟨?_, ?_, orientedDatum_self _ 0⟩
  · rw [orientedDatum_fin _ (by decide)]
    simp
  · rw [orientedDatum_fin _ (by decide)]
    simp

/-- The quiver with `m` arrows from `0` to `1` and no other arrow: `Q 0 1 = (v - u) ^ m` and
`Q 1 0 = (u - v) ^ m`. -/
theorem orientedDatum_arrows (m : ℕ) :
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, m], ![0, 0]] a b)⟩ 0 1 =
      (X 1 - X 0) ^ m ∧
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, m], ![0, 0]] a b)⟩ 1 0 =
      (X 0 - X 1) ^ m := by
  constructor
  · rw [orientedDatum_fin _ (by decide)]
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_zero]
    rw [← mul_pow, neg_one_mul, neg_sub]
  · rw [orientedDatum_fin _ (by decide)]
    simp

/-- The quiver with three arrows from `0` to `1` and two arrows from `1` to `0`:
`Q 0 1 = -(u - v) ^ 5` and `Q 1 0 = (u - v) ^ 5`. -/
theorem orientedDatum_three_two :
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 3], ![2, 0]] a b)⟩ 0 1 =
      -(X 0 - X 1) ^ 5 ∧
    orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 3], ![2, 0]] a b)⟩ 1 0 =
      (X 0 - X 1) ^ 5 := by
  constructor
  · rw [orientedDatum_fin _ (by decide)]
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · rw [orientedDatum_fin _ (by decide)]
    simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring

/-! ### Symmetry and reversal of the arrows -/

/-- `Q j i (u, v) = Q i j (v, u)`, for every quiver. -/
theorem orientedDatum_swap (Γ : Quiver.{w} I) (i j : I) :
    orientedDatum (k := k) Γ j i = rename (Equiv.swap 0 1) (orientedDatum Γ i j) := by
  by_cases hij : i = j
  · subst hij
    simp [orientedDatum_self]
  · have hji : ¬ j = i := fun h => hij h.symm
    have h : (X 1 - X 0 : MvPolynomial (Fin 2) k) = -1 * (X 0 - X 1) := by ring
    simp only [orientedDatum, if_neg hij, if_neg hji, map_mul, map_pow, map_neg, map_one, map_sub,
      rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [h, mul_pow, pow_add (-1 : MvPolynomial (Fin 2) k), ← mul_assoc, ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, Nat.add_comm]

/-- Reversing all arrows exchanges `Q i j` and `Q j i`. -/
theorem orientedDatum_reverse (Γ : Quiver.{w} I) (i j : I) :
    orientedDatum (k := k) ⟨fun a b => Γ.Hom b a⟩ i j = orientedDatum Γ j i := by
  by_cases hij : i = j
  · subst hij
    rw [orientedDatum_self, orientedDatum_self]
  · have hji : ¬ j = i := fun h => hij h.symm
    simp only [orientedDatum, if_neg hij, if_neg hji]

/-- Reversing all arrows of a quiver with finitely many arrows multiplies `Q i j` by
`(-1) ^ (d_ij + d_ji)`: the sign changes when the number of arrows between `i` and `j` is odd. -/
theorem orientedDatum_reverse_eq (Γ : Quiver.{w} I) [∀ a b, Fintype (Γ.Hom a b)] (i j : I) :
    orientedDatum (k := k) ⟨fun a b => Γ.Hom b a⟩ i j =
      (-1) ^ (Fintype.card (Γ.Hom i j) + Fintype.card (Γ.Hom j i)) * orientedDatum Γ i j := by
  by_cases hij : i = j
  · subst hij
    rw [orientedDatum_self, orientedDatum_self, mul_zero]
  · have h : ((-1) ^ (Fintype.card (Γ.Hom i j) + Fintype.card (Γ.Hom j i)) *
        (-1) ^ Fintype.card (Γ.Hom i j) : MvPolynomial (Fin 2) k) =
        (-1) ^ Fintype.card (Γ.Hom j i) := by
      rw [pow_add, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [orientedDatum_reverse, orientedDatum_eq_pow Γ hij, orientedDatum_eq_pow Γ (Ne.symm hij),
      ← mul_assoc, h, Nat.add_comm]

/-- The matrix depends only on the numbers of arrows between different vertices: two quivers
whose arrows between different vertices are in bijection have the same matrix. In particular
the loops of a quiver do not matter. -/
theorem orientedDatum_congr (Γ : Quiver.{w} I) (Γ' : Quiver.{w'} I)
    (e : ∀ a b, a ≠ b → Nonempty (Γ.Hom a b ≃ Γ'.Hom a b)) :
    orientedDatum (k := k) Γ = orientedDatum Γ' := by
  funext i j
  by_cases hij : i = j
  · subst hij
    rw [orientedDatum_self, orientedDatum_self]
  · have hji : ¬ j = i := fun h => hij h.symm
    obtain ⟨e1⟩ := e i j hij
    obtain ⟨e2⟩ := e j i hji
    simp only [orientedDatum, if_neg hij, Nat.card_congr e1, Nat.card_congr e2]

/-- Adding a loop at every vertex does not change the matrix. -/
theorem orientedDatum_loops (Γ : Quiver.{w} I) :
    orientedDatum (k := k) ⟨fun a b => Γ.Hom a b ⊕ PLift (a = b)⟩ = orientedDatum Γ :=
  orientedDatum_congr _ _ fun a b hab =>
    haveI : IsEmpty (PLift (a = b)) := ⟨fun h => hab h.down⟩
    ⟨Equiv.sumEmpty _ _⟩

/-- Outside the domain of the sources: infinitely many arrows from `i` to `j` count as none, so
that `Q i j = (u - v) ^ d_ji`. -/
theorem orientedDatum_of_infinite (Γ : Quiver.{w} I) {i j : I} (hij : i ≠ j)
    [Infinite (Γ.Hom i j)] :
    orientedDatum (k := k) Γ i j = (X 0 - X 1) ^ Nat.card (Γ.Hom j i) := by
  simp [orientedDatum, hij]

/-- For the quiver on two vertices with an arrow for every natural number in both directions,
`Q 0 1 = 1`. -/
theorem orientedDatum_nat : orientedDatum (k := k) ⟨fun _ _ : Fin 2 => ℕ⟩ 0 1 = 1 := by
  simp [orientedDatum]

/-! ### Degree and homogeneity -/

/-- For a quiver with finitely many arrows, `Q i j` is a homogeneous polynomial of degree
`d_ij + d_ji` for `i ≠ j`. -/
theorem isHomogeneous_orientedDatum_apply (Γ : Quiver.{w} I) [∀ a b, Fintype (Γ.Hom a b)]
    {i j : I} (hij : i ≠ j) :
    (orientedDatum (k := k) Γ i j).IsHomogeneous
      (Fintype.card (Γ.Hom i j) + Fintype.card (Γ.Hom j i)) := by
  have h := orientedDatum_isHomogeneous (k := k) Γ hij
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h

/-- `Q i j` vanishes at `u = v` when there are arrows between `i` and `j`, finitely many in
each direction. -/
theorem eval_orientedDatum_of_pos (Γ : Quiver.{w} I) [∀ a b, Fintype (Γ.Hom a b)] {i j : I}
    (hij : i ≠ j) (h : 0 < Fintype.card (Γ.Hom i j) + Fintype.card (Γ.Hom j i)) (a : k) :
    eval (fun _ => a) (orientedDatum (k := k) Γ i j) = 0 := by
  rw [orientedDatum_eq_pow Γ hij]
  simp only [map_mul, map_pow, map_neg, map_one, map_sub, eval_X, sub_self]
  rw [zero_pow (Nat.pos_iff_ne_zero.1 h), mul_zero]

/-- The matrix of the Kronecker quiver is homogeneous for the form with `i · i = 2` and
`0 · 1 = -2`, the form of the affine Cartan matrix of type `A₁`. -/
theorem isHomogeneous_kronecker :
    IsHomogeneous (fun a b : Fin 2 => if a = b then 2 else -2)
      (orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩) := by
  refine isHomogeneous_orientedDatum _ _ (fun i => if_pos rfl) fun i j hij => ?_
  rw [if_neg hij]
  change (-2 : ℤ) = -((Nat.card (Fin (![![0, 2], ![0, 0]] i j)) +
    Nat.card (Fin (![![0, 2], ![0, 0]] j i)) : ℕ) : ℤ)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp

/-- The coefficient of `u ^ 2` in `(u - v) ^ 2` is `1`. -/
theorem coeff_sub_sq :
    coeff (Finsupp.single (0 : Fin 2) 2) ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℚ) = 1 := by
  have e : ((X 0 - X 1) ^ 2 : MvPolynomial (Fin 2) ℚ) =
      monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℚ) -
        2 * monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (1 : ℚ) +
        monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℚ) := by
    rw [← X_pow_eq_monomial, ← X_pow_eq_monomial, monomial_add_single]
    change (X 0 - X 1) ^ 2 = X 0 ^ 2 - 2 * (X 0 * X 1 ^ 1) + X 1 ^ 2
    ring
  have h2 : (2 : MvPolynomial (Fin 2) ℚ) = C 2 := (map_ofNat (C (σ := Fin 2) (R := ℚ)) 2).symm
  have hne1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 0 2 := fun h' => by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h'
    simp at this
  have hne2 : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h' => by
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h'
    simp at this
  rw [e, h2, coeff_add, coeff_sub, coeff_C_mul, coeff_monomial, coeff_monomial,
    coeff_monomial, if_pos rfl, if_neg hne1, if_neg hne2]
  norm_num

/-- The matrix of the Kronecker quiver is not homogeneous for the form of the graph with one
edge, which has `0 · 1 = -1`: the polynomial `(u - v) ^ 2` has degree `4` when `u` and `v` have
degree `2`, and `-2 (0 · 1) = 2`. -/
theorem not_isHomogeneous_kronecker :
    ¬ IsHomogeneous (fun a b : Fin 2 => if a = b then 2 else -1)
      (orientedDatum (k := ℚ) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩) := fun h => by
  have hm := h 0 1 (by decide) (Finsupp.single (0 : Fin 2) 2)
    (mem_support_iff.2 (by rw [orientedDatum_kronecker.1, coeff_sub_sq]; norm_num))
  simp at hm

/-- The matrix of the Kronecker quiver makes `R(ν)` a graded algebra, with the degrees of the
form with `0 · 1 = -2`. -/
theorem nonempty_gradedAlgebra_kronecker (ν : Multiset (Fin 2)) :
    Nonempty (GradedAlgebra (grading (fun a b : Fin 2 => if a = b then 2 else -2)
      (orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩) ν)) :=
  haveI : Fact (IsHomogeneous (fun a b : Fin 2 => if a = b then 2 else -2)
      (orientedDatum (k := k) ⟨fun a b : Fin 2 => Fin (![![0, 2], ![0, 0]] a b)⟩)) :=
    ⟨isHomogeneous_kronecker⟩
  ⟨inferInstance⟩

/-! ### Directed graphs: the values -/

variable (D : Digraph I)

/-- `Q i j = v - u` when the only arrow between `i` and `j` goes from `i` to `j`. -/
theorem orientedDatum_of_adj {i j : I} (hij : i ≠ j) (h : D.Adj i j) (h' : ¬ D.Adj j i) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j = X 1 - X 0 := by
  simp [orientedDatum, hij, h, h']

/-- `Q i j = u - v` when the only arrow between `i` and `j` goes from `j` to `i`. -/
theorem orientedDatum_of_adj_symm {i j : I} (hij : i ≠ j) (h : D.Adj j i) (h' : ¬ D.Adj i j) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j = X 0 - X 1 := by
  simp [orientedDatum, hij, h, h']

/-- `Q i j = 1` for different vertices that are not joined by an arrow. -/
theorem orientedDatum_of_not_adj {i j : I} (hij : i ≠ j) (h : ¬ D.Adj i j) (h' : ¬ D.Adj j i) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j = 1 := by
  simp [orientedDatum, hij, h, h']

/-- `Q i j = -(u - v) ^ 2` for different vertices joined by arrows in both directions. -/
theorem orientedDatum_of_adj_adj {i j : I} (hij : i ≠ j) (h : D.Adj i j) (h' : D.Adj j i) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j = -(X 0 - X 1) ^ 2 := by
  simp [orientedDatum, hij, h, h']

/-- In an orientation of a simple graph, two different vertices are not joined by arrows in
both directions. -/
theorem not_adj_of_adj (hD : D.toSimpleGraphStrict = ⊥) {i j : I} (hij : i ≠ j)
    (h : D.Adj i j) : ¬ D.Adj j i := fun h' => by
  have : D.toSimpleGraphStrict.Adj i j := ⟨hij, h, h'⟩
  rw [hD] at this
  exact this

/-- The adjacency of the underlying graph: different vertices joined by an arrow in one of the
two directions. -/
theorem toSimpleGraphInclusive_adj {i j : I} :
    D.toSimpleGraphInclusive.Adj i j ↔ i ≠ j ∧ (D.Adj i j ∨ D.Adj j i) := by
  unfold Digraph.toSimpleGraphInclusive
  rw [SimpleGraph.fromRel_adj]

/-- The quiver of a directed graph has one arrow from `i` to `j` when `i` and `j` are adjacent
and none otherwise. -/
theorem card_hom_digraph (i j : I) :
    (D.Adj i j → Nat.card (PLift (D.Adj i j)) = 1) ∧
      (¬ D.Adj i j → Nat.card (PLift (D.Adj i j)) = 0) := by
  classical
  exact ⟨fun h => by rw [card_plift_prop, if_pos h], fun h => by rw [card_plift_prop, if_neg h]⟩

/-- For an orientation of a simple graph the number `d_ij + d_ji` of arrows between two
different vertices is `-(i · j)`, for the bilinear form of the underlying graph. -/
theorem arrows_eq_neg_graphForm (hD : D.toSimpleGraphStrict = ⊥) {i j : I} (hij : i ≠ j) :
    ((Nat.card (PLift (D.Adj i j)) + Nat.card (PLift (D.Adj j i)) : ℕ) : ℤ) =
      -graphForm D.toSimpleGraphInclusive i j := by
  unfold graphForm
  rw [if_neg hij]
  by_cases h : D.Adj i j
  · rw [(card_hom_digraph D i j).1 h, (card_hom_digraph D j i).2 (not_adj_of_adj D hD hij h),
      if_pos ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inl h⟩)]
    rfl
  · by_cases h' : D.Adj j i
    · rw [(card_hom_digraph D i j).2 h, (card_hom_digraph D j i).1 h',
        if_pos ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inr h'⟩)]
      rfl
    · rw [(card_hom_digraph D i j).2 h, (card_hom_digraph D j i).2 h',
        if_neg fun hadj => ((toSimpleGraphInclusive_adj D).1 hadj).2.elim h h']
      rfl

/-- For an orientation of a simple graph, `Q j i = -Q i j` when `i` and `j` are joined. -/
theorem orientedDatum_add_symm (hD : D.toSimpleGraphStrict = ⊥) {i j : I}
    (h : D.toSimpleGraphInclusive.Adj i j) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j +
      orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩ j i = 0 := by
  obtain ⟨hij, h | h⟩ := (toSimpleGraphInclusive_adj D).1 h
  · have h' := not_adj_of_adj D hD hij h
    rw [orientedDatum_of_adj D hij h h', orientedDatum_of_adj_symm D hij.symm h h']
    ring
  · have h' := not_adj_of_adj D hD hij.symm h
    rw [orientedDatum_of_adj D hij.symm h h', orientedDatum_of_adj_symm D hij h h']
    ring

/-- For the directed graph on two vertices with arrows in both directions, which is not an
orientation of a simple graph, `Q 0 1 = Q 1 0 = -(u - v) ^ 2`. -/
theorem orientedDatum_top :
    orientedDatum (k := k) ⟨fun a b => PLift ((⊤ : Digraph (Fin 2)).Adj a b)⟩ 0 1 =
      -(X 0 - X 1) ^ 2 ∧
    orientedDatum (k := k) ⟨fun a b => PLift ((⊤ : Digraph (Fin 2)).Adj a b)⟩ 1 0 =
      -(X 0 - X 1) ^ 2 :=
  ⟨orientedDatum_of_adj_adj _ (by decide) trivial trivial,
    orientedDatum_of_adj_adj _ (by decide) trivial trivial⟩

/-! ### Directed graphs: the diagonal `u = v` -/

/-- On an edge, `Q i j` vanishes at `u = v`. -/
theorem eval_orientedDatum_of_adj {i j : I} (h : D.toSimpleGraphInclusive.Adj i j) (a : k) :
    eval (fun _ => a) (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j) = 0 := by
  obtain ⟨hij, h⟩ := (toSimpleGraphInclusive_adj D).1 h
  by_cases h1 : D.Adj i j
  · by_cases h2 : D.Adj j i
    · rw [orientedDatum_of_adj_adj D hij h1 h2]
      simp
    · rw [orientedDatum_of_adj D hij h1 h2]
      simp
  · rw [orientedDatum_of_adj_symm D hij (h.resolve_left h1) h1]
    simp

/-- The matrix of the graph without orientation takes the value `2 * a` at `u = v = a` on an
edge. -/
theorem eval_graphDatum_of_adj (G : SimpleGraph I) {i j : I} (h : G.Adj i j) (a : k) :
    eval (fun _ => a) (graphDatum (k := k) G i j) = 2 * a := by
  simp [graphDatum, h.ne, h, two_mul]

/-! ### Directed graphs: reversing the arrows -/

/-- Reversing all arrows of an orientation changes the sign of `Q i j` on the edges. -/
theorem orientedDatum_reverse_of_adj (hD : D.toSimpleGraphStrict = ⊥) {i j : I}
    (h : D.toSimpleGraphInclusive.Adj i j) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj b a)⟩ i j =
      -orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩ i j := by
  rw [show orientedDatum (k := k) ⟨fun a b => PLift (D.Adj b a)⟩ i j =
      orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩ j i from
    orientedDatum_reverse ⟨fun a b => PLift (D.Adj a b)⟩ i j, eq_neg_iff_add_eq_zero, add_comm]
  exact orientedDatum_add_symm D hD h

/-- Reversing all arrows does not change `Q i j` when `i` and `j` are not joined. -/
theorem orientedDatum_reverse_of_not_adj {i j : I} (h : ¬ D.toSimpleGraphInclusive.Adj i j) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj b a)⟩ i j =
      orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩ i j := by
  rw [show orientedDatum (k := k) ⟨fun a b => PLift (D.Adj b a)⟩ i j =
      orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩ j i from
    orientedDatum_reverse ⟨fun a b => PLift (D.Adj a b)⟩ i j]
  by_cases hij : i = j
  · subst hij
    rfl
  · have h1 : ¬ D.Adj i j := fun h' => h ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inl h'⟩)
    have h2 : ¬ D.Adj j i := fun h' => h ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inr h'⟩)
    rw [orientedDatum_of_not_adj D hij h1 h2,
      orientedDatum_of_not_adj D (fun h => hij h.symm) h2 h1]

/-! ### Comparison with the matrix of the graph without orientation -/

/-- When `2 = 0` in `k`, the matrix of an orientation of a simple graph is the matrix of the
graph. -/
theorem orientedDatum_eq_graphDatum_of_two_eq_zero (h2 : (2 : k) = 0)
    (hD : D.toSimpleGraphStrict = ⊥) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ =
      graphDatum D.toSimpleGraphInclusive := by
  have hneg : ∀ p : MvPolynomial (Fin 2) k, -p = p := fun p => by
    have h2' : (2 : MvPolynomial (Fin 2) k) = 0 := by
      rw [← map_ofNat (C (σ := Fin 2) (R := k)) 2, h2, C_0]
    linear_combination -p * h2'
  funext i j
  by_cases hij : i = j
  · subst hij
    simp [orientedDatum_self, graphDatum]
  · by_cases h : D.Adj i j
    · rw [orientedDatum_of_adj D hij h (not_adj_of_adj D hD hij h)]
      simp only [graphDatum, if_neg hij, if_pos ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inl h⟩)]
      rw [sub_eq_add_neg, hneg, add_comm]
    · by_cases h' : D.Adj j i
      · rw [orientedDatum_of_adj_symm D hij h' h]
        simp only [graphDatum, if_neg hij,
          if_pos ((toSimpleGraphInclusive_adj D).2 ⟨hij, Or.inr h'⟩)]
        rw [sub_eq_add_neg, hneg]
      · rw [orientedDatum_of_not_adj D hij h h']
        simp only [graphDatum, if_neg hij]
        rw [if_neg fun hadj => ((toSimpleGraphInclusive_adj D).1 hadj).2.elim h h']

/-- When `2 ≠ 0` in `k`, the matrix of a directed graph differs on every edge from the matrix
`u + v` of the underlying graph. -/
theorem orientedDatum_ne_graphDatum (h2 : (2 : k) ≠ 0) {i j : I}
    (h : D.toSimpleGraphInclusive.Adj i j) :
    orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ i j ≠
      graphDatum D.toSimpleGraphInclusive i j := fun heq => by
  have h1 := congrArg (eval fun _ => (1 : k)) heq
  rw [eval_orientedDatum_of_adj D h, eval_graphDatum_of_adj _ h, mul_one] at h1
  exact h2 h1.symm

/-- Over the rational numbers, the matrix `u + v` of the graph with two vertices and one edge
is not the matrix of any quiver. -/
theorem orientedDatum_ne_graphDatum_top (Γ : Quiver.{w} (Fin 2)) :
    orientedDatum (k := ℚ) Γ ≠ graphDatum (⊤ : SimpleGraph (Fin 2)) := fun heq => by
  have h01 : orientedDatum (k := ℚ) Γ 0 1 = X 0 + X 1 := by
    rw [heq]
    simp [graphDatum]
  have h1 := congrArg (eval fun _ => (1 : ℚ)) h01
  have h2 : eval (fun _ => (1 : ℚ)) (orientedDatum (k := ℚ) Γ 0 1) =
      (-1) ^ Nat.card (Γ.Hom 0 1) * 0 ^ (Nat.card (Γ.Hom 0 1) + Nat.card (Γ.Hom 1 0)) := by
    simp [orientedDatum]
  rw [h2] at h1
  by_cases h0 : Nat.card (Γ.Hom 0 1) + Nat.card (Γ.Hom 1 0) = 0
  · have h3 := congrArg (eval fun _ => (0 : ℚ)) h01
    simp [orientedDatum, h0] at h3
  · rw [zero_pow h0, mul_zero] at h1
    norm_num at h1

/-! ### Directed graphs: homogeneity and the algebra `R(ν)` -/

/-- The matrix of an orientation of a simple graph is homogeneous for the form of the graph, so
that the algebra `R(ν)` is graded. -/
theorem isHomogeneous_of_orientation (hD : D.toSimpleGraphStrict = ⊥) :
    IsHomogeneous (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) :=
  isHomogeneous_oriented D hD

/-- For a pair of opposite arrows the matrix is not homogeneous for the form of the underlying
graph: `-(u - v) ^ 2` has degree `4`, and `-2 (i · j) = 2`. -/
theorem not_isHomogeneous_top :
    ¬ IsHomogeneous (graphForm (⊤ : Digraph (Fin 2)).toSimpleGraphInclusive)
      (orientedDatum (k := ℚ) ⟨fun a b => PLift ((⊤ : Digraph (Fin 2)).Adj a b)⟩) := fun h => by
  have hm := h 0 1 (by decide) (Finsupp.single (0 : Fin 2) 2)
    (mem_support_iff.2 (by rw [orientedDatum_top.1, coeff_neg, coeff_sub_sq]; norm_num))
  simp [graphForm] at hm

variable {ν : Multiset I}

/-- In the algebra `R(ν)` of a directed graph a dot has degree `2`. -/
theorem dot_mem_grading_two (a : Fin (Multiset.card ν)) (s : Seq ν) :
    dot (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) a s ∈
      grading (graphForm D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) ν 2 := by
  have h := dot_mem_grading (graphForm D.toSimpleGraphInclusive)
    (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) ν a s
  simpa [graphForm] using h

/-- In the algebra `R(ν)` of a directed graph a crossing of two strands whose colours are joined
by an arrow, in either direction, has degree `1`. -/
theorem cross_mem_grading_one (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : D.toSimpleGraphInclusive.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) a s ∈
      grading (graphForm D.toSimpleGraphInclusive)
        (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) ν 1 := by
  have h1 := cross_mem_grading (graphForm D.toSimpleGraphInclusive)
    (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) ν a s
  have h2 : graphForm D.toSimpleGraphInclusive (s.1 (lo a)) (s.1 (hi a)) = -1 := by
    unfold graphForm
    rw [if_neg h.ne, if_pos h]
  rw [h2, neg_neg] at h1
  exact h1

/-- The matrix of an orientation of a simple graph makes `R(ν)` a graded algebra. -/
theorem nonempty_gradedAlgebra (hD : D.toSimpleGraphStrict = ⊥) :
    Nonempty (GradedAlgebra (grading (graphForm D.toSimpleGraphInclusive)
      (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) ν)) :=
  haveI : Fact (D.toSimpleGraphStrict = ⊥) := ⟨hD⟩
  ⟨inferInstance⟩

/-- A double crossing of two strands of the same colour is zero. -/
theorem double_cross_of_eq (Γ : Quiver.{w} I) (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) = s.1 (hi a)) :
    cross (orientedDatum (k := k) Γ) a (s.swap a) * cross (orientedDatum Γ) a s = 0 :=
  cross_mul_cross_of_eq (orientedDatum (k := k) Γ) h

/-- A double crossing of strands coloured `i`, `j` whose only arrow goes from `i` to `j` is
`x_{a+1} - x_a`. -/
theorem double_cross_of_adj (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a)) (h' : D.Adj (s.1 (lo a)) (s.1 (hi a)))
    (h'' : ¬ D.Adj (s.1 (hi a)) (s.1 (lo a))) :
    cross (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) a (s.swap a) *
        cross (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) a s =
      dot (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) (hi a) s -
        dot (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) (lo a) s := by
  generalize hQ : orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ = Q
  have hv : Q (s.1 (lo a)) (s.1 (hi a)) = X 1 - X 0 := by
    rw [← hQ]
    exact orientedDatum_of_adj D h h' h''
  rw [cross_mul_cross_of_ne Q h, hv, sub_eq_add_neg, evalTwo_add]
  have hneg : evalTwo (-(X 0) : MvPolynomial (Fin 2) k) (idem Q s)
      (dot Q (lo a) s) (dot Q (hi a) s) = -(idem Q s * dot Q (lo a) s) := by
    have h0 := evalTwo_add (k := k) (-(X 0)) (X 0) (idem Q s) (dot Q (lo a) s) (dot Q (hi a) s)
    rw [neg_add_cancel, evalTwo_zero, evalTwo_X_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  rw [hneg, evalTwo_X_one, idem_mul_dot, idem_mul_dot, sub_eq_add_neg]

/-- A double crossing of strands coloured `i`, `j` whose only arrow goes from `j` to `i` is
`x_a - x_{a+1}`. -/
theorem double_cross_of_adj_symm (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a)) (h' : D.Adj (s.1 (hi a)) (s.1 (lo a)))
    (h'' : ¬ D.Adj (s.1 (lo a)) (s.1 (hi a))) :
    cross (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) a (s.swap a) *
        cross (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) a s =
      dot (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) (lo a) s -
        dot (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) (hi a) s := by
  generalize hQ : orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩ = Q
  have hv : Q (s.1 (lo a)) (s.1 (hi a)) = X 0 - X 1 := by
    rw [← hQ]
    exact orientedDatum_of_adj_symm D h h' h''
  rw [cross_mul_cross_of_ne Q h, hv, sub_eq_add_neg, evalTwo_add]
  have hneg : evalTwo (-(X 1) : MvPolynomial (Fin 2) k) (idem Q s)
      (dot Q (lo a) s) (dot Q (hi a) s) = -(idem Q s * dot Q (hi a) s) := by
    have h0 := evalTwo_add (k := k) (-(X 1)) (X 1) (idem Q s) (dot Q (lo a) s) (dot Q (hi a) s)
    rw [neg_add_cancel, evalTwo_zero, evalTwo_X_one] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  rw [hneg, evalTwo_X_zero, idem_mul_dot, idem_mul_dot, sub_eq_add_neg]

/-- A double crossing of strands of different colours that are not joined is the identity
diagram. -/
theorem double_cross_of_not_adj (a : Fin (Multiset.card ν - 1)) (s : Seq ν)
    (h : s.1 (lo a) ≠ s.1 (hi a)) (h' : ¬ D.Adj (s.1 (lo a)) (s.1 (hi a)))
    (h'' : ¬ D.Adj (s.1 (hi a)) (s.1 (lo a))) :
    cross (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) a (s.swap a) *
        cross (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) a s =
      idem (orientedDatum ⟨fun a b => PLift (D.Adj a b)⟩) s := by
  rw [cross_mul_cross_of_ne (orientedDatum (k := k) ⟨fun a b => PLift (D.Adj a b)⟩) h,
    orientedDatum_of_not_adj D h h' h'', evalTwo_one]

/-! ### Examples -/

/-- The linear quiver `0 → 1 → ⋯ → n - 1` is an orientation of the path graph, the Dynkin
graph of type `A`. -/
theorem linearQuiver_toSimpleGraphInclusive (n : ℕ) :
    (Digraph.mk fun i j : Fin n => (i : ℕ) + 1 = j).toSimpleGraphInclusive =
      SimpleGraph.pathGraph n := by
  ext i j
  rw [toSimpleGraphInclusive_adj, SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rintro (h | h)
    · exact ⟨fun hij => by rw [hij] at h; omega, Or.inl (by omega)⟩
    · exact ⟨fun hij => by rw [hij] at h; omega, Or.inr (by omega)⟩

/-- In the linear quiver no two vertices are joined by arrows in both directions. -/
theorem linearQuiver_toSimpleGraphStrict (n : ℕ) :
    (Digraph.mk fun i j : Fin n => (i : ℕ) + 1 = j).toSimpleGraphStrict = ⊥ := by
  ext i j
  simp only [Digraph.toSimpleGraphStrict, SimpleGraph.bot_adj, iff_false]
  rintro ⟨-, h1, h2⟩
  omega

/-- For the quiver `0 → 1` of type `A₂`: `Q 0 1 = v - u`, `Q 1 0 = u - v`, `Q 0 0 = 0`. -/
theorem orientedDatum_linearQuiver_two :
    orientedDatum (k := k) ⟨fun i j : Fin 2 => PLift ((i : ℕ) + 1 = j)⟩ 0 1 = X 1 - X 0 ∧
    orientedDatum (k := k) ⟨fun i j : Fin 2 => PLift ((i : ℕ) + 1 = j)⟩ 1 0 = X 0 - X 1 ∧
    orientedDatum (k := k) ⟨fun i j : Fin 2 => PLift ((i : ℕ) + 1 = j)⟩ 0 0 = 0 :=
  ⟨orientedDatum_of_adj (Digraph.mk fun i j : Fin 2 => (i : ℕ) + 1 = j) (by decide) (by decide)
      (by decide),
    orientedDatum_of_adj_symm (Digraph.mk fun i j : Fin 2 => (i : ℕ) + 1 = j) (by decide)
      (by decide) (by decide), orientedDatum_self _ 0⟩

/-- For the quiver `0 → 1 → 2` of type `A₃` the vertices `0` and `2` are not joined:
`Q 0 2 = 1`. -/
theorem orientedDatum_linearQuiver_three :
    orientedDatum (k := k) ⟨fun i j : Fin 3 => PLift ((i : ℕ) + 1 = j)⟩ 0 2 = 1 :=
  orientedDatum_of_not_adj (Digraph.mk fun i j : Fin 3 => (i : ℕ) + 1 = j) (by decide)
    (by decide) (by decide)

/-- Every simple graph has an orientation: a directed graph with the same edges in which no two
vertices are joined by arrows in both directions. -/
theorem exists_orientation (G : SimpleGraph I) :
    ∃ D : Digraph I, D.toSimpleGraphInclusive = G ∧ D.toSimpleGraphStrict = ⊥ := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := I)
  refine ⟨Digraph.mk fun i j => G.Adj i j ∧ i < j, ?_, ?_⟩
  · ext i j
    rw [toSimpleGraphInclusive_adj]
    constructor
    · rintro ⟨-, h | h⟩
      · exact h.1
      · exact h.1.symm
    · intro h
      refine ⟨h.ne, ?_⟩
      rcases lt_or_gt_of_ne h.ne with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr ⟨h.symm, h'⟩
  · ext i j
    simp only [Digraph.toSimpleGraphStrict, SimpleGraph.bot_adj, iff_false]
    rintro ⟨-, h1, h2⟩
    exact lt_asymm h1.2 h2.2

end KLRAlgebra.OrientedDatumSanity
