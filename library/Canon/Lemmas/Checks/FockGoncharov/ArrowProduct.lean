/-
The vertex and edge functions as products of minors along the arrows of the m-triangulation.
-/
import Canon.Lemmas.FockGoncharov.FlagMinor
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Vertex and edge functions and the arrows of the `m`-triangulation

Fock and Goncharov define the function at a point `i` of the `m`-triangulation by (9.4), as the
product of the minors `Δ_j` with the exponents `ε_ij`, the number of oriented edges from `i` to `j`
less the number of those from `j` to `i`, and then work it out.  Here the exponents are counted in
one triangle and in a quadrilateral cut by a diagonal, and the definitions of the library are shown
to be these products.

## Main results

* `Checks.vertexCoordinate_eq_prod`: the vertex function.
* `Checks.edgeCoordinate_eq_prod`: the edge function.
-/

open Matrix HigherTeichmuller FockGoncharov
open scoped MatrixGroups

namespace Checks

variable {K : Type*} [Field K] {m n : ℕ}

/-- The oriented edges of the `m`-triangulation of the triangle with the corners `t 0, t 1, t 2`
of a polygon that are parallel to the side from `t k` to `t (k + 1)` and inside the triangle.
A point is given by its weights at the corners of the polygon. -/
def IsArrow (t : Fin 3 → Fin n) (k : Fin 3) (i j : Fin n → ℕ) : Prop :=
  (∀ c, i c ≠ 0 → ∃ l, t l = c) ∧ i (t (k + 2)) ≠ 0 ∧
    j + Pi.single (t k) 1 = i + Pi.single (t (k + 1)) 1

instance (t : Fin 3 → Fin n) (k : Fin 3) (i j : Fin n → ℕ) : Decidable (IsArrow t k i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The exponent `ε_ij` for a polygon cut into the triangles `t`. -/
def arrowCount {r : ℕ} (t : Fin r → Fin 3 → Fin n) (i j : Fin n → ℕ) : ℤ :=
  ∑ f, ∑ k, ((if IsArrow (t f) k i j then 1 else 0) - if IsArrow (t f) k j i then 1 else 0)

/-- A product with the exponents `1` on `P` and `-1` on `Q`. -/
theorem prod_zpow_ite_sub {α : Type*} [DecidableEq α] {s P Q : Finset α} (hP : P ⊆ s) (hQ : Q ⊆ s)
    (h : Disjoint P Q) (f : α → K) :
    ∏ j ∈ s, f j ^ ((if j ∈ P then 1 else 0) - (if j ∈ Q then 1 else 0) : ℤ) =
      (∏ j ∈ P, f j) / ∏ j ∈ Q, f j := by
  have hp := Finset.prod_ite_mem s P f
  have hq := Finset.prod_ite_mem s Q f
  rw [Finset.inter_eq_right.2 hP] at hp
  rw [Finset.inter_eq_right.2 hQ] at hq
  rw [← hp, ← hq, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j ∈ P → j ∉ Q := fun hj => Finset.disjoint_left.1 h hj
  by_cases h1 : j ∈ P <;> by_cases h2 : j ∈ Q <;> simp_all

/-- The exponents at a point inside a triangle. -/
theorem arrowCount_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (j : Fin 3 → ℕ) :
    arrowCount ![![0, 1, 2]] ![a, b, c] j =
      (if j ∈ ({![a - 1, b + 1, c], ![a, b - 1, c + 1], ![a + 1, b, c - 1]} :
        Finset (Fin 3 → ℕ)) then 1 else 0) -
      if j ∈ ({![a + 1, b - 1, c], ![a, b + 1, c - 1], ![a - 1, b, c + 1]} :
        Finset (Fin 3 → ℕ)) then 1 else 0 := by
  simp only [arrowCount, IsArrow, Fin.sum_univ_three, Fin.sum_univ_one, funext_iff,
    Fin.forall_fin_succ, Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton]
  simp
  grind (splits := 40)

/-- The exponents at a point on the diagonal of a quadrilateral. -/
theorem arrowCount_quadrilateral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (j : Fin 4 → ℕ) :
    arrowCount ![![0, 1, 2], ![0, 2, 3]] ![a, 0, b, 0] j =
      (if j ∈ ({![a, 0, b - 1, 1], ![a - 1, 1, b, 0]} : Finset (Fin 4 → ℕ)) then 1 else 0) -
      if j ∈ ({![a - 1, 0, b, 1], ![a, 1, b - 1, 0]} : Finset (Fin 4 → ℕ)) then 1 else 0 := by
  simp only [arrowCount, IsArrow, Fin.sum_univ_three, Fin.sum_univ_two, funext_iff,
    Fin.forall_fin_succ, Fin.exists_fin_succ, Finset.mem_insert, Finset.mem_singleton]
  simp
  grind (splits := 40)

/-- **The vertex function** of three flags is the product (9.4) for a point inside a triangle. -/
theorem vertexCoordinate_eq_prod (g : Fin 3 → GL (Fin m) K) {a : Fin 3 → ℕ} (ha : ∀ i, 0 < a i)
    (hm : ∑ i, a i = m) :
    vertexCoordinate (fun i => (g i : Flag K m)) a =
      ∏ j ∈ Finset.Nat.antidiagonalTuple 3 m,
        wedgeMinor (colFrames g) j ^ arrowCount ![![0, 1, 2]] a j := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, a = ![x, y, z] := ⟨a 0, a 1, a 2, by ext i; fin_cases i <;> rfl⟩
  have hx : 0 < x := ha 0
  have hy : 0 < y := ha 1
  have hz : 0 < z := ha 2
  have hs : x + y + z = m := by simpa [Fin.sum_univ_three] using hm
  have e : ![x, y, z] - Pi.single 0 1 + Pi.single 1 1 = ![x - 1, y + 1, z] ∧
      ![x, y, z] - Pi.single 1 1 + Pi.single 2 1 = ![x, y - 1, z + 1] ∧
      ![x, y, z] - Pi.single 2 1 + Pi.single 0 1 = ![x + 1, y, z - 1] ∧
      ![x, y, z] + Pi.single 0 1 - Pi.single 1 1 = ![x + 1, y - 1, z] ∧
      ![x, y, z] + Pi.single 1 1 - Pi.single 2 1 = ![x, y + 1, z - 1] ∧
      ![x, y, z] + Pi.single 2 1 - Pi.single 0 1 = ![x - 1, y, z + 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> rfl
  simp only [arrowCount_triangle hx hy hz]
  rw [vertexCoordinate_mk, vertexXRatio, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2,
    prod_zpow_ite_sub]
  · rw [Finset.prod_insert, Finset.prod_pair, Finset.prod_insert, Finset.prod_pair]
    · ring
    all_goals simp [funext_iff, Fin.forall_fin_succ]
  · intro j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.Nat.mem_antidiagonalTuple]
    rintro (rfl | rfl | rfl) <;> simp [Fin.sum_univ_three] <;> omega
  · intro j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.Nat.mem_antidiagonalTuple]
    rintro (rfl | rfl | rfl) <;> simp [Fin.sum_univ_three] <;> omega
  · simp [funext_iff, Fin.forall_fin_succ]
    omega

/-- **The edge function** of four flags is the product (9.4) for a point on the diagonal of a
quadrilateral. -/
theorem edgeCoordinate_eq_prod (g : Fin 4 → GL (Fin m) K) {a : ℕ} (ha : 0 < a) (ham : a < m) :
    edgeCoordinate (fun i => (g i : Flag K m)) a =
      ∏ j ∈ Finset.Nat.antidiagonalTuple 4 m,
        wedgeMinor (colFrames g) j ^
          arrowCount ![![0, 1, 2], ![0, 2, 3]] ![a, 0, m - a, 0] j := by
  simp only [arrowCount_quadrilateral ha (Nat.sub_pos_of_lt ham)]
  rw [edgeCoordinate_mk, edgeXRatio, prod_zpow_ite_sub, Finset.prod_pair, Finset.prod_pair]
  · simp [funext_iff, Fin.forall_fin_succ]
  · simp [funext_iff, Fin.forall_fin_succ]
  · intro j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.Nat.mem_antidiagonalTuple]
    rintro (rfl | rfl) <;> simp [Fin.sum_univ_four] <;> omega
  · intro j
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.Nat.mem_antidiagonalTuple]
    rintro (rfl | rfl) <;> simp [Fin.sum_univ_four] <;> omega
  · simp [funext_iff, Fin.forall_fin_succ]
    omega

end Checks
