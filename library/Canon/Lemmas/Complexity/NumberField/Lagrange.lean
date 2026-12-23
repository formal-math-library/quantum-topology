import Canon.Lemmas.Complexity.NumberField.Computable
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Lagrange

/-!
# Lagrange interpolation at the powers of a number, in polynomial time

Let `Y` be an element of a field whose powers are pairwise different. A polynomial of degree at
most `D` is determined by its values at `1, Y, …, Y ^ D`, and its value at any point `τ` is the
combination of these values with the weights `Complexity.lagrangeWeight Y τ D k`
(`Complexity.sum_eval_mul_lagrangeWeight`). The same holds in several variables, on the grid of
the points `(Y 0 ^ k 0, …, Y (r - 1) ^ k (r - 1))` with `k i ≤ D i`, for a polynomial of degree
at most `D i` in the `i`-th variable (`Complexity.sum_prod_lagrangeWeight_mul_eval`).

In a field with a finite basis over `ℚ` the weights are computed in polynomial time from `D` in
unary (`Complexity.FieldPolyTime.lagrangeWeight`), and the points of the grid are listed in
polynomial time (`Complexity.gridPoints`, `Complexity.PolyTime.gridPoints`).
-/

namespace Complexity

open PCode

section Identity

variable {K : Type*} [Field K]

/-- The weight of the value at `Y ^ k` in the Lagrange interpolation at the point `τ` from the
nodes `1, Y, …, Y ^ D`. -/
def lagrangeWeight (Y τ : K) (D k : ℕ) : K :=
  ∏ j ∈ (Finset.range (D + 1)).erase k, (τ - Y ^ j) / (Y ^ k - Y ^ j)

/-- A homomorphism of fields sends the Lagrange weights to the Lagrange weights. -/
theorem map_lagrangeWeight {L : Type*} [Field L] (φ : K →+* L) (Y τ : K) (D k : ℕ) :
    φ (lagrangeWeight Y τ D k) = lagrangeWeight (φ Y) (φ τ) D k := by
  simp only [lagrangeWeight, map_prod, map_div₀, map_sub, map_pow]

/-- The powers of the image of `Y` under a homomorphism of fields are pairwise different when
those of `Y` are. -/
theorem eq_of_map_pow_eq {L : Type*} [Field L] (φ : K →+* L) {Y : K}
    (hY : ∀ j k : ℕ, Y ^ j = Y ^ k → j = k) (j k : ℕ) (h : φ Y ^ j = φ Y ^ k) : j = k :=
  hY j k (φ.injective (by rw [map_pow, map_pow, h]))

/-- **Lagrange interpolation at the powers of a number.** If the powers of `Y` are pairwise
different, the value at `τ` of a polynomial of degree at most `D` is the combination of its
values at `1, Y, …, Y ^ D` with the Lagrange weights. -/
theorem sum_eval_mul_lagrangeWeight {Y : K} (hY : ∀ j k : ℕ, Y ^ j = Y ^ k → j = k) (τ : K)
    {D : ℕ} {P : Polynomial K} (hP : P.natDegree ≤ D) :
    ∑ k ∈ Finset.range (D + 1), P.eval (Y ^ k) * lagrangeWeight Y τ D k = P.eval τ := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => Y ^ j) (Finset.range (D + 1) : Set ℕ) :=
    fun j _ k _ h => hY j k h
  have hdeg : P.degree < (Finset.range (D + 1)).card := by
    rw [Finset.card_range]
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  conv_rhs => rw [Lagrange.eq_interpolate hinj hdeg]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
    lagrangeWeight]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, div_eq_inv_mul]

/-- **Lagrange interpolation on a grid of powers.** If the powers of each `Y i` are pairwise
different, the value at `τ` of a polynomial in `r` variables of degree at most `D i` in the
`i`-th variable is the combination of its values at the points `(Y i ^ k i)`, `k i ≤ D i`, with
the products of the Lagrange weights. -/
theorem sum_prod_lagrangeWeight_mul_eval {r : ℕ} {Y : Fin r → K}
    (hY : ∀ i, ∀ j k : ℕ, Y i ^ j = Y i ^ k → j = k) (τ : Fin r → K) {D : Fin r → ℕ}
    {p : MvPolynomial (Fin r) K} (hp : ∀ i, p.degreeOf i ≤ D i) :
    ∑ k ∈ Fintype.piFinset fun i => Finset.range (D i + 1),
        (∏ i, lagrangeWeight (Y i) (τ i) (D i) (k i)) *
          MvPolynomial.eval (fun i => Y i ^ k i) p =
      MvPolynomial.eval τ p := by
  have h₁ : ∀ k : Fin r → ℕ, (∏ i, lagrangeWeight (Y i) (τ i) (D i) (k i)) *
      MvPolynomial.eval (fun i => Y i ^ k i) p =
      ∑ d ∈ p.support, p.coeff d *
        ∏ i, ((Y i ^ k i) ^ d i * lagrangeWeight (Y i) (τ i) (D i) (k i)) := by
    intro k
    rw [MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun k _ => h₁ k, Finset.sum_comm, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.prod_univ_sum (fun i => Finset.range (D i + 1))
    (fun i j => (Y i ^ j) ^ d i * lagrangeWeight (Y i) (τ i) (D i) j)]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h₂ : ((Polynomial.X : Polynomial K) ^ d i).natDegree ≤ D i := by
    rw [Polynomial.natDegree_X_pow]
    exact (MvPolynomial.monomial_le_degreeOf i hd).trans (hp i)
  have h₃ := sum_eval_mul_lagrangeWeight (hY i) (τ i) h₂
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h₃
  exact h₃

end Identity

/-! ### The points of a grid -/

/-- The list of the points `k` with `k i ≤ D i` for all `i`, in lexicographic order. -/
def gridPoints : {r : ℕ} → (Fin r → ℕ) → List (Fin r → ℕ)
  | 0, _ => [fun i => i.elim0]
  | _ + 1, D => (List.range (D 0 + 1)).flatMap fun k => (gridPoints (Fin.tail D)).map (Fin.cons k)

/-- The points of the grid are the points below `D` at every place. -/
theorem mem_gridPoints {r : ℕ} {D k : Fin r → ℕ} : k ∈ gridPoints D ↔ ∀ i, k i ≤ D i := by
  induction r with
  | zero =>
    rw [gridPoints, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | succ r ih =>
    rw [gridPoints, List.mem_flatMap]
    constructor
    · rintro ⟨j, hj, hk⟩
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hk
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [Fin.cons_zero]
        exact Nat.lt_succ_iff.1 (List.mem_range.1 hj)
      · rw [Fin.cons_succ]
        exact ih.1 hk' i
    · intro h
      refine ⟨k 0, List.mem_range.2 (Nat.lt_succ_of_le (h 0)), List.mem_map.2
        ⟨Fin.tail k, ih.2 fun i => h i.succ, Fin.cons_self_tail k⟩⟩

/-- The list of the points of a grid has no repetition. -/
theorem nodup_gridPoints {r : ℕ} (D : Fin r → ℕ) : (gridPoints D).Nodup := by
  induction r with
  | zero => exact List.nodup_singleton _
  | succ r ih =>
    rw [gridPoints, List.nodup_flatMap]
    refine ⟨fun j _ => (ih (Fin.tail D)).map (Fin.cons_right_injective (α := fun _ => ℕ) j), ?_⟩
    refine List.Nodup.pairwise_of_forall_ne List.nodup_range fun j _ j' _ hjj' => ?_
    rw [Function.onFun, List.disjoint_left]
    intro k hk hk'
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
    obtain ⟨x', -, hx'⟩ := List.mem_map.1 hk'
    have := congrFun hx' 0
    rw [Fin.cons_zero, Fin.cons_zero] at this
    exact hjj' this.symm

/-- The sum of a function over the points of a grid, as a sum over the list of the points. -/
theorem sum_map_gridPoints {M : Type*} [AddCommMonoid M] {r : ℕ} (D : Fin r → ℕ)
    (f : (Fin r → ℕ) → M) :
    ((gridPoints D).map f).sum = ∑ k ∈ Fintype.piFinset fun i => Finset.range (D i + 1), f k := by
  classical
  rw [← List.sum_toFinset f (nodup_gridPoints D)]
  refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
  rw [List.mem_toFinset, mem_gridPoints, Fintype.mem_piFinset]
  exact forall_congr' fun i => by rw [Finset.mem_range, Nat.lt_succ_iff]

variable {α : Type} [PCode α]

/-- The list of the points of a grid is computed in polynomial time from its sides in unary. -/
theorem PolyTime.gridPoints {r : ℕ} {D : Fin r → α → ℕ}
    (hD : ∀ i, PolyTime fun a => List.replicate (D i a) ()) :
    PolyTime fun a => Complexity.gridPoints fun i => D i a := by
  induction r with
  | zero => exact polyTime_const _
  | succ r ih =>
    have h₀ : PolyTime fun a => List.replicate (D 0 a + 1) () :=
      ((polyTime_const ()).cons (hD 0)).congr fun a => rfl
    have hcons : PolyTime fun q : (α × ℕ) × (Fin r → ℕ) =>
        (Fin.cons q.1.2 q.2 : Fin (r + 1) → ℕ) := by
      refine PolyTime.pi fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        fun_prop
      · simp only [Fin.cons_succ]
        fun_prop
    have htail : PolyTime fun p : α × ℕ => Complexity.gridPoints fun i : Fin r => D i.succ p.1 :=
      (ih fun i => hD i.succ).comp PolyTime.fst'
    have hinner : PolyTime fun p : α × ℕ =>
        (Complexity.gridPoints fun i : Fin r => D i.succ p.1).map
          (Fin.cons p.2 : _ → Fin (r + 1) → ℕ) :=
      PolyTime.map (g := fun (p : α × ℕ) x => (Fin.cons p.2 x : Fin (r + 1) → ℕ)) hcons htail
    exact PolyTime.flatMap (g := fun a k => (Complexity.gridPoints fun i : Fin r => D i.succ a).map
      (Fin.cons k : _ → Fin (r + 1) → ℕ)) hinner (PolyTime.listRange h₀)

/-! ### The weights in polynomial time -/

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The product, over a fixed finite set, of functions into a number field computed in
polynomial time. -/
theorem FieldPolyTime.finsetProd {b : Module.Basis (Fin n) ℚ K} {ι : Type*} (s : Finset ι)
    {f : ι → α → K} (hf : ∀ i ∈ s, FieldPolyTime b (f i)) :
    FieldPolyTime b fun a => ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (FieldPolyTime.const b 1).congr fun a => Finset.prod_empty.symm
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr
        fun a => (Finset.prod_insert (f := fun j => f j a) hi).symm

/-- **The Lagrange weights in polynomial time.** For fixed `Y` and `τ`, the weight of the node
`Y ^ k` among the nodes `1, Y, …, Y ^ D` is computed in polynomial time from `D` in unary and
`k`; a number `k` above `D` is read as `D`. -/
theorem FieldPolyTime.lagrangeWeight (b : Module.Basis (Fin n) ℚ K) (Y τ : K) {D k : α → ℕ}
    (hD : PolyTime fun a => List.replicate (D a) ()) (hk : PolyTime k) :
    FieldPolyTime b fun a => lagrangeWeight Y τ (D a) (min (k a) (D a)) := by
  classical
  have h₀ : PolyTime fun a => List.replicate (D a + 1) () :=
    ((polyTime_const ()).cons hD).congr fun a => rfl
  have hk' : PolyTime fun a => min (k a) (D a) := PolyTime.of_unary (hk.unaryMin hD)
  have hl : PolyTime fun a =>
      (List.range (D a + 1)).filter fun j => decide (j ≠ min (k a) (D a)) := by
    refine PolyTime.filter (p := fun a j => decide (j ≠ min (k a) (D a))) ?_
      (PolyTime.listRange h₀)
    have e : PolyTime fun p : α × ℕ => !decide (p.2 = min (k p.1) (D p.1)) :=
      (PolyTime.natEq PolyTime.snd' (hk'.comp PolyTime.fst')).bnot
    exact e.congr fun p => by simp
  have hg : FieldPolyTime b fun p : α × ℕ =>
      (τ - Y ^ min p.2 (D p.1)) / (Y ^ min (k p.1) (D p.1) - Y ^ min p.2 (D p.1)) := by
    have hD' : PolyTime fun p : α × ℕ => List.replicate (D p.1) () := hD.comp PolyTime.fst'
    have e₁ : FieldPolyTime b fun p : α × ℕ => Y ^ min p.2 (D p.1) :=
      (FieldPolyTime.const b Y).pow_min PolyTime.snd' hD'
    have e₂ : FieldPolyTime b fun p : α × ℕ => Y ^ min (k p.1) (D p.1) :=
      (FieldPolyTime.const b Y).pow_min (hk.comp PolyTime.fst') hD'
    exact ((FieldPolyTime.const b τ).sub e₁).div (e₂.sub e₁)
  refine (FieldListPolyTime.map (g := fun a j =>
    (τ - Y ^ min j (D a)) / (Y ^ min (k a) (D a) - Y ^ min j (D a))) hg hl).prod.congr fun a => ?_
  have hmap : ((List.range (D a + 1)).filter fun j => decide (j ≠ min (k a) (D a))).map
      (fun j => (τ - Y ^ min j (D a)) / (Y ^ min (k a) (D a) - Y ^ min j (D a))) =
      ((List.range (D a + 1)).filter fun j => decide (j ≠ min (k a) (D a))).map
        fun j => (τ - Y ^ j) / (Y ^ min (k a) (D a) - Y ^ j) := by
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 (List.mem_filter.1 hj).1
    rw [min_eq_left (Nat.lt_succ_iff.1 hj')]
  rw [hmap, ← List.prod_toFinset _ (List.nodup_range.filter _), Complexity.lagrangeWeight]
  refine Finset.prod_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  simp [Finset.mem_erase, and_comm]

end Complexity
