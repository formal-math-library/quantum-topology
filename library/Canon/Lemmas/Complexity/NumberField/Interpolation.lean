import Canon.Lemmas.Complexity.NumberField.Coordinate
import Canon.Lemmas.Complexity.NumberField.Lagrange

/-!
# A natural number recovered by two nested interpolations, in polynomial time

Let `K` be a field with a finite basis `b` over `ℚ`, and let `φ` be a homomorphism from `K` to
a field `L`. Let the powers of each of the fixed elements `Y 0, …, Y (r - 1)` and `Y'` of `K`
be pairwise different. Suppose that for each parameter `a` a polynomial `p` in `r` variables
over `L`, of degree at most `D i a` in the `i`-th variable, has the natural number `g` as its
value at the image of a fixed point `τ` of `K`; that its value at the image of each point
`(Y i ^ k i)` of the grid `k i ≤ D i a` is the value, at the image of a fixed element `τ'` of
`K`, of a polynomial `q k` in one variable over `L` of degree at most `D' a k`; and that the
values of `q k` at the images of the powers `Y' ^ j`, `j ≤ D' a k`, are known up to factors
`c a k j` of `K` computed in polynomial time: the image of `c a k j * V k j` is the value at
the image of `Y' ^ j`. Then `g` is computed in polynomial time from `a` and the words that
write the elements `V k j` of `K` by their coordinates, listed along the grid in the order of
`Complexity.gridPoints` and, for each point of the grid, in the order of `j`
(`Complexity.exists_polyTime_post_of_nested`). The polynomials need not have their
coefficients in `K`: only the nodes, the points `τ` and `τ'`, the factors and the values are
there.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [Field L] {α : Type}
  [PCode α]

/-- **Two nested interpolations, in polynomial time.** For fixed elements `Y i` and `Y'` of `K`
with pairwise different powers, fixed points `τ` and `τ'`, sides `D i a` and `D' a k` computed
in unary and factors `c a k j` computed in polynomial time, some function `P` computed in
polynomial time has this property. Let a polynomial `p` over a field `L` that receives `K` by
`φ`, of degree at most `D i a` in the `i`-th variable, have the natural number `g` as value at
the image of `τ`, and let its value at the image of each point `(Y i ^ k i)` of the grid be the
value at the image of `τ'` of a polynomial `q k` in one variable of degree at most `D' a k`,
whose value at the image of each power `Y' ^ j`, `j ≤ D' a k`, is the image of
`c a k j * V k j`. Then `P` gives `g` on `a` and the words that write the `V k j`, listed along
the grid, and for each point of the grid in the order of `j`. -/
theorem exists_polyTime_post_of_nested (b : Module.Basis (Fin n) ℚ K) (φ : K →+* L) {r : ℕ}
    {Y : Fin r → K} (hY : ∀ i, ∀ j k : ℕ, Y i ^ j = Y i ^ k → j = k) (τ : Fin r → K)
    {D : Fin r → α → ℕ} (hD : ∀ i, PolyTime fun a => List.replicate (D i a) ()) {Y' : K}
    (hY' : ∀ j k : ℕ, Y' ^ j = Y' ^ k → j = k) (τ' : K) {D' : α → (Fin r → ℕ) → ℕ}
    (hD' : PolyTime fun p : α × (Fin r → ℕ) => List.replicate (D' p.1 p.2) ())
    {c : α → (Fin r → ℕ) → ℕ → K}
    (hc : FieldPolyTime b fun p : α × (Fin r → ℕ) × ℕ => c p.1 p.2.1 p.2.2) :
    ∃ P : α × List (List Γ') → ℕ, PolyTime P ∧
      ∀ (a : α) (V : (Fin r → ℕ) → ℕ → K) (p : MvPolynomial (Fin r) L)
        (q : (Fin r → ℕ) → Polynomial L) (g : ℕ),
        (∀ i, p.degreeOf i ≤ D i a) →
        (∀ k, (∀ i, k i ≤ D i a) → (q k).natDegree ≤ D' a k ∧
          (q k).eval (φ τ') = MvPolynomial.eval (fun i => φ (Y i) ^ k i) p ∧
          ∀ j ≤ D' a k, φ (c a k j * V k j) = (q k).eval (φ Y' ^ j)) →
        MvPolynomial.eval (fun i => φ (τ i)) p = g →
        P (a, (gridPoints fun i => D i a).flatMap fun k =>
          (List.range (D' a k + 1)).map fun j => coordinateCode b (V k j)) = g := by
  -- the list of the pairs of a point of the grid and an inner index
  have hD'' : PolyTime fun p : α × (Fin r → ℕ) => List.replicate (D' p.1 p.2 + 1) () :=
    ((polyTime_const ()).cons hD').congr fun p => rfl
  have hL : PolyTime fun a => (gridPoints fun i => D i a).flatMap fun k =>
      (List.range (D' a k + 1)).map fun j => (k, j) := by
    refine PolyTime.flatMap (g := fun a k => (List.range (D' a k + 1)).map fun j => (k, j)) ?_
      (PolyTime.gridPoints hD)
    exact PolyTime.map (g := fun (p : α × (Fin r → ℕ)) j => (p.2, j)) (by fun_prop)
      (PolyTime.listRange hD'')
  -- the coefficients
  have hW : FieldPolyTime b fun q : α × (Fin r → ℕ) × ℕ =>
      ∏ i, lagrangeWeight (Y i) (τ i) (D i q.1) (min (q.2.1 i) (D i q.1)) :=
    FieldPolyTime.finsetProd Finset.univ fun i _ =>
      FieldPolyTime.lagrangeWeight b (Y i) (τ i) ((hD i).comp PolyTime.fst')
        ((polyTime_apply i).comp (PolyTime.fst'.comp PolyTime.snd'))
  have hw : FieldPolyTime b fun q : α × (Fin r → ℕ) × ℕ =>
      lagrangeWeight Y' τ' (D' q.1 q.2.1) (min q.2.2 (D' q.1 q.2.1)) :=
    FieldPolyTime.lagrangeWeight b Y' τ'
      (D := fun q : α × (Fin r → ℕ) × ℕ => D' q.1 q.2.1) (k := fun q => q.2.2)
      (hD'.comp (PolyTime.fst'.prodMk (PolyTime.fst'.comp PolyTime.snd')))
      (PolyTime.snd'.comp PolyTime.snd')
  have hcoef := FieldListPolyTime.map (g := fun a (kj : (Fin r → ℕ) × ℕ) =>
    (∏ i, lagrangeWeight (Y i) (τ i) (D i a) (min (kj.1 i) (D i a))) *
      lagrangeWeight Y' τ' (D' a kj.1) (min kj.2 (D' a kj.1)) * c a kj.1 kj.2)
    ((hW.mul hw).mul hc) hL
  obtain ⟨P, hP, hP'⟩ := exists_polyTime_post_of_linear b hcoef
  refine ⟨P, hP, fun a V p q g hp hq hg => ?_⟩
  have key := hP' a (((gridPoints fun i => D i a).flatMap fun k =>
    (List.range (D' a k + 1)).map fun j => (k, j)).map fun kj => V kj.1 kj.2) g ?_
  · rw [List.map_map, List.map_flatMap] at key
    simp only [List.map_map] at key
    exact key
  · refine φ.injective ?_
    rw [List.zipWith_map, List.zipWith_self, List.map_flatMap, List.flatMap_def,
      List.sum_flatten, List.map_map, sum_map_gridPoints, map_natCast, ← hg,
      ← sum_prod_lagrangeWeight_mul_eval (fun i => eq_of_map_pow_eq φ (hY i))
        (fun i => φ (τ i)) hp, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : ∀ i, k i ≤ D i a := fun i =>
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i))
    obtain ⟨hq₁, hq₂, hq₃⟩ := hq k hk'
    rw [← hq₂, ← sum_eval_mul_lagrangeWeight (eq_of_map_pow_eq φ hY') (φ τ') hq₁,
      Finset.mul_sum, Function.comp_apply, List.map_map,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ D' a k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Function.comp_apply, ← hq₃ j hj', min_eq_left hj',
      Finset.prod_congr rfl fun i _ => by rw [min_eq_left (hk' i)]]
    simp only [map_mul, map_prod, map_lagrangeWeight]
    ring

end Complexity
