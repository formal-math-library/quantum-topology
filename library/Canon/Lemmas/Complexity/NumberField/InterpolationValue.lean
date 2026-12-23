import Canon.Lemmas.Complexity.NumberField.Interpolation

/-!
# The value of a polynomial recovered by interpolation, in a larger field

Let `K` and `L` be fields with finite bases `b` and `b'` over `ℚ`, and let `ψ` be a homomorphism
from `K` to `L`. Let the powers of each of the fixed elements `Y 0, …, Y (r - 1)` of `K` be
pairwise different. Suppose that for each parameter `a` the values of a polynomial `p` in `r`
variables over `L`, of degree at most `D i a` in the `i`-th variable, at the images of the
points `(Y i ^ k i)` of the grid `k i ≤ D i a` are known up to factors `c a k` of `K` computed
in polynomial time: the image of `c a k * V k` is the value at the point of `k`. Then the value
of `p` at a fixed point `τ` of `L` is a function, computed in polynomial time in the basis
`b'`, of `a` and the words that write the elements `V k` of `K` by their coordinates in the
basis `b`, listed in the order of `Complexity.gridPoints`
(`Complexity.exists_fieldPolyTime_eval_of_mvPolynomial`). The nodes, the factors and the
elements `V k` are in `K`; the polynomial, the point `τ` and the value are in `L`.

On the way:

* `Complexity.FieldPolyTime.map`: a function computed in polynomial time in `K`, followed by
  `ψ`, is computed in polynomial time in `L`.
* `Complexity.exists_fieldPolyTime_read`: the image under `ψ` of an element of `K` is computed
  in polynomial time from the word that writes the element by its coordinates.
-/

namespace Complexity

open PCode Computability JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

variable {n n' : ℕ} {K : Type*} [Field K] [Algebra ℚ K] {L : Type*} [Field L] [Algebra ℚ L]
  {α : Type} [PCode α]

/-- The sum, over a fixed finite set, of functions into a number field computed in polynomial
time. -/
theorem FieldPolyTime.finsetSum {b : Module.Basis (Fin n) ℚ K} {ι : Type*} (s : Finset ι)
    {f : ι → α → K} (hf : ∀ i ∈ s, FieldPolyTime b (f i)) :
    FieldPolyTime b fun a => ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (FieldPolyTime.const b 0).congr fun a => Finset.sum_empty.symm
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr
        fun a => (Finset.sum_insert (f := fun j => f j a) hi).symm

/-- **From a field to a larger one.** A function into `K` computed in polynomial time,
followed by a homomorphism from `K` to a field `L` with a finite basis over `ℚ`, is computed in
polynomial time. -/
theorem FieldPolyTime.map {b : Module.Basis (Fin n) ℚ K} (ψ : K →+* L)
    (b' : Module.Basis (Fin n') ℚ L) {f : α → K} (hf : FieldPolyTime b f) :
    FieldPolyTime b' fun a => ψ (f a) := by
  obtain ⟨c, hc, hc'⟩ := hf
  have hvec : ∀ v : α → IntVec n, PolyTime v →
      FieldPolyTime b' fun a => ψ (IntVec.val b (v a)) := by
    intro v hv
    have h : ∀ i : Fin n, FieldPolyTime b' fun a =>
        (((v a i).1 : L) - ((v a i).2 : L)) * ψ (b i) := fun i =>
      ((FieldPolyTime.natCast b' (k := fun a => (v a i).1)
          (PolyTime.fst'.comp ((polyTime_apply i).comp hv))).sub
        (FieldPolyTime.natCast b' (k := fun a => (v a i).2)
          (PolyTime.snd'.comp ((polyTime_apply i).comp hv)))).mul
        (FieldPolyTime.const b' (ψ (b i)))
    refine (FieldPolyTime.finsetSum Finset.univ fun i _ => h i).congr fun a => ?_
    simp only [IntVec.val, map_sum, map_mul, map_sub, map_natCast]
  refine ((hvec (fun a => (c a).1) (PolyTime.fst'.comp hc)).div
    (hvec (fun a => (c a).2) (PolyTime.snd'.comp hc))).congr fun a => ?_
  rw [← (hc' a).2, Frac.val, map_div₀]

/-- **Reading an element into a larger field.** For a homomorphism `ψ` from `K` to `L`, some
function computed in polynomial time in a basis of `L` gives `ψ v` on the word that writes `v`
by its coordinates in the basis `b` of `K`. -/
theorem exists_fieldPolyTime_read (b : Module.Basis (Fin n) ℚ K) (ψ : K →+* L)
    (b' : Module.Basis (Fin n') ℚ L) :
    ∃ R : List Γ' → L, FieldPolyTime b' R ∧ ∀ v : K, R (coordinateCode b v) = ψ v := by
  refine ⟨fun w => ∑ i : Fin n, (bif coordNeg (intPairs w) i then (-1 : L) else 1) *
    ((coordNum (intPairs w) i : L) / (coordDen (intPairs w) i : L)) * ψ (b i), ?_, fun v => ?_⟩
  · refine FieldPolyTime.finsetSum Finset.univ fun i _ => ?_
    exact ((FieldPolyTime.cond ((polyTime_coordNeg (i : ℕ)).comp polyTime_intPairs)
      (FieldPolyTime.const b' (-1)) (FieldPolyTime.const b' 1)).mul
      ((FieldPolyTime.natCast b' ((polyTime_coordNum (i : ℕ)).comp polyTime_intPairs)).div
        (FieldPolyTime.natCast b' ((polyTime_coordDen (i : ℕ)).comp polyTime_intPairs)))).mul
      (FieldPolyTime.const b' (ψ (b i)))
  · have hL : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
    have hsum : ψ v = ∑ i, ((b.repr v i : ℚ) : L) * ψ (b i) := by
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_rat_smul, Algebra.smul_def, eq_ratCast]
    rw [hsum]
    beta_reduce
    rw [intPairs_coordinateCode]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordNeg_coordList, coordNum_coordList, coordDen_coordList]
    congr 1
    set q : ℚ := b.repr v i with hq
    have hcast : (q : L) = (q.num : L) / (q.den : L) := Rat.cast_def q
    rw [hcast]
    by_cases hneg : q.num < 0
    · have habs : ((q.num.natAbs : ℕ) : L) = -(q.num : L) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hneg.le, Int.cast_neg]
      rw [decide_eq_true hneg, cond_true, habs]
      ring
    · have habs : ((q.num.natAbs : ℕ) : L) = (q.num : L) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.1 hneg)]
      rw [decide_eq_false hneg, cond_false, habs]
      ring

/-- **The value of a polynomial from its values on a grid of powers, in polynomial time.** For
fixed elements `Y i` of `K` with pairwise different powers, a fixed point `τ` of a field `L`
that receives `K` by `ψ`, sides `D i a` computed in unary and factors `c a k` computed in
polynomial time, some function `F` into `L` computed in polynomial time has this property: if
a polynomial `p` over `L`, of degree at most `D i a` in the `i`-th variable, has the image of
`c a k * V k` as value at the image of each point `(Y i ^ k i)` of the grid, then `F` gives
the value of `p` at `τ` on `a` and the words that write the `V k` along the grid. -/
theorem exists_fieldPolyTime_eval_of_mvPolynomial (b : Module.Basis (Fin n) ℚ K) (ψ : K →+* L)
    (b' : Module.Basis (Fin n') ℚ L) {r : ℕ} {Y : Fin r → K}
    (hY : ∀ i, ∀ j k : ℕ, Y i ^ j = Y i ^ k → j = k) (τ : Fin r → L) {D : Fin r → α → ℕ}
    (hD : ∀ i, PolyTime fun a => List.replicate (D i a) ()) {c : α → (Fin r → ℕ) → K}
    (hc : FieldPolyTime b fun p : α × (Fin r → ℕ) => c p.1 p.2) :
    ∃ F : α × List (List Γ') → L, FieldPolyTime b' F ∧
      ∀ (a : α) (V : (Fin r → ℕ) → K) (p : MvPolynomial (Fin r) L),
        (∀ i, p.degreeOf i ≤ D i a) →
        (∀ k, (∀ i, k i ≤ D i a) →
          ψ (c a k * V k) = MvPolynomial.eval (fun i => ψ (Y i) ^ k i) p) →
        F (a, (gridPoints fun i => D i a).map fun k => coordinateCode b (V k)) =
          MvPolynomial.eval τ p := by
  obtain ⟨R, hR, hR'⟩ := exists_fieldPolyTime_read b ψ b'
  -- one term of the combination, from the parameter, a point of the grid and a word
  have hterm : FieldPolyTime b' fun q : (α × List (List Γ')) × (Fin r → ℕ) × List Γ' =>
      (∏ i, lagrangeWeight (ψ (Y i)) (τ i) (D i q.1.1) (min (q.2.1 i) (D i q.1.1))) *
        ψ (c q.1.1 q.2.1) * R q.2.2 := by
    refine ((FieldPolyTime.finsetProd Finset.univ fun i _ => ?_).mul ?_).mul ?_
    · exact FieldPolyTime.lagrangeWeight b' (ψ (Y i)) (τ i)
        (D := fun q : (α × List (List Γ')) × (Fin r → ℕ) × List Γ' => D i q.1.1)
        (k := fun q => q.2.1 i) ((hD i).comp (PolyTime.fst'.comp PolyTime.fst'))
        ((polyTime_apply i).comp (PolyTime.fst'.comp PolyTime.snd'))
    · exact (hc.map ψ b').comp (g := fun q : (α × List (List Γ')) × (Fin r → ℕ) × List Γ' =>
        (q.1.1, q.2.1))
        ((PolyTime.fst'.comp PolyTime.fst').prodMk (PolyTime.fst'.comp PolyTime.snd'))
    · exact hR.comp (PolyTime.snd'.comp PolyTime.snd')
  have hlist : PolyTime fun x : α × List (List Γ') =>
      List.zip (gridPoints fun i => D i x.1) x.2 :=
    PolyTime.zip ((PolyTime.gridPoints hD).comp PolyTime.fst') PolyTime.snd'
  refine ⟨fun x => ((List.zip (gridPoints fun i => D i x.1) x.2).map fun kw =>
    (∏ i, lagrangeWeight (ψ (Y i)) (τ i) (D i x.1) (min (kw.1 i) (D i x.1))) *
      ψ (c x.1 kw.1) * R kw.2).sum,
    (FieldListPolyTime.map (g := fun (x : α × List (List Γ')) (kw : (Fin r → ℕ) × List Γ') =>
      (∏ i, lagrangeWeight (ψ (Y i)) (τ i) (D i x.1) (min (kw.1 i) (D i x.1))) *
        ψ (c x.1 kw.1) * R kw.2) hterm hlist).sum, fun a V p hp hV => ?_⟩
  have hzip : List.zip (gridPoints fun i => D i a)
      ((gridPoints fun i => D i a).map fun k => coordinateCode b (V k)) =
      (gridPoints fun i => D i a).map fun k => (k, coordinateCode b (V k)) := by
    have h := List.zip_map' (f := fun k : Fin r → ℕ => k)
      (g := fun k => coordinateCode b (V k)) (l := gridPoints fun i => D i a)
    rwa [List.map_id'] at h
  change ((List.zip (gridPoints fun i => D i a)
    ((gridPoints fun i => D i a).map fun k => coordinateCode b (V k))).map fun kw =>
    (∏ i, lagrangeWeight (ψ (Y i)) (τ i) (D i a) (min (kw.1 i) (D i a))) *
      ψ (c a kw.1) * R kw.2).sum = _
  rw [hzip, List.map_map, sum_map_gridPoints,
    ← sum_prod_lagrangeWeight_mul_eval (fun i => eq_of_map_pow_eq ψ (hY i)) τ hp]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : ∀ i, k i ≤ D i a := fun i =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk i))
  rw [Function.comp_apply, hR', mul_assoc, ← map_mul, hV k hk']
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [min_eq_left (hk' i)]

end Complexity
