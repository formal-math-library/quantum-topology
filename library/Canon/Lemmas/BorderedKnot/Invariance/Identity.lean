/-
The bimodule of a slice in which nothing happens.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstZigzag
import Canon.Lemmas.BorderedKnot.Invariance.ShortBox

/-!
# The straight bimodule

A slice without crossings and extrema gives the bimodule with one generator for each state, which
returns its one input.  Below a type D structure it changes nothing.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.straight`: the bimodule.

## Main results

* `BorderedKnot.straight_box`: below a type D structure it changes only names.
-/

namespace BorderedKnot

open SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ}

/-- The bimodule with one generator for each state, which returns its one input. -/
noncomputable abbrev straight (m k : ℕ) (S : Finset ℕ) : DAOperations m k S m k S where
  Gen := IdemState m k
  fintype := inferInstance
  left x := x
  right x := x
  maslov _ := 0
  alexander _ := 0
  op x as y :=
    match as with
    | [a] => if a.left = x ∧ a.right = y then basisElem a else 0
    | _ => 0

/-- The operation with one input. -/
theorem straight_op_single (x y : IdemState m k) (a : PureElement m k S) :
    (straight m k S).op x [a] y = if a.left = x ∧ a.right = y then basisElem a else 0 :=
  rfl

/-- Only lists of one input act. -/
theorem straight_op_of_length {as : List (PureElement m k S)} (h : as.length ≠ 1)
    (x y : IdemState m k) : (straight m k S).op x as y = 0 := by
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rfl
  · simp at h
  · rfl

/-- A term of an operation is the one input. -/
theorem straight_coeff {x y : IdemState m k} {as : List (PureElement m k S)}
    {b : PureElement m k S} (h : coeff ((straight m k S).op x as y) b ≠ 0) :
    as = [b] ∧ b.left = x ∧ b.right = y := by
  rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
  · exact absurd rfl h
  · rw [straight_op_single] at h
    split_ifs at h with hc
    · obtain rfl : b = a := by
        by_contra hne
        exact h (Finsupp.single_eq_of_ne hne)
      exact ⟨rfl, hc⟩
    · exact absurd rfl h
  · exact absurd rfl h

/-- The structure equation: the algebra is associative and its differential a derivation. -/
theorem straight_structure_eq (x : IdemState m k) (as : List (PureElement m k S))
    (y : IdemState m k) : (straight m k S).relation x as y = 0 := by
  have h0 : ∀ (z w : IdemState m k) (l : List (PureElement m k S)), l.length ≠ 1 →
      (straight m k S).op z l w = 0 := fun z w l hl => straight_op_of_length hl z w
  have hext : ∀ (e : SliceAlgebra m k S),
      (∀ p, coeff e p ≠ 0 → p.left = x ∧ p.right = y) →
        extend (fun b => (straight m k S).op x [b] y) e = e := fun e he => by
    refine toFinsupp.injective ?_
    rw [toFinsupp_extend, Coefficients.spread_congr (g := fun p => Finsupp.single p 1)
      fun p hp => ?_]
    · simp [Coefficients.spread, Finsupp.linearCombination_apply]
    · rw [straight_op_single, if_pos (he p (Finsupp.mem_support_iff.1 hp)), toFinsupp_basisElem]
  have hext0 : ∀ (e : SliceAlgebra m k S),
      (∀ p, coeff e p ≠ 0 → ¬ (p.left = x ∧ p.right = y)) →
        extend (fun b => (straight m k S).op x [b] y) e = 0 := fun e he => by
    refine toFinsupp.injective ?_
    rw [toFinsupp_extend, map_zero]
    exact Coefficients.spread_eq_zero fun p hp => by
      rw [straight_op_single, if_neg (he p (Finsupp.mem_support_iff.1 hp)), map_zero]
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · rw [relation_nil, h0 _ _ _ (by simp), map_zero, zero_add]
    exact Finset.sum_eq_zero fun z _ => by rw [h0 _ _ _ (by simp), zero_mul]
  · rw [relation_single, straight_op_single]
    rw [Finset.sum_eq_zero fun z _ => by rw [h0 _ _ [] (by simp), zero_mul],
      Finset.sum_eq_zero fun z _ => by rw [h0 z _ [] (by simp), mul_zero], add_zero, add_zero]
    have hd : ∀ p, coeff (differential (basisElem a)) p ≠ 0 →
        p.left = a.left ∧ p.right = a.right := fun p hp => by
      rw [coeff_eq, differential_basisElem, map_sum, Finsupp.finsetSum_apply] at hp
      obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
      have := eq_some_of_coeff_ne_zero (o := PureElement.deriv j a) (b := p) hj
      unfold PureElement.deriv at this
      split_ifs at this
      obtain ⟨e1, e2, -⟩ := PureElement.eq_of_ofData this
      exact ⟨e1, e2⟩
    by_cases hc : a.left = x ∧ a.right = y
    · rw [if_pos hc, hext _ fun p hp => ⟨(hd p hp).1.trans hc.1, (hd p hp).2.trans hc.2⟩,
        ZModModule.add_self]
    · rw [if_neg hc, map_zero, zero_add, hext0 _ fun p hp e =>
        hc ⟨(hd p hp).1.symm.trans e.1, (hd p hp).2.symm.trans e.2⟩]
  · rw [relation_pair, h0 _ _ _ (by simp), map_zero, zero_add]
    have hp : ∀ p, coeff (basisElem a * basisElem b) p ≠ 0 →
        p.left = a.left ∧ p.right = b.right ∧ a.right = b.left := fun p hp => by
      rw [mul_def, mulHom_basisElem] at hp
      obtain ⟨h1, -, h3, h4, -⟩ := PureElement.of_mul_eq_some (eq_some_of_coeff_ne_zero hp)
      exact ⟨h3, h4, h1⟩
    have hz : ∀ f : PureElement m k S → SliceAlgebra m k S, (∀ p, f p = 0) →
        ∀ v, extend f v = 0 := fun f hf v => by
      induction v using SliceAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single p r => simp [hf]
    rw [hz _ (fun u => h0 _ _ _ (by simp)), hz _ (fun u => h0 _ _ _ (by simp)), add_zero, zero_add,
      Finset.sum_eq_zero fun z _ => by rw [h0 _ _ [] (by simp), zero_mul],
      zero_add, add_zero]
    by_cases hx : a.left = x ∧ b.right = y
    · rw [hext _ fun p hpp => ⟨(hp p hpp).1.trans hx.1, (hp p hpp).2.1.trans hx.2⟩,
        Finset.sum_eq_single a.right (fun z _ hz => ?_) (by simp), straight_op_single,
        straight_op_single, if_pos ⟨hx.1, rfl⟩]
      · by_cases hab : b.left = a.right
        · rw [if_pos ⟨hab, hx.2⟩, ZModModule.add_self]
        · rw [if_neg fun h => hab h.1, mul_zero, add_zero, mul_def, mulHom_basisElem,
            PureElement.mul, if_neg fun h => hab h.1.symm]
          rfl
      · rw [straight_op_single, if_neg fun h => hz h.2.symm, zero_mul]
    · rw [hext0 _ fun p hpp e => hx ⟨(hp p hpp).1.symm.trans e.1, (hp p hpp).2.1.symm.trans e.2⟩,
        zero_add]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [straight_op_single, straight_op_single]
      by_cases h1 : a.left = x ∧ a.right = z
      · rw [if_neg (c := b.left = z ∧ b.right = y) fun h => hx ⟨h1.1, h.2⟩, mul_zero]
      · rw [if_neg h1, zero_mul]
  · exact (straight m k S).relation_eq_zero_of_long 2 (fun u l v hl => h0 u v l (by omega))
      x _ y (by simp) (by simp)

/-- The straight bimodule is a type DA bimodule. -/
theorem straight_isDABimodule : (straight m k S).IsDABimodule where
  outgoing x as y b hb := (straight_coeff hb).2
  incoming x as y h := by
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero h
    obtain ⟨rfl, e1, e2⟩ := straight_coeff hb
    exact ⟨e1, e2⟩
  unit_self x := by
    show (if _ then _ else _) = _
    rw [if_pos ⟨rfl, rfl⟩]
  unit_other x y h := by
    show (if _ then _ else _) = _
    rw [if_neg fun e => h e.2]
  unit_among x as y h _ := straight_op_of_length (by omega) x y
  maslov_op x as y b hb := by
    obtain ⟨rfl, -⟩ := straight_coeff hb
    simp
  alexander_op x as y b hb := by
    obtain ⟨rfl, -⟩ := straight_coeff hb
    simp
  structure_eq := straight_structure_eq

/-- The straight bimodule is graded by the straight arcs. -/
theorem straight_isGradedBy : (straight m k S).IsGradedBy Sum.swap :=
  ⟨isOrientedMatching_swap m S, straight_isDABimodule.maslov_op, fun _ _ => 0,
    fun _ _ _ => rfl, fun _ => by simp, fun _ _ _ _ hb => swap_balance fun t _ => by
      obtain ⟨rfl, -⟩ := straight_coeff hb
      simp [inputWeight]⟩

/-- Below a type D structure the straight bimodule changes only names. -/
theorem straight_box {m' k' : ℕ} {S' : Finset ℕ} {A : DAOperations m k S m' k' S'}
    (hA : A.IsDABimodule) : IsRelabelledTo ((straight m k S).box A) A := by
  refine ⟨⟨fun p => p.1.2, fun g => ⟨(A.left g, g), rfl⟩,
    fun ⟨⟨x, g⟩, (h : x = A.left g)⟩ => Subtype.ext (Prod.ext h.symm rfl), fun _ => rfl⟩,
    ⟨fun p => p.2.symm, fun _ => rfl, fun p => (zero_add _).symm, fun p => (zero_add _).symm,
      fun p as q => ?_⟩⟩
  obtain ⟨⟨x, g⟩, (hx : x = A.left g)⟩ := p
  obtain ⟨⟨y, g'⟩, (hy : y = A.left g')⟩ := q
  refine ((box_op_of_length_one (X := straight m k S)
    (fun z l z' hl => straight_op_of_length (by omega) z z') ⟨(x, g), hx⟩ ⟨(y, g'), hy⟩
    as).trans ?_).symm
  show (if _ then _ else _) + _ = A.op g as g'
  rw [straight_op_of_length (as := []) (by simp), ite_self, zero_add]
  refine toFinsupp.injective ?_
  rw [toFinsupp_extend, Coefficients.spread_congr (g := fun p => Finsupp.single p 1)
    fun b hb => ?_]
  · simp [Coefficients.spread, Finsupp.linearCombination_apply]
  · obtain ⟨e1, e2⟩ := hA.outgoing g as g' b (Finsupp.mem_support_iff.1 hb)
    subst hx hy
    rw [straight_op_single, if_pos ⟨e1, e2⟩, toFinsupp_basisElem]

end BorderedKnot
