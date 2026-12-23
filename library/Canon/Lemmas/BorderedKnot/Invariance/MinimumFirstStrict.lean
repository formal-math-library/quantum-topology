/-
The zigzag of a leftmost minimum with a downward first point.
-/
import Canon.Lemmas.BorderedKnot.Duality.CanonicalDD
import Canon.Lemmas.BorderedKnot.Invariance.Identity
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstSingle

/-!
# The zigzag with a downward first point

When the first point is downward there are no operations with two inputs, so the operation with
one input is multiplicative.  It returns small inputs, hence all of them, and the zigzag is the
straight bimodule up to the names of its generators.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.zigzagFirst_isRelabelledTo_straight`: the zigzag changes nothing.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {u : Bool}

/-- An element with more than a full turn at the first point has a full turn as a left factor. -/
theorem exists_mul_firstTurn (hm : 1 ≤ m) (a : PureElement m k S) (ha : 2 < a.weight 1) :
    ∃ c b : PureElement m k S, PureElement.mul c b = some a ∧ c.left = a.left ∧
      c.right = a.left ∧ c.weight = Pi.single 1 2 ∧ c.gens = ∅ ∧ b.left = a.left ∧
        b.right = a.right ∧ b.weight 1 + 2 = a.weight 1 ∧ b.gens = a.gens := by
  have hclose : Close a.left.1 a.right.1 :=
    Classical.not_not.1 fun h => a.not_vanishes (Or.inl h)
  have g := abs_le.1 (hclose.abs_gap_le 1)
  let W : ℕ → ℕ := fun t => if t = 1 then a.weight 1 - 2 else a.weight t
  let b : PureElement m k S :=
    { left := a.left
      right := a.right
      weight := W
      gens := a.gens
      min_le := fun t => by
        by_cases ht : t = 1
        · subst ht; simp only [W, if_true]; rw [abs_le]; omega
        · simp only [W, if_neg ht]; exact a.min_le t
      parity := fun t => by
        by_cases ht : t = 1
        · subst ht
          have h := a.parity 1
          simp only [W, if_true, Int.even_iff] at h ⊢
          omega
        · simp only [W, if_neg ht]; exact a.parity t
      support := fun t ht => by
        simp only [W, if_neg (show t ≠ 1 by omega)]; exact a.support t ht
      gens_subset := a.gens_subset
      not_vanishes := fun hv => a.not_vanishes (hv.imp_right
        fun ⟨i, j, h1, h2, h3, h4, h5⟩ => ⟨i, j, h1, h2, h3, h4, fun t t1 t2 => by
          obtain ⟨e, w⟩ := h5 t t1 t2
          refine ⟨e, ?_⟩
          simp only [W] at w
          split_ifs at w with ht
          · subst ht; omega
          · exact w⟩) }
  let c : PureElement m k S :=
    { left := a.left
      right := a.left
      weight := Pi.single 1 2
      gens := ∅
      min_le := fun t => by simp
      parity := fun t => by
        rcases eq_or_ne t 1 with rfl | ht <;> simp [*]
      support := fun t ht => Pi.single_eq_of_ne (by omega) _
      gens_subset := Finset.empty_subset _
      not_vanishes := fun hv => by
        rcases hv with hv | ⟨i, j, hij, hjm, hi, hj, hW⟩
        · exact hv (Close.refl _)
        have hone : ∀ t, i < t → t ≤ j → t = 1 := fun t h1 h2 => by
          have := (hW t h1 h2).2
          by_contra hne
          simp [Pi.single_eq_of_ne hne] at this
        obtain rfl : j = 1 := hone j hij le_rfl
        obtain rfl : i = 0 := by have := hone (i + 1) (by omega) (by omega); omega
        simp only [Finset.inter_self] at hi hj
        have e0 := countFrom_eq_succ_add_ind a.left.1 0
        have e0' := countFrom_eq_succ_add_ind a.right.1 0
        have e1 := countFrom_eq_succ_add_ind a.left.1 1
        have c1 := (hclose 1).1
        rw [countFrom_zero, a.left.card] at e0
        rw [countFrom_zero, a.right.card] at e0'
        simp only [ind, if_neg hi, if_neg hj, Nat.reduceAdd, add_zero] at e0 e0' e1 c1
        refine a.not_vanishes (Or.inr ⟨0, 1, one_pos, hm, fun h => hi (Finset.mem_inter.1 h).1,
          fun h => hj (Finset.mem_inter.1 h).1, fun t t1 t2 => ?_⟩)
        obtain rfl : t = 1 := by omega
        refine ⟨?_, by omega⟩
        split_ifs at e0' <;> omega }
  refine ⟨c, b, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · rw [PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
    refine PureElement.ofData_eq rfl rfl (funext fun t => ?_) (Finset.empty_union _).symm
    rcases eq_or_ne t 1 with rfl | ht
    · simp only [b, c, W, if_true, Pi.single_eq_same]; omega
    · simp [b, c, W, ht]
  · simp only [b, W, if_true]; omega

/-- A product of pure elements as an element of the algebra. -/
theorem basisElem_mul_eq {c b a : PureElement m k S} (h : PureElement.mul c b = some a) :
    basisElem c * basisElem b = basisElem a := by
  rw [mul_def, mulHom_basisElem, h]
  rfl

/-- With a downward first point every input is returned. -/
theorem zigzagFirst_single_of_downward (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (h1 : 1 ∉ S)
    (p q : (zigzagFirst m k S true).Gen) (a : PureElement m k S)
    (hl : a.left = (zigzagFirst m k S true).left p)
    (hr : a.right = (zigzagFirst m k S true).left q) :
    (zigzagFirst m k S true).op p [a] q = basisElem a := by
  induction hn : a.weight 1 using Nat.strong_induction_on generalizing a q with
  | _ n ih =>
    subst hn
    have hu : (true = true) ↔ 1 ∉ S := iff_of_true rfl h1
    have hg : ∀ b : PureElement m k S, 1 ∉ b.gens := fun b h =>
      h1 (Finset.mem_inter.1 (b.gens_subset h)).1
    rcases le_or_gt (a.weight 1) 2 with hw | hw
    · refine zigzagFirst_single hS hm hu p q a hl hr ?_
      rcases Nat.eq_or_lt_of_le hw with e | e
      · exact Or.inr (Or.inl ⟨e, hg a, Or.inr rfl⟩)
      · exact Or.inl ⟨by omega, hg a⟩
    obtain ⟨c, b, hmul, c1, c2, c3, -, b1, b2, b3, -⟩ := exists_mul_firstTurn hm a hw
    have hcb := basisElem_mul_eq hmul
    have hP := zigzagFirst_isDABimodule (k := k) hS hm hu
    have hrel := hP.structure_eq p [c, b] q
    have h2 : ∀ x y z w, (zigzagFirst m k S true).op x [z, w] y = 0 := fun x y z w =>
      zigzagFirst_op_long hS hm hu x y _ (Or.inr ⟨rfl, le_rfl⟩)
    have hz : ∀ f : PureElement m k S → SliceAlgebra m k S, (∀ s, f s = 0) →
        ∀ v, extend f v = 0 := fun f hf v => by
      induction v using SliceAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single p r => simp [hf]
    rw [relation_pair, h2, map_zero, hz _ (fun s => h2 _ _ _ _), hz _ (fun s => h2 _ _ _ _),
      hcb, extend_basisElem,
      Finset.sum_eq_zero fun z _ => by rw [zigzagFirst_op_nil hS hm hu, zero_mul],
      Finset.sum_eq_zero (f := fun z => (zigzagFirst m k S true).op p [c, b] z * _)
        fun z _ => by rw [zigzagFirst_op_nil hS hm hu, mul_zero],
      Finset.sum_eq_single p (fun z _ hzp => ?_) (by simp),
      zigzagFirst_single hS hm hu p p c (c1.trans hl) (c2.trans hl) (Or.inr (Or.inl
        ⟨by simp [c3], hg c, Or.inr rfl⟩)),
      ih _ (by omega) q b (b1.trans hl) (b2.trans hr) rfl, hcb] at hrel
    · simp only [zero_add, add_zero] at hrel
      rwa [← ZModModule.sub_eq_add, sub_eq_zero] at hrel
    · have hinc : (zigzagFirst m k S true).op p [c] z = 0 := by
        by_contra hne
        have h := (hP.incoming p [c] z hne).2
        rw [← zigzagFirst_left_eq_right] at h
        refine hzp (zigzagFirst_gen_ext ?_)
        rw [← zigzagFirst_left_eq_right, ← zigzagFirst_left_eq_right, ← h, c2, hl]
      rw [hinc, zero_mul]

/-- With a downward first point the zigzag is the straight bimodule, up to names. -/
theorem zigzagFirst_isRelabelledTo_straight (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m)
    (h1 : 1 ∉ S) : (zigzagFirst m k S true).IsRelabelledTo (straight m k S) := by
  have hu : (true = true) ↔ 1 ∉ S := iff_of_true rfl h1
  have hbij : Function.Bijective fun p : (zigzagFirst m k S true).Gen =>
      ((zigzagFirst m k S true).right p : IdemState m k) :=
    ⟨fun _ _ h => zigzagFirst_gen_ext h, zigzagFirst_exists_gen hm⟩
  refine ⟨Equiv.ofBijective _ hbij, fun p => (zigzagFirst_left_eq_right p).symm, fun _ => rfl,
    fun _ => (add_zero _).symm, fun _ => (add_zero _).symm, fun p as q => ?_⟩
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · rw [straight_op_of_length (by simp), zigzagFirst_op_nil hS hm hu]
  · show (if _ then _ else _) = _
    split_ifs with h
    · exact (zigzagFirst_single_of_downward hS hm h1 p q a
        (h.1.trans (zigzagFirst_left_eq_right p).symm)
        (h.2.trans (zigzagFirst_left_eq_right q).symm)).symm
    · by_contra hne
      obtain ⟨h', h''⟩ := (zigzagFirst_isDABimodule hS hm hu).incoming p [a] q (Ne.symm hne)
      exact h ⟨h', h''⟩
  · rw [straight_op_of_length (by simp),
      zigzagFirst_op_long hS hm hu p q _ (Or.inr ⟨rfl, by simp⟩)]

end BorderedKnot
