/-
What remains after cancelling pairs of generators is equivalent to the whole.
-/
import Canon.Lemmas.BorderedKnot.Cancellation
import Canon.Lemmas.BorderedKnot.Invariance.Transport

/-!
# Cancellation is an equivalence

Six copies of a bimodule, joined by identities, are three copies of the cone of its identity with
the null homotopy that goes back.  Cancelling the pairs in the copies on the source side of the
cone leaves three copies of a cone from what remains after cancellation to the bimodule, so the
two are equivalent along the same one-manifold.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DAOperations.IsCancellable.isEquivalentAlong_cancel`: the equivalence.
-/

namespace BorderedKnot.DAOperations

open SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

section Copies

variable {J : Type} [Fintype J] {r : J → J → Prop} {deg : J → ℤ}

variable (X r deg) in
/-- Copies of a bimodule, with an identity from a copy to each related one. -/
noncomputable abbrev joinedCopies : DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := X.Gen × J
  fintype := inferInstance
  left g := X.left g.1
  right g := X.right g.1
  maslov g := X.maslov g.1 + deg g.2
  alexander g := X.alexander g.1
  op g as h := (if g.2 = h.2 then X.op g.1 as h.1 else 0) +
    if as = [] ∧ g.1 = h.1 ∧ r g.2 h.2 then X.leftIdem g.1 else 0

/-- The operations of joined copies. -/
theorem joinedCopies_op (g h : (X.joinedCopies r deg).Gen) (as : List (PureElement m₁ k₁ S₁)) :
    (X.joinedCopies r deg).op g as h = (if g.2 = h.2 then X.op g.1 as h.1 else 0) +
      if as = [] ∧ g.1 = h.1 ∧ r g.2 h.2 then X.leftIdem g.1 else 0 :=
  rfl

/-- The operations with inputs stay within a copy. -/
theorem joinedCopies_op_inputs (g h : (X.joinedCopies r deg).Gen)
    {as : List (PureElement m₁ k₁ S₁)} (has : as ≠ []) :
    (X.joinedCopies r deg).op g as h = if g.2 = h.2 then X.op g.1 as h.1 else 0 := by
  simp [has]

/-- The terms of the operations of copies. -/
theorem coeff_joinedCopies_op {g h : (X.joinedCopies r deg).Gen}
    {as : List (PureElement m₁ k₁ S₁)} {b : PureElement m₂ k₂ S₂}
    (hb : coeff ((X.joinedCopies r deg).op g as h) b ≠ 0) :
    (g.2 = h.2 ∧ coeff (X.op g.1 as h.1) b ≠ 0) ∨
      (as = [] ∧ g.1 = h.1 ∧ r g.2 h.2 ∧ b = PureElement.idem (X.left g.1)) := by
  simp only [coeff_eq, map_add, Finsupp.add_apply] at hb
  by_cases h2 : as = [] ∧ g.1 = h.1 ∧ r g.2 h.2
  · by_cases hbe : b = PureElement.idem (X.left g.1)
    · exact Or.inr ⟨h2.1, h2.2.1, h2.2.2, hbe⟩
    · rw [if_pos h2, show toFinsupp (X.leftIdem g.1) b = 0 from Finsupp.single_eq_of_ne hbe,
        add_zero] at hb
      split_ifs at hb with h1
      · exact Or.inl ⟨h1, hb⟩
      · exact absurd rfl hb
  · rw [if_neg h2, map_zero, Finsupp.zero_apply, add_zero] at hb
    split_ifs at hb with h1
    · exact Or.inl ⟨h1, hb⟩
    · exact absurd rfl hb

/-- A sum over pairs whose summands live at one pair. -/
theorem sum_pair_eq {V : Type*} [AddCommMonoid V] {f : X.Gen × J → V} (z₀ : X.Gen × J)
    (hf : ∀ z, z ≠ z₀ → f z = 0) : ∑ z, f z = f z₀ :=
  Finset.sum_eq_single z₀ (fun z _ hz => hf z hz) fun h => absurd (Finset.mem_univ z₀) h

/-- Composites of two operations of joined copies. -/
theorem joinedCopies_composite (hX : X.IsDABimodule)
    (hsq : ∀ i l, Even (Finset.univ.filter fun j => r i j ∧ r j l).card)
    (g : (X.joinedCopies r deg).Gen) (as : List (PureElement m₁ k₁ S₁))
    (h : (X.joinedCopies r deg).Gen) :
    ∑ j ∈ Finset.range (as.length + 1), ∑ z : (X.joinedCopies r deg).Gen,
      (X.joinedCopies r deg).op g (as.take j) z * (X.joinedCopies r deg).op z (as.drop j) h =
      if g.2 = h.2 then ∑ j ∈ Finset.range (as.length + 1), ∑ z : X.Gen,
        X.op g.1 (as.take j) z * X.op z (as.drop j) h.1 else 0 := by
  let cross := if r g.2 h.2 then X.op g.1 as h.1 else 0
  have hz : ∀ j ∈ Finset.range (as.length + 1), ∑ z : X.Gen × J,
      ((if g.2 = z.2 then X.op g.1 (as.take j) z.1 else 0) +
          if as.take j = [] ∧ g.1 = z.1 ∧ r g.2 z.2 then X.leftIdem g.1 else 0) *
        ((if z.2 = h.2 then X.op z.1 (as.drop j) h.1 else 0) +
          if as.drop j = [] ∧ z.1 = h.1 ∧ r z.2 h.2 then X.leftIdem z.1 else 0) =
        (if g.2 = h.2 then ∑ z : X.Gen, X.op g.1 (as.take j) z * X.op z (as.drop j) h.1 else 0) +
          ((if j = as.length then cross else 0) + if j = 0 then cross else 0) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    simp only [add_mul, mul_add, Finset.sum_add_distrib]
    have e1 : ∑ z : X.Gen × J, (if g.2 = z.2 then X.op g.1 (as.take j) z.1 else 0) *
        (if z.2 = h.2 then X.op z.1 (as.drop j) h.1 else 0) =
          if g.2 = h.2 then ∑ z : X.Gen, X.op g.1 (as.take j) z * X.op z (as.drop j) h.1
            else 0 := by
      simp only [Fintype.sum_prod_type, ite_mul, mul_ite, zero_mul, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> simp
    have e2 : ∑ z : X.Gen × J, (if g.2 = z.2 then X.op g.1 (as.take j) z.1 else 0) *
        (if as.drop j = [] ∧ z.1 = h.1 ∧ r z.2 h.2 then X.leftIdem z.1 else 0) =
          if j = as.length then cross else 0 := by
      rw [sum_pair_eq ((h.1, g.2) : X.Gen × J) fun z hz => ?_]
      · by_cases hjl : j = as.length
        · subst hjl
          simp [cross, (hX.idem_mul_op g.1 as h.1).2]
        · have : as.drop j ≠ [] := fun e => by rw [List.drop_eq_nil_iff] at e; omega
          simp [this, hjl]
      · simp only [ite_mul, mul_ite, zero_mul, mul_zero]
        split_ifs with e e' <;>
          first | rfl | exact absurd (show z = (h.1, g.2) from Prod.ext e.2.1 e'.symm) hz
    have e3 : ∑ z : X.Gen × J,
        (if as.take j = [] ∧ g.1 = z.1 ∧ r g.2 z.2 then X.leftIdem g.1 else 0) *
        (if z.2 = h.2 then X.op z.1 (as.drop j) h.1 else 0) = if j = 0 then cross else 0 := by
      rw [sum_pair_eq ((g.1, h.2) : X.Gen × J) fun z hz => ?_]
      · by_cases hj0 : j = 0
        · subst hj0
          simp [cross, (hX.idem_mul_op g.1 as h.1).1]
        · have : as.take j ≠ [] := fun e => by
            rcases List.take_eq_nil_iff.1 e with e | e
            · exact hj0 e
            · subst e; simp at hj; omega
          simp [this, hj0]
      · simp only [ite_mul, mul_ite, zero_mul, mul_zero]
        split_ifs with e e' <;>
          first | rfl | exact absurd (show z = (g.1, h.2) from Prod.ext e'.2.1.symm e) hz
    have e4 : ∑ z : X.Gen × J,
        (if as.take j = [] ∧ g.1 = z.1 ∧ r g.2 z.2 then X.leftIdem g.1 else 0) *
        (if as.drop j = [] ∧ z.1 = h.1 ∧ r z.2 h.2 then X.leftIdem z.1 else 0) = 0 := by
      by_cases hgh : as.take j = [] ∧ as.drop j = [] ∧ g.1 = h.1
      · obtain ⟨h1, h2, h3⟩ := hgh
        rw [Fintype.sum_prod_type, Finset.sum_eq_single h.1
          (fun x _ hx => Finset.sum_eq_zero fun y _ => by
            simp [hx]) (by simp)]
        simp only [h1, h2, h3, true_and, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and,
          leftIdem_mul_self]
        obtain ⟨c, hc⟩ := hsq g.2 h.2
        rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_congr
          (q := fun j => r g.2 j ∧ r j h.2) (fun x _ => and_comm), hc, add_nsmul,
          ZModModule.add_self]
      · refine Finset.sum_eq_zero fun z _ => ?_
        simp only [ite_mul, mul_ite, zero_mul, mul_zero]
        split_ifs with e e' <;>
          first | rfl | exact absurd ⟨e'.1, e.1, e'.2.1.trans e.2.1⟩ hgh
    rw [e1, e2, e3, e4]
    abel
  refine (Finset.sum_congr rfl hz).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self,
    if_true, Nat.zero_lt_succ, ZModModule.add_self, add_zero]
  split_ifs <;> simp

/-- Joined copies of a bimodule form a bimodule, if the arrows lower the degree by one and square
to zero. -/
theorem joinedCopies_isDABimodule (hX : X.IsDABimodule) (hdeg : ∀ i j, r i j → deg j + 1 = deg i)
    (hsq : ∀ i l, Even (Finset.univ.filter fun j => r i j ∧ r j l).card) :
    (X.joinedCopies r deg).IsDABimodule where
  outgoing g as h b hb := by
    rcases coeff_joinedCopies_op hb with ⟨-, hb⟩ | ⟨-, e, -, rfl⟩
    · exact hX.outgoing g.1 as h.1 b hb
    · exact ⟨rfl, congrArg X.left e⟩
  incoming g as h hne := by
    obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
    rcases coeff_joinedCopies_op hb with ⟨-, hb⟩ | ⟨rfl, e, -, -⟩
    · exact hX.incoming g.1 as h.1 fun e => hb (by rw [e]; rfl)
    · exact congrArg X.right e
  unit_self g := by
    rw [joinedCopies_op_inputs g g (List.cons_ne_nil _ _), if_pos rfl]
    exact hX.unit_self g.1
  unit_other g h hne := by
    rw [joinedCopies_op_inputs g h (List.cons_ne_nil _ _)]
    split_ifs with e
    · exact hX.unit_other g.1 h.1 fun e' => hne (Prod.ext e' e)
    · rfl
  unit_among g as h hl hs := by
    rw [joinedCopies_op_inputs g h fun e => by simp [e] at hl]
    split_ifs
    · exact hX.unit_among g.1 as h.1 hl hs
    · rfl
  maslov_op g as h b hb := by
    rcases coeff_joinedCopies_op hb with ⟨e, hb⟩ | ⟨rfl, e, hr, rfl⟩
    · have := hX.maslov_op g.1 as h.1 b hb
      simp only [e]
      omega
    · simp only [e, (PureElement.idem_gradings (X.left h.1)).1, List.map_nil,
        List.sum_nil, List.length_nil, Nat.cast_zero]
      have := hdeg _ _ hr
      omega
  alexander_op g as h b hb := by
    rcases coeff_joinedCopies_op hb with ⟨-, hb⟩ | ⟨rfl, e, -, rfl⟩
    · exact hX.alexander_op g.1 as h.1 b hb
    · simp [e, (PureElement.idem_gradings (X.left h.1)).2.1]
  structure_eq g as h := by
    have hset : ∀ (j : Fin as.length) b, as.set (j : ℕ) b ≠ [] := fun j b e => by
      have := congrArg List.length e
      have := j.2
      simp only [List.length_set, List.length_nil] at *
      omega
    have happ : ∀ j b, as.take j ++ b :: as.drop (j + 2) ≠ [] := fun j b => by simp
    have hd : ∀ j : Fin as.length, (fun b => (X.joinedCopies r deg).op g (as.set (j : ℕ) b) h) =
        fun b => if g.2 = h.2 then X.op g.1 (as.set (j : ℕ) b) h.1 else 0 := fun j =>
      funext fun b => joinedCopies_op_inputs g h (hset j b)
    have hp : ∀ j : Fin (as.length - 1), (fun b => (X.joinedCopies r deg).op g
        (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) h) =
          fun b => if g.2 = h.2 then
            X.op g.1 (as.take (j : ℕ) ++ b :: as.drop ((j : ℕ) + 2)) h.1 else 0 := fun j =>
      funext fun b => joinedCopies_op_inputs g h (happ _ b)
    have hdiff : differential ((X.joinedCopies r deg).op g as h) =
        if g.2 = h.2 then differential (X.op g.1 as h.1) else 0 := by
      show differential (_ + _) = _
      rw [map_add, apply_ite differential, apply_ite differential, map_zero]
      simp only [leftIdem, differential_idem, ite_self, add_zero]
    unfold relation
    rw [joinedCopies_composite hX hsq g as h, hdiff]
    simp only [hd, hp]
    split_ifs with e
    · exact hX.structure_eq g.1 as h.1
    · have hzero : ∀ v : SliceAlgebra m₁ k₁ S₁,
          extend (fun _ => (0 : SliceAlgebra m₂ k₂ S₂)) v = 0 := fun v => by
        induction v using SliceAlgebra.induction_linear with
        | zero => exact map_zero _
        | add u u' hu hu' => rw [map_add, hu, hu', add_zero]
        | single q c => rw [map_smul, extend_basisElem, smul_zero]
      simp [hzero]

/-- Joined copies of a graded bimodule are graded by the same one-manifold. -/
theorem joinedCopies_isGradedBy (hX : X.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hA : X.IsGradedBy W)
    (hdeg : ∀ i j, r i j → deg j + 1 = deg i)
    (hsq : ∀ i l, Even (Finset.univ.filter fun j => r i j ∧ r j l).card) :
    (X.joinedCopies r deg).IsGradedBy W := by
  obtain ⟨hW, -, gr, h1, h2, h3⟩ := hA
  refine ⟨hW, (joinedCopies_isDABimodule hX hdeg hsq).maslov_op, fun g => gr g.1,
    fun g => h1 g.1, fun g => h2 g.1, fun g as h b hb p hp => ?_⟩
  rcases coeff_joinedCopies_op hb with ⟨-, hb⟩ | ⟨rfl, e, -, rfl⟩
  · exact h3 g.1 as h.1 b hb p hp
  · have hw := (PureElement.idem_gradings (S := S₂) (X.left g.1)).2.2
    have h0 : ∀ q : ℕ ⊕ ℕ, Sum.elim (fun t => (((PureElement.idem (X.left g.1) :
        PureElement m₂ k₂ S₂).totalWeight t : ℕ) : ℚ) / 2) (fun _ => (0 : ℚ)) q = 0 ∧
        Sum.elim (fun _ => (0 : ℚ)) (fun t => ((inputWeight
          ([] : List (PureElement m₁ k₁ S₁)) t : ℕ) : ℚ) / 2) q = 0 := fun q => by
      rcases q with q | q <;> simp [hw, inputWeight]
    simp only [(h0 p).1, (h0 p).2, (h0 (W p)).1, (h0 (W p)).2, mul_zero, add_zero]
    rw [e]

end Copies

/-- A side of a cone and one of three copies. -/
abbrev ConeCopy : Type := Fin 2 × Fin 3

/-- The identities between the six copies: across each cone, to the next cone on each side, and
back from the target of the first cone to the source of the last. -/
def coneArrow (i j : ConeCopy) : Prop :=
  i.2 = j.2 ∧ i.1 = 0 ∧ j.1 = 1 ∨ i.1 = j.1 ∧ (i.2 : ℕ) + 1 = j.2 ∨ i = (1, 0) ∧ j = (0, 2)

/-- An identity between two cones keeps the side and goes one on, or goes from the first to the
last. -/
theorem coneArrow.cases_of_ne {i j : ConeCopy} (h : coneArrow i j) (hne : i.2 ≠ j.2) :
    i.1 = j.1 ∧ (i.2 : ℕ) + 1 = j.2 ∨ i.2 = 0 ∧ j.2 = 2 := by
  rcases h with ⟨e, -⟩ | h | ⟨rfl, rfl⟩
  · exact absurd e hne
  · exact Or.inl h
  · exact Or.inr ⟨rfl, rfl⟩

/-- Within a cone the identity goes from the source to the target. -/
theorem coneArrow.fst_of_eq {i j : ConeCopy} (h : coneArrow i j) (he : i.2 = j.2) : i.1 = 0 := by
  rcases h with ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨rfl, rfl⟩
  · exact h
  · rw [he] at h; omega
  · exact absurd he (by decide)

/-- The Maslov degree of a copy. -/
def coneDegree (i : ConeCopy) : ℤ :=
  (if i.1 = 0 then 1 else 0) + (2 - ((i.2 : ℕ) : ℤ))

/-- No identity goes from a copy to itself. -/
theorem not_coneArrow_self (i : ConeCopy) : ¬ coneArrow i i := by
  unfold coneArrow; revert i; decide

/-- The identities lower the degree by one. -/
theorem coneDegree_succ : ∀ i j, coneArrow i j → coneDegree j + 1 = coneDegree i := by
  unfold coneArrow; decide

/-- The identities square to zero. -/
theorem coneArrow_sq (i l : ConeCopy) :
    Even (Finset.univ.filter fun j => coneArrow i j ∧ coneArrow j l).card := by
  have h : ∀ i l : ConeCopy, Even (Finset.univ.filter fun j : ConeCopy =>
      (i.2 = j.2 ∧ i.1 = 0 ∧ j.1 = 1 ∨ i.1 = j.1 ∧ (i.2 : ℕ) + 1 = j.2 ∨ i = (1, 0) ∧ j = (0, 2)) ∧
      (j.2 = l.2 ∧ j.1 = 0 ∧ l.1 = 1 ∨ j.1 = l.1 ∧ (j.2 : ℕ) + 1 = l.2 ∨
        j = (1, 0) ∧ l = (0, 2))).card := by decide
  convert h i l
  all_goals exact Iff.rfl

variable (X) in
/-- Six copies of a bimodule: three copies of the cone of its identity. -/
noncomputable abbrev identityCones : DAOperations m₂ k₂ S₂ m₁ k₁ S₁ :=
  X.joinedCopies coneArrow coneDegree

variable (X) in
/-- The pairs in the copies on the source side. -/
def sourcePairs (Pair : X.Gen → X.Gen → Prop) (g h : X.identityCones.Gen) : Prop :=
  g.2 = h.2 ∧ g.2.1 = 0 ∧ Pair g.1 h.1

variable {Pair : X.Gen → X.Gen → Prop}

/-- The reduced operations on six copies. -/
theorem reduced_identityCones (g h : X.identityCones.Gen) (as : List (PureElement m₁ k₁ S₁))
    (hne : g.2 = h.2) : X.identityCones.reduced (X.sourcePairs Pair) g as h =
      if g.2.1 = 0 then X.reduced Pair g.1 as h.1 else X.op g.1 as h.1 := by
  have hirr : ¬ coneArrow h.2 h.2 := not_coneArrow_self _
  simp [reduced, sourcePairs, hne, hirr]
  split_ifs <;> simp_all

/-- Between two copies the reduced operations are the identities. -/
theorem reduced_identityCones_of_ne (g h : X.identityCones.Gen)
    (as : List (PureElement m₁ k₁ S₁)) (hne : g.2 ≠ h.2) :
    X.identityCones.reduced (X.sourcePairs Pair) g as h =
      if as = [] ∧ g.1 = h.1 ∧ coneArrow g.2 h.2 then X.leftIdem g.1 else 0 := by
  simp [reduced, sourcePairs, hne]

/-- A step of a zigzag that leaves its copy follows an identity. -/
theorem step_identityCones {g t : X.identityCones.Gen} {as : List (PureElement m₁ k₁ S₁)}
    (hne : g.2 ≠ t.2) (hr : X.identityCones.reduced (X.sourcePairs Pair) g as t ≠ 0) :
    as = [] ∧ g.1 = t.1 ∧ coneArrow g.2 t.2 := by
  rw [reduced_identityCones_of_ne g t as hne] at hr
  exact by_contra fun e => hr (if_neg e)

variable (hP : X.IsCancellable Pair)
include hP

omit hP in
/-- A step from a generator that is no target into a target stays in its copy, unless it comes
from the target side. -/
theorem step_copy_eq {g t s : X.identityCones.Gen} (hst : X.sourcePairs Pair s t)
    (hg : g.2.1 = 0 → ∀ u, ¬ Pair u g.1) {as : List (PureElement m₁ k₁ S₁)}
    (hr : X.identityCones.reduced (X.sourcePairs Pair) g as t ≠ 0) (h0 : g.2.1 = 0) :
    g.2 = t.2 := by
  by_contra hne
  obtain ⟨-, e, -⟩ := step_identityCones hne hr
  exact hg h0 s.1 (e ▸ hst.2.2)

/-- The pairs in the source copies can be cancelled. -/
theorem IsCancellable.sourcePairs : X.identityCones.IsCancellable (X.sourcePairs Pair) where
  target_unique h h' := Prod.ext (hP.target_unique h.2.2 h'.2.2) (h.1.symm.trans h'.1)
  source_unique h h' := Prod.ext (hP.source_unique h.2.2 h'.2.2) (h.1.trans h'.1.symm)
  disjoint h h' := hP.disjoint h.2.2 h'.2.2
  arrow {s t} h := by
    have := hP.arrow h.2.2
    have hirr : ¬ coneArrow s.2 t.2 := h.1 ▸ not_coneArrow_self _
    show coeff (_ + _) _ ≠ 0
    rwa [if_pos h.1, if_neg fun e => hirr e.2.2, add_zero]
  ranked := by
    obtain ⟨ρ, hρ⟩ := hP.ranked
    refine ⟨fun g => ρ g.1, fun {s t s' t'} h h' hr => hρ h.2.2 h'.2.2 ?_⟩
    have e := step_copy_eq h' (fun _ u hu => hP.disjoint hu h.2.2) hr h.2.1
    rwa [reduced_identityCones s t' [] e, if_pos h.2.1] at hr

omit hP in
/-- One step of the zigzags from a generator on the source side. -/
theorem zigzagSum_succ_source (n : ℕ) (i : ConeCopy) (hi : i.1 = 0) (g : X.Gen)
    (hg : ∀ u, ¬ Pair u g) (as : List (PureElement m₁ k₁ S₁)) (h : X.identityCones.Gen) :
    X.identityCones.zigzagSum (X.sourcePairs Pair) (n + 1) (g, i) as h =
      X.identityCones.reduced (X.sourcePairs Pair) (g, i) as h +
        ∑ j ∈ Finset.range (as.length + 1), ∑ t : X.Gen, ∑ s : X.Gen,
          if Pair s t then X.reduced Pair g (as.take j) t *
            X.identityCones.zigzagSum (X.sourcePairs Pair) n (s, i) (as.drop j) h else 0 := by
  rw [zigzagSum_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single i (fun l _ hl => Finset.sum_eq_zero fun s _ => ?_) (by simp),
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single i (fun l _ hl => if_neg fun e => hl e.1) (by simp)]
    by_cases hst : Pair s t
    · rw [if_pos ⟨rfl, hi, hst⟩, if_pos hst,
        reduced_identityCones (X := X) (g, i) (t, i) _ rfl, if_pos hi]
    · rw [if_neg fun e => hst e.2.2, if_neg hst]
  · by_cases hst : X.sourcePairs Pair s (t, l)
    · rw [if_pos hst]
      by_cases hr : X.identityCones.reduced (X.sourcePairs Pair) (g, i) (as.take j) (t, l) = 0
      · rw [hr, zero_mul]
      · exact absurd (step_copy_eq hst (fun _ => hg) hr hi).symm hl
    · exact if_neg hst

/-- Zigzags within a source copy are those of the bimodule. -/
theorem zigzagSum_identityCones (i : ConeCopy) (hi : i.1 = 0) :
    ∀ (n : ℕ) (g h : X.Gen) (as : List (PureElement m₁ k₁ S₁)), (∀ u, ¬ Pair u g) →
      X.identityCones.zigzagSum (X.sourcePairs Pair) n (g, i) as (h, i) =
        X.zigzagSum Pair n g as h
  | 0, g, h, as, _ => by
    simp only [zigzagSum, zigzagsOf, Finset.sum_singleton, zigzag]
    rw [reduced_identityCones (X := X) (g, i) (h, i) as rfl, if_pos hi]
  | n + 1, g, h, as, hg => by
    rw [zigzagSum_succ_source n i hi g hg, zigzagSum_succ,
      reduced_identityCones (X := X) (g, i) (h, i) as rfl, if_pos hi]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hst
    · rw [zigzagSum_identityCones i hi n s h _ fun u hu => hP.disjoint hu hst]
    · rfl

/-- The zigzags across a cone do not depend on the cone. -/
theorem zigzagSum_across (i i' : Fin 3) :
    ∀ (n : ℕ) (g h : X.Gen) (as : List (PureElement m₁ k₁ S₁)), (∀ u, ¬ Pair u g) →
      X.identityCones.zigzagSum (X.sourcePairs Pair) n (g, (0, i)) as (h, (1, i)) =
        X.identityCones.zigzagSum (X.sourcePairs Pair) n (g, (0, i')) as (h, (1, i'))
  | 0, g, h, as, _ => by
    simp only [zigzagSum, zigzagsOf, Finset.sum_singleton, zigzag]
    rw [reduced_identityCones_of_ne (X := X) (g, (0, i)) (h, (1, i)) as (by simp),
      reduced_identityCones_of_ne (X := X) (g, (0, i')) (h, (1, i')) as (by simp)]
    exact if_congr (by simp [coneArrow]) rfl rfl
  | n + 1, g, h, as, hg => by
    rw [zigzagSum_succ_source n (0, i) rfl g hg, zigzagSum_succ_source n (0, i') rfl g hg,
      reduced_identityCones_of_ne (X := X) (g, (0, i)) (h, (1, i)) as (by simp),
      reduced_identityCones_of_ne (X := X) (g, (0, i')) (h, (1, i')) as (by simp)]
    refine congrArg₂ _ (if_congr (by simp [coneArrow]) rfl rfl)
      (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun s _ => ?_)
    split_ifs with hst
    · rw [zigzagSum_across i i' n s h _ fun u hu => hP.disjoint hu hst]
    · rfl

/-- A zigzag that passes through a pair starts on the source side, or leaves the first cone for
the last, and ends in the cone of its first target. -/
theorem zigzag_copy :
    ∀ (r : List (List (PureElement m₁ k₁ S₁) × X.identityCones.Gen × X.identityCones.Gen))
      (g : X.identityCones.Gen) (last : List (PureElement m₁ k₁ S₁)) (h : X.identityCones.Gen),
      r ≠ [] → (g.2.1 = 0 → ∀ u, ¬ Pair u g.1) → (h.2.1 = 0 → ∀ u, ¬ Pair h.1 u) →
      X.identityCones.zigzag (X.sourcePairs Pair) g r last h ≠ 0 →
        g.2.1 = 0 ∧ g.2.2 = h.2.2 ∨ g.2 = (1, 0) ∧ h.2.2 = 2
  | [], _, _, _, hr, _, _, _ => absurd rfl hr
  | (u, t, s) :: r, g, last, h, _, hg, hh, hne => by
    simp only [zigzag] at hne
    by_cases hst : X.sourcePairs Pair s t
    swap
    · exact absurd (if_neg hst) hne
    rw [if_pos hst] at hne
    have h1 : X.identityCones.reduced (X.sourcePairs Pair) g u t ≠ 0 := fun e =>
      hne (by rw [e, zero_mul])
    have h2 : X.identityCones.zigzag (X.sourcePairs Pair) s r last h ≠ 0 := fun e =>
      hne (by rw [e, mul_zero])
    have hs : s.2.2 = h.2.2 := by
      rcases r with _ | ⟨x, r⟩
      · simp only [zigzag] at h2
        by_contra hcopy
        obtain ⟨-, e, harr⟩ := step_identityCones (fun e => hcopy (congrArg Prod.snd e)) h2
        rcases harr with ⟨e', -⟩ | ⟨e', -⟩ | ⟨e', -⟩
        · exact hcopy e'
        · exact hh (e' ▸ hst.2.1) t.1 (e ▸ hst.2.2)
        · exact absurd (hst.2.1.symm.trans (congrArg Prod.fst e')) (by decide)
      · obtain ⟨-, e⟩ | ⟨e, -⟩ := zigzag_copy (x :: r) s last h (List.cons_ne_nil _ _)
          (fun _ v hv => hP.disjoint hv hst.2.2) hh h2
        · exact e
        · exact absurd (hst.2.1.symm.trans (congrArg Prod.fst e)) (by decide)
    have ht : t.2.2 = h.2.2 := by rw [← hst.1]; exact hs
    by_cases h0 : g.2.1 = 0
    · exact Or.inl ⟨h0, by rw [step_copy_eq hst hg h1 h0, ht]⟩
    · have hne' : g.2 ≠ t.2 := fun e => h0 (by rw [e, ← hst.1]; exact hst.2.1)
      obtain ⟨-, -, harr⟩ := step_identityCones hne' h1
      rcases harr with ⟨-, e', -⟩ | ⟨e', -⟩ | ⟨e', e''⟩
      · exact absurd e' h0
      · exact absurd (e'.trans (by rw [← hst.1]; exact hst.2.1)) h0
      · exact Or.inr ⟨e', by rw [← ht, e'']⟩

/-- Where no zigzag can pass through a pair, the operations themselves remain. -/
theorem cancel_identityCones_op_of_short
    (g h : (X.identityCones.cancel (X.sourcePairs Pair)).Gen)
    (hgh : ¬ (g.1.2.1 = 0 ∧ g.1.2.2 = h.1.2.2 ∨ g.1.2 = (1, 0) ∧ h.1.2.2 = 2))
    (as : List (PureElement m₁ k₁ S₁)) :
    (X.identityCones.cancel (X.sourcePairs Pair)).op g as h = X.identityCones.op g.1 as h.1 := by
  obtain ⟨ρ, -, hop⟩ := hP.sourcePairs.cancel_op
  rw [hop g h as _ le_rfl, zigzagSum, Finset.sum_eq_single (([], as) : _ × _)]
  · show X.identityCones.reduced (X.sourcePairs Pair) g.1 as h.1 = _
    rw [reduced, if_neg fun e => (g.2 h.1).1 e.2, add_zero]
  · intro p hp hne
    rcases p with ⟨_ | ⟨x, r⟩, last⟩
    · have := ((mem_zigzagsOf _ as _).1 hp).2
      simp only [List.map_nil, List.flatten_nil, List.nil_append] at this
      exact absurd (by rw [this]) hne
    · by_contra hz
      exact hgh (zigzag_copy hP (x :: r) g.1 last h.1 (List.cons_ne_nil _ _)
        (fun h0 u hu => (g.2 (u, g.1.2)).2 ⟨rfl, h0, hu⟩)
        (fun h0 u hu => (h.2 (u, h.1.2)).1 ⟨rfl, h0, hu⟩) hz)
  · exact fun hn => absurd ((mem_zigzagsOf _ as _).2 ⟨Nat.zero_le _, by simp⟩) hn

omit hP in
variable (X Pair) in
/-- The unpaired generators of the six copies as the generators of three cones. -/
def unpairedEquiv :
    (X.identityCones.cancel (X.sourcePairs Pair)).Gen ≃ ((X.cancel Pair).Gen ⊕ X.Gen) × Fin 3 where
  toFun g := (if h0 : g.1.2.1 = 0 then Sum.inl ⟨g.1.1, fun u =>
      ⟨fun hu => (g.2 (u, g.1.2)).1 ⟨rfl, h0, hu⟩, fun hu => (g.2 (u, g.1.2)).2 ⟨rfl, h0, hu⟩⟩⟩
    else Sum.inr g.1.1, g.1.2.2)
  invFun p :=
    match p with
    | (.inl x, i) => ⟨(x.1, (0, i)), fun u =>
        ⟨fun e => (x.2 u.1).1 e.2.2, fun e => (x.2 u.1).2 e.2.2⟩⟩
    | (.inr x, i) => ⟨(x, (1, i)), fun u =>
        ⟨fun e => absurd e.2.1 (by decide : (1 : Fin 2) ≠ 0),
          fun e => absurd ((congrArg Prod.fst e.1).symm.trans e.2.1) (by decide : (1 : Fin 2) ≠ 0)⟩⟩
  left_inv g := by
    obtain ⟨⟨g, s, i⟩, hg⟩ := g
    fin_cases s <;> rfl
  right_inv p := by
    obtain ⟨x | x, i⟩ := p <;> rfl

/-- The six copies after cancellation are three copies of a cone with other names. -/
theorem IsCancellable.exists_relabelling_cancel :
    ∃ F H, IsRelabelling (X.identityCones.cancel (X.sourcePairs Pair))
      (threeCopies (coneOf (X.cancel Pair) X F) H) (unpairedEquiv X Pair) := by
  let Y := X.identityCones.cancel (X.sourcePairs Pair)
  let e := unpairedEquiv X Pair
  refine ⟨fun x as y => Y.op (e.symm (.inl x, 0)) as (e.symm (.inr y, 0)),
    fun x as y => Y.op (e.symm (x, 0)) as (e.symm (y, 2)), ?_⟩
  set F := fun x as y => Y.op (e.symm (.inl x, 0)) as (e.symm (.inr y, 0))
  set H : (coneOf (X.cancel Pair) X F).Gen → List (PureElement m₁ k₁ S₁) →
      (coneOf (X.cancel Pair) X F).Gen → SliceAlgebra m₂ k₂ S₂ :=
    fun x as y => Y.op (e.symm (x, 0)) as (e.symm (y, 2))
  refine ⟨fun g => ?_, fun g => ?_, fun g => ?_, fun g => ?_, fun g as h => ?_⟩
  · obtain ⟨⟨g, s, i⟩, hg⟩ := g; fin_cases s <;> rfl
  · obtain ⟨⟨g, s, i⟩, hg⟩ := g; fin_cases s <;> rfl
  · obtain ⟨⟨g, s, i⟩, hg⟩ := g
    fin_cases s
    · show (X.maslov g + 1) + _ = X.maslov g + ((if (0 : Fin 2) = 0 then 1 else 0) + _)
      simp [add_assoc]
      rfl
    · show X.maslov g + _ = X.maslov g + ((if (1 : Fin 2) = 0 then 1 else 0) + _)
      simp
      rfl
  · obtain ⟨⟨g, s, i⟩, hg⟩ := g; fin_cases s <;> rfl
  obtain ⟨⟨a, i⟩, rfl⟩ := e.symm.surjective g
  obtain ⟨⟨b, j⟩, rfl⟩ := e.symm.surjective h
  refine Eq.trans (congrArg₂ (fun u v => (threeCopies (coneOf (X.cancel Pair) X F) H).op u as v)
    (e.apply_symm_apply _) (e.apply_symm_apply _)) ?_
  rcases eq_or_ne i j with rfl | hij
  · refine (threeCopies_op_self (C := coneOf (X.cancel Pair) X F) (H := H) a b as i).trans ?_
    rcases a with x | x <;> rcases b with y | y
    · -- within the source side
      show (X.cancel Pair).op x as y = _
      obtain ⟨ρ, -, hop⟩ := hP.sourcePairs.cancel_op
      obtain ⟨σ, -, hop'⟩ := hP.cancel_op
      rw [hop' x y as _ (le_max_left _ (stepBound (X.sourcePairs Pair) ρ
          ((e.symm (.inl x, i)).1) as.length)),
        hop (e.symm (.inl x, i)) (e.symm (.inl y, i)) as _ (le_max_right _ _)]
      exact (zigzagSum_identityCones hP (0, i) rfl _ x.1 y.1 as fun u => (x.2 u).2).symm
    · -- the inclusion
      show F x as y = _
      obtain ⟨ρ, -, hop⟩ := hP.sourcePairs.cancel_op
      refine (hop (e.symm (.inl x, 0)) (e.symm (.inr y, 0)) as _ (le_max_left _
        (stepBound (X.sourcePairs Pair) ρ ((e.symm (.inl x, i)).1) as.length))).trans ?_
      rw [hop (e.symm (.inl x, i)) (e.symm (.inr y, i)) as _ (le_max_right _ _)]
      exact zigzagSum_across hP 0 i _ x.1 y as fun u => (x.2 u).2
    · -- back across a cone
      refine Eq.symm ((cancel_identityCones_op_of_short hP _ _ ?_ as).trans ?_)
      · rintro (⟨h0, -⟩ | ⟨h0, h1⟩)
        · exact absurd h0 (by decide : (1 : Fin 2) ≠ 0)
        · exact absurd ((congrArg Prod.snd h0).symm.trans h1) (by decide : (0 : Fin 3) ≠ 2)
      · refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
          ((x, (1, i)) : X.Gen × ConeCopy) (y.1, (0, i)) as).trans ?_
        rw [if_neg (by simp), if_neg, add_zero]
        · rfl
        · exact fun hc => absurd (hc.2.2.fst_of_eq rfl) (by decide : (1 : Fin 2) ≠ 0)
    · refine Eq.symm ((cancel_identityCones_op_of_short hP _ _ ?_ as).trans ?_)
      · rintro (⟨h0, -⟩ | ⟨h0, h1⟩)
        · exact absurd h0 (by decide : (1 : Fin 2) ≠ 0)
        · exact absurd ((congrArg Prod.snd h0).symm.trans h1) (by decide : (0 : Fin 3) ≠ 2)
      · refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
          ((x, (1, i)) : X.Gen × ConeCopy) (y, (1, i)) as).trans ?_
        rw [if_pos rfl, if_neg, add_zero]
        · rfl
        · exact fun hc => absurd (hc.2.2.fst_of_eq rfl) (by decide : (1 : Fin 2) ≠ 0)
  · by_cases hfar : i = 0 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := hfar
      exact threeCopies_op_far (C := coneOf (X.cancel Pair) X F) (H := H) a b as
    · have hside : ∀ s : ((X.cancel Pair).Gen ⊕ X.Gen) × Fin 3, (e.symm s).1.2.2 = s.2 := by
        rintro ⟨z | z, l⟩ <;> rfl
      rw [Eq.comm, cancel_identityCones_op_of_short hP]
      swap
      · rintro (⟨-, h1⟩ | ⟨h0, h1⟩)
        · rw [hside, hside] at h1; exact hij h1
        · refine hfar ⟨?_, ?_⟩
          · rw [← show (e.symm (a, i)).1.2.2 = i from hside _, h0]
          · rw [← show (e.symm (b, j)).1.2.2 = j from hside _, h1]
      clear hside
      rcases a with x | x <;> rcases b with y | y
      all_goals
        first
        | refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
            ((x.1, (0, i)) : X.Gen × ConeCopy) (y.1, (0, j)) as).trans ?_
        | refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
            ((x.1, (0, i)) : X.Gen × ConeCopy) (y, (1, j)) as).trans ?_
        | refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
            ((x, (1, i)) : X.Gen × ConeCopy) (y.1, (0, j)) as).trans ?_
        | refine (joinedCopies_op (r := coneArrow) (deg := coneDegree)
            ((x, (1, i)) : X.Gen × ConeCopy) (y, (1, j)) as).trans ?_
        rw [if_neg fun h2 => hij (Prod.ext_iff.1 h2).2, zero_add]
      all_goals
        by_cases hnext : (i : ℕ) + 1 = j
        · refine Eq.trans ?_ (threeCopies_op_next (C := coneOf (X.cancel Pair) X F) (H := H)
            (g := (_, i)) (h := (_, j)) hnext as).symm
          first
          | exact if_congr ⟨fun h2 => ⟨h2.1, congrArg Sum.inl (Subtype.ext h2.2.1)⟩,
              fun h2 => ⟨h2.1, congrArg Subtype.val (Sum.inl.inj h2.2),
                Or.inr (Or.inl ⟨rfl, hnext⟩)⟩⟩ rfl rfl
          | exact if_congr ⟨fun h2 => ⟨h2.1, congrArg Sum.inr h2.2.1⟩,
              fun h2 => ⟨h2.1, Sum.inr.inj h2.2, Or.inr (Or.inl ⟨rfl, hnext⟩)⟩⟩ rfl rfl
          | rw [if_neg, if_neg]
            · rintro ⟨-, e⟩; cases e
            · rintro ⟨-, -, hc⟩
              rcases hc.cases_of_ne hij with ⟨e, -⟩ | e
              · exact absurd (show _ = _ from e) (by simp)
              · exact hfar e
        · have hback : (j : ℕ) < i := by
            revert hij hfar hnext; revert i j; decide
          refine Eq.trans ?_ (threeCopies_op_back (C := coneOf (X.cancel Pair) X F) (H := H)
            (g := (_, i)) (h := (_, j)) hback as).symm
          rw [if_neg]
          rintro ⟨-, -, hc⟩
          rcases hc.cases_of_ne hij with ⟨-, e⟩ | e
          · exact hnext e
          · exact hfar e

/-- What remains after cancellation is equivalent to the bimodule. -/
theorem IsCancellable.isEquivalentAlong_cancel (hX : X.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hA : X.IsGradedBy W) : (X.cancel Pair).IsEquivalentAlong W X := by
  obtain ⟨F, H, he⟩ := hP.exists_relabelling_cancel
  have hD := joinedCopies_isDABimodule hX coneDegree_succ coneArrow_sq
  exact ⟨F, H, he.isDABimodule (hP.sourcePairs.isDABimodule_cancel hD),
    he.isGradedBy (hP.sourcePairs.isGradedBy_cancel hD
      (joinedCopies_isGradedBy hX hA coneDegree_succ coneArrow_sq))⟩

end BorderedKnot.DAOperations
