/-
The bimodule of the line without points.
-/
import Canon.BorderedKnot.Bimodule
import Canon.Lemmas.BorderedKnot.Cancellation
import Canon.Lemmas.BorderedKnot.ShortInputs
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# The line without points

The algebra without points has one pure element, its unit.  So the bimodule that only passes on
the unit satisfies the laws of a type DA bimodule and is graded by the empty one-manifold.

## Main results

* `BorderedKnot.empty_laws`: the laws and the grading.
-/

namespace BorderedKnot

open DAOperations SliceAlgebra

/-- The line without points has one state. -/
theorem subsingleton_idemState_zero : Subsingleton (IdemState 0 0) :=
  ⟨fun x y => Subtype.ext
    ((Finset.card_eq_zero.1 x.card).trans (Finset.card_eq_zero.1 y.card).symm)⟩

/-- The only pure element without points is an idempotent. -/
theorem eq_idem_zero (p : PureElement 0 0 ∅) (x : IdemState 0 0) : p = PureElement.idem x :=
  ((Nat.card_eq_one_iff_unique.1 natCard_pureElement_zero).1).elim _ _

/-- The unit without points squares to itself. -/
theorem basisElem_idem_mul_self (x : IdemState 0 0) :
    basisElem (PureElement.idem x : PureElement 0 0 ∅) * basisElem (PureElement.idem x) =
      basisElem (PureElement.idem x) := by
  have := subsingleton_idemState_zero
  exact idem_mul_of_left fun _ _ => Subsingleton.elim _ _

/-- **The bimodule of the line without points is a type DA bimodule graded by every pairing.** -/
theorem empty_laws (W : ℕ ⊕ ℕ → ℕ ⊕ ℕ) :
    DAOperations.empty.IsDABimodule ∧ DAOperations.empty.IsGradedBy W := by
  classical
  have : Subsingleton DAOperations.empty.Gen := subsingleton_idemState_zero
  have : Subsingleton (IdemState 0 0) := subsingleton_idemState_zero
  let e : IdemState 0 0 := ⟨∅, by simp⟩
  have hop : ∀ x as y, DAOperations.empty.op x as y =
      if as.length = 1 then basisElem (PureElement.idem e) else 0 := fun x as y => by
    split_ifs with h
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
      refine (if_pos ⟨Subsingleton.elim x y, by rw [eq_idem_zero a x]⟩).trans ?_
      exact congrArg (fun z => basisElem (PureElement.idem z)) (Subsingleton.elim _ _)
    · exact if_neg fun hc => h (by rw [hc.2]; rfl)
  have hcoeff : ∀ x as y b, coeff (DAOperations.empty.op x as y) b ≠ 0 → as.length = 1 :=
    fun x as y b hb => by_contra fun h => hb (by rw [hop, if_neg h]; rfl)
  have hgrade : ∀ p : PureElement 0 0 ∅, p.maslov = 0 ∧ p.alexander = 0 := fun p => by
    rw [eq_idem_zero p ⟨∅, by simp⟩]
    simp [PureElement.maslov, PureElement.alexander, PureElement.idem, PureElement.totalWeight]
  have hsum : ∀ as : List (PureElement 0 0 ∅), (as.map PureElement.maslov).sum = 0 ∧
      (as.map PureElement.alexander).sum = 0 := fun as =>
    ⟨List.sum_eq_zero fun z hz => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz; exact (hgrade p).1,
      List.sum_eq_zero fun z hz => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz; exact (hgrade p).2⟩
  have hmaslov : ∀ x as y, ∀ b : PureElement 0 0 ∅,
      coeff (DAOperations.empty.op x as y) b ≠ 0 → b.maslov + DAOperations.empty.maslov y =
        DAOperations.empty.maslov x + (as.map PureElement.maslov).sum + as.length - 1 :=
    fun x as y b hb => by simp [hgrade b, hsum as, hcoeff x as y b hb, DAOperations.empty]
  refine ⟨⟨fun x as y b _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun x as y h => ?_,
    fun x => ((hop _ _ _).trans (if_pos rfl)).trans
      (congrArg (fun z => basisElem (PureElement.idem z)) (Subsingleton.elim _ _)),
    fun x y h => absurd (Subsingleton.elim x y) h,
    fun x as y h _ => by rw [hop, if_neg (by omega)], hmaslov,
    fun x as y b hb => by simp [hgrade b, hsum as, DAOperations.empty], fun x as y => ?_⟩,
    fun p hp => ?_, hmaslov, fun _ _ => 0, fun _ _ _ => rfl, fun _ => ?_, fun x as y b _ p hp => ?_⟩
  · obtain ⟨b, hb⟩ := exists_coeff_ne_zero h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (hcoeff x as y b hb)
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hd : differential (basisElem (PureElement.idem e : PureElement 0 0 ∅)) = 0 := by
      simp [differential, PureElement.idem]
    have hsum' : ∀ f : DAOperations.empty.Gen → SliceAlgebra 0 0 ∅, ∑ z, f z = f x := fun f =>
      Fintype.sum_eq_single x fun z h => absurd (Subsingleton.elim z x) h
    match as with
    | [] => simp [relation_nil, hop]
    | [a] => simp [relation_single, hop, eq_idem_zero a e, hd, hsum']
    | [a, b] =>
      rw [relation_pair, eq_idem_zero a e, eq_idem_zero b e, hd, hsum', hsum', hsum',
        basisElem_idem_mul_self, extend_basisElem]
      simp [hop, basisElem_idem_mul_self, ZModModule.add_self]
    | a :: b :: c :: r =>
      exact relation_eq_zero_of_long _ 2 (fun x as y h => by rw [hop, if_neg (by omega)]) x _ y
        (by simp) (by simp)
  · rcases p with t | t <;> simp [boundaryPoints] at hp
  · simp [DAOperations.empty, boundaryPoints]
  · rcases p with t | t <;> simp [boundaryPoints] at hp

end BorderedKnot
