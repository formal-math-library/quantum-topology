/-
Values on the smallest slices: gradings and the global maximum.
-/
import Canon.BorderedKnot.Complex
import Canon.Lemmas.BorderedKnot.BoxSteps
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.PureOption
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws

/-!
# Small values

The product over the global maximum alone is
the type D structure with `δ¹(Z) = C_1 U_2 ⊗ Z`, or `U_1 C_2 ⊗ Z` for the other orientation.

## Main results

* `BorderedKnot.maximum_box_empty_op`: the type D structure of the global maximum.
-/

namespace BorderedKnot

open SliceAlgebra SliceState

variable {m k : ℕ} {S : Finset ℕ}

/-- Off the slice the variable is zero. -/
theorem SliceAlgebra.varU_eq_zero_of_notMem {i : ℕ} (hi : i ∉ Finset.Icc 1 m) :
    (varU i : SliceAlgebra m k S) = 0 := by
  rw [varU_eq_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [PureElement.ofData, dif_neg fun h => ?_]
  · rfl
  · have := h.2.2.1 i (by rw [Finset.mem_Icc] at hi; omega)
    simp at this

/-- Inserting one of the two ends undoes the passage below a minimum. -/
theorem minimumPoints_maximumPoints (c : ℕ) (up : Bool) (T : Finset ℕ) :
    minimumPoints c (maximumPoints c up T) = T := by
  ext t
  simp only [minimumPoints_eq_image, maximumPoints, Finset.mem_image, Finset.mem_erase,
      Finset.mem_insert]
  constructor
  · rintro ⟨a, ⟨ha, ha', h⟩, rfl⟩
    rcases h with rfl | ⟨b, hb, rfl⟩
    · split_ifs at ha ha' <;> omega
    · convert hb using 1
      unfold shiftUp
      split_ifs <;> omega
  · intro ht
    refine ⟨shiftUp c t, ⟨?_, ?_, Or.inr ⟨t, ht, rfl⟩⟩, ?_⟩ <;> unfold shiftUp <;>
      split_ifs <;> omega

/-- The type D structure of the global maximum: its one operation is the exterior generator at
the upward end times the variable at the other. -/
theorem maximum_box_empty_op (up : Bool)
    (p q : ((maximum 0 0 ∅ 1 up).box DAOperations.empty).Gen) :
    ((maximum 0 0 ∅ 1 up).box DAOperations.empty).op p [] q =
      genC (if up then 1 else 2) *
        (idempotent (((maximum 0 0 ∅ 1 up).box DAOperations.empty).left p) *
          varU (if up then 2 else 1)) := by
  classical
  obtain ⟨⟨⟨y, hy⟩, u⟩, hu⟩ := p
  obtain ⟨⟨⟨y', hy'⟩, u'⟩, hu'⟩ := q
  have hone : ∀ z : IdemState 2 1, IsAllowedBelowMax 0 1 z.1 → z = ⟨{1}, by decide⟩ :=
      fun z hz => by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 z.card
    have := hz.2.1
    rw [ha, Finset.mem_singleton] at this
    exact Subtype.ext (by rw [ha, ← this])
  obtain rfl := hone y hy
  obtain rfl := hone y' hy'
  obtain rfl : u = u' := Subtype.ext
    ((Finset.card_eq_zero.1 u.card).trans (Finset.card_eq_zero.1 u'.card).symm)
  have hnil : ∀ a b, DAOperations.empty.op a [] b = 0 := fun a b => if_neg fun h => by simp at h
  refine (DAOperations.box_op_eq_boxTerm _ [] fun steps hne => ?_).trans ?_
  · match steps with
    | [] => exact absurd rfl hne
    | (a, b, z) :: r =>
      simp only [DAOperations.boxTerm, List.map_cons, List.flatten_cons, List.append_eq_nil_iff]
      split_ifs with hf
      · obtain ⟨rfl, -⟩ := hf
        show (coeff (DAOperations.empty.op u [] z) b * _ : ZMod 2) • _ = _
        rw [hnil]
        exact (congrArg (· • _) (zero_mul _)).trans (zero_smul _ _)
      · rfl
  set o : IdemState 2 1 := ⟨{1}, by decide⟩
  set v := if up then 2 else 1 with hv
  set c := if up then 1 else 2 with hc
  have hvc : (v = 1 ∧ c = 2) ∨ (v = 2 ∧ c = 1) := by cases up <;> simp [v, c]
  let W : ℕ → ℕ := fun t => if t = v then 2 else 0
  have hW : ¬ Vanishes 2 o.1 o.1 W := by
    rintro (hclose | ⟨i, j, hij, hj, hi', hj', hall⟩)
    · refine hclose fun a => ⟨?_, ?_⟩ <;>
        exact Int.ofNat_le.2 (Finset.card_le_card fun b hb => by
          simp only [Finset.mem_filter] at hb ⊢
          exact ⟨hb.1, by omega⟩)
    · have hi1 : i ≠ 1 := fun e => hi' (by subst e; decide)
      have hj1 : j ≠ 1 := fun e => hj' (by subst e; decide)
      have h1 := (hall 1 (by omega) (by omega)).2
      have h2 := (hall 2 (by omega) (by omega)).2
      rcases hvc with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [W, e] at h1 h2
  let r : PureElement 2 1 (maximumPoints 1 up ∅) :=
    ⟨o, o, W, ∅, fun t => by simp, fun t => by
      rw [Int.even_iff]
      simp only [W]
      split_ifs <;> simp,
      fun t ht => if_neg (by omega), Finset.empty_subset _, hW⟩
  have hJ : {c} ⊆ maximumPoints 1 up ∅ ∩ Finset.Icc 1 2 := by
    simp only [c]
    cases up <;> decide
  have hU : idempotent o * varU v = basisElem r := by
    rw [idempotent, varU_eq_sum, mul_sum_ofData _ W (fun t => by simp [W]; split_ifs <;> decide)
      (fun t ht => if_neg (by omega))]
    refine (congrArg (fun W => ofOption (PureElement.ofData o o W ∅)) ?_).trans
      (congrArg ofOption (PureElement.ofData_self r))
    funext t
    simp [PureElement.idem, r]
  show _ = genC c * (idempotent o * varU v)
  rw [hU, genC_eq_sum, sum_ofData_mul r _ {c} (fun _ => Even.zero) (fun _ _ => rfl) hJ
    (Finset.disjoint_empty_right _)]
  simp only [DAOperations.boxTerm, DAOperations.pathCoeff, List.map_nil, List.flatten_nil,
    if_true, one_smul]
  refine ((if_pos (show DAOperations.Composable _ [] _ from rfl)).trans (if_pos rfl)).trans ?_
  refine (pureOf_eq _ _ _ W _ fun t => ?_).trans ?_
  · rcases hvc with ⟨e, e'⟩ | ⟨e, e'⟩ <;> cases up <;> simp [v, c] at e e' <;>
      rcases (show t = 1 ∨ t = 2 ∨ (t ≠ 1 ∧ t ≠ 2) by omega) with rfl | rfl | ⟨h1, h2⟩ <;>
        simp_all [W]
  · refine congrArg ofOption (congrArg₂ (PureElement.ofData o o) ?_ ?_)
    · funext t
      simp [r]
    · cases up <;> simp [c, r]

end BorderedKnot
