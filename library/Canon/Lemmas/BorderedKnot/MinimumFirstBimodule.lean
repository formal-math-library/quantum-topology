/-
The bimodule of a leftmost minimum is an adapted type DA bimodule.
-/
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.MinimumFirst

/-!
# The bimodule of a leftmost minimum

Along a path of the operation graph the weights at the two legs are balanced, and the exterior
generators at the upward leg together with its weight make up the Maslov degree.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.minimum_one_isDABimodule`: the laws.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

namespace MinimumQuotient

open MinimumVertex

variable {m k : ℕ} {S : Finset ℕ}

/-- The difference of the weights at the two legs at a vertex, the exterior generator counted. -/
def legDiff (v : MinimumVertex) : ℤ :=
  (values v).1 - (values v).2.1 - if (values v).2.2 then 2 else 0

/-- The Maslov potential of a vertex that is reached. -/
def potential : MinimumVertex → ℤ
  | .innerC => 1
  | _ => 0

/-- The Maslov potential of a vertex that is left. -/
def potentialFrom : MinimumVertex → ℤ
  | .boundaryR => 1
  | .boundaryLC => 1
  | v => potential v

/-- An edge changes the two potentials by the weights of its label. -/
theorem edge_potential {P Q : ℕ} {C : Bool} {u v : MinimumVertex} (h : edge P Q C u = some v) :
    legDiff u + (P : ℤ) - Q - (if C then 2 else 0) = legDiff v ∧
      potentialFrom u + Q + (if C then 1 else 0) - 1 = potential v := by
  cases u <;> cases C <;> simp [edge] at h <;> (try split_ifs at h) <;>
    (try simp at h) <;> (try obtain ⟨h0, rfl⟩ := h) <;>
    simp_all [legDiff, values, potential, potentialFrom] <;> omega

/-- The inputs on a path balance the potentials. -/
theorem isPath_potential {r : Bool} : ∀ (as : List (PureElement m k S)) (u w : MinimumVertex),
    MinimumVertex.IsPath r u as w →
      legDiff u + (as.map fun a => ((a.totalWeight (dn r) : ℤ) - a.totalWeight (up r) +
          (if dn r ∈ a.gens then -2 else 0))).sum = legDiff w ∧
        potentialFrom u + (as.map fun a => ((a.weight (up r) : ℤ) +
          if up r ∈ a.gens then 1 else 0)).sum - as.length = 0 ∧ w.IsBoundary
  | [], _, _, h => h.elim
  | a :: as, u, w, h => by
    have key : ∀ v, edgeOf r a u = some v →
        legDiff u + ((a.totalWeight (dn r) : ℤ) - a.totalWeight (up r) +
          (if dn r ∈ a.gens then -2 else 0)) = legDiff v ∧
        potentialFrom u + ((a.weight (up r) : ℤ) + if up r ∈ a.gens then 1 else 0) - 1 =
          potential v := fun v hv => by
      have e : edgeOf r a u =
          edge (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) u := by
        cases r <;> simp [edgeOf, up, dn]
      obtain ⟨h1, h2⟩ := edge_potential (e ▸ hv)
      simp only [PureElement.totalWeight, decide_eq_true_eq] at h1 h2 ⊢
      push_cast
      constructor <;> split_ifs at h1 h2 ⊢ <;> omega
    cases as with
    | nil =>
      obtain ⟨he, hw⟩ := h
      obtain ⟨h1, h2⟩ := key w he
      have : potential w = 0 := by cases w <;> simp_all [MinimumVertex.IsBoundary, potential]
      exact ⟨by simpa using h1, by simp; omega, hw⟩
    | cons b as =>
      obtain ⟨v, he, hv, hp⟩ := h
      obtain ⟨h1, h2⟩ := key v he
      obtain ⟨i1, i2, i3⟩ := isPath_potential (b :: as) v w hp
      have : potentialFrom v = potential v := by
        cases v <;> simp_all [MinimumVertex.IsBoundary, potentialFrom, potential]
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        at i1 i2 ⊢
      exact ⟨by omega, by omega, i3⟩

/-- Inputs that spell a path between boundary vertices are balanced at the two legs and have the
Maslov degree of one less than their number. -/
theorem spells_balance {r : Bool} (hS : dn r ∉ S) {u : MinimumVertex} (hu : u.IsBoundary)
    {as : List (PureElement m k S)} (h : Spells r u as) :
    DAOperations.inputWeight as (dn r) = DAOperations.inputWeight as (up r) ∧
      (as.map fun a => ((a.weight (up r) : ℤ) + if up r ∈ a.gens then 1 else 0)).sum =
        as.length - 1 := by
  have hdn : ∀ a : PureElement m k S, dn r ∉ a.gens := fun a hm =>
    hS (Finset.mem_inter.1 (a.gens_subset hm)).1
  obtain ⟨w, ⟨⟨a, rfl, rfl, h1, h2, h3⟩, -⟩ | hp⟩ := h
  · have h3' : up r ∉ a.gens := by cases r <;> exact h3
    cases r <;> simp [up, dn] at h3' hdn ⊢ <;>
      simp [DAOperations.inputWeight, PureElement.totalWeight, h1, h2, h3', hdn a]
  · obtain ⟨i1, i2, hw⟩ := isPath_potential as u w hp
    have hb : ∀ v : MinimumVertex, v.IsBoundary → legDiff v = -1 ∧ potentialFrom v = 1 := fun v hv => by
      cases v <;> simp_all [MinimumVertex.IsBoundary, legDiff, values, potentialFrom]
    rw [(hb u hu).1, (hb w hw).1] at i1
    rw [(hb u hu).2] at i2
    refine ⟨?_, by omega⟩
    have e : ∀ l : List (PureElement m k S), (l.map fun a => ((a.totalWeight (dn r) : ℤ) -
        a.totalWeight (up r) + (if dn r ∈ a.gens then -2 else 0))).sum =
        (DAOperations.inputWeight l (dn r) : ℤ) - DAOperations.inputWeight l (up r) := fun l => by
      induction l with
      | nil => simp [DAOperations.inputWeight]
      | cons a l ih =>
        simp only [DAOperations.inputWeight, List.map_cons, List.sum_cons, if_neg (hdn a),
          Nat.cast_add] at ih ⊢
        omega
    have := e as
    omega

/-- An idempotent is the label of no edge. -/
theorem not_isPath_of_idem {r : Bool} {s : IdemState m k} :
    ∀ (as : List (PureElement m k S)) (u w : MinimumVertex), PureElement.idem s ∈ as →
      ¬ MinimumVertex.IsPath r u as w
  | [], _, _, h => by simp at h
  | a :: as, u, w, h => fun hp => by
    have hedge : ∀ v, edgeOf r (PureElement.idem s : PureElement m k S) v = none := fun v => by
      cases r <;> cases v <;> simp [edgeOf, edge, PureElement.idem]
    rcases List.mem_cons.1 h with rfl | h
    · cases as with
      | nil => simp [MinimumVertex.IsPath, hedge] at hp
      | cons b as =>
        obtain ⟨v, hv, -⟩ := hp
        simp [hedge] at hv
    · cases as with
      | nil => simp at h
      | cons b as =>
        obtain ⟨v, -, -, hp⟩ := hp
        exact not_isPath_of_idem (b :: as) v w h hp

/-- An operation of a leftmost minimum puts out the rest of the inputs. -/
theorem firstMinimum_coeff {x y : MinGen m k} {as : List (PureElement m k S)}
    {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)}
    (h : coeff ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).op x as y) b ≠ 0) :
    ∃ a l, as = a :: l ∧ Fits ∅ x.1 a l ∧ y.1 = lastRight a l ∧
      Spells (decide (2 ∈ S)) (ofState (decide (2 ∈ S)) x.1.1) as ∧
      b.left = belowMinimum x.1 x.2 ∧ b.right = belowMinimum y.1 y.2 ∧
      b.weight = outWeight as ∧ b.gens = outGens as := by
  change coeff ((firstMinimum m k (minimumPoints 1 S) S).op x as y) b ≠ 0 at h
  rcases as with _ | ⟨a, l⟩
  · rw [firstMinimum_op_nil] at h
    exact absurd rfl h
  rw [firstMinimum_op_cons] at h
  split_ifs at h with hc
  · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData (eq_some_of_coeff_ne_zero h)
    exact ⟨a, l, rfl, hc.1, hc.2.1, hc.2.2, e1, e2, e3, e4⟩
  · exact absurd rfl h

/-- The total weight of an output is that of the inputs two places to the right. -/
theorem totalWeight_out {x : IdemState m k} {a : PureElement m k S} {l : List (PureElement m k S)}
    (hf : Fits ∅ x a l) {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)}
    (hw : b.weight = outWeight (a :: l)) (hg : b.gens = outGens (a :: l)) {t : ℕ} (ht : 1 ≤ t) :
    b.totalWeight t = DAOperations.inputWeight (a :: l) (t + 2) := by
  rw [inputWeight_eq _ hf.2.1 _ (by omega), PureElement.totalWeight, hw, hg, outWeight,
    if_neg (by omega)]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [mem_outGens, mem_foldr_gens]
  simp [ht]

/-- The exterior generators put out, and those at the upward leg, are those of the inputs. -/
theorem card_outGens {r : Bool} (hS : dn r ∉ S) : ∀ (as : List (PureElement m k S)),
    (as.Pairwise fun (a b : PureElement m k S) => ∀ j ∈ a.gens, 2 < j → j ∉ b.gens) →
      ((outGens as).card : ℤ) + (as.map fun a => if up r ∈ a.gens then (1 : ℤ) else 0).sum =
        (as.map fun a => (a.gens.card : ℤ)).sum
  | [], _ => by simp [outGens]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have ih := card_outGens hS l h2
    have hsplit : outGens (a :: l) = (a.gens.filter (2 < ·)).image (· - 2) ∪ outGens l := by
      simp [outGens, Finset.filter_union, Finset.image_union]
    have hdisj : Disjoint ((a.gens.filter (2 < ·)).image (· - 2)) (outGens l) := by
      refine Finset.disjoint_left.2 fun j hj hj' => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      obtain ⟨-, c, hc, hjc⟩ := mem_outGens.1 hj'
      rw [show i - 2 + 2 = i by omega] at hjc
      exact h1 c hc i hi1 hi2 hjc
    have hlow : (a.gens.filter fun j => ¬ 2 < j).card = if up r ∈ a.gens then 1 else 0 := by
      have : (a.gens.filter fun j => ¬ 2 < j) = if up r ∈ a.gens then {up r} else ∅ := by
        ext j
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hj, hj2⟩
          have hm := a.gens_subset hj
          simp only [Finset.mem_inter, Finset.mem_Icc] at hm
          have : j ≠ dn r := fun e => hS (e ▸ hm.1)
          obtain rfl : j = up r := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
          simp [hj]
        · intro hj
          split_ifs at hj with hu
          · obtain rfl := Finset.mem_singleton.1 hj
            exact ⟨hu, by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega⟩
          · simp at hj
      rw [this]; split_ifs <;> simp
    have hcard := Finset.card_filter_add_card_filter_not (s := a.gens) (p := fun j => 2 < j)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn
      (fun i hi j hj e => by
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj e
        omega)]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [hlow] at hcard
    split_ifs at hcard ⊢ <;> omega

/-- The Maslov grading of inputs without repeated exterior generators. -/
theorem sum_maslov_eq (hS : S ⊆ Finset.Icc 1 m) : ∀ as : List (PureElement m k S),
    (as.map PureElement.maslov).sum = (as.map fun a => (a.gens.card : ℤ)).sum -
      ∑ t ∈ S, (DAOperations.inputWeight as t : ℤ)
  | [] => by simp [DAOperations.inputWeight]
  | a :: l => by
    rw [List.map_cons, List.sum_cons, sum_maslov_eq hS l, PureElement.maslov,
      Finset.inter_eq_left.2 hS]
    simp only [DAOperations.inputWeight, List.map_cons, List.sum_cons, Nat.cast_add,
      Finset.sum_add_distrib]
    ring

/-- The weights at the upward leg and the exterior generators there. -/
theorem inputWeight_up (r : Bool) : ∀ as : List (PureElement m k S),
    (DAOperations.inputWeight as (up r) : ℤ) =
      (as.map fun a => ((a.weight (up r) : ℤ) + if up r ∈ a.gens then 1 else 0)).sum +
        (as.map fun a => if up r ∈ a.gens then (1 : ℤ) else 0).sum
  | [] => by simp [DAOperations.inputWeight]
  | a :: l => by
    have := inputWeight_up r l
    simp only [DAOperations.inputWeight, List.map_cons, List.sum_cons, Nat.cast_add,
      PureElement.totalWeight] at this ⊢
    split_ifs <;> simp only [Nat.cast_ofNat, Nat.cast_zero] <;> omega

end MinimumQuotient

open MinimumQuotient

variable {m k : ℕ} {S : Finset ℕ}

/-- Membership among the points below a leftmost minimum. -/
theorem mem_minimumPoints_one {t : ℕ} (ht : 1 ≤ t) :
    t ∈ minimumPoints 1 S ↔ t + 2 ∈ S := by
  simp only [minimumPoints_eq_image, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨s, ⟨h2, h1, hs⟩, e⟩
    split_ifs at e
    · omega
    · rwa [show t + 2 = s by omega]
  · exact fun h => ⟨t + 2, ⟨by omega, by omega, h⟩, by simp⟩

/-- The operations of a leftmost minimum preserve the Maslov grading. -/
theorem minimum_one_maslov (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 1 + 1 ∉ S) {x y : MinGen m k}
    {as : List (PureElement m k S)} {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)}
    (h : coeff ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).op x as y) b ≠ 0) :
    b.maslov = (as.map PureElement.maslov).sum + as.length - 1 := by
  set r := decide (2 ∈ S) with hr
  have hdn : dn r ∉ S := dn_notMem h12
  have hup : up r ∈ S := by
    have : 1 ∈ S ∨ 2 ∈ S := by by_cases h2 : 2 ∈ S <;> simp [h2, h12]
    by_cases h2 : 2 ∈ S <;> simp [hr, h2, up] <;> simp_all
  obtain ⟨a, l, rfl, hf, -, hs, -, -, hw, hg⟩ := firstMinimum_coeff h
  obtain ⟨-, hmas⟩ := spells_balance hdn (values_ofState r x.1.1).2 hs
  have hcard := card_outGens (r := r) hdn (a :: l) hf.2.1
  rw [sum_maslov_eq hS]
  have hout : (∑ t ∈ minimumPoints 1 S ∩ Finset.Icc 1 (m - 2), (b.totalWeight t : ℤ)) =
      ∑ t ∈ S.erase (up r), (DAOperations.inputWeight (a :: l) t : ℤ) := by
    refine Finset.sum_nbij' (· + 2) (· - 2) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => by simp)
      (fun t ht => ?_) (fun t ht => ?_)
    · simp only [Finset.mem_inter, Finset.mem_Icc] at ht
      refine Finset.mem_erase.2 ⟨?_, (mem_minimumPoints_one ht.2.1).1 ht.1⟩
      rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · obtain ⟨hne, ht⟩ := Finset.mem_erase.1 ht
      have hne' : t ≠ dn r := fun e => hdn (e ▸ ht)
      have := Finset.mem_Icc.1 (hS ht)
      have h3 : 3 ≤ t := by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      refine Finset.mem_inter.2 ⟨(mem_minimumPoints_one (show 1 ≤ t - 2 by omega)).2 ?_,
        Finset.mem_Icc.2 (by omega)⟩
      rwa [show t - 2 + 2 = t by omega]
    · obtain ⟨hne, ht⟩ := Finset.mem_erase.1 ht
      have hne' : t ≠ dn r := fun e => hdn (e ▸ ht)
      have := Finset.mem_Icc.1 (hS ht)
      show t - 2 + 2 = t
      rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
    · simp only [Finset.mem_inter, Finset.mem_Icc] at ht
      rw [totalWeight_out hf hw hg ht.2.1]
  rw [PureElement.maslov, hout, ← Finset.add_sum_erase S _ hup, hg]
  have := inputWeight_up r (a :: l)
  omega

/-- The two legs of a leftmost minimum are joined, the other points go straight through. -/
theorem minimum_one_isOrientedMatching (hm : 1 + 1 ≤ m) (h12 : 1 ∈ S ↔ 1 + 1 ∉ S) :
    DAOperations.IsOrientedMatching (m - 2) (minimumPoints 1 S) m S (minimumArcs 1) := by
  rintro (t | t) hp
  · simp only [DAOperations.boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc] at hp
    have e : shiftUp 1 t = t + 2 := by simp [shiftUp]; omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, e, DAOperations.boundaryPoints,
        Finset.inr_mem_disjSum, Finset.mem_Icc, DAOperations.IsUpward]
    · omega
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
    · exact fun h => nomatch h
    · simp [mem_minimumPoints_one hp.1]
  · simp only [DAOperations.boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    by_cases h1 : t = 1
    · subst h1
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [minimumArcs, DAOperations.boundaryPoints, DAOperations.IsUpward] <;> grind
    by_cases h2 : t = 1 + 1
    · subst h2
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [minimumArcs, DAOperations.boundaryPoints, DAOperations.IsUpward] <;> grind
    have e : shiftUp 1 (t - 2) = t := by simp only [shiftUp]; split_ifs <;> omega
    have ht : ¬ t < 1 := by omega
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, h1, h2, ht, if_false, e,
        DAOperations.boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc,
        DAOperations.IsUpward]
    · omega
    · exact fun h => nomatch h
    · simp [mem_minimumPoints_one (S := S) (show 1 ≤ t - 2 by omega),
        show t - 2 + 2 = t by omega]

/-- The operations of a leftmost minimum are balanced on every arc. -/
theorem minimum_one_balance (h12 : 1 ∈ S ↔ 1 + 1 ∉ S) {x y : MinGen m k}
    {as : List (PureElement m k S)} {b : PureElement (m - 2) (k - 1) (minimumPoints 1 S)}
    (h : coeff ((reducedMinimumOver m k (minimumPoints 1 S) 1 S).op x as y) b ≠ 0) :
    ∀ p ∈ DAOperations.boundaryPoints (m - 2) m,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ minimumPoints 1 S then -1 else 1)
        (fun t => if t ∈ S then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ :=
        Sum.elim (fun _ => 0) (fun t => (DAOperations.inputWeight as t : ℚ) / 2)
      0 + (σ p * inp p + σ (minimumArcs 1 p) * inp (minimumArcs 1 p)) =
        0 + (σ p * out p + σ (minimumArcs 1 p) * out (minimumArcs 1 p)) := by
  set r := decide (2 ∈ S) with hr
  obtain ⟨a, l, rfl, hf, -, hs, -, -, hw, hg⟩ := firstMinimum_coeff h
  obtain ⟨hleg, -⟩ := spells_balance (dn_notMem h12) (values_ofState r x.1.1).2 hs
  have h12' : DAOperations.inputWeight (a :: l) 1 = DAOperations.inputWeight (a :: l) (1 + 1) := by
    rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hleg <;> simp only [Nat.reduceAdd] <;>
      omega
  rintro (t | t) hp
  · simp only [DAOperations.boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc] at hp
    have e : shiftUp 1 t = t + 2 := by simp [shiftUp]; omega
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, e, mul_zero, zero_add, add_zero,
      totalWeight_out hf hw hg hp.1, if_congr (mem_minimumPoints_one (S := S) hp.1) rfl rfl]
  · simp only [DAOperations.boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    by_cases h1 : t = 1
    · subst h1
      simp only [minimumArcs, Sum.elim_inr, if_true, mul_zero, zero_add, add_zero, ← h12']
      by_cases hm : 1 ∈ S
      · simp [hm, show ¬ 1 + 1 ∈ S from h12.1 hm]
      · simp [hm, show 1 + 1 ∈ S from not_not.1 fun hn => hm (h12.2 hn)]
    by_cases h2 : t = 1 + 1
    · subst h2
      simp only [minimumArcs, Sum.elim_inr, h1, if_false, if_true, mul_zero, zero_add, add_zero,
        ← h12']
      by_cases hm : 1 ∈ S
      · simp [hm, show ¬ 1 + 1 ∈ S from h12.1 hm]
      · simp [hm, show 1 + 1 ∈ S from not_not.1 fun hn => hm (h12.2 hn)]
    have ht : ¬ t < 1 := by omega
    have e : t - 2 + 2 = t := by omega
    simp only [minimumArcs, Sum.elim_inl, Sum.elim_inr, h1, h2, ht, if_false, mul_zero, zero_add,
      add_zero, totalWeight_out hf hw hg (show 1 ≤ t - 2 by omega), e,
      if_congr (mem_minimumPoints_one (S := S) (show 1 ≤ t - 2 by omega)) rfl rfl]

/-- The bimodule of a leftmost minimum is a type DA bimodule. -/
theorem minimum_one_isDABimodule (hS : S ⊆ Finset.Icc 1 m) (hm : 1 + 1 ≤ m)
    (h12 : 1 ∈ S ↔ 1 + 1 ∉ S) :
    (reducedMinimumOver m k (minimumPoints 1 S) 1 S).IsDABimodule where
  outgoing x as y b hb := by
    obtain ⟨a, l, -, -, -, -, e1, e2, -, -⟩ := firstMinimum_coeff (x := x) (y := y) hb
    exact ⟨e1, e2⟩
  incoming x as y h := by
    by_contra hn
    exact h (if_neg fun hc => hn hc.1)
  unit_self x := by
    refine (firstMinimum_op_cons x x _ []).trans ?_
    rw [if_pos ⟨⟨⟨rfl, rfl⟩, List.pairwise_singleton _ _, by simp⟩, rfl, _,
      Or.inl ⟨⟨_, rfl, rfl, rfl, rfl, by simp [PureElement.idem]⟩, (values_ofState _ x.1.1).2⟩⟩]
    have hg : outGens [(PureElement.idem x.1 : PureElement m k S)] = ∅ := by
      simp [outGens, PureElement.idem]
    have hw : outWeight [(PureElement.idem x.1 : PureElement m k S)] = fun _ => 0 := by
      funext t; simp [outWeight, PureElement.idem]
    show ofOption _ = ofOption (some (PureElement.idem (belowMinimum x.1 x.2)))
    exact congrArg ofOption ((congrArg₂ (PureElement.ofData _ _) hw hg).trans
      (PureElement.ofData_self (PureElement.idem (belowMinimum x.1 x.2))))
  unit_other x y h := (firstMinimum_op_cons x y _ []).trans
    (if_neg fun hh => h (Subtype.ext (hh.2.1.trans rfl).symm))
  unit_among x as y hl hs := by
    obtain ⟨s, hs⟩ := hs
    by_contra hne
    refine hne (if_neg fun hc => ?_)
    rcases hc.2.2 with ⟨a, rfl, -⟩ | hp
    · simp at hl
    · exact not_isPath_of_idem as _ _ hs hp
  maslov_op x as y b hb := by
    have := minimum_one_maslov hS h12 (x := x) (y := y) hb
    show b.maslov + 0 = 0 + _ + _ - 1
    omega
  alexander_op x as y b hb :=
    (reducedMinimumOver m k (minimumPoints 1 S) 1 S).alexander_of_balance
      (minimum_one_isOrientedMatching hm h12) (fun _ _ => 0) (fun _ => (by simp : (0 : ℚ) = _))
      x y as b (minimum_one_balance h12 (x := x) (y := y) hb)
  structure_eq x as y := minimum_one_structure_eq m k S h12 x as y

end BorderedKnot
