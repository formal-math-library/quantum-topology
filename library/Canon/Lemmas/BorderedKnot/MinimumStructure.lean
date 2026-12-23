/-
The structure equation of the bimodule of a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.MinimumLowering
import Canon.Lemmas.BorderedKnot.MinimumWalk
import Canon.Lemmas.BorderedKnot.OperationsBridge
import Canon.Lemmas.BorderedKnot.PureOption

/-!
# The bimodule of a leftmost minimum satisfies the structure equation

An output of the minimum with the generator it leads to is lifted to a retained element of the
quotient module.  The lift takes the operations of the minimum to the transferred operations, so
their relation is the structure equation.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.minimum_one_structure_eq`: the structure equation.
-/

open Finsupp

namespace BorderedKnot.MinimumQuotient

open SliceState SlicePure SliceAlgebra Coefficients MinimumLowering MinimumVertex

attribute [local instance] Classical.propDecidable
attribute [local simp] up_ne_dn dn_ne_up

variable {m k : ℕ} {S S₂ : Finset ℕ}

/-- The generators of a leftmost minimum. -/
abbrev MinGen (m k : ℕ) := {z : IdemState m k // IsPreferred m 1 z.1}

/-- Preferred states of a leftmost minimum are preferred. -/
theorem preferred_of_gen (y : MinGen m k) : Preferred y.1.1 :=
  ⟨y.2.2.1, y.2.2.2⟩

/-- The state below a leftmost minimum is the lowering of the state above. -/
theorem isLowering_belowMinimum (y : MinGen m k) :
    IsLowering y.1.1 (belowMinimum y.1 y.2).1 := by
  obtain ⟨-, h1, h02⟩ := y.2
  have hk : 0 < k := by
    have := y.1.card
    rcases h02 with h | h <;> have := Finset.card_pos.2 ⟨_, h⟩ <;> omega
  refine ⟨fun a ha => ?_, ?_, by have := (belowMinimum y.1 y.2).card; have := y.1.card; omega⟩
  all_goals simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, mergeInterval]
  · constructor
    · rintro ⟨b, ⟨-, hb⟩, e⟩
      split_ifs at e <;> try omega
      rwa [show a + 2 = b by omega]
    · intro h
      refine ⟨a + 2, ⟨by split_ifs <;> omega, h⟩, ?_⟩
      split_ifs <;> omega
  · constructor
    · rintro ⟨b, ⟨hb', hb⟩, e⟩
      split_ifs at hb' <;> split_ifs at e <;> try omega
      · have : b = 0 := by
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with h | rfl | rfl
          · exact h
          · exact absurd hb h1
          · exact absurd rfl hb'
        subst this
        exact ⟨hb, ‹1 + 1 ∈ y.1.1›⟩
      · exact absurd (show b = 2 by
          rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with rfl | rfl | h
          · exact absurd rfl hb'
          · exact absurd hb h1
          · exact h) (fun e' => by subst e'; exact ‹1 + 1 ∉ y.1.1› hb)
    · rintro ⟨h0, h2⟩
      exact ⟨0, ⟨by simp [h2], h0⟩, by norm_num⟩

/-- The union of the exterior generators of a list of inputs. -/
theorem mem_foldr_gens {as : List (PureElement m k S)} {j : ℕ} :
    j ∈ ((as.map fun b => b.gens).foldr (· ∪ ·) ∅) ↔ ∃ a ∈ as, j ∈ a.gens := by
  induction as <;> simp [*]

/-- Inputs that follow on one another add up to a pure element with the parities of the
counts. -/
theorem sum_of_composable : ∀ (as : List (PureElement m k S)) (x y : IdemState m k),
    DAOperations.Composable x as y →
      (∀ t, |countFrom x.1 t - countFrom y.1 t| ≤ (as.map fun b => b.weight t).sum) ∧
      (∀ t, Even ((((as.map fun b => b.weight t).sum : ℕ) : ℤ) - (countFrom x.1 t - countFrom y.1 t))) ∧
      ∀ t, t = 0 ∨ m < t → (as.map fun b => b.weight t).sum = 0
  | [], x, y, h => by
    obtain rfl : x = y := h
    simp
  | a :: as, x, y, ⟨e, h⟩ => by
    obtain ⟨h1, h2, h3⟩ := sum_of_composable as a.right y h
    subst e
    refine ⟨fun t => ?_, fun t => ?_, fun t ht => by simp [a.support t ht, h3 t ht]⟩
    · have := abs_le.1 (h1 t)
      have := abs_le.1 (a.min_le t)
      rw [List.map_cons, List.sum_cons, Nat.cast_add, abs_le]
      omega
    · have := (a.parity t).add (h2 t)
      rw [List.map_cons, List.sum_cons, Nat.cast_add]
      rw [Int.even_iff] at this ⊢
      omega

/-- Without repeated exterior generators away from the first two points, the total weights add
up to the weights and two for each generator. -/
theorem inputWeight_eq : ∀ (as : List (PureElement m k S)),
    (as.Pairwise fun (a b : PureElement m k S) => ∀ j ∈ a.gens, 2 < j → j ∉ b.gens) →
      ∀ t, 2 < t → DAOperations.inputWeight as t = (as.map fun b => b.weight t).sum +
        if t ∈ ((as.map fun b => b.gens).foldr (· ∪ ·) ∅) then 2 else 0
  | [], _, t, _ => by simp [DAOperations.inputWeight]
  | a :: as, h, t, ht => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    have := inputWeight_eq as h2 t ht
    simp only [DAOperations.inputWeight, List.map_cons, List.sum_cons, List.foldr_cons,
      Finset.mem_union, PureElement.totalWeight] at this ⊢
    rw [this]
    by_cases hj : t ∈ a.gens
    · have : t ∉ ((as.map fun b => b.gens).foldr (· ∪ ·) ∅) := fun hh => by
        obtain ⟨b, hb, hb'⟩ := mem_foldr_gens.1 hh
        exact h1 b hb t hj ht hb'
      simp [hj, this]; omega
    · simp [hj]; omega

/-- The values of a kind at the downward leg have the parity of the interval `0`. -/
theorem values_ofState (r : Bool) (y : Finset ℕ) :
    (values (ofState r y)).1 = (if decide (0 ∈ y) = r then 1 else 0) ∧
      (ofState r y).IsBoundary := by
  unfold ofState
  split_ifs <;> simp [values, MinimumVertex.IsBoundary]

/-- The vertex reached has the parity of the weight at the downward leg. -/
theorem stepVertex_parity {P Q : ℕ} {C : Bool} {v : MinimumVertex}
    (h : stepVertex P Q C = some v) : (values v).1 % 2 = P % 2 := by
  unfold stepVertex at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [values] <;> omega

/-- A path ends at a vertex with the parity of the weights at the downward leg. -/
theorem isPath_parity {r : Bool} : ∀ (as : List (PureElement m k S)) (u w : MinimumVertex),
    MinimumVertex.IsPath r u as w →
      w.IsBoundary ∧
        ((values u).1 + (as.map fun b => b.weight (dn r)).sum) % 2 = (values w).1 % 2
  | [], _, _, h => h.elim
  | a :: as, u, w, h => by
    have key : ∀ v, edgeOf r a u = some v →
        ((values u).1 + a.weight (dn r)) % 2 = (values v).1 % 2 := fun v hv => by
      have e : edgeOf r a u =
          edge (a.weight (dn r)) (a.weight (up r)) (decide (up r ∈ a.gens)) u := by
        cases r <;> simp [edgeOf, up, dn]
      exact (stepVertex_parity ((edge_eq_stepVertex _ _ _ u v).1 (Or.inl (e ▸ hv))).2).symm
    cases as with
    | nil =>
      obtain ⟨he, hw⟩ := h
      exact ⟨hw, by simpa using key w he⟩
    | cons b as =>
      obtain ⟨v, he, -, hp⟩ := h
      obtain ⟨hw, hpar⟩ := isPath_parity (b :: as) v w hp
      have := key v he
      simp only [List.map_cons, List.sum_cons] at hpar ⊢
      exact ⟨hw, by omega⟩

/-- Inputs from one preferred state to another spell a path to the vertex of the second exactly
when they spell a path. -/
theorem spells_ofState (r : Bool) (x y : MinGen m k) (as : List (PureElement m k S))
    (hc : DAOperations.Composable x.1 as y.1) :
    Spells r (ofState r x.1.1) as ↔
      (MinimumVertex.IsLoop r (ofState r x.1.1) as (ofState r y.1.1) ∨
        MinimumVertex.IsPath r (ofState r x.1.1) as (ofState r y.1.1)) := by
  constructor
  · rintro ⟨w, hw⟩
    have hpar : w.IsBoundary ∧
        ((values (ofState r x.1.1)).1 + (as.map fun b => b.weight (dn r)).sum) % 2 =
          (values w).1 % 2 := by
      rcases hw with ⟨⟨a, rfl, rfl, h1, h2, -⟩, hb⟩ | hp
      · exact ⟨hb, by cases r <;> simp [dn, h1, h2]⟩
      · exact isPath_parity as _ _ hp
    obtain ⟨hb, hpar⟩ := hpar
    suffices e : w = ofState r y.1.1 by
      subst e
      exact hw.imp_left (·.1)
    obtain ⟨h1, h2, -⟩ := sum_of_composable as x.1 y.1 hc
    have hd := h2 (dn r)
    rw [Int.even_iff] at hd
    obtain ⟨px1, px2, -⟩ := (preferred_of_gen x).countFrom_low
    obtain ⟨py1, py2, -⟩ := (preferred_of_gen y).countFrom_low
    rw [x.1.card] at px1
    rw [y.1.card] at py1
    have hgap : countFrom x.1.1 (dn r) - countFrom y.1.1 (dn r) =
        ind y.1.1 0 - ind x.1.1 0 := by
      cases r <;> simp [dn, px2, py2, px1, py1]
    rw [hgap] at hd
    rw [(values_ofState r x.1.1).1] at hpar
    generalize (as.map fun b => b.weight (dn r)).sum = N at hd hpar
    have hval : (values w).1 % 2 = (values (ofState r y.1.1)).1 % 2 := by
      rw [(values_ofState r y.1.1).1]
      unfold SliceState.ind at hd
      cases r <;> by_cases ha : 0 ∈ x.1.1 <;> by_cases hb' : 0 ∈ y.1.1 <;>
        simp [ha, hb'] at hd hpar ⊢ <;> omega
    unfold ofState at hval ⊢
    cases w <;> simp [MinimumVertex.IsBoundary] at hb <;> split_ifs at hval ⊢ <;>
      simp_all [values]
  · exact fun h => ⟨_, h.imp_left fun hl => ⟨hl, (values_ofState r x.1.1).2⟩⟩

/-- The data above a leftmost minimum of an element below it that leads to a state. -/
def liftData (r : Bool) (x y : Finset ℕ) (W : ℕ → ℕ) (J : Finset ℕ) : SlicePure :=
  coreElem r (liftState x) y (fun t => W (t - 2)) (J.image (· + 2))

/-- A pair of an output and a generator, lifted. -/
noncomputable def lift (r : Bool) (p : PureElement (m - 2) (k - 1) S₂ × MinGen m k) :
    Retained r m →₀ ZMod 2 :=
  proj r m (cls r m (liftData r p.1.left.1 p.2.1.1 p.1.weight p.1.gens))

/-- An element of the kind of its state is retained. -/
theorem core_coreElem (r : Bool) (x y : Finset ℕ) (W : ℕ → ℕ) (J : Finset ℕ) :
    Core r (coreElem r x y W J) := by
  unfold Core coreElem ofState
  by_cases h : decide (0 ∈ y) = r <;> simp [h, values]

variable {r : Bool}

/-- Lifted data are admissible. -/
theorem adm_liftData {x' : IdemState (m - 2) (k - 1)} {y : MinGen m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (h1 : ∀ t, |countFrom x'.1 t - countFrom (belowMinimum y.1 y.2).1 t| ≤ W t)
    (h2 : ∀ t, Even ((W t : ℤ) -
      (countFrom x'.1 t - countFrom (belowMinimum y.1 y.2).1 t))) (h0 : W 0 = 0)
    (hJ : ∀ j ∈ J, 1 ≤ j) :
    Adm r m (liftData r x'.1 y.1.1 W J) ∧ LeftLifted (liftData r x'.1 y.1.1 W J) := by
  have hm := y.2.1.2
  have hlow := isLowering_belowMinimum y
  obtain ⟨py1, py2, -, -⟩ := (preferred_of_gen y).countFrom_low
  obtain ⟨l1, l2, -⟩ := countFrom_liftState_low x'.1
  rw [y.1.card] at py1
  rw [x'.card] at l1 l2
  have hk : 0 < k := by
    have := hlow.2.2; have := y.1.card; omega
  have hval : ∀ t, ((countFrom (liftState x'.1) t - countFrom y.1.1 t) : ℤ) =
      if t = 0 then 0 else if t = 1 then ind y.1.1 0 else if t = 2 then ind y.1.1 0 - 1
        else countFrom x'.1 (t - 2) - countFrom (belowMinimum y.1 y.2).1 (t - 2) := by
    intro t
    rcases t with _ | _ | _ | t
    · rw [countFrom_zero, countFrom_zero, card_liftState, x'.card, y.1.card]
      simp; omega
    · simp [l1, py1]; omega
    · simp [l2, py2, py1]; omega
    · rw [countFrom_liftState x'.1 (t + 1), hlow.countFrom_eq (by omega)]
      simp
  have hind : ind y.1.1 0 = if 0 ∈ y.1.1 then 1 else 0 := rfl
  refine ⟨⟨⟨?_, y.1.le, by
      show (liftState x'.1).card = y.1.1.card
      rw [card_liftState, x'.card, y.1.card]; omega, fun t => ?_⟩,
    fun t => ?_, ?_⟩, zero_notMem_liftState⟩
  · intro a ha
    rcases mem_liftState.1 ha with rfl | ⟨_, h⟩
    · omega
    · have := x'.le _ h; omega
  · show |countFrom (liftState x'.1) t - countFrom y.1.1 t| ≤ _
    rw [hval t]
    simp only [liftData, coreElem, ofState, hind]
    rcases t with _ | _ | _ | t
    · rw [if_neg (show 0 ≠ dn r by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
        if_neg (show 0 ≠ up r by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega)]
      simp
    · cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]
    · cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]
    · have := h1 (t + 1)
      cases r <;> simpa [up, dn] using this
  · show Even (_ - (countFrom (liftState x'.1) t - countFrom y.1.1 t))
    rw [hval t]
    simp only [liftData, coreElem, ofState, hind]
    rcases t with _ | _ | _ | t
    · cases r <;> simp [up, dn, h0]
    · cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]
    · cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]
    · have := h2 (t + 1)
      cases r <;> simpa [up, dn] using this
  · simp only [liftData, coreElem, Finset.mem_union, Finset.mem_erase, Finset.mem_image]
    rintro (⟨-, b, hb', hb⟩ | h)
    · rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> have := hJ b hb' <;> omega
    · split_ifs at h <;> simp at h

/-- The lift of data that may vanish is the class of the lifted data. -/
theorem spread_lift (x' : IdemState (m - 2) (k - 1)) (y : MinGen m k) (W : ℕ → ℕ) (J : Finset ℕ)
    (h1 : ∀ t, |countFrom x'.1 t - countFrom (belowMinimum y.1 y.2).1 t| ≤ W t)
    (h2 : ∀ t, Even ((W t : ℤ) -
      (countFrom x'.1 t - countFrom (belowMinimum y.1 y.2).1 t)))
    (h3 : ∀ t, t = 0 ∨ m - 2 < t → W t = 0) (h4 : J ⊆ S₂ ∩ Finset.Icc 1 (m - 2)) :
    spread (fun b => lift r (b, y))
        (toFinsupp (ofOption (PureElement.ofData (S := S₂) x' (belowMinimum y.1 y.2) W J))) =
      proj r m (cls r m (liftData r x'.1 y.1.1 W J)) := by
  obtain ⟨hA, hL⟩ := adm_liftData (r := r) (J := J) h1 h2 (h3 0 (Or.inl rfl))
    fun j hj => (Finset.mem_Icc.1 (Finset.mem_inter.1 (h4 hj)).2).1
  have hiff := vanishes_lower (W := (liftData r x'.1 y.1.1 W J).weight)
    (J := (liftData r x'.1 y.1.1 W J).gens) y.2.1.2 (preferred_of_gen y)
    (isLowering_belowMinimum y) hA.pure (by
      simp only [liftData, coreElem, ofState]
      cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]) (W' := W) (fun t ht => by
      simp only [liftData, coreElem]
      rw [if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
        if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega)]
      simp)
  by_cases hv : Vanishes (m - 2) x'.1 (belowMinimum y.1 y.2).1 W
  · rw [show PureElement.ofData (S := S₂) x' (belowMinimum y.1 y.2) W J = none from
        dif_neg fun h => h.2.2.2.2 hv, ofOption, map_zero, map_zero,
      cls_of_lost (Or.inl (hiff.2 hv)), map_zero]
  · rw [show PureElement.ofData (S := S₂) x' (belowMinimum y.1 y.2) W J =
        some ⟨x', belowMinimum y.1 y.2, W, J, h1, h2, h3, h4, hv⟩ from
        dif_pos ⟨h1, h2, h3, h4, hv⟩, ofOption, toFinsupp_basisElem, spread_single, lift]

/-- A pair leads to its generator when the output ends at the state below it. -/
def Leads (p : PureElement (m - 2) (k - 1) S₂ × MinGen m k) : Prop :=
  p.1.right = belowMinimum p.2.1 p.2.2

/-- The lift of a pair that leads to its generator is one retained element. -/
theorem exists_lift {p : PureElement (m - 2) (k - 1) S₂ × MinGen m k} (hp : Leads p) :
    ∃ q : Retained r m, q.1.1 = liftData r p.1.left.1 p.2.1.1 p.1.weight p.1.gens ∧
      lift r p = single q 1 := by
  obtain ⟨b, y⟩ := p
  replace hp : b.right = belowMinimum y.1 y.2 := hp
  have hmin := hp ▸ b.min_le
  have hpar := hp ▸ b.parity
  have hnv := hp ▸ b.not_vanishes
  obtain ⟨hA, hL⟩ := adm_liftData (r := r) (J := b.gens) hmin hpar
    (b.support 0 (Or.inl rfl)) fun j hj =>
      (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset hj)).2).1
  have hv : ¬ Lost m (liftData r b.left.1 y.1.1 b.weight b.gens) := by
    rintro (h | h)
    · refine hnv ?_
      refine (vanishes_lower (W := (liftData r b.left.1 y.1.1 b.weight b.gens).weight)
        (J := (liftData r b.left.1 y.1.1 b.weight b.gens).gens) y.2.1.2 (preferred_of_gen y)
        (isLowering_belowMinimum y) hA.pure ?_ fun t ht => ?_).1 h
      · simp only [liftData, coreElem, ofState]
        cases r <;> simp [up, dn] <;> split_ifs <;> simp [values]
      · simp only [liftData, coreElem]
        rw [if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
          if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega)]
        simp
    · simp only [liftData, coreElem, ofState] at h
      cases r <;> simp [up, dn] at h <;> split_ifs at h <;> simp [values] at h
  refine ⟨⟨⟨_, hA, hL, hv⟩, core_coreElem r _ _ _ _⟩, rfl, ?_⟩
  show proj r m (cls r m (liftData r b.left.1 y.1.1 b.weight b.gens)) = _
  rw [cls, dif_pos ⟨hA, hL, hv⟩, proj, spread_single,
    dif_pos (show Core r (liftData r b.left.1 y.1.1 b.weight b.gens) from
      core_coreElem r _ _ _ _)]

/-- Pairs that lead to their generators are fixed by their lifts. -/
theorem liftData_injective {p p' : PureElement (m - 2) (k - 1) S₂ × MinGen m k} (hp : Leads p)
    (hp' : Leads p') (h : liftData r p.1.left.1 p.2.1.1 p.1.weight p.1.gens =
      liftData r p'.1.left.1 p'.2.1.1 p'.1.weight p'.1.gens) : p = p' := by
  obtain ⟨b, y⟩ := p
  obtain ⟨b', y'⟩ := p'
  simp only [liftData, coreElem, SlicePure.mk.injEq] at h
  obtain ⟨hl, hy, hw, hg⟩ := h
  obtain rfl : y = y' := Subtype.ext (Subtype.ext hy)
  refine Prod.ext (PureElement.ext (Subtype.ext ?_) (hp.trans hp'.symm) (funext fun t => ?_) ?_) rfl
  · ext a
    have := Finset.ext_iff.1 hl (a + 2)
    simpa [mem_liftState] using this
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [b.support 0 (Or.inl rfl), b'.support 0 (Or.inl rfl)]
    · have := congrFun hw (t + 2)
      rwa [if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
        if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
        if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega),
        if_neg (by rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega), Nat.add_sub_cancel] at this
  · have e : ∀ c : PureElement (m - 2) (k - 1) S₂, ∀ a, 1 ≤ a → (a ∈ c.gens ↔
        a + 2 ∈ (c.gens.image (· + 2)).erase (up r) ∪
          if (values (ofState r y.1.1)).2.2 then {up r} else ∅) := fun c a ha1 => by
      have hne : 1 ≤ a → a + 2 ≠ up r := fun _ => by
        rcases legs r with ⟨e, e'⟩ | ⟨e, e'⟩ <;> omega
      have hpos : a ∈ c.gens → 1 ≤ a := fun ha =>
        (Finset.mem_Icc.1 (Finset.mem_inter.1 (c.gens_subset ha)).2).1
      constructor
      · intro ha
        simp [hne (hpos ha), ha]
      · intro ha
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_image, add_left_inj,
          exists_eq_right] at ha
        rcases ha with ⟨-, ha⟩ | ha
        · exact ha
        · split_ifs at ha
          · exact absurd (Finset.mem_singleton.1 ha) (hne ha1)
          · simp at ha
    ext a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · constructor <;> intro h0
      · exact absurd (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset h0)).2).1 (by omega)
      · exact absurd (Finset.mem_Icc.1 (Finset.mem_inter.1 (b'.gens_subset h0)).2).1 (by omega)
    · rw [e b a ha, e b' a ha, hg]

/-- Combinations of pairs that lead to their generators vanish when their lifts do. -/
theorem eq_zero_of_spread_lift {v : PureElement (m - 2) (k - 1) S₂ × MinGen m k →₀ ZMod 2}
    (hv : ∀ p ∈ v.support, Leads p) (h : spread (lift r) v = 0) : v = 0 := by
  let back : Retained r m → PureElement (m - 2) (k - 1) S₂ × MinGen m k →₀ ZMod 2 := fun q =>
    if hq : ∃ p, Leads p ∧ q.1.1 = liftData r p.1.left.1 p.2.1.1 p.1.weight p.1.gens then
      single hq.choose 1 else 0
  have e : spread back (spread (lift r) v) = v := by
    rw [spread_spread]
    refine (spread_congr (g := fun p => single p 1) fun p hp => ?_).trans ?_
    · obtain ⟨q, hq, e⟩ := exists_lift (r := r) (hv p hp)
      have hex : ∃ p', Leads p' ∧
          q.1.1 = liftData r p'.1.left.1 p'.2.1.1 p'.1.weight p'.1.gens := ⟨p, hv p hp, hq⟩
      rw [e, spread_single]
      simp only [back, dif_pos hex]
      rw [liftData_injective hex.choose_spec.1 (hv p hp) (hex.choose_spec.2.symm.trans hq)]
    · simp [spread, Finsupp.linearCombination_apply]
  rw [← e, h, map_zero]

end BorderedKnot.MinimumQuotient
