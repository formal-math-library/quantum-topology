/-
The steps of a maximum at two that a leftmost minimum below it can read.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstZigzag

/-!
# The steps of the zigzag of a leftmost minimum

A step of the maximum is a loop, a switch or an input pushed forward, and from a given generator
it is fixed by its kind.  Read by the minimum, a kind is a label of its operation graph, so the
sequences of steps that contribute with one input are few.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.ZigzagKind.steps_eq`: steps are fixed by their kinds and inputs.
* `BorderedKnot.ZigzagKind.reads_of_spells`: contributing steps spell a path of labels.
-/

namespace BorderedKnot

open SliceState SliceAlgebra MinimumQuotient DAOperations MinimumVertex

attribute [local instance] Classical.propDecidable

/-- The kinds of steps of a maximum. -/
inductive ZigzagKind : Type
  /-- the loop at a generator -/
  | loop
  /-- the switch to the other generator with the same state above -/
  | switch
  /-- an input pushed forward -/
  | input
  deriving DecidableEq

namespace ZigzagKind

variable {m k : ℕ} {S : Finset ℕ} {u : Bool}

/-- The kind of a step. -/
noncomputable def ofStep (s : (maximum m k S 2 u).Step) : ZigzagKind :=
  if s.1 ≠ [] then input else if s.2.1.gens = ∅ then switch else loop

/-- The label of a kind at the downward and the upward leg of the minimum, and whether the
exterior generator of the upward one divides it, for an input of weight `w` at the first point. -/
def label (u : Bool) (w : ℕ) (c : Bool) : ZigzagKind → ℕ × ℕ × Bool
  | loop => bif u then (0, 0, true) else (2, 0, false)
  | switch => bif u then (0, 1, false) else (1, 0, false)
  | input => bif u then (w, 0, false) else (0, w, c)

/-- The vertex a kind leads to. -/
def next (u : Bool) (w : ℕ) (c : Bool) (κ : ZigzagKind) (v : MinimumVertex) :
    Option MinimumVertex :=
  edge (κ.label u w c).1 (κ.label u w c).2.1 (κ.label u w c).2.2 v

/-- The kinds spell a path that reads exactly one input, none of it before when `done` is false. -/
def Reads (u : Bool) (w : ℕ) (c : Bool) : MinimumVertex → Bool → List ZigzagKind → Prop
  | _, _, [] => False
  | v, done, [κ] => (∃ v', κ.next u w c v = some v' ∧ v'.IsBoundary) ∧
      (done = false ↔ κ = input)
  | v, done, κ :: κ' :: r => ∃ v', κ.next u w c v = some v' ∧ ¬ v'.IsBoundary ∧
      (κ = input → done = false) ∧ Reads u w c v' (done || decide (κ = input)) (κ' :: r)

/-- The upward points in the middle, at the first two of them. -/
theorem decide_two_mem : decide (2 ∈ maximumPoints 2 u S) = u := by
  have h : ∀ a, shiftUp 2 a ≠ 2 := fun a => by unfold shiftUp; split_ifs <;> omega
  cases u <;> simp [maximumPoints, h]

/-- The data of a step of given kind. -/
theorem step_data {y z : MaxGen m k 2} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints 2 u S)}
    (h : coeff ((maximum m k S 2 u).op y as z) b ≠ 0) :
    b.left = y.1 ∧ b.right = z.1 ∧
      ((ofStep (as, b, z) = loop ∧ as = [] ∧ z = y ∧
          b.weight = SlicePure.raise (maxEnds 2 u).2 (fun _ => 0) ∧
            b.gens = {(maxEnds 2 u).1}) ∨
        (ofStep (as, b, z) = switch ∧ as = [] ∧ z ≠ y ∧
          aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 ∧
            b.weight = (fun t => if t = 2 ∨ t = 3 then 1 else 0) ∧ b.gens = ∅) ∨
        ∃ a, ofStep (as, b, z) = input ∧ as = [a] ∧ a.left = aboveMaximum y.1 y.2 ∧
          a.right = aboveMaximum z.1 z.2 ∧ countFrom y.1.1 2 = countFrom z.1.1 2 ∧
            b.weight = spreadAt 2 a.weight ∧ b.gens = a.gens.image (shiftUp 2)) := by
  obtain ⟨e1, e2, ⟨rfl, he, ⟨rfl, hw, hg⟩ | ⟨hw, hg⟩⟩ | ⟨a, rfl, hw, hg⟩⟩ :=
    maximum_coeff_cases h
  · exact ⟨e1, e2, Or.inl ⟨by simp [ofStep, hg], rfl, rfl, hw, hg⟩⟩
  · refine ⟨e1, e2, Or.inr (Or.inl ⟨by simp [ofStep, hg], rfl, fun e => ?_, he, hw, hg⟩)⟩
    subst e
    have hp := b.parity 2
    rw [hw, e1, e2] at hp
    simp at hp
  · rw [maximum_op_single] at h
    have hb := eq_some_of_coeff_ne_zero h
    unfold pushed at hb
    split_ifs at hb with hc
    exact ⟨e1, e2, Or.inr (Or.inr ⟨a, by simp [ofStep], rfl, hc.2.1, hc.2.2, hc.1, hw, hg⟩)⟩

/-- Two states above with equal counts below are equal, and there are only two counts. -/
theorem switch_unique {y z z' : MaxGen m k 2} (hz : z ≠ y) (hz' : z' ≠ y)
    (h : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2)
    (h' : aboveMaximum y.1 y.2 = aboveMaximum z'.1 z'.2) : z = z' := by
  refine maxGen_ext (h.symm.trans h') ?_
  have hy := count_mem_range y
  have h1 := count_mem_range z
  have h2 := count_mem_range z'
  rw [← h] at h1
  rw [← h'] at h2
  have hind := countFrom_eq_succ_add_ind (aboveMaximum y.1 y.2).1 1
  have hle : ind (aboveMaximum y.1 y.2).1 1 ≤ 1 := by unfold ind; split <;> norm_num
  have n1 : countFrom y.1.1 2 ≠ countFrom z.1.1 2 := fun e => hz (maxGen_ext h e).symm
  have n2 : countFrom y.1.1 2 ≠ countFrom z'.1.1 2 := fun e => hz' (maxGen_ext h' e).symm
  simp only [show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl] at hind hy h1 h2
  omega

/-- Steps with the same kinds and the same inputs are equal. -/
theorem steps_eq : ∀ (l l' : List (maximum m k S 2 u).Step) (y z z' : MaxGen m k 2),
    (maximum m k S 2 u).pathCoeff y l z ≠ 0 → (maximum m k S 2 u).pathCoeff y l' z' ≠ 0 →
      l.map ofStep = l'.map ofStep →
        (l.map fun s => s.1).flatten = (l'.map fun s => s.1).flatten → l = l'
  | [], l', _, _, _, _, _, hk, _ => by simpa using hk.symm
  | s :: r, [], _, _, _, _, _, hk, _ => by simp at hk
  | (as, b, w) :: r, (as', b', w') :: r', y, z, z', h, h', hk, hf => by
    simp only [pathCoeff] at h h'
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 h
    obtain ⟨hb', hr'⟩ := mul_ne_zero_iff.1 h'
    simp only [List.map_cons, List.cons.injEq] at hk
    simp only [List.map_cons, List.flatten_cons] at hf
    obtain ⟨e1, e2, hd⟩ := step_data hb
    obtain ⟨e1', e2', hd'⟩ := step_data hb'
    have key : as = as' ∧ w = w' ∧ b.weight = b'.weight ∧ b.gens = b'.gens := by
      rcases hd with ⟨k1, rfl, rfl, hw, hg⟩ | ⟨k1, rfl, hne, he, hw, hg⟩ |
          ⟨a, k1, rfl, hl, hr', hc, hw, hg⟩ <;>
        rcases hd' with ⟨k2, rfl, rfl, hw', hg'⟩ | ⟨k2, rfl, hne', he', hw', hg'⟩ |
          ⟨a', k2, rfl, hl', hr'', hc', hw', hg'⟩ <;>
        first
          | exact absurd (k1.symm.trans (hk.1.trans k2)) (by decide)
          | exact ⟨rfl, rfl, hw.trans hw'.symm, hg.trans hg'.symm⟩
          | exact ⟨rfl, switch_unique hne hne' he he', hw.trans hw'.symm, hg.trans hg'.symm⟩
          | (simp only [List.singleton_append, List.cons.injEq] at hf
             obtain ⟨rfl, -⟩ := hf
             exact ⟨rfl, maxGen_ext (hr'.symm.trans hr'') (hc.symm.trans hc'),
               hw.trans hw'.symm, hg.trans hg'.symm⟩)
    obtain ⟨rfl, rfl, hw, hg⟩ := key
    obtain rfl : b = b' := PureElement.ext (e1.trans e1'.symm) (e2.trans e2'.symm) hw hg
    rw [steps_eq r r' w z z' hr hr' hk.2 (List.append_cancel_left hf)]

/-- The label of a step. -/
theorem edgeOf_step {y z : MaxGen m k 2} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints 2 u S)} (hu : u = true ↔ 1 ∉ S)
    (h : coeff ((maximum m k S 2 u).op y as z) b ≠ 0) {a : PureElement m k S}
    (has : as = [] ∨ as = [a]) (v : MinimumVertex) :
    edgeOf u b v = (ofStep (as, b, z)).next u (a.weight 1) (decide (1 ∈ a.gens)) v := by
  have hs : ∀ t, shiftUp 2 t = 1 ↔ t = 1 := fun t => by unfold shiftUp; split_ifs <;> omega
  have hs2 : ∀ t, shiftUp 2 t ≠ 2 := fun t => by unfold shiftUp; split_ifs <;> omega
  obtain ⟨-, -, ⟨hk, -, -, hw, hg⟩ | ⟨hk, -, -, -, hw, hg⟩ | ⟨a', hk, rfl, -, -, -, hw, hg⟩⟩ :=
    step_data h
  · rw [hk]
    cases u <;> simp [edgeOf, next, label, hw, hg, maxEnds, SlicePure.raise]
  · rw [hk]
    cases u <;> simp [edgeOf, next, label, hw, hg]
  · obtain rfl : a' = a := by simpa using has
    rw [hk]
    cases u with
    | false => simp [edgeOf, next, label, hw, hg, spreadAt, hs]
    | true => simp [edgeOf, next, label, hw, hg, spreadAt, hs2]

/-- A step reads the input exactly when it is of that kind. -/
theorem ofStep_eq_input_iff (s : (maximum m k S 2 u).Step) : ofStep s = input ↔ s.1 ≠ [] := by
  unfold ofStep
  split_ifs with h1 h2 <;> simp_all

/-- Steps that spell a path read the one input. -/
theorem reads_of_isPath (hu : u = true ↔ 1 ∉ S) (a : PureElement m k S) :
    ∀ (l : List (maximum m k S 2 u).Step) (y z : MaxGen m k 2) (v v' : MinimumVertex) (done : Bool),
      (maximum m k S 2 u).pathCoeff y l z ≠ 0 →
        (l.map fun s => s.1).flatten = (if done then [] else [a]) →
          IsPath u v ((maximum m k S 2 u).outputsOf l) v' →
            Reads u (a.weight 1) (decide (1 ∈ a.gens)) v done (l.map ofStep)
  | [], _, _, _, _, _, _, _, h => h.elim
  | (as, b, w) :: r, y, z, v, v', done, hp, hf, h => by
    simp only [pathCoeff] at hp
    obtain ⟨hb, hr⟩ := mul_ne_zero_iff.1 hp
    simp only [List.map_cons, List.flatten_cons] at hf
    have has : as = [] ∨ as = [a] := by
      cases done <;> simp [List.append_eq_singleton_iff] at hf <;> tauto
    have he := edgeOf_step hu hb has
    rcases r with _ | ⟨s', r⟩
    · obtain ⟨he', hv'⟩ := h
      refine ⟨⟨v', (he v).symm.trans he', hv'⟩, ?_⟩
      rw [ofStep_eq_input_iff]
      cases done <;> simp at hf <;> simp [hf]
    · obtain ⟨x, hx, hxb, hrest⟩ := h
      refine ⟨x, (he v).symm.trans hx, hxb, fun hi => ?_,
        reads_of_isPath hu a (s' :: r) w z x v' _ hr ?_ hrest⟩
      · rw [ofStep_eq_input_iff] at hi
        cases done
        · rfl
        · simp at hf; exact absurd hf.1 hi
      · rcases has with rfl | rfl
        · simpa [ofStep_eq_input_iff] using hf
        · cases done <;> simp [ofStep_eq_input_iff] at hf ⊢
          exact hf

/-- Steps that contribute with one input read it along a path, or are one loop of the minimum. -/
theorem reads_of_spells (hu : u = true ↔ 1 ∉ S) (a : PureElement m k S)
    (l : List (maximum m k S 2 u).Step) (y z : MaxGen m k 2) (v : MinimumVertex)
    (hp : (maximum m k S 2 u).pathCoeff y l z ≠ 0) (hf : (l.map fun s => s.1).flatten = [a])
    (h : Spells u v ((maximum m k S 2 u).outputsOf l)) :
    Reads u (a.weight 1) (decide (1 ∈ a.gens)) v false (l.map ofStep) ∨
      (l.map ofStep = [input] ∧ a.weight 1 = 0 ∧ 1 ∉ a.gens) := by
  obtain ⟨v', ⟨⟨b, hb, -, h1, h2, h3⟩, -⟩ | hpath⟩ := h
  swap
  · exact Or.inl (reads_of_isPath hu a l y z v v' false hp hf hpath)
  obtain ⟨⟨as, b', w⟩, rfl⟩ : ∃ s, l = [s] :=
    List.length_eq_one_iff.1 ((List.length_map _).symm.trans (congrArg List.length hb))
  obtain rfl : b' = b := by simpa [outputsOf] using hb
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil] at hf
  subst hf
  simp only [pathCoeff] at hp
  obtain ⟨-, -, ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨a', hk, e, -, -, -, hw, hg⟩⟩ :=
    step_data (mul_ne_zero_iff.1 hp).1
  · simp at e
  · simp at e
  obtain rfl : a = a' := by simpa using e
  refine Or.inr ⟨by simp [hk], by simpa [hw, spreadAt] using h1, fun hmem => ?_⟩
  cases u with
  | false => exact h3 (hg ▸ Finset.mem_image.2 ⟨1, hmem, rfl⟩)
  | true => exact hu.1 rfl (Finset.mem_inter.1 (a.gens_subset hmem)).1

end ZigzagKind

end BorderedKnot
