/-
The word of a link diagram: reading back and length.
-/
import Canon.Diagram.Code
import Canon.Lemmas.Complexity.NatListCode
import Mathlib.Tactic

/-!
# The word of a link diagram

Facts about `Diagram.PD.code` that proofs use: the length of the list of numbers, what stands at
each place, that the word determines the diagram, and a polynomial bound on its length.

## Main results

* `Diagram.PD.CodeWord.length_codeList`, `getElem?_edge`, `getElem?_oddOver`;
* `Diagram.PD.CodeWord.code_injective`;
* `Diagram.PD.CodeWord.le_of_mem_codeList`, `length_code_le`.
-/

namespace Diagram.PD.CodeWord

open Computability

/-- The positions of the listed darts are the numbers below four times the crossings, in order. -/
theorem map_dartIndex (D : PD) :
    D.dartList.map D.dartIndex = List.range (4 * D.numCrossings) := by
  have h : ∀ n, ((List.finRange n).flatMap fun c =>
      [4 * c.val, 4 * c.val + 1, 4 * c.val + 2, 4 * c.val + 3]) = List.range (4 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, Nat.mul_succ,
        List.range_add, ← ih]
      simp [List.range_succ]
  rw [dartList, List.map_flatMap, ← h]
  rfl

/-- There are four listed darts for each crossing. -/
theorem length_dartList (D : PD) : D.dartList.length = 4 * D.numCrossings := by
  simpa using congrArg List.length (map_dartIndex D)

/-- The position of a dart is below four times the crossings. -/
theorem dartIndex_lt (D : PD) (d : D.Dart) : D.dartIndex d < 4 * D.numCrossings := by
  show 4 * d.1.val + ZMod.val d.2 < _
  have := ZMod.val_lt d.2
  have := d.1.isLt
  omega

/-- The position determines the dart. -/
theorem dartIndex_inj (D : PD) {d d' : D.Dart} (h : D.dartIndex d = D.dartIndex d') : d = d' := by
  change 4 * d.1.val + ZMod.val d.2 = 4 * d'.1.val + ZMod.val d'.2 at h
  have := ZMod.val_lt d.2
  have := ZMod.val_lt d'.2
  exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))

/-- Five numbers for each crossing, one for each loop, and their count at the front. -/
theorem length_codeList (D : PD) : D.codeList.length = 5 * D.numCrossings + D.loops + 1 := by
  simp [codeList, length_dartList]
  omega

/-- The number at the place of a dart is the position of the other end of its arc. -/
theorem getElem?_edge (D : PD) (d : D.Dart) :
    D.codeList[1 + D.dartIndex d]? = some (D.dartIndex (D.edge d)) := by
  have hk := dartIndex_lt D d
  have hlen : D.dartIndex d < D.dartList.length := (length_dartList D).symm ▸ hk
  have hd : D.dartList[D.dartIndex d] = d := dartIndex_inj D (by
    have := congrArg (fun l => l[D.dartIndex d]?) (map_dartIndex D)
    simpa [hlen, hk] using this)
  simp [codeList, Nat.add_comm 1, List.getElem?_append, hlen, hd]

/-- The number at the place of a crossing is its over bit. -/
theorem getElem?_oddOver (D : PD) (c : D.Crossing) :
    D.codeList[1 + 4 * D.numCrossings + c.val]? = some (D.oddOver c).toNat := by
  have hlen : (D.dartList.map fun d => D.dartIndex (D.edge d)).length = 4 * D.numCrossings := by
    rw [List.length_map, length_dartList]
  rw [show 1 + 4 * D.numCrossings + c.val = (4 * D.numCrossings + c.val) + 1 by omega, codeList,
    List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by simp [hlen]), hlen, Nat.add_sub_cancel_left]
  simp

/-- The word determines the diagram. -/
theorem code_injective : Function.Injective PD.code := by
  intro D D' h
  have hl := Complexity.natListCode_inj.1 h
  have hn : D.numCrossings = D'.numCrossings := by
    simpa [codeList] using congrArg List.head? hl
  obtain ⟨n, edge, h1, h2, ov, hr, k⟩ := D
  obtain ⟨n', edge', h1', h2', ov', hr', k'⟩ := D'
  subst hn
  have hk : k = k' := by
    have := congrArg List.length hl
    rw [length_codeList, length_codeList] at this
    simpa using this
  have hedge : edge = edge' := funext fun d => by
    have e := getElem?_edge ⟨n, edge, h1, h2, ov, hr, k⟩ d
    rw [hl] at e
    exact dartIndex_inj ⟨n, edge, h1, h2, ov, hr, k⟩ (Option.some.inj
      (e.symm.trans (getElem?_edge ⟨n, edge', h1', h2', ov', hr', k'⟩ d)))
  have hov : ov = ov' := funext fun ⟨c, i⟩ => by
    have e := getElem?_oddOver ⟨n, edge, h1, h2, ov, hr, k⟩ c
    rw [hl] at e
    have hc : ov (c, 1) = ov' (c, 1) := by
      have := Option.some.inj (e.symm.trans (getElem?_oddOver ⟨n, edge', h1', h2', ov', hr', k'⟩ c))
      revert this
      show (ov (c, 1)).toNat = (ov' (c, 1)).toNat → _
      cases ov (c, 1) <;> cases ov' (c, 1) <;> simp
    have e₁ : ov (c, i) = (decide (i = 1 ∨ i = 3) == ov (c, 1)) :=
      PD.isOver_eq ⟨n, edge, h1, h2, ov, hr, k⟩ c i
    have e₂ : ov' (c, i) = (decide (i = 1 ∨ i = 3) == ov' (c, 1)) :=
      PD.isOver_eq ⟨n, edge', h1', h2', ov', hr', k'⟩ c i
    rw [e₁, e₂, hc]
  subst hk hedge hov
  rfl

/-- No number of the list exceeds four times the crossings plus one. -/
theorem le_of_mem_codeList (D : PD) {x : ℕ} (hx : x ∈ D.codeList) :
    x ≤ 4 * D.numCrossings + 1 := by
  simp only [codeList, List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate] at hx
  rcases hx with rfl | (⟨d, -, rfl⟩ | ⟨c, -, rfl⟩) | ⟨-, rfl⟩
  · omega
  · exact (dartIndex_lt D _).le.trans (Nat.le_succ _)
  · exact (Bool.toNat_le _).trans (by omega)
  · omega

/-- The word of a diagram is quadratically long in its crossings and loops. -/
theorem length_code_le (D : PD) :
    D.code.length ≤ (5 * D.numCrossings + D.loops + 1) * (4 * D.numCrossings + 3) := by
  have key : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) →
      (Complexity.natListCode l).length ≤ l.length * (B + 2) := by
    intro l B
    induction l with
    | nil => simp [Complexity.natListCode]
    | cons a l ih =>
      intro h
      have ha : (Complexity.binaryNat a).length ≤ B + 1 := by
        have := h a List.mem_cons_self
        have := Nat.size_le.2 (Nat.lt_two_pow_self (n := a))
        have := Nat.size_eq_bits_len a
        unfold Complexity.binaryNat
        split_ifs <;> simp <;> omega
      have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [Complexity.natListCode, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, Nat.succ_mul] at this ⊢
      omega
  have := key D.codeList _ fun x hx => le_of_mem_codeList D hx
  rw [length_codeList] at this
  exact this

end Diagram.PD.CodeWord
