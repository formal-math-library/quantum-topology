import Canon.Bridge.Proofs.Complexity.Verifier
import Canon.Bridge.Proofs.Diagram.Code
import Canon.Diagram.Code
import Canon.Other.Proofs.Lemmas.Complexity.DiagramRecognition
import Canon.Other.Proofs.Lemmas.Complexity.Program.Table

/-!
# From the word of a diagram to the code of the renamed diagram

The word `Diagram.PD.code D` writes numbers in binary over the alphabet of stack machines; the code
of the other part of the library writes, in bits, the free circles in unary and the partner of each slot, the
over strand lying on the odd slots. The second is computed from the first in polynomial time.

## Main results

* `Diagram.CodeBridge.exists_translation`: a program at polynomial cost that sends the bits of
  `D.code` to `D.toUnoriented.code`.
* `Diagram.CodeBridge.inNP_of_mem_NP`: a set of diagrams whose image under that renaming is cut out
  by a language in NP is in NP for the word of a diagram.
-/

namespace Diagram.CodeBridge

open Computability
open Canon (slotCode)
open Canon.Complexity (Word IsPolyTimeFun pairCode listCode slotTable rotationList slots slotIndex
  splitWords ProgramComputable)

/-- The bits by which a letter of a diagram word is written. -/
def letterBits : Γ' → List Bool
  | .bit b => [true, b]
  | .comma => [false]
  | _ => []

/-- The numeral of a number as a word of bits, high bit first. -/
def numeral (n : ℕ) : Word := ⟨if n = 0 then [false] else n.bits.reverse⟩

/-- The bits of a list of numbers are the code of the list of their numerals. -/
theorem flatMap_letterBits_natListCode (l : List ℕ) :
    (Complexity.natListCode l).flatMap letterBits =
      listCode Canon.Complexity.code (l.map numeral) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [Complexity.natListCode, List.flatMap_cons, List.flatMap_append] at ih ⊢
    rw [ih, List.map_cons, Canon.Complexity.listCode, pairCode, Canon.Complexity.code_word, numeral,
      Complexity.binaryNat]
    split_ifs <;> simp [letterBits, List.flatMap_map, ← List.map_reverse]

/-- One digit more, never above `cap`. -/
def addDigit (cap t : ℕ) (b : Bool) : ℕ :=
  (2 * t + cond b 1 0) - ((2 * t + cond b 1 0) - cap)

/-- The value of a numeral, high bit first, cut at `cap`. -/
def value (cap : ℕ) (w : Word) : ℕ :=
  ((List.range w.bits.length).map fun i => decide (w.bits[i]? = some true)).foldl (addDigit cap) 0

/-- A number within the bound is read back from its numeral. -/
theorem value_numeral {cap n : ℕ} (h : n ≤ cap) : value cap (numeral n) = n := by
  have hbits : ∀ w : Word,
      ((List.range w.bits.length).map fun i => decide (w.bits[i]? = some true)) = w.bits := by
    intro w
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp [List.getElem?_eq_getElem h₂]
  rw [value, hbits]
  have key : ∀ n, n ≤ cap → n.bits.reverse.foldl (addDigit cap) 0 = n := by
    intro n
    induction n using Nat.binaryRec' with
    | zero => simp
    | bit b m hb ih =>
      intro hm
      rw [Nat.bit_val] at hm
      rw [Nat.bits_append_bit m b hb, List.reverse_cons, List.foldl_append, ih (by omega),
        Nat.bit_val]
      cases b <;> simp [addDigit] at hm ⊢ <;> omega
  by_cases h0 : n = 0
  · simp [numeral, h0, addDigit]
  · simpa [numeral, h0] using key n h

/-- The numbers written by a list of numerals. -/
def numbers (ws : List Word) : List ℕ := ws.map (value ws.length)

/-- The crossings of a diagram word. -/
def crossings (ws : List Word) : ℕ := (numbers ws).head?.getD 0

/-- Whether the odd slots of the crossing `c` of a diagram word are over. -/
def odd (ws : List Word) (c : ℕ) : Bool :=
  decide ((numbers ws)[1 + 4 * crossings ws + c]?.getD 0 = 1)

/-- For each slot, the place of the dart that it names. -/
def slotToDart (ws : List Word) : List ℕ :=
  (List.range (crossings ws)).flatMap fun c =>
    (bif odd ws c then [0, 1, 2, 3] else [1, 2, 3, 0]).map fun s => 4 * c + s

/-- For each dart, the place of the slot that names it. -/
def dartToSlot (ws : List Word) : List ℕ :=
  (List.range (crossings ws)).flatMap fun c =>
    (bif odd ws c then [0, 1, 2, 3] else [3, 0, 1, 2]).map fun s => 4 * c + s

/-- For each slot, the place of the slot at the other end of its edge. -/
def partners (ws : List Word) : List ℕ :=
  (slotToDart ws).map fun j =>
    (dartToSlot ws)[(numbers ws)[1 + j]?.getD 0]?.getD 0

/-- The code of the renamed diagram, from the numerals of the diagram word. -/
def translate (ws : List Word) : Word :=
  ⟨pairCode (Canon.Complexity.code (ws.length - (1 + 5 * crossings ws)))
    (Canon.Complexity.code ((partners ws).map fun q =>
      (slotTable (crossings ws))[q]?.getD ⟨[]⟩))⟩

section polyTime

open Canon.Complexity.IsPolyTimeFun (const bite)

/-- Reading a numeral under a bound takes polynomial time. -/
theorem isPolyTimeFun_value : IsPolyTimeFun fun p : ℕ × Word => value p.1 p.2 := by
  have hl : IsPolyTimeFun fun p : ℕ × Word =>
      (List.range p.2.bits.length).map fun i => decide (p.2.bits[i]? = some true) :=
    (IsPolyTimeFun.id.snd.length_code.listRange).map
      (g := fun (p : ℕ × Word) i => decide (p.2.bits[i]? = some true))
      (IsPolyTimeFun.bitAt IsPolyTimeFun.id.fst.snd IsPolyTimeFun.id.snd)
  have hdigit : IsPolyTimeFun fun p : (ℕ × Word) × ℕ × Bool =>
      addDigit p.1.1 p.2.1 p.2.2 := by
    have hx : IsPolyTimeFun fun p : (ℕ × Word) × ℕ × Bool => 2 * p.2.1 + cond p.2.2 1 0 :=
      ((const 2).mul IsPolyTimeFun.id.snd.fst).add
        (bite IsPolyTimeFun.id.snd.snd (const 1) (const 0))
    exact hx.tsub (hx.tsub IsPolyTimeFun.id.fst.fst)
  refine (IsPolyTimeFun.foldl (F := fun p => addDigit p.1) hl (const 0) hdigit
    Polynomial.X fun p i => ?_).congr fun p => rfl
  have hle : ∀ (l : List Bool) t, t ≤ p.1 → l.foldl (addDigit p.1) t ≤ p.1 := by
    intro l
    induction l with
    | nil => exact fun t h => h
    | cons b l ih => exact fun t _ => ih _ (by simp only [addDigit]; omega)
  rw [Canon.Complexity.length_code_nat, Polynomial.eval_X, Canon.Complexity.length_code_prod,
    Canon.Complexity.length_code_nat]
  exact (hle _ _ (Nat.zero_le _)).trans (by omega)

/-- The numbers of a list of numerals take polynomial time. -/
theorem isPolyTimeFun_numbers : IsPolyTimeFun numbers :=
  IsPolyTimeFun.id.map (g := fun (ws : List Word) w => value ws.length w)
    (isPolyTimeFun_value.comp (IsPolyTimeFun.id.fst.listLength.pair IsPolyTimeFun.id.snd))

/-- The crossings take polynomial time. -/
theorem isPolyTimeFun_crossings : IsPolyTimeFun crossings :=
  isPolyTimeFun_numbers.head?.getD (const 0)

/-- The bit of a crossing takes polynomial time. -/
theorem isPolyTimeFun_odd : IsPolyTimeFun fun p : List Word × ℕ => odd p.1 p.2 :=
  (((isPolyTimeFun_numbers.comp IsPolyTimeFun.id.fst).getElem?
    (((const 1).add ((const 4).mul (isPolyTimeFun_crossings.comp IsPolyTimeFun.id.fst))).add
      IsPolyTimeFun.id.snd)).getD (const 0)).beq (const 1)

/-- A table of four offsets at each crossing, chosen by its bit, takes polynomial time. -/
theorem isPolyTimeFun_table (r r' : List ℕ) : IsPolyTimeFun fun ws =>
    (List.range (crossings ws)).flatMap fun c =>
      (bif odd ws c then r else r').map fun s => 4 * c + s :=
  isPolyTimeFun_crossings.listRange.flatMap
    (g := fun ws c => (bif odd ws c then r else r').map fun s => 4 * c + s)
    ((bite isPolyTimeFun_odd (const r) (const r')).map
      (g := fun (p : List Word × ℕ) s => 4 * p.2 + s)
      (((const 4).mul IsPolyTimeFun.id.fst.snd).add IsPolyTimeFun.id.snd))

/-- The partners take polynomial time. -/
theorem isPolyTimeFun_partners : IsPolyTimeFun partners :=
  (isPolyTimeFun_table [0, 1, 2, 3] [1, 2, 3, 0]).map
    (g := fun ws j => (dartToSlot ws)[(numbers ws)[1 + j]?.getD 0]?.getD 0)
    ((((isPolyTimeFun_table [0, 1, 2, 3] [3, 0, 1, 2]).comp IsPolyTimeFun.id.fst).getElem?
      (((isPolyTimeFun_numbers.comp IsPolyTimeFun.id.fst).getElem?
        ((const 1).add IsPolyTimeFun.id.snd)).getD (const 0))).getD (const 0))

/-- The translation takes polynomial time. -/
theorem isPolyTimeFun_translate : IsPolyTimeFun translate := by
  have hitems : IsPolyTimeFun fun ws => (partners ws).map fun q =>
      (slotTable (crossings ws))[q]?.getD (⟨[]⟩ : Word) :=
    isPolyTimeFun_partners.map
      (g := fun ws q => (slotTable (crossings ws))[q]?.getD (⟨[]⟩ : Word))
      (((Canon.Complexity.isPolyTimeFun_slotTable.comp
        (isPolyTimeFun_crossings.comp IsPolyTimeFun.id.fst)).getElem? IsPolyTimeFun.id.snd).getD
          (const (⟨[]⟩ : Word)))
  obtain ⟨g, hg, hg'⟩ := ((IsPolyTimeFun.id.listLength.tsub
    ((const 1).add ((const 5).mul isPolyTimeFun_crossings))).pair hitems)
  exact ⟨g, hg, fun ws => (hg' ws).trans rfl⟩

end polyTime

section spec

variable (D : PD)

/-- The numerals of the word of a diagram. -/
def numerals : List Word := D.codeList.map numeral

/-- The darts of a diagram, slot by slot. -/
theorem map_dartList {β : Type} (f : D.Dart → β) :
    D.dartList.map f = (slots D.numCrossings).map fun x => f x := by
  refine Eq.trans ?_ (List.map_flatMap ..).symm
  simp only [PD.dartList, List.map_flatMap]
  exact List.flatMap_congr fun c _ => rfl

/-- A diagram has four darts at each crossing. -/
theorem length_dartList : D.dartList.length = D.numCrossings * 4 := by
  simp [PD.dartList, List.map_const']

/-- The word of a diagram has one number for its crossings, five for each crossing and one for
each loop. -/
theorem length_codeList : D.codeList.length = 1 + 5 * D.numCrossings + D.loops := by
  simp [PD.codeList, length_dartList]
  omega

/-- No number of the word of a diagram exceeds their count. -/
theorem le_length_codeList {m : ℕ} (hm : m ∈ D.codeList) : m ≤ D.codeList.length := by
  have hlen := length_codeList D
  simp only [PD.codeList, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_replicate] at hm
  rcases hm with rfl | (⟨d, -, rfl⟩ | ⟨c, -, rfl⟩) | ⟨-, rfl⟩
  · omega
  · have h₁ := (D.edge d).1.isLt
    have h₂ := ZMod.val_lt (D.edge d).2
    simp only [PD.dartIndex]
    change 4 * ((D.edge d).1 : ℕ) + (D.edge d).2.val ≤ _
    omega
  · cases D.oddOver c <;> simp <;> omega
  · omega

/-- The word of a diagram has at least one symbol for each crossing and each loop. -/
theorem numCrossings_add_loops_le_length_code : D.numCrossings + D.loops ≤ D.code.length := by
  have h : ∀ l : List ℕ, l.length ≤ (Complexity.natListCode l).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [Complexity.natListCode, List.flatMap_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢
      omega
  have := h D.codeList
  rw [length_codeList] at this
  simp only [PD.code]
  omega

/-- The numbers are read back. -/
theorem numbers_numerals : numbers (numerals D) = D.codeList := by
  rw [numbers, numerals, List.map_map]
  conv_rhs => rw [← List.map_id D.codeList]
  exact List.map_congr_left fun m hm => value_numeral (by simpa using le_length_codeList D hm)

/-- The crossings are read back. -/
theorem crossings_numerals : crossings (numerals D) = D.numCrossings := by
  simp [crossings, numbers_numerals, PD.codeList]

/-- The bit of a crossing is read back. -/
theorem odd_numerals (c : D.Crossing) : odd (numerals D) c = D.oddOver c := by
  rw [odd, numbers_numerals, crossings_numerals]
  have hd : (D.dartList.map fun d => D.dartIndex (D.edge d)).length = D.numCrossings * 4 := by
    simp [length_dartList]
  have : D.codeList[1 + 4 * D.numCrossings + (c : ℕ)]? = some (D.oddOver c).toNat := by
    rw [show 1 + 4 * D.numCrossings + (c : ℕ) = (4 * D.numCrossings + c) + 1 by omega,
      PD.codeList, List.getElem?_cons_succ, List.getElem?_append_left (by simp [hd]; omega),
      List.getElem?_append_right (by omega), hd]
    rw [show 4 * D.numCrossings + (c : ℕ) - D.numCrossings * 4 = c by omega]
    simp
  rw [this]
  cases D.oddOver c <;> rfl

/-- The table from slots to darts. -/
theorem slotToDart_numerals : slotToDart (numerals D) =
    D.dartList.map fun x => D.dartIndex (D.slotMap x) := by
  rw [slotToDart, crossings_numerals, PD.dartList, List.map_flatMap,
    ← List.map_coe_finRange_eq_range (n := D.numCrossings), List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  rw [odd_numerals]
  cases h : D.oddOver c <;>
    simp [PD.dartIndex, PD.slotMap, PD.slotShift, h] <;> decide

/-- The table from darts to slots. -/
theorem dartToSlot_numerals : dartToSlot (numerals D) =
    D.dartList.map fun x => D.dartIndex (D.slotMap.symm x) := by
  rw [dartToSlot, crossings_numerals, PD.dartList, List.map_flatMap,
    ← List.map_coe_finRange_eq_range (n := D.numCrossings), List.flatMap_map]
  refine List.flatMap_congr fun c _ => ?_
  rw [odd_numerals]
  cases h : D.oddOver c <;>
    simp [PD.dartIndex, PD.slotMap, PD.slotShift, h] <;> decide

/-- The place of a dart is its place among the slots. -/
theorem dartIndex_eq (x : Fin D.numCrossings × Fin 4) :
    D.dartIndex (x : D.Dart) = (slotIndex x : ℕ) := by
  rw [Canon.Complexity.slotIndex_val]
  exact Nat.add_comm _ _

/-- The translation of the numerals of a diagram is the code of the renamed diagram. -/
theorem translate_numerals : translate (numerals D) = ⟨D.toUnoriented.code⟩ := by
  have hget : ∀ y : D.Dart,
      D.codeList[1 + D.dartIndex y]? = some (D.dartIndex (D.edge y)) := by
    intro y
    rw [show 1 + D.dartIndex y = D.dartIndex y + 1 by omega, PD.codeList,
      List.getElem?_cons_succ,
      List.getElem?_append_left, List.getElem?_append_left]
    · rw [map_dartList, dartIndex_eq D y]
      exact Canon.Complexity.getElem?_map_slots _ (y : Fin D.numCrossings × Fin 4)
    all_goals
      simp [length_dartList]
      have h₁ := y.1.isLt
      have h₂ := ZMod.val_lt y.2
      simp only [PD.dartIndex]
      omega
  have hpartners : partners (numerals D) =
      (slots D.numCrossings).map fun x => (slotIndex (D.toUnoriented.edge x) : ℕ) := by
    rw [partners, slotToDart_numerals, dartToSlot_numerals, numbers_numerals, map_dartList,
      map_dartList]
    refine List.map_map.trans (List.map_congr_left fun x _ => ?_)
    simp only [Function.comp_apply]
    rw [hget, Option.getD_some]
    erw [dartIndex_eq D (D.edge (D.slotMap x) : Fin D.numCrossings × Fin 4)]
    erw [Canon.Complexity.getElem?_map_slots]
    exact dartIndex_eq D _
  rw [translate, crossings_numerals, hpartners]
  refine Word.ext (congrArg₂ pairCode ?_ ?_)
  · simp [numerals, length_codeList, Canon.Complexity.code_nat,
      Canon.Complexity.unaryEncodeNat_eq_replicate, PD.toUnoriented]
  · erw [List.map_map, Canon.Complexity.slotTable_eq]
    refine Eq.trans ?_ (Canon.Complexity.listCode_map_slotCode D.toUnoriented.partnerList)
    refine congrArg (listCode Canon.Complexity.code) ?_
    rw [Canon.UnorientedDiagram.partnerList, List.map_map]
    exact List.map_congr_left fun x _ => by
      simp only [Function.comp_apply]
      erw [Canon.Complexity.getElem?_map_slots]
      rfl

end spec

/-- A program at polynomial cost sends the bits of the word of a diagram to the code of the
renamed diagram. -/
theorem exists_translation : ∃ τ : List Bool → List Bool, ProgramComputable τ ∧
    ∀ D : PD, τ (D.code.flatMap letterBits) = D.toUnoriented.code := by
  obtain ⟨g, hg, hg'⟩ :=
    isPolyTimeFun_translate.comp Canon.Complexity.isPolyTimeFun_splitWords
  refine ⟨g, hg, fun D => ?_⟩
  rw [PD.code, flatMap_letterBits_natListCode]
  refine (hg' ⟨listCode Canon.Complexity.code (D.codeList.map numeral)⟩).trans ?_
  simp only [Canon.Complexity.splitWords_listCode]
  exact congrArg Word.bits (translate_numerals D)

/-- A set of diagrams in one of the shapes of `α` is in NP when the renamed diagrams of its members
are those whose codes lie in a language in NP. -/
theorem inNP_of_mem_NP {α : Type} (diagram : α → PD) {size : α → ℕ} {Y : Set α}
    (hsize : ∃ q : Polynomial ℕ, ∀ a, size a ≤ q.eval (diagram a).code.length)
    (hlen : ∃ q : Polynomial ℕ, ∀ a, (diagram a).code.length ≤ q.eval (size a))
    {L : Language Bool} (hL : L ∈ Canon.Complexity.NP)
    (hY : ∀ a, a ∈ Y ↔ (diagram a).toUnoriented.code ∈ L) :
    Complexity.InNP (fun a => (diagram a).code) size Y := by
  obtain ⟨τ, hτ, hτD⟩ := exists_translation
  exact Complexity.InNP.of_mem_NP letterBits hsize hlen hL τ hτ fun a => by rw [hτD, hY]

end Diagram.CodeBridge
