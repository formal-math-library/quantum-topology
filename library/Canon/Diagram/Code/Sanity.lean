import Canon.Diagram.Basic.Sanity
import Canon.Diagram.Code
import Canon.Diagram.KnotDiagram
import Canon.Diagram.RecordCode
import Canon.Diagram.Witnesses.Standard
import Canon.Complexity.Encoding.Sanity
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.NatSub
import Canon.Lemmas.Complexity.PolyTime.Orbits
import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.FurtherTheory.PDCodeFormats
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.NormalisedCode
import Canon.Lemmas.JonesCounting.DartTables
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.JonesCounting.WriteWord
import Mathlib.Tactic

/-!
# Tests for the words of link diagrams

* Words of the standard diagrams of `Canon/Diagram/Witnesses/Standard.lean`: the empty diagram,
  loops, the unknot with one crossing, the Hopf link, the trefoils.
* The word determines the diagram (`code_injective`): nothing is lost.
* The word is read back as the labelled graph (`getElem_codeList_edge`), and each change of a
  crossing changes it (`code_crossingChange`).
* Length: `2 (5 n + l + 1) ≤ |code D| ≤ (5 n + 1) (log₂ (4 n) + 2) + 2 l` for `n` crossings and
  `l` loops; the number of crossings plus the number of components is at most the length, which
  is at most a polynomial in that number.
* Decoding in polynomial time, the lists of numbers that are lists of diagrams, and a test in
  polynomial time whether a word writes a diagram (`exists_polyTime_isCode`).
* The word holds no directions: one word for the Hopf diagram under orientations whose record words
  differ (`code_hopf_forgets_directions`); every diagram has an orientation.  For a knot diagram it
  determines the signs of the crossings (`sign_eq_of_code_eq`).
* The word and the record word `Diagram.PD.recordCode` of an oriented diagram are computed from each
  other in polynomial time (`exists_polyTime_recordCode`); they agree without crossings
  (`recordCode_eq_code`), and never otherwise (`recordCode_ne_code`).
* Diagrams with directions: their words are the record words (`code_of_directed`), with values for
  the trefoil and for the Hopf link under two orientations; the words hold the signs of the
  crossings (`exists_code_directed_sign`), bound `n` plus the number of components and are bounded
  by it (`length_code_directed_mem_Icc`), tell the diagrams with and without directions apart
  (`code_directed_injective`), and are turned into the words without directions in polynomial time
  (`exists_polyTime_forget_directions`).
* Words that write no diagram.
-/

namespace Diagram

namespace PD

open Computability Complexity Example

/-! ### Computed words -/

/-- The empty diagram is written `0,`. -/
theorem code_unlink_zero : (unlink 0).code = [Γ'.bit false, Γ'.comma] := by decide

/-- The diagram of one loop is written `0,0,`: no crossing, then one numeral for the loop. -/
theorem code_unlink_one :
    (unlink 1).code = [Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.comma] := by decide

/-- The unknot with one crossing is written `1,1,0,11,10,1,`: one crossing, the darts glued to
the darts `0`, `1`, `2`, `3` are `1`, `0`, `3`, `2`, and the over bit is `1`. -/
theorem code_kink :
    kink.code = [Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.comma,
      Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit false, Γ'.comma,
      Γ'.bit true, Γ'.comma] := by decide

theorem codeList_hopf : hopf.codeList = [2, 7, 6, 5, 4, 3, 2, 1, 0, 1, 1] := by
  decide

theorem codeList_trefoilLeft :
    trefoilLeft.codeList = [3, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 1, 1, 1] := by decide

theorem code_trefoilLeft :
    trefoilLeft.code = natListCode [3, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 1, 1, 1] := by
  decide

/-- The word of the trefoil diagram has `55` symbols. -/
theorem length_code_trefoilLeft : trefoilLeft.code.length = 55 := by decide

/-- Three loops take three numerals, not one. -/
theorem code_unlink_three : (unlink 3).code = natListCode [0, 0, 0, 0] := by decide

/-- Changing the crossings changes the word: the two trefoils differ in the over bits only. -/
theorem code_trefoilRight :
    trefoilRight.code = natListCode [3, 7, 6, 9, 8, 11, 10, 1, 0, 3, 2, 5, 4, 0, 0, 0] := by
  decide

theorem code_trefoilRight_ne : trefoilRight.code ≠ trefoilLeft.code := by decide

/-- The mirror image of the left-handed trefoil diagram is written as the right-handed one. -/
theorem code_mirror_trefoilLeft : trefoilLeft.mirror.code = trefoilRight.code := by decide

/-! ### Nothing is lost -/

theorem mem_dartList (D : PD) (d : D.Dart) : d ∈ D.dartList := by
  obtain ⟨c, i⟩ := d
  simp only [dartList, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨c, ?_⟩
  have h : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases h i with rfl | rfl | rfl | rfl <;> simp

theorem length_dartList (D : PD) : D.dartList.length = 4 * D.numCrossings := by
  simp [dartList, List.length_flatMap, mul_comm]

/-- Distinct darts have distinct positions. -/
theorem dartIndex_injective (D : PD) : Function.Injective D.dartIndex := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  change 4 * c.val + ZMod.val i = 4 * c'.val + ZMod.val i' at h
  have hi : ZMod.val i < 4 := ZMod.val_lt i
  have hi' : ZMod.val i' < 4 := ZMod.val_lt i'
  have h1 : c.val = c'.val := by omega
  have h2 : ZMod.val i = ZMod.val i' := by omega
  exact Prod.ext (Fin.ext h1) (ZMod.val_injective 4 h2)

/-- The position of a dart of a diagram with `n` crossings is less than `4 n`. -/
theorem dartIndex_lt (D : PD) (d : D.Dart) : D.dartIndex d < 4 * D.numCrossings := by
  have hi : ZMod.val d.2 < 4 := ZMod.val_lt d.2
  have hc : d.1.val < D.numCrossings := d.1.isLt
  change 4 * d.1.val + ZMod.val d.2 < 4 * D.numCrossings
  omega

/-- The list of numbers determines the diagram. -/
theorem codeList_injective : Function.Injective codeList := by
  rintro ⟨n, edge, h1, h2, ov, hr, l⟩ ⟨n', edge', h1', h2', ov', hr', l'⟩ h
  simp only [codeList, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  simp only [List.append_assoc] at h
  obtain ⟨hA, h⟩ := List.append_inj h
    (by rw [List.length_map, List.length_map, length_dartList, length_dartList])
  obtain ⟨hB, hC⟩ := List.append_inj h (by simp)
  have hl : l = l' := by simpa using congrArg List.length hC
  have hedge : edge = edge' := by
    funext d
    exact dartIndex_injective ⟨n, edge, h1, h2, ov, hr, l⟩
      (List.map_inj_left.1 hA d (mem_dartList ⟨n, edge, h1, h2, ov, hr, l⟩ d))
  have hov : ov = ov' := by
    funext ⟨c, i⟩
    have hc : ov (c, 1) = ov' (c, 1) := by
      have := List.map_inj_left.1 hB c (List.mem_finRange c)
      revert this
      show (ov (c, 1)).toNat = (ov' (c, 1)).toNat → _
      cases ov (c, 1) <;> cases ov' (c, 1) <;> simp
    have e1 := PD.isOver_eq ⟨n, edge, h1, h2, ov, hr, l⟩ c i
    have e2 := PD.isOver_eq ⟨n, edge', h1', h2', ov', hr', l'⟩ c i
    have e3 : ov (c, i) = (decide (i = 1 ∨ i = 3) == ov (c, 1)) := e1
    have e4 : ov' (c, i) = (decide (i = 1 ∨ i = 3) == ov' (c, 1)) := e2
    rw [e3, e4, hc]
  subst hl hedge hov
  rfl

/-- The word determines the diagram: the code loses nothing. -/
theorem code_injective : Function.Injective fun D : PD => D.code := fun _ _ h =>
  codeList_injective (natListCode_injective h)

/-- The word holds the diagram alone, and the record word more: oriented diagrams with one word have
one underlying diagram, every diagram underlies an oriented one, and the two orientations of the
Hopf diagram with linking numbers `1` and `-1` have different record words. -/
theorem code_hopf_forgets_directions :
    (∀ D : PD, Nonempty D.Orientation) ∧
      (∀ x y : Σ D : PD, D.Orientation, x.1.code = y.1.code → x.1 = y.1) ∧
      hopf.recordCode hopfOrientation ≠ hopf.recordCode hopfOrientationNeg :=
  ⟨nonempty_orientation, fun _ _ h => code_injective h, by decide⟩

/-- The signs of the crossings are not lost: for a knot diagram the word determines the sign of
every crossing, whichever way the knot is directed. -/
theorem sign_eq_of_code_eq (D D' : PD) (hD : D.IsKnotDiagram) (h : D.code = D'.code)
    (o : D.Orientation) (o' : D'.Orientation) (c : D.Crossing) (c' : D'.Crossing)
    (hc : c.val = c'.val) : D.sign o c = D'.sign o' c' := by
  obtain rfl := code_injective h
  obtain rfl : c = c' := Fin.ext hc
  exact D.sign_eq_of_numComponents_eq_one hD.2 o o' c

/-- A link of several components has no signs of its own, and its word none: under two
orientations of the Hopf diagram, with one word, the crossings have opposite signs. -/
theorem sign_hopf_ne (c : hopf.Crossing) :
    hopf.sign hopfOrientation c = -hopf.sign hopfOrientationNeg c := by
  revert c
  decide

/-- Diagrams that differ only in the number of loops have different words. -/
theorem code_unlink_injective : Function.Injective fun k => (unlink k).code :=
  fun k k' h => by
    have := congrArg PD.loops (code_injective h)
    exact this

/-- Listing the darts puts the dart at position `k` in the place `k`. -/
theorem map_dartIndex_dartList (D : PD) :
    D.dartList.map D.dartIndex = List.range (4 * D.numCrossings) := by
  have h : ∀ n, ((List.finRange n).flatMap fun c =>
      [4 * c.val, 4 * c.val + 1, 4 * c.val + 2, 4 * c.val + 3]) = List.range (4 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_castSucc,
        Fin.val_last, ih]
      rw [show 4 * (n + 1) = 4 * n + 4 by ring, List.range_add]
      simp [List.range_succ]
  rw [dartList, List.map_flatMap, ← h]
  rfl

/-- The word is read back as the labelled graph: after the number of crossings, the numeral in
the place of an edge end is the position of the other end of the same edge. -/
theorem getElem_codeList_edge (D : PD) (d : D.Dart) :
    D.codeList[1 + D.dartIndex d]? = some (D.dartIndex (D.edge d)) := by
  have hk := dartIndex_lt D d
  have hmap := map_dartIndex_dartList D
  have hlen : D.dartIndex d < D.dartList.length := by rw [length_dartList]; exact hk
  have hd : D.dartList[D.dartIndex d] = d := by
    apply dartIndex_injective D
    have h1 : (D.dartList.map D.dartIndex)[D.dartIndex d]? =
        (List.range (4 * D.numCrossings))[D.dartIndex d]? := by rw [hmap]
    simpa [hlen, hk] using h1
  simp [codeList, Nat.add_comm 1, List.getElem?_append, hlen, hd]

/-- Changing one crossing of a diagram changes its word. -/
theorem code_crossingChange (D : PD) (c : D.Crossing) :
    (D.crossingChange c).code ≠ D.code := by
  intro h
  have h1 : (D.crossingChange c).codeList = D.codeList := natListCode_injective h
  simp only [codeList, List.cons.injEq, List.append_assoc] at h1
  obtain ⟨-, h1⟩ := List.append_inj h1.2 (by simp [length_dartList, crossingChange])
  obtain ⟨h2, -⟩ := List.append_inj h1 (by simp [crossingChange])
  have h3 := List.map_inj_left.1 h2 c (List.mem_finRange c)
  revert h3
  simp only [oddOver, crossingChange]
  cases D.isOver (c, 1) <;> simp

theorem length_codeList (D : PD) : D.codeList.length = 5 * D.numCrossings + D.loops + 1 := by
  simp [codeList, length_dartList]
  omega

/-! ### The figure-eight knot and the Whitehead link

The two diagrams that Burton draws as examples: a knot diagram with four crossings and eight arcs
and a diagram of a link of two components with five crossings and ten arcs, of writhes `0` and
`-1`. -/

/-- The word of the figure-eight diagram: `4`, the sixteen ends of its eight arcs, four over
bits. -/
theorem code_figureEight :
    figureEight.code =
      natListCode [4, 11, 12, 7, 6, 15, 8, 3, 2, 5, 14, 13, 0, 1, 10, 9, 4, 1, 1, 1, 1] := by
  decide

/-- The first diagram of Burton's Figure 1 is a knot diagram in the plane with four crossings and
eight arcs; it is written with 78 symbols. -/
theorem length_code_figureEight :
    figureEight.numCrossings = 4 ∧ numCycles figureEight.edgePerm = 8 ∧ figureEight.IsPlanar ∧
      figureEight.numComponentsB = 1 ∧ figureEight.code.length = 78 := by decide

/-- The word of the Whitehead link diagram: `5`, the twenty ends of its ten arcs, five over
bits. -/
theorem code_whitehead :
    whitehead.code =
      natListCode [5, 11, 10, 5, 12, 13, 2, 9, 16, 17, 6, 1, 0, 3, 4, 19, 18, 7, 8, 15, 14,
        1, 1, 1, 1, 1] := by decide

/-- The second diagram of Burton's Figure 1 is a diagram in the plane of a link of two components
with five crossings and ten arcs; it is written with 104 symbols. -/
theorem length_code_whitehead :
    whitehead.numCrossings = 5 ∧ numCycles whitehead.edgePerm = 10 ∧ whitehead.IsPlanar ∧
      whitehead.numComponentsB = 2 ∧ whitehead.code.length = 104 := by decide

/-! ### Length -/

theorem count_comma_code (D : PD) :
    D.code.count Γ'.comma = 5 * D.numCrossings + D.loops + 1 := by
  rw [code, count_comma_natListCode, length_codeList]

/-- Every numeral takes at least two symbols, its comma included. -/
theorem le_length_code (D : PD) : 2 * (5 * D.numCrossings + D.loops + 1) ≤ D.code.length := by
  rw [code, length_natListCode, ← length_codeList]
  have h : ∀ l : List ℕ, 2 * l.length ≤ (l.map fun n => Nat.log 2 n + 2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  exact h _

/-- Every number in the list of a diagram with `n` crossings, but for the zeros of the loops, is
at most `4 n`. -/
theorem codeList_le (D : PD) :
    ∀ x ∈ D.numCrossings :: (D.dartList.map (fun d => D.dartIndex (D.edge d)) ++
      (List.finRange D.numCrossings).map (fun c => (D.oddOver c).toNat)),
      x ≤ 4 * D.numCrossings := by
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hx
  rcases hx with rfl | ⟨d, -, rfl⟩ | ⟨c, rfl⟩
  · omega
  · exact (dartIndex_lt D _).le
  · have hc : 0 < D.numCrossings := c.pos
    have : (D.oddOver c).toNat ≤ 1 := Bool.toNat_le _
    omega

/-- The word of a diagram with `n` crossings and `l` loops has at most
`(5 n + 1) (log₂ (4 n) + 2) + 2 l` symbols: `O(n log n)` when there are no loops. -/
theorem length_code_le (D : PD) :
    D.code.length ≤
      (5 * D.numCrossings + 1) * (Nat.log 2 (4 * D.numCrossings) + 2) + 2 * D.loops := by
  have h : ∀ (l : List ℕ) (B : ℕ), (∀ x ∈ l, x ≤ B) →
      (l.map fun n => Nat.log 2 n + 2).sum ≤ l.length * (Nat.log 2 B + 2) := by
    intro l B hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha : Nat.log 2 a ≤ Nat.log 2 B := Nat.log_mono_right (hl a List.mem_cons_self)
      have := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      nlinarith
  have h0 : ((List.replicate D.loops 0).map fun n => Nat.log 2 n + 2).sum = 2 * D.loops := by
    simp [mul_comm]
  have hlen : (D.numCrossings :: (D.dartList.map (fun d => D.dartIndex (D.edge d)) ++
      (List.finRange D.numCrossings).map (fun c => (D.oddOver c).toNat))).length =
      5 * D.numCrossings + 1 := by
    simp [length_dartList]
    omega
  have h1 := h _ _ (codeList_le D)
  rw [hlen] at h1
  have hsplit : D.codeList = (D.numCrossings :: (D.dartList.map (fun d => D.dartIndex (D.edge d)) ++
      (List.finRange D.numCrossings).map (fun c => (D.oddOver c).toNat))) ++
      List.replicate D.loops 0 := by
    simp [codeList]
  rw [code, length_natListCode, hsplit, List.map_append, List.sum_append, h0]
  omega

/-- The trefoil meets the upper bound with room to spare: `55 ≤ 16 * 5`. -/
theorem length_code_trefoilLeft_le : trefoilLeft.code.length ≤ 16 * 5 := by decide

/-- A permutation of a finite set has at most as many cycles as the set has elements. -/
theorem numCycles_le_card_aux {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ ≤ Fintype.card α := by
  unfold numCycles
  exact @Fintype.card_quotient_le α _ (Equiv.Perm.SameCycle.setoid σ)
    (fun a b => inferInstanceAs (Decidable (σ.SameCycle a b)))

/-- A diagram with `n` crossings and `l` loops has at most `2 n + l` components. -/
theorem numComponents_le (D : PD) : D.numComponentsB ≤ 2 * D.numCrossings + D.loops := by
  have h := numCycles_le_card_aux (D.oppPerm * D.edgePerm)
  have hcard : Fintype.card D.Dart = 4 * D.numCrossings := by
    simp [Dart, Crossing, ZMod.card, mul_comm]
  unfold numComponentsB
  omega

/-- The number of crossings plus the number of components of the link, which measures the size
of a diagram in the sources, is at most the length of the word. -/
theorem numCrossings_add_numComponents_le_length_code (D : PD) :
    D.numCrossings + D.numComponentsB ≤ D.code.length := by
  have h1 := numComponents_le D
  have h2 := le_length_code D
  omega

/-- Conversely the length of the word is bounded by a polynomial in the number of crossings plus
the number of loops, so in the number of crossings plus the number of components. -/
theorem length_code_le_sq (D : PD) :
    D.code.length ≤ 10 * (D.numCrossings + D.loops + 1) ^ 2 := by
  have h := length_code_le D
  have hlog : Nat.log 2 (4 * D.numCrossings) ≤ D.numCrossings + 1 := by
    rcases Nat.eq_zero_or_pos D.numCrossings with h0 | h0
    · simp [h0]
    · have : Nat.log 2 (4 * D.numCrossings) = Nat.log 2 D.numCrossings + 2 := by
        rw [show 4 * D.numCrossings = D.numCrossings * 2 * 2 by ring,
          Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega)]
      have h2 : Nat.log 2 D.numCrossings < D.numCrossings := Nat.log_lt_self 2 (by omega)
      omega
  nlinarith

theorem loops_le_numComponents (D : PD) : D.loops ≤ D.numComponentsB := by
  unfold numComponentsB
  omega

/-- The length of the word and the number of crossings plus the number of components bound each
other by polynomials: a machine is polynomial in one exactly when it is polynomial in the
other. -/
theorem exists_polynomial_length_code_le :
    ∃ q : Polynomial ℕ, ∀ D : PD,
      D.numCrossings + D.numComponentsB ≤ D.code.length ∧
        D.code.length ≤ q.eval (D.numCrossings + D.numComponentsB) := by
  refine ⟨10 * (Polynomial.X + 1) ^ 2, fun D =>
    ⟨numCrossings_add_numComponents_le_length_code D, (length_code_le_sq D).trans ?_⟩⟩
  have h := loops_le_numComponents D
  simpa using Nat.pow_le_pow_left (by omega : D.numCrossings + D.loops + 1 ≤
    D.numCrossings + D.numComponentsB + 1) 2

/-! ### Reading back and validity -/

/-- The over bits of a diagram with crossings of both kinds follow the crossings: changing the
second crossing of the Hopf link gives the bits `1, 0`. -/
theorem code_crossingChange_hopf :
    (hopf.crossingChange (1 : Fin 2)).code = natListCode [2, 7, 6, 5, 4, 3, 2, 1, 0, 1, 0] := by
  decide

/-- The number of loops is read from the length. -/
theorem loops_eq_length (D : PD) :
    D.loops = D.codeList.length - 1 - 5 * D.numCrossings := by
  rw [length_codeList]
  omega

section PolynomialTime

attribute [local instance] Complexity.instPCodeMachineLetter
attribute [local fun_prop] PolyTime.listGetD_nat

/-- The word can be decoded in polynomial time: one program, given the word, returns for every
edge end in turn the other end of its edge, for every vertex its over bit, and the number of
loops. -/
theorem exists_polyTime_decode_code :
    ∃ dec : List Γ' → List ℕ × List Bool × ℕ, PolyTime dec ∧
      ∀ D : PD, dec D.code = (D.dartList.map fun d => D.dartIndex (D.edge d),
        (List.finRange D.numCrossings).map D.oddOver, D.loops) := by
  let read : List ℕ → List ℕ × List Bool × ℕ := fun l =>
    ((List.range (min (4 * l.getD 0 0) l.length)).map fun i => l.getD (1 + i) 0,
      (List.range (min (l.getD 0 0) l.length)).map fun c =>
        decide (l.getD (1 + 4 * l.getD 0 0 + c) 0 = 1),
      l.length - 1 - 5 * l.getD 0 0)
  have hread : PolyTime read := by
    have hr4 : PolyTime fun l : List ℕ => List.range (min (4 * l.getD 0 0) l.length) :=
      PolyTime.listRange (PolyTime.unaryMin (n := fun l : List ℕ => 4 * l.getD 0 0)
        (b := fun l => l.length) (by fun_prop) (by fun_prop))
    have hr1 : PolyTime fun l : List ℕ => List.range (min (l.getD 0 0) l.length) :=
      PolyTime.listRange (PolyTime.unaryMin (n := fun l : List ℕ => l.getD 0 0)
        (b := fun l => l.length) (by fun_prop) (by fun_prop))
    have hA := PolyTime.map (g := fun (l : List ℕ) (i : ℕ) => l.getD (1 + i) 0) (by fun_prop) hr4
    have hB := PolyTime.map
      (g := fun (l : List ℕ) (c : ℕ) => decide (l.getD (1 + 4 * l.getD 0 0 + c) 0 = 1))
      (by fun_prop) hr1
    exact hA.prodMk (hB.prodMk (by fun_prop))
  refine ⟨fun w => read (readNatsBits w).1, hread.comp polyTime_readNatsBits.fst, fun D => ?_⟩
  change read (readNatsBits D.code).1 = _
  rw [code, readNatsBits_natListCode]
  have h0 : D.codeList.getD 0 0 = D.numCrossings := by simp [codeList]
  have hlen := length_codeList D
  simp only [read, h0, ← loops_eq_length,
    min_eq_left (show 4 * D.numCrossings ≤ D.codeList.length by omega),
    min_eq_left (show D.numCrossings ≤ D.codeList.length by omega)]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    rw [← map_dartIndex_dartList, List.map_map]
    refine List.map_congr_left fun d _ => ?_
    simp [List.getD_eq_getElem?_getD, CodeWord.getElem?_edge]
  · dsimp only
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp [List.getD_eq_getElem?_getD, CodeWord.getElem?_oddOver]

end PolynomialTime

/-- Which lists are lists of diagrams: those that start with a number `n` and go on with `4 n`
numbers below `4 n` that pair these positions without a fixed point, in a way that is planar for
the quadruples `4 c, …, 4 c + 3` in their cyclic order, then with `n` bits, and then with zeros
only. -/
theorem exists_codeList_eq_iff (l : List ℕ) :
    (∃ D : PD, D.codeList = l) ↔ ∃ n k : ℕ,
      l.length = 5 * n + k + 1 ∧ l.getD 0 0 = n ∧
      (∀ i < 4 * n, l.getD (1 + i) 0 < 4 * n ∧ l.getD (1 + i) 0 ≠ i ∧
        l.getD (1 + l.getD (1 + i) 0) 0 = i) ∧
      (∀ c < n, l.getD (1 + 4 * n + c) 0 ≤ 1) ∧
      (∀ j < k, l.getD (1 + 5 * n + j) 0 = 0) ∧
      (∀ p : Fin n × ZMod 4 → Fin n × ZMod 4,
        (∀ d, 4 * (p d).1.val + (p d).2.val = l.getD (1 + (4 * d.1.val + d.2.val)) 0) →
          IsPlanarPairing p) := by
  have hget : ∀ (D : PD) (d : D.Dart),
      D.codeList.getD (1 + D.dartIndex d) 0 = D.dartIndex (D.edge d) := fun D d => by
    simp [List.getD_eq_getElem?_getD, CodeWord.getElem?_edge]
  have hpos : ∀ n : ℕ, ∀ i < 4 * n, ∃ d : Fin n × ZMod 4, 4 * d.1.val + d.2.val = i :=
    fun n i hi => ⟨(⟨i / 4, by omega⟩, ((i % 4 : ℕ) : ZMod 4)), by
      simp only [ZMod.val_natCast]
      omega⟩
  have hzero : ∀ (D : PD), ∀ j < D.loops, D.codeList.getD (1 + 5 * D.numCrossings + j) 0 = 0 := by
    intro D j hj
    rw [show 1 + 5 * D.numCrossings + j = (5 * D.numCrossings + j) + 1 by omega, codeList,
      List.getD_cons_succ, List.getD_append_right _ _ _ _ (by simp [length_dartList]; omega)]
    simp [length_dartList, List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨D.numCrossings, D.loops, length_codeList D, by simp [codeList], fun i hi => ?_,
      fun c hc => ?_, hzero D, fun p hp => ?_⟩
    · obtain ⟨d, hd⟩ := hpos _ i hi
      change D.dartIndex d = i at hd
      subst hd
      rw [hget, hget, D.edge_edge]
      exact ⟨dartIndex_lt D _, fun h => D.edge_ne d (dartIndex_injective D h), rfl⟩
    · have h1 := CodeWord.getElem?_oddOver D ⟨c, hc⟩
      simp only at h1
      rw [List.getD_eq_getElem?_getD, h1]
      exact Bool.toNat_le _
    · obtain rfl : p = D.edge := funext fun d => dartIndex_injective D <| by
        rw [← hget D d]
        exact hp d
      exact D.planar.out
  · rintro ⟨n, k, hlen, h0, hglue, hbit, hz, hplane⟩
    have hlt : ∀ d : Fin n × ZMod 4, 4 * d.1.val + d.2.val < 4 * n := fun d => by
      have := d.1.isLt
      have := ZMod.val_lt d.2
      omega
    have hinj : ∀ d d' : Fin n × ZMod 4,
        4 * d.1.val + d.2.val = 4 * d'.1.val + d'.2.val → d = d' := fun d d' h => by
      have := ZMod.val_lt d.2
      have := ZMod.val_lt d'.2
      exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))
    choose p hp using fun d : Fin n × ZMod 4 => hpos n _ (hglue _ (hlt d)).1
    have hedge : ∀ d, p (p d) = d := fun d => hinj _ _ <| by
      rw [hp, hp]
      exact (hglue _ (hlt d)).2.2
    have hne : ∀ d, p d ≠ d := fun d h => (hglue _ (hlt d)).2.1 <| by
      rw [← hp, h]
    have : Fact (IsPlanarPairing p) := ⟨hplane p hp⟩
    let D : PD := ⟨n, p, hedge, hne,
      PD.overOfOdd fun c => decide (l.getD (1 + 4 * n + c.val) 0 = 1), PD.overOfOdd_rot _, k⟩
    refine ⟨D, List.ext_getElem (by rw [length_codeList]; exact hlen.symm) fun i h1 h2 => ?_⟩
    have hi : i < 5 * n + k + 1 := hlen ▸ h2
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [h0]
      simp [codeList, D]
    rcases lt_or_ge i (1 + 4 * n) with h4 | h4
    · obtain ⟨d, hd⟩ := hpos n (i - 1) (by omega)
      obtain rfl : i = 1 + (4 * d.1.val + d.2.val) := by omega
      exact (hget D d).trans (hp d)
    rcases lt_or_ge i (1 + 5 * n) with h5 | h5
    · obtain ⟨c, rfl⟩ : ∃ c, i = 1 + 4 * n + c := ⟨i - (1 + 4 * n), by omega⟩
      have h6 := CodeWord.getElem?_oddOver D ⟨c, by change c < n; omega⟩
      simp only at h6
      rw [List.getD_eq_getElem?_getD (l := D.codeList), h6, Option.getD_some]
      have hb := hbit c (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with hb | hb <;>
        simp only [D, oddOver, overOfOdd, hb] <;> rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = 1 + 5 * n + j := ⟨i - (1 + 5 * n), by omega⟩
      rw [hz j (by omega)]
      exact hzero D j (by change j < k; omega)

/-! ### Validity in polynomial time

A word writes a diagram exactly when it is the word of its list of numbers and that list passes
the conditions of `exists_codeList_eq_iff`; planarity is a count of two kinds of orbits of the
ends, each found in polynomial time from the table of the gluing. -/

section Validity

open JonesCounting BasicTest

attribute [local instance] Complexity.instPCodeMachineLetter
attribute [local fun_prop] PolyTime.listGetD_nat

/-- The table of the gluing read from a list of numbers. -/
def gluingTable (l : List ℕ) : List ℕ :=
  (List.range (4 * min (l.getD 0 0) l.length)).map fun i => l.getD (1 + i) 0

/-- Whether a list of numbers passes the conditions for the list of a diagram. -/
def isCodeList (l : List ℕ) : Bool :=
  decide (5 * l.getD 0 0 + 1 ≤ l.length) &&
  ((List.range (4 * min (l.getD 0 0) l.length)).all fun i =>
    decide (l.getD (1 + i) 0 < 4 * l.getD 0 0) && !decide (l.getD (1 + i) 0 = i) &&
      decide (l.getD (1 + l.getD (1 + i) 0) 0 = i)) &&
  ((List.range (min (l.getD 0 0) l.length)).all fun c =>
    decide (l.getD (1 + 4 * l.getD 0 0 + c) 0 ≤ 1)) &&
  ((List.range (l.length - 1 - 5 * l.getD 0 0)).all fun j =>
    decide (l.getD (1 + 5 * l.getD 0 0 + j) 0 = 0)) &&
  decide (cycleCount [(gluingTable l).map (turnAt 1)] (gluingTable l).length =
    l.getD 0 0 + 2 * cycleCount [gluingTable l, (List.range (gluingTable l).length).map (turnAt 1)]
      (gluingTable l).length)

/-- For a table of a pairing of the ends at `n` crossings, planarity is an equation between the
numbers of orbits. -/
theorem isPlanarPairing_iff_cycleCount {n : ℕ} (p : Fin n × ZMod 4 → Fin n × ZMod 4)
    (he : ∀ d, p (p d) = d) (T : List ℕ) (hlen : T.length = 4 * n)
    (hT : ∀ d : Fin n × ZMod 4,
      T.getD (4 * d.1.val + d.2.val) 0 = 4 * (p d).1.val + (p d).2.val) :
    IsPlanarPairing p ↔ cycleCount [T.map (turnAt 1)] (4 * n) =
      n + 2 * cycleCount [T, (List.range (4 * n)).map (turnAt 1)] (4 * n) := by
  let e : Fin n × ZMod 4 ≃ Fin (4 * n) := Equiv.ofBijective
    (fun d => ⟨4 * d.1.val + d.2.val, by have := ZMod.val_lt d.2; omega⟩)
    ⟨fun d d' h => by
      have h' := congrArg Fin.val h
      simp only at h'
      have := ZMod.val_lt d.2
      have := ZMod.val_lt d'.2
      exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega)),
    fun i => ⟨(⟨i.val / 4, by omega⟩, ((i.val % 4 : ℕ) : ZMod 4)), Fin.ext (by
      simp only [ZMod.val_natCast]
      omega)⟩⟩
  have hturn : ∀ d : Fin n × ZMod 4,
      turnAt 1 (e d : ℕ) = (e (quarterTurn n d) : ℕ) := fun d => by
    have h1 := ZMod.val_lt d.2
    have h2 : (d.2 + 1).val = (d.2.val + 1) % 4 := ZMod.val_add d.2 1
    change turnAt 1 (4 * d.1.val + d.2.val) = 4 * d.1.val + (d.2 + 1).val
    rw [h2, turnAt]
    omega
  have hTe : T = permTable e (Function.Involutive.toPerm p he) :=
    eq_permTable_of_getD e _ hlen hT
  have hR : (List.range (4 * n)).map (turnAt 1) = permTable e (quarterTurn n) :=
    eq_permTable_of_getD e _ (by simp) fun d => by
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hturn]
  have hF : T.map (turnAt 1) =
      permTable e (quarterTurn n * Function.Involutive.toPerm p he) :=
    eq_permTable_of_getD e _ (by rw [List.length_map, hlen]) fun d => by
      have hd : (e d : ℕ) < T.length := (e d).isLt.trans_eq hlen.symm
      rw [List.getD_eq_getElem _ _ (by simpa using hd), List.getElem_map,
        ← List.getD_eq_getElem _ 0 hd]
      exact (congrArg (turnAt 1) (hT d)).trans (hturn (p d))
  have hpieces : cycleCount [permTable e (Function.Involutive.toPerm p he),
      permTable e (quarterTurn n)] (4 * n) = pieceCount p := by
    let σs := [Function.Involutive.toPerm p he, quarterTurn n]
    let S : Setoid (Fin n × ZMod 4) :=
      Relation.EqvGen.setoid fun x y => ∃ σ ∈ σs, σ x = y
    refine (cycleCount_eq_natCard_quotient e σs S fun a b => eqvGen_perm_iff σs a b).trans ?_
    have hS : S = Setoid.ker fun d : Fin n × ZMod 4 => Quotient.mk (reachSetoid p) d.1 := by
      refine le_antisymm ?_ ?_
      · rw [← sup_quarterTurn_toPerm p he]
        refine Setoid.eqvGen_le ?_
        rintro x y ⟨σ, hσ, rfl⟩
        simp only [σs, List.mem_cons, List.not_mem_nil, or_false] at hσ
        rcases hσ with rfl | rfl
        · exact (le_sup_right : Equiv.Perm.SameCycle.setoid (Function.Involutive.toPerm p he) ≤ _)
            (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
        · exact (le_sup_left : Equiv.Perm.SameCycle.setoid (quarterTurn n) ≤ _)
            (Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _))
      · rw [← sup_quarterTurn_toPerm p he]
        exact sup_le
          (Equiv.Perm.sameCycle_setoid_le_of_step _ S fun x =>
            Relation.EqvGen.rel _ _ ⟨quarterTurn n, by simp [σs], rfl⟩)
          (Equiv.Perm.sameCycle_setoid_le_of_step _ S fun x =>
            Relation.EqvGen.rel _ _ ⟨Function.Involutive.toPerm p he, by simp [σs], rfl⟩)
    rw [hS, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ ?_),
      pieceCount_eq_card_reachSetoid p he]
    intro q
    induction q using Quotient.inductionOn with
    | _ c => exact ⟨(c, 0), rfl⟩
  rw [hF, hR, hTe, hpieces, cycleCount_eq_numCycles, isPlanarPairing_iff he, faceCount]

/-- The test passes exactly on the lists of diagrams. -/
theorem isCodeList_iff (l : List ℕ) : isCodeList l = true ↔ ∃ D : PD, D.codeList = l := by
  rw [exists_codeList_eq_iff]
  set n := l.getD 0 0 with hn
  have hplan : ∀ (_ : n ≤ l.length) (p : Fin n × ZMod 4 → Fin n × ZMod 4),
      (∀ d, p (p d) = d) →
      (∀ d, 4 * (p d).1.val + (p d).2.val = l.getD (1 + (4 * d.1.val + d.2.val)) 0) →
      (IsPlanarPairing p ↔ cycleCount [(gluingTable l).map (turnAt 1)] (gluingTable l).length =
        n + 2 * cycleCount [gluingTable l, (List.range (gluingTable l).length).map (turnAt 1)]
          (gluingTable l).length) := by
    intro hle p he hp
    have hlen : (gluingTable l).length = 4 * n := by
      simp only [gluingTable, List.length_map, List.length_range]
      rw [← hn, min_eq_left hle]
    rw [hlen]
    refine isPlanarPairing_iff_cycleCount p he _ hlen fun d => ?_
    have hd : 4 * d.1.val + d.2.val < (gluingTable l).length := by
      have := d.1.isLt
      have := ZMod.val_lt d.2
      omega
    rw [List.getD_eq_getElem _ _ hd, hp]
    simp only [gluingTable, List.getElem_map, List.getElem_range]
  simp only [isCodeList, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, ← hn]
  constructor
  · rintro ⟨⟨⟨⟨h5, hg⟩, hb⟩, hz⟩, hc⟩
    have hle : n ≤ l.length := by omega
    rw [min_eq_left hle] at hg hb
    refine ⟨n, l.length - 1 - 5 * n, by omega, hn.symm,
      fun i hi => ⟨(hg i hi).1.1, (hg i hi).1.2, (hg i hi).2⟩, hb, hz, fun p hp => ?_⟩
    refine (hplan hle p (fun d => ?_) hp).2 hc
    have hlt : 4 * d.1.val + d.2.val < 4 * n := by
      have := d.1.isLt
      have := ZMod.val_lt d.2
      omega
    have h := (hg _ hlt).2
    rw [← hp d, ← hp (p d)] at h
    have := ZMod.val_lt d.2
    have := ZMod.val_lt (p (p d)).2
    exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))
  · rintro ⟨m, k, hlen, hm, hg, hb, hz, hp⟩
    obtain rfl : m = n := hm.symm.trans hn.symm
    have hle : n ≤ l.length := by omega
    rw [min_eq_left hle]
    refine ⟨⟨⟨⟨by omega, fun i hi => ⟨⟨(hg i hi).1, (hg i hi).2.1⟩, (hg i hi).2.2⟩⟩, hb⟩,
      fun j hj => hz j (by omega)⟩, ?_⟩
    have hlt : ∀ d : Fin n × ZMod 4, 4 * d.1.val + d.2.val < 4 * n := fun d => by
      have := d.1.isLt
      have := ZMod.val_lt d.2
      omega
    let p : Fin n × ZMod 4 → Fin n × ZMod 4 := fun d =>
      (⟨l.getD (1 + (4 * d.1.val + d.2.val)) 0 / 4, by
          have := (hg _ (hlt d)).1
          omega⟩,
        ((l.getD (1 + (4 * d.1.val + d.2.val)) 0 % 4 : ℕ) : ZMod 4))
    have hpd : ∀ d, 4 * (p d).1.val + (p d).2.val =
        l.getD (1 + (4 * d.1.val + d.2.val)) 0 := fun d => by
      simp only [p, ZMod.val_natCast]
      omega
    refine (hplan hle p (fun d => ?_) hpd).1 (hp p hpd)
    have h := (hg _ (hlt d)).2.2
    rw [← hpd d, ← hpd (p d)] at h
    have := ZMod.val_lt d.2
    have := ZMod.val_lt (p (p d)).2
    exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 4 (by omega))

/-- The test is computed in polynomial time. -/
theorem polyTime_isCodeList : PolyTime isCodeList := by
  have hn : PolyTime fun l : List ℕ => l.getD 0 0 := by fun_prop
  have hu : PolyTime fun l : List ℕ => List.replicate (min (l.getD 0 0) l.length) () :=
    PolyTime.unaryMin (n := fun l : List ℕ => l.getD 0 0) (b := fun l => l.length)
      (by fun_prop) (by fun_prop)
  have hr4 : PolyTime fun l : List ℕ => List.range (4 * min (l.getD 0 0) l.length) := by
    refine PolyTime.listRange (((hu.append hu).append (hu.append hu)).congr fun l => ?_)
    simp only [← List.replicate_add]
    congr 1
    omega
  have hr1 : PolyTime fun l : List ℕ => List.range (min (l.getD 0 0) l.length) :=
    PolyTime.listRange (PolyTime.unaryMin (n := fun l : List ℕ => l.getD 0 0)
      (b := fun l => l.length) (by fun_prop) (by fun_prop))
  have hrk : PolyTime fun l : List ℕ => List.range (l.length - 1 - 5 * l.getD 0 0) :=
    (PolyTime.listRange (PolyTime.unaryMin (n := fun l : List ℕ => l.length - 1 - 5 * l.getD 0 0)
      (b := fun l => l.length) (by fun_prop) (by fun_prop))).congr fun l => by
        congr 1
        omega
  have hT : PolyTime gluingTable :=
    PolyTime.map (g := fun (l : List ℕ) (i : ℕ) => l.getD (1 + i) 0) (by fun_prop) hr4
  have hF : PolyTime fun l => [(gluingTable l).map (turnAt 1)] :=
    PolyTime.cons (PolyTime.map (g := fun (_ : List ℕ) d => turnAt 1 d) (by fun_prop) hT)
      (polyTime_const [])
  have hP : PolyTime fun l =>
      [gluingTable l, (List.range (gluingTable l).length).map (turnAt 1)] :=
    PolyTime.cons hT (PolyTime.cons (PolyTime.map (g := fun (_ : List ℕ) d => turnAt 1 d)
      (by fun_prop) (PolyTime.listRange hT.length)) (polyTime_const []))
  have h1 : PolyTime fun l : List ℕ => decide (5 * l.getD 0 0 + 1 ≤ l.length) :=
    PolyTime.natLE (by fun_prop) (by fun_prop)
  have h2 := PolyTime.all (p := fun (l : List ℕ) (i : ℕ) =>
    decide (l.getD (1 + i) 0 < 4 * l.getD 0 0) && !decide (l.getD (1 + i) 0 = i) &&
      decide (l.getD (1 + l.getD (1 + i) 0) 0 = i))
    (((PolyTime.natLT (by fun_prop) (by fun_prop)).band
      (PolyTime.natEq (by fun_prop) (by fun_prop)).bnot).band
        (PolyTime.natEq (by fun_prop) (by fun_prop))) hr4
  have h3 := PolyTime.all (p := fun (l : List ℕ) (c : ℕ) =>
    decide (l.getD (1 + 4 * l.getD 0 0 + c) 0 ≤ 1))
    (PolyTime.natLE (by fun_prop) (by fun_prop)) hr1
  have h4 := PolyTime.all (p := fun (l : List ℕ) (j : ℕ) =>
    decide (l.getD (1 + 5 * l.getD 0 0 + j) 0 = 0))
    (PolyTime.natEq (by fun_prop) (by fun_prop)) hrk
  have h5 : PolyTime fun l => decide (cycleCount [(gluingTable l).map (turnAt 1)]
      (gluingTable l).length = l.getD 0 0 + 2 * cycleCount
        [gluingTable l, (List.range (gluingTable l).length).map (turnAt 1)]
        (gluingTable l).length) :=
    PolyTime.natEq (PolyTime.cycleCount hF hT.length)
      (hn.add ((polyTime_const 2).mul (PolyTime.cycleCount hP hT.length)))
  exact (((h1.band h2).band h3).band h4).band h5

/-- Validity of a word can be decided in polynomial time: one program tells of every word
whether it writes a diagram. -/
theorem exists_polyTime_isCode :
    ∃ chk : List Γ' → Bool, PolyTime chk ∧ ∀ w, chk w = true ↔ ∃ D : PD, D.code = w := by
  let eq : List Γ' → List Γ' → Bool := fun u v =>
    decide (u.length = v.length) && (List.zipWith (fun a b => decide (a = b)) u v).all id
  have heq : ∀ u v, eq u v = true ↔ u = v := by
    intro u
    induction u with
    | nil => intro v; cases v <;> simp [eq]
    | cons a u ih =>
      intro v
      cases v with
      | nil => simp [eq]
      | cons b v =>
        have h := ih v
        simp only [eq, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
          List.zipWith_cons_cons, List.all_cons, id_eq, List.cons.injEq] at h ⊢
        rw [← h]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, h1, h3⟩
  let back : List Γ' → List Γ' := fun w => natListCode (readNatsBits w).1
  have hback : PolyTime back :=
    PolyTime.flatMap (g := fun (_ : List Γ') (m : ℕ) => binaryNat m ++ [Γ'.comma])
      ((polyTime_binaryNat.comp PolyTime.snd').append (polyTime_const _))
      polyTime_readNatsBits.fst
  have hzip : PolyTime fun w => List.zipWith (fun a b => decide (a = b)) (back w) w :=
    PolyTime.zipWith (g := fun (_ : List Γ') (a b : Γ') => decide (a = b))
      ((PolyTime.of_finite fun q : Γ' × Γ' => decide (q.1 = q.2)).comp PolyTime.snd')
      hback polyTime_id
  refine ⟨fun w => isCodeList (readNatsBits w).1 && eq (back w) w, ?_, fun w => ?_⟩
  · exact (polyTime_isCodeList.comp polyTime_readNatsBits.fst).band
      ((PolyTime.natEq hback.natLength polyTime_id.natLength).band
        (PolyTime.all (p := fun _ b => b) PolyTime.snd' hzip))
  · simp only [Bool.and_eq_true, heq, isCodeList_iff, back]
    constructor
    · rintro ⟨⟨D, hD⟩, hw⟩
      exact ⟨D, by rw [code, hD, hw]⟩
    · rintro ⟨D, rfl⟩
      rw [code, readNatsBits_natListCode]
      exact ⟨⟨D, rfl⟩, rfl⟩

end Validity

/-! ### The record words of oriented diagrams -/

/-- For a diagram without crossings the record word is the word of the diagram. -/
theorem recordCode_eq_code (D : PD) (o : D.Orientation) (h : D.numCrossings = 0) :
    D.recordCode o = D.code := by
  obtain ⟨n, edge, h1, h2, ov, hr, l⟩ := D
  obtain rfl : n = 0 := h
  rfl

/-- The two formats are never mixed up: the record word of an oriented diagram with a crossing is
the word of no diagram. -/
theorem recordCode_ne_code (D D' : PD) (o : D.Orientation) (h : D.numCrossings ≠ 0) :
    D.recordCode o ≠ D'.code := by
  intro heq
  have hl : D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0) = D'.codeList := natListCode_injective heq
  have hn : D.numCrossings = D'.numCrossings := by
    simpa [codeList] using congrArg List.head? hl
  have hlast : 4 * D.numCrossings - 1 ∈ D'.codeList := by
    have hlt : D'.numCrossings - 1 < D'.numCrossings := by omega
    have hmem := List.mem_of_getElem?
      (D'.getElem_codeList_edge (D'.edge (⟨D'.numCrossings - 1, hlt⟩, 3)))
    rw [D'.edge_edge] at hmem
    have hidx : D'.dartIndex (⟨D'.numCrossings - 1, hlt⟩, 3) = 4 * D.numCrossings - 1 := by
      change 4 * (D'.numCrossings - 1) + 3 = _
      omega
    rwa [hidx] at hmem
  have hlabel : ∀ d, D.edgeLabel o d ≤ 2 * D.numCrossings := fun d => by
    have hc := (D.leavingEnd o d).1.isLt
    rw [edgeLabel]
    split_ifs <;> omega
  rw [← hl] at hlast
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_replicate, recordList,
    List.not_mem_nil, or_false] at hlast
  rcases hlast with h' | ⟨c, -, h' | h' | h' | h' | h'⟩ | ⟨-, h'⟩
  · omega
  · have := hlabel (D.underIn o c)
    omega
  · have := hlabel (D.rot (D.underIn o c))
    omega
  · have := hlabel (D.opp (D.underIn o c))
    omega
  · have := hlabel (D.rot (D.opp (D.underIn o c)))
    omega
  · split_ifs at h' <;> omega
  · omega

section Formats

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The two formats carry each other: a program in polynomial time writes the record word of some
orientation of the diagram from its word, and one in polynomial time writes the word back from the
record word when the ends are numbered as the records number them.  So a decision problem about the
link without directions may take either word as its input. -/
theorem exists_polyTime_recordCode :
    (∃ f : List Γ' → List Γ', PolyTime f ∧
      ∀ D : PD, ∃ o : D.Orientation, f D.code = D.recordCode o) ∧
    ∃ g : List Γ' → List Γ', PolyTime g ∧
      ∀ (D : PD) (o : D.Orientation), (∀ c, D.isOver (c, 0) = false ∧ o.out (c, 0) = false) →
        g (D.recordCode o) = D.code :=
  ⟨FurtherTheory.exists_polyTime_recordCode_of_code,
    FurtherTheory.exists_polyTime_code_of_recordCode⟩

end Formats

/-! ### Diagrams with directions -/

section Directed

attribute [local instance] Complexity.instPCodeMachineLetter

variable {D : PD} {o : D.Orientation}

/-- A diagram with directions is written by the records of its crossings: its word is that of a
planar-diagram code of the oriented diagram. -/
theorem code_of_directed (o : D.Orientation) : D.code (some o) = D.recordCode o := rfl

/-- The left-handed trefoil with directions: three crossings on six named edges, all negative. -/
theorem code_trefoilLeft_directed :
    trefoilLeft.code (some trefoilLeftOrientation) =
      natListCode [3, 4, 3, 1, 2, 0, 6, 5, 3, 4, 0, 2, 1, 5, 6, 0] := by
  decide

/-- The left-handed trefoil run through the other way: the signs stay, the records change. -/
theorem code_trefoilLeft_directed_rev :
    trefoilLeft.code (some trefoilLeftOrientationRev) =
      natListCode [3, 6, 5, 1, 2, 0, 2, 1, 3, 4, 0, 4, 3, 5, 6, 0] := by
  decide

/-- The Hopf link with linking number `1`: two positive crossings on four named edges. -/
theorem code_hopf_directed :
    hopf.code (some hopfOrientation) = natListCode [2, 4, 2, 1, 3, 1, 2, 4, 3, 1, 1] := by
  decide

/-- The Hopf link with one component reversed: both crossings are negative. -/
theorem code_hopf_directed_neg :
    hopf.code (some hopfOrientationNeg) = natListCode [2, 4, 3, 1, 2, 0, 2, 1, 3, 4, 0] := by
  decide

/-- The last entry of each of the records of five entries in a list of records. -/
private theorem getElem?_flatMap_five {α β : Type*} {f : α → List β} (hf : ∀ a, (f a).length = 5) :
    ∀ (l : List α) (i : ℕ) (h : i < l.length), (l.flatMap f)[5 * i + 4]? = (f l[i])[4]?
  | a :: l, 0, _ => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf]; norm_num)]
    rfl
  | a :: l, i + 1, h => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; omega), hf,
      show 5 * (i + 1) + 4 - 5 = 5 * i + 4 by omega]
    exact getElem?_flatMap_five hf l i (Nat.lt_of_succ_lt_succ h)

/-- The word of a diagram with directions holds the signs of the crossings: it is a list of
`5 n + l + 1` numerals, and the one that ends the record of a crossing is `1` if the crossing is
positive and `0` if it is negative. -/
theorem exists_code_directed_sign (o : D.Orientation) :
    ∃ l : List ℕ, D.code (some o) = natListCode l ∧ l.length = 5 * D.numCrossings + D.loops + 1 ∧
      ∀ c : D.Crossing, l[5 * c.val + 5]? = some (if D.sign o c = 1 then 1 else 0) := by
  have hlen : ((List.finRange D.numCrossings).flatMap (D.recordList o)).length =
      5 * D.numCrossings := by
    simp [List.length_flatMap, recordList, Nat.mul_comm]
  refine ⟨_, code_of_directed o, by simp [hlen], fun c => ?_⟩
  rw [List.getElem?_cons_succ, List.getElem?_append_left (by rw [hlen]; omega),
    getElem?_flatMap_five (fun _ => rfl) _ c.val (by simp)]
  simp [recordList]

/-- A diagram with directions and a crossing has another word than every diagram without them. -/
theorem code_directed_ne_code (h0 : D.numCrossings ≠ 0) (D' : PD) : D.code (some o) ≠ D'.code :=
  recordCode_ne_code D D' o h0

/-- The length of a word of numerals, each at most `B`. -/
private theorem length_natListCode_mem_Icc {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) :
    (natListCode l).length ∈ Set.Icc (2 * l.length) (l.length * (Nat.log 2 B + 2)) := by
  rw [length_natListCode]
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : Nat.log 2 a ≤ Nat.log 2 B := Nat.log_mono_right (hl a List.mem_cons_self)
    obtain ⟨h1, h2⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    exact ⟨by omega, by nlinarith⟩

/-- With directions too, the length of the word and the number of crossings plus the number of
components bound each other by polynomials. -/
theorem length_code_directed_mem_Icc (o : D.Orientation) :
    (D.code (some o)).length ∈ Set.Icc (D.numCrossings + D.numComponentsB)
      (10 * (D.numCrossings + D.numComponentsB + 1) ^ 2) := by
  have hlabel : ∀ d, D.edgeLabel o d ≤ 2 * D.numCrossings := fun d => by
    have hc := (D.leavingEnd o d).1.isLt
    rw [edgeLabel]
    split_ifs <;> omega
  have hlen : (D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)).length = 5 * D.numCrossings + D.loops + 1 := by
    simp [List.length_flatMap, recordList, Nat.mul_comm]
  obtain ⟨h1, h2⟩ := length_natListCode_mem_Icc (B := 2 * D.numCrossings)
    (l := D.numCrossings :: ((List.finRange D.numCrossings).flatMap (D.recordList o) ++
      List.replicate D.loops 0)) fun x hx => by
    simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_replicate, recordList,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | ⟨c, -, rfl | rfl | rfl | rfl | rfl⟩ | ⟨-, rfl⟩
    · omega
    · exact hlabel _
    · exact hlabel _
    · exact hlabel _
    · exact hlabel _
    · have := c.pos
      split_ifs <;> omega
    · omega
  rw [hlen] at h1 h2
  have hlog : Nat.log 2 (2 * D.numCrossings) ≤ 2 * D.numCrossings := Nat.log_le_self ..
  have h3 := numComponents_le D
  have h4 := loops_le_numComponents D
  have h5 : (5 * D.numCrossings + D.loops + 1) * (Nat.log 2 (2 * D.numCrossings) + 2) ≤
      (5 * (D.numCrossings + D.numComponentsB + 1)) * (2 * (D.numCrossings + D.numComponentsB + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [code_of_directed, recordCode]
  exact ⟨by omega, by nlinarith⟩

/-- The directions can be forgotten in polynomial time: one program turns the word of every diagram
with directions, its crossings numbered from the end at which the under strand enters, into the word
of the diagram without them. -/
theorem exists_polyTime_forget_directions :
    ∃ g : List Γ' → List Γ', PolyTime g ∧
      ∀ (D : PD) (o : D.Orientation), (∀ c, D.isOver (c, 0) = false ∧ o.out (c, 0) = false) →
        g (D.code (some o)) = D.code :=
  exists_polyTime_recordCode.2

/-- Diagrams with and without directions side by side: no two have one word.  A planar-diagram code
numbers each crossing from the end at which the under strand enters and gives no direction to a
component without crossings, so the diagrams with directions are taken in this form and with a
crossing. -/
theorem code_directed_injective :
    Function.Injective fun x : {x : Σ D : PD, Option D.Orientation // ∀ o ∈ x.2,
        x.1.numCrossings ≠ 0 ∧ (∀ c, x.1.isOver (c, 0) = false ∧ o.out (c, 0) = false) ∧
          ∀ i, o.loopDir i = true} => x.1.1.code x.1.2 := by
  rintro ⟨⟨D, _ | o⟩, h⟩ ⟨⟨D', _ | o'⟩, h'⟩ heq
  · obtain rfl := code_injective heq
    rfl
  · exact absurd (Eq.symm heq) (code_directed_ne_code (h' o' rfl).1 D)
  · exact absurd heq (code_directed_ne_code (h o rfl).1 D')
  · cases recordCode_injective_of_normalised (a₁ := ⟨⟨D, o⟩, (h o rfl).2⟩)
      (a₂ := ⟨⟨D', o'⟩, (h' o' rfl).2⟩) heq
    rfl

end Directed

/-! ### Words that write no diagram -/

/-- The empty word writes no diagram. -/
theorem code_ne_nil (D : PD) : D.code ≠ [] := fun h => by
  have := le_length_code D
  simp [h] at this

/-- The numeral `1` alone writes no diagram: one crossing needs five more numerals. -/
theorem code_ne_one (D : PD) : D.code ≠ natListCode [1] := fun h => by
  have h1 : D.codeList = [1] := natListCode_injective h
  have h2 := length_codeList D
  have h3 : D.numCrossings = 1 := by
    have := congrArg List.head? h1
    simpa [codeList] using this
  rw [h1] at h2
  simp at h2
  omega

/-- A gluing with a fixed dart is no diagram: the list `1, 0, 1, 2, 3, 1` is no list of a
diagram. -/
theorem codeList_ne_fixed (D : PD) : D.codeList ≠ [1, 0, 1, 2, 3, 1] := fun h => by
  obtain ⟨n, edge, h1, h2, ov, hr, l⟩ := D
  simp only [codeList, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  have hd : dartList ⟨1, edge, h1, h2, ov, hr, l⟩ = [(0, 0), (0, 1), (0, 2), (0, 3)] := rfl
  rw [hd] at h
  simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
  have h3 : edge (0, 0) = (0, 0) :=
    dartIndex_injective ⟨1, edge, h1, h2, ov, hr, l⟩ (h.1.trans rfl)
  exact h2 _ h3

end PD

end Diagram
