import Canon.Jacobi.Contract
import Canon.Jacobi.Truncation
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Bool

/-!
# Tests for the contraction of the legs of Jacobi diagrams

Struts and tripods are glued along matchings of their legs and the results are compared with the
expected graphs: a strut closed up on itself is a circle and gives the factor `δ`, two struts
give `δ²` or `δ` according to the matching, any number of struts joined in a row are one strut,
two tripods give plus or minus the theta graph, a strut glued to a leg of a tripod gives the
tripod, and gluing nothing changes nothing.
-/

noncomputable section

namespace Jacobi

namespace ContractSanity

variable (R : Type*) [CommRing R]

/-- The graph without trivalent vertices on the legs `0, …, n - 1` in which an edge joins the
leg `i` to the leg `f i`. -/
def chords {n : ℕ} (f : Fin n → Fin n) (hf : ∀ i, f (f i) = i) (hf' : ∀ i, f i ≠ i) :
    Diagram (Fin 0) (Fin n) where
  pair := Function.Involutive.toPerm (Sum.map id f) (by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i))
  pair_pair := by
    rintro (x | i)
    · rfl
    · exact congrArg Sum.inr (hf i)
  pair_ne := by
    rintro (⟨v, _⟩ | i) h
    · exact v.elim0
    · exact hf' i (Sum.inr_injective h)

/-- The strut: one edge joining the legs `0` and `1`. -/
def strut : Diagram (Fin 0) (Fin 2) := chords ![1, 0] (by decide) (by decide)

/-- Two struts: an edge joins the legs `0` and `1`, another the legs `2` and `3`. -/
def twoStruts : Diagram (Fin 0) (Fin 4) := chords ![1, 0, 3, 2] (by decide) (by decide)

/-- When every leg is glued, no leg is left. -/
def noLegs {L : Type*} (m : L → L) (h : ∀ l, m l ≠ l) : {l : L // m l = l} ≃ Empty :=
  haveI : IsEmpty {l : L // m l = l} := ⟨fun l => h l.1 l.2⟩
  Equiv.equivEmpty _

/-- A graph with two legs and no trivalent vertex is the strut. -/
theorem eq_strut (D : Diagram (Fin 0) (Fin 2)) : D = strut := by
  have key : ∀ i : Fin 2, D.pair (Sum.inr i) = Sum.inr (![1, 0] i) := by
    intro i
    rcases h : D.pair (Sum.inr i) with ⟨v, _⟩ | j
    · exact v.elim0
    · have hne : j ≠ i := fun hji => D.pair_ne (Sum.inr i) (by rw [h, hji])
      congr 1
      fin_cases i <;> fin_cases j <;> simp_all
  apply Diagram.ext
  rintro (⟨v, _⟩ | i)
  · exact v.elim0
  · rw [key]
    rfl

/-- Example. Gluing the two ends of a strut, the only graph with two legs and no trivalent
vertex, closes one circle. -/
theorem glueLoops_strut (D : Diagram (Fin 0) (Fin 2)) : D.glueLoops ![1, 0] = 1 := by
  rw [eq_strut D]
  decide

/-- Value. Gluing the two ends of a strut gives a circle, which is `δ` times the empty graph. -/
theorem contract_strut (δ : R) :
    Space.relabelLegs R (noLegs ![1, 0] (by decide))
        (Space.contract R δ ![1, 0] (by decide) (Space.of R 0 strut)) = δ • 1 := by
  rw [Space.contract_of, glueLoops_strut, pow_one, map_smul, Space.relabelLegs_cls,
    Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The matching of the legs of two tripods that joins the leg `i` of the first to the leg `-i`
of the second. -/
def twist : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3
  | Sum.inl i => Sum.inr (-i)
  | Sum.inr i => Sum.inl (-i)

/-- The matching is an involution. -/
theorem twist_twist : ∀ l, twist (twist l) = l := by decide

/-- The matching fixes no leg. -/
theorem twist_ne : ∀ l, twist l ≠ l := by decide

/-- Example. Gluing two tripods closes no circle. -/
theorem glueLoops_tripods : (Diagram.tripod.sum Diagram.tripod).glueLoops twist = 0 := by decide

/-- Example. The graph obtained by gluing two tripods, the leg `i` to the leg `-i`, is the theta
graph, after the two vertices are named `0` and `1`. -/
theorem glue_tripods :
    (((Diagram.tripod.sum Diagram.tripod).glue twist
      (Diagram.glueValid_of_involutive _ twist_twist)).relabelLegs (noLegs twist twist_ne)).relabel
        finSumFinEquiv = Diagram.theta := by
  apply Diagram.ext
  decide

/-- Value. Two tripods whose legs are glued in pairs, the leg `i` of the first to the leg `-i` of
the second, give the theta graph; no circle arises and `δ` does not enter. -/
theorem contract_tripods (δ : R) :
    Space.relabelLegs R (noLegs twist twist_ne)
        (Space.contract R δ twist twist_twist ((Diagram.tripod.sum Diagram.tripod).cls R)) =
      Diagram.theta.cls R := by
  rw [Space.contract_cls, glueLoops_tripods, pow_zero, one_smul, Space.relabelLegs_cls,
    ← glue_tripods, Diagram.cls_relabel]

/-- The matching of the legs of two tripods that joins the leg `i` of the first to the leg `i`
of the second. -/
def straight : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 := Sum.swap

/-- The matching is an involution. -/
theorem straight_straight : ∀ l, straight (straight l) = l := by decide

/-- The matching fixes no leg. -/
theorem straight_ne : ∀ l, straight l ≠ l := by decide

/-- Example. Gluing two tripods closes no circle. -/
theorem glueLoops_tripods_straight :
    (Diagram.tripod.sum Diagram.tripod).glueLoops straight = 0 := by decide

/-- Example. The graph obtained by gluing two tripods, the leg `i` to the leg `i`, is the theta
graph with two half-edges exchanged at one vertex. -/
theorem glue_tripods_straight :
    (((Diagram.tripod.sum Diagram.tripod).glue straight
      (Diagram.glueValid_of_involutive _ straight_straight)).relabelLegs
        (noLegs straight straight_ne)).relabel finSumFinEquiv =
      Diagram.theta.conj (Equiv.swap (Sum.inl (1, 1)) (Sum.inl (1, 2))) := by
  apply Diagram.ext
  decide

/-- Value. Two tripods whose legs are glued in pairs, the leg `i` of the first to the leg `i` of
the second, give minus the theta graph: one of the two vertices is turned over. -/
theorem contract_tripods_straight (δ : R) :
    Space.relabelLegs R (noLegs straight straight_ne)
        (Space.contract R δ straight straight_straight
          ((Diagram.tripod.sum Diagram.tripod).cls R)) = - Diagram.theta.cls R := by
  rw [Space.contract_cls, glueLoops_tripods_straight, pow_zero, one_smul,
    Space.relabelLegs_cls, ← Diagram.cls_relabel _ finSumFinEquiv, glue_tripods_straight,
    Diagram.cls_swap_slots _ _ (by decide)]

/-- Example. Two struts, each closed up on itself, give two circles. -/
theorem glueLoops_twoStruts_self : twoStruts.glueLoops ![1, 0, 3, 2] = 2 := by decide

/-- Example. Two struts glued to each other at both ends give one circle. -/
theorem glueLoops_twoStruts_cross : twoStruts.glueLoops ![2, 3, 0, 1] = 1 := by decide

/-- Value. Each of two struts closed up on itself gives a circle: the result is `δ²`. -/
theorem contract_twoStruts_self (δ : R) :
    Space.relabelLegs R (noLegs ![1, 0, 3, 2] (by decide))
        (Space.contract R δ ![1, 0, 3, 2] (by decide) (Space.of R 0 twoStruts)) = δ ^ 2 • 1 := by
  rw [Space.contract_of, glueLoops_twoStruts_self, map_smul, Space.relabelLegs_cls, Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- Value. Two struts glued to each other at both ends give one circle: the result is `δ`. -/
theorem contract_twoStruts_cross (δ : R) :
    Space.relabelLegs R (noLegs ![2, 3, 0, 1] (by decide))
        (Space.contract R δ ![2, 3, 0, 1] (by decide) (Space.of R 0 twoStruts)) = δ • 1 := by
  rw [Space.contract_of, glueLoops_twoStruts_cross, pow_one, map_smul, Space.relabelLegs_cls,
    Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- A number of struts: the edge `k` joins the legs `(k, false)` and `(k, true)`. -/
def struts (n : ℕ) : Diagram (Fin 0) (Fin (n + 1) × Bool) where
  pair := Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)
  pair_pair := by rintro (x | ⟨k, _ | _⟩) <;> rfl
  pair_ne := by
    rintro (⟨v, _⟩ | ⟨k, b⟩) h
    · exact v.elim0
    · exact Bool.not_ne_self b (congrArg Prod.snd (Sum.inr_injective h))

/-- The matching that joins the end `true` of every strut to the end `false` of the next one, and
the last strut to the first. -/
def cycle (n : ℕ) (l : Fin (n + 1) × Bool) : Fin (n + 1) × Bool :=
  if l.2 then (l.1 + 1, false) else (l.1 - 1, true)

/-- The matching is an involution. -/
theorem cycle_cycle (n : ℕ) : ∀ l, cycle n (cycle n l) = l := by
  rintro ⟨k, _ | _⟩ <;> simp [cycle]

/-- The matching fixes no leg. -/
theorem cycle_ne (n : ℕ) : ∀ l, cycle n l ≠ l := by
  rintro ⟨k, _ | _⟩ <;> simp [cycle]

open Fin.NatCast Fin.CommRing in
/-- Crossing the glued legs, one moves along the struts, forwards or backwards. -/
theorem iterate_struts (n i : ℕ) (k : Fin (n + 1)) (b : Bool) :
    (fun z => (struts n).pair (Diagram.legMap (cycle n) z))^[i] (Sum.inr (k, b)) =
      Sum.inr (if b then k + (i : Fin (n + 1)) else k - (i : Fin (n + 1)), b) := by
  induction i with
  | zero => cases b <;> simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
    cases b
    · exact congrArg (fun j => Sum.inr (j, false)) (sub_sub k (i : Fin (n + 1)) 1)
    · exact congrArg (fun j => Sum.inr (j, true)) (add_assoc k (i : Fin (n + 1)) 1)

/-- Property. Any number of struts glued end to end close one circle. -/
theorem glueLoops_cycle (n : ℕ) : (struts n).glueLoops (cycle n) = 1 := by
  have hl (l) : (struts n).chainLegs (cycle n) l = Finset.univ := by
    obtain ⟨k, b⟩ := l
    refine Finset.filter_true_of_mem fun ⟨k', b'⟩ _ => ?_
    have hi (j : Fin (n + 1)) : j.val ∈ Finset.range (Fintype.card (Fin (n + 1) × Bool)) := by
      simp
      omega
    simp only [iterate_struts]
    cases b <;> cases b'
    · exact ⟨(k - k').val, hi _, .inl (by simp)⟩
    · exact ⟨(k - (k' + 1)).val, hi _, .inr (by simp [cycle])⟩
    · exact ⟨(k' - 1 - k).val, hi _, .inr (by simp [cycle])⟩
    · exact ⟨(k' - k).val, hi _, .inl (by simp)⟩
  have hc (x : HalfEdge (Fin 0) (Fin (n + 1) × Bool)) : Diagram.legMap (cycle n) x ≠ x := by
    rcases x with ⟨v, _⟩ | l
    · exact v.elim0
    · exact fun h => cycle_ne n l (Sum.inr_injective h)
  rw [Diagram.glueLoops, Finset.filter_true_of_mem fun l _ => hc _, funext hl,
    Finset.image_const Finset.univ_nonempty, Finset.card_singleton]

/-- Value. Any number of struts glued end to end give one circle: the result is `δ`. -/
theorem contract_cycle (δ : R) (n : ℕ) :
    Space.relabelLegs R (noLegs (cycle n) (cycle_ne n))
        (Space.contract R δ (cycle n) (cycle_cycle n) (Space.of R 0 (struts n))) = δ • 1 := by
  rw [Space.contract_of, glueLoops_cycle, pow_one, map_smul, Space.relabelLegs_cls, Space.one_def]
  congr 2
  exact Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]

/-- The matching that joins a number of struts in a row: the end `true` of every strut but the last
goes to the end `false` of the next one, and the two far ends are fixed. -/
def row (n : ℕ) : Fin (n + 1) × Bool → Fin (n + 1) × Bool
  | (k, true) => Fin.lastCases (Fin.last n, true) (fun j => (j.succ, false)) k
  | (k, false) => Fin.cases (0, false) (fun j => (j.castSucc, true)) k

/-- The matching is an involution. -/
theorem row_row (n : ℕ) : ∀ l, row n (row n l) = l := by
  rintro ⟨k, _ | _⟩
  · cases k using Fin.cases <;> simp [row]
  · cases k using Fin.lastCases <;> simp [row]

/-- Following a row of struts forwards one comes to its last end. -/
theorem chase_row_true (n i : ℕ) (k : Fin (n + 1)) (hi : n ≤ i + k) :
    (struts n).chase (row n) i (Sum.inr (k, true)) = Sum.inr (Fin.last n, true) := by
  induction i generalizing k with
  | zero => exact congrArg (fun k => Sum.inr (k, true)) (Fin.ext (by simp; omega))
  | succ i ih =>
    cases k using Fin.lastCases with
    | last => exact Diagram.chase_of_fixed _ _ _ (by simp [Diagram.legMap, row])
    | cast j =>
      have h : Diagram.legMap (V := Fin 0) (row n) (Sum.inr (j.castSucc, true)) =
          Sum.inr (j.succ, false) := by simp [Diagram.legMap, row]
      rw [Diagram.chase, h, if_neg (by simp)]
      exact ih j.succ (by simp at hi ⊢; omega)

/-- Following a row of struts backwards one comes to its first end. -/
theorem chase_row_false (n i : ℕ) (k : Fin (n + 1)) (hi : (k : ℕ) ≤ i) :
    (struts n).chase (row n) i (Sum.inr (k, false)) = Sum.inr (0, false) := by
  induction i generalizing k with
  | zero => exact congrArg (fun k => Sum.inr (k, false)) (Fin.ext (Nat.le_zero.1 hi))
  | succ i ih =>
    cases k using Fin.cases with
    | zero => exact Diagram.chase_of_fixed _ _ _ (by simp [Diagram.legMap, row])
    | succ j =>
      have h : Diagram.legMap (V := Fin 0) (row n) (Sum.inr (j.succ, false)) =
          Sum.inr (j.castSucc, true) := by simp [Diagram.legMap, row]
      rw [Diagram.chase, h, if_neg (by simp)]
      exact ih j.castSucc (by simp at hi ⊢; omega)

/-- Property. Any number of struts joined in a row close no circle. -/
theorem glueLoops_row (n : ℕ) : (struts n).glueLoops (row n) = 0 := by
  have h (l : Fin (n + 1) × Bool) : Diagram.legMap (row n) ((struts n).chase (row n)
      (Fintype.card (Fin (n + 1) × Bool)) (Sum.inr l)) =
        (struts n).chase (row n) (Fintype.card (Fin (n + 1) × Bool)) (Sum.inr l) := by
    obtain ⟨k, _ | _⟩ := l
    · rw [chase_row_false _ _ _ (by simp; omega)]
      simp [Diagram.legMap, row]
    · rw [chase_row_true _ _ _ (by simp; omega)]
      simp [Diagram.legMap, row]
  rw [Diagram.glueLoops, Finset.filter_false_of_mem fun l _ h' => h' (h l), Finset.image_empty,
    Finset.card_empty]

/-- The two far ends of a row of struts. -/
def rowEnds (n : ℕ) : {l // row n l = l} ≃ Fin 2 where
  toFun l := if l.1.2 then 1 else 0
  invFun i := if i = 1 then ⟨(Fin.last n, true), by simp [row]⟩ else ⟨(0, false), by simp [row]⟩
  left_inv := by
    rintro ⟨⟨k, _ | _⟩, h⟩
    · cases k using Fin.cases with
      | zero => rfl
      | succ j => simp [row] at h
    · cases k using Fin.lastCases with
      | last => rfl
      | cast j => simp [row] at h
  right_inv i := by fin_cases i <;> rfl

/-- Value. Any number of struts joined in a row are one strut between the two far ends, and no circle
arises. -/
theorem contract_row (δ : R) (n : ℕ) :
    Space.relabelLegs R (rowEnds n)
      (Space.contract R δ (row n) (row_row n) (Space.of R 0 (struts n))) = Space.of R 0 strut := by
  rw [Space.contract_of, glueLoops_row, pow_zero, one_smul, Space.relabelLegs_cls, eq_strut
    (((struts n).glue _ _).relabelLegs _), Diagram.cls_fin]

/-- The two legs `0` and `3` that remain when the legs `1` and `2` of four are glued, named `0`
and `1`. -/
def ends : {l : Fin 4 // (![0, 2, 1, 3] : Fin 4 → Fin 4) l = l} ≃ Fin 2 where
  toFun l := if l.1 = 0 then 0 else 1
  invFun i := if i = 0 then ⟨0, by decide⟩ else ⟨3, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- Example. Two struts joined at one end of each close no circle. -/
theorem glueLoops_twoStruts_chain : twoStruts.glueLoops ![0, 2, 1, 3] = 0 := by decide

/-- Example. Two struts joined at one end of each form one strut on the two legs that remain. -/
theorem glue_twoStruts_chain :
    (twoStruts.glue ![0, 2, 1, 3] (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
      ends = strut := by
  apply Diagram.ext
  decide

/-- Value. Two struts joined at one end of each give one strut on the two legs that remain: the
glued legs disappear, the others are kept, and no circle arises. -/
theorem contract_twoStruts_chain (δ : R) :
    Space.relabelLegs R ends
        (Space.contract R δ ![0, 2, 1, 3] (by decide) (Space.of R 0 twoStruts)) =
      Space.of R 0 strut := by
  rw [Space.contract_of, glueLoops_twoStruts_chain, pow_zero, one_smul, Space.relabelLegs_cls,
    glue_twoStruts_chain, Diagram.cls_fin]

/-- Three struts: an edge joins the legs `0` and `1`, one the legs `2` and `3`, one the legs `4`
and `5`. -/
def threeStruts : Diagram (Fin 0) (Fin 6) := chords ![1, 0, 3, 2, 5, 4] (by decide) (by decide)

/-- The two legs `0` and `5` that remain when the other four of six are glued, named `0` and
`1`. -/
def farEnds : {l : Fin 6 // (![0, 2, 1, 4, 3, 5] : Fin 6 → Fin 6) l = l} ≃ Fin 2 where
  toFun l := if l.1 = 0 then 0 else 1
  invFun i := if i = 0 then ⟨0, by decide⟩ else ⟨5, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- Example. Three struts joined in a row close no circle. -/
theorem glueLoops_threeStruts_chain : threeStruts.glueLoops ![0, 2, 1, 4, 3, 5] = 0 := by decide

/-- Example. Three struts joined in a row form one strut on the two legs that remain. -/
theorem glue_threeStruts_chain :
    (threeStruts.glue ![0, 2, 1, 4, 3, 5]
      (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs farEnds = strut := by
  apply Diagram.ext
  decide

/-- Value. Three struts joined in a row give one strut: the edge through the glued legs runs on
along the strut in the middle, both ends of which are glued. -/
theorem contract_threeStruts_chain (δ : R) :
    Space.relabelLegs R farEnds
        (Space.contract R δ ![0, 2, 1, 4, 3, 5] (by decide) (Space.of R 0 threeStruts)) =
      Space.of R 0 strut := by
  rw [Space.contract_of, glueLoops_threeStruts_chain, pow_zero, one_smul, Space.relabelLegs_cls,
    glue_threeStruts_chain, Diagram.cls_fin]

/-- The matching of the legs of a tripod and of a strut that joins the leg `2` of the tripod to
the end `0` of the strut and fixes the other three legs. -/
def graft (l : Fin 3 ⊕ Fin 2) : Fin 3 ⊕ Fin 2 :=
  if l = Sum.inl 2 then Sum.inr 0 else if l = Sum.inr 0 then Sum.inl 2 else l

/-- The matching is an involution. -/
theorem graft_graft : ∀ l, graft (graft l) = l := by decide

/-- The three legs that remain when a strut is glued to the leg `2` of a tripod: the legs `0`
and `1` of the tripod keep their names, and the free end of the strut is named `2`. -/
def graftLegs : {l : Fin 3 ⊕ Fin 2 // graft l = l} ≃ Fin 3 where
  toFun l := if l.1 = Sum.inl 0 then 0 else if l.1 = Sum.inl 1 then 1 else 2
  invFun i :=
    if i = 0 then ⟨Sum.inl 0, by decide⟩ else
      if i = 1 then ⟨Sum.inl 1, by decide⟩ else ⟨Sum.inr 1, by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- Example. Gluing a strut to a leg of a tripod closes no circle. -/
theorem glueLoops_tripod_strut : (Diagram.tripod.sum strut).glueLoops graft = 0 := by decide

/-- Example. A strut glued to a leg of a tripod prolongs that leg: the graph obtained is the
tripod again, with the free end of the strut as its third leg. -/
theorem glue_tripod_strut :
    (((Diagram.tripod.sum strut).glue graft
      (Diagram.glueValid_of_involutive _ graft_graft)).relabelLegs graftLegs).relabel
        (Equiv.sumEmpty (Fin 1) (Fin 0)) = Diagram.tripod := by
  apply Diagram.ext
  decide

/-- Value. A strut glued to a leg of a tripod gives the tripod: the chain of edges through the
glued legs is one edge, the trivalent vertex keeps its cyclic order, the legs that are not glued
remain, and no sign and no factor `δ` appear. -/
theorem contract_tripod_strut (δ : R) :
    Space.relabelLegs R graftLegs
        (Space.contract R δ graft graft_graft ((Diagram.tripod.sum strut).cls R)) =
      Diagram.tripod.cls R := by
  rw [Space.contract_cls, glueLoops_tripod_strut, pow_zero, one_smul, Space.relabelLegs_cls]
  conv_rhs => rw [← glue_tripod_strut]
  rw [Diagram.cls_relabel]

/-- All legs remain when nothing is glued. -/
def allLegs (L : Type*) : {l : L // id l = l} ≃ L := Equiv.subtypeUnivEquiv fun _ => rfl

/-- The identity matching moves no half-edge. -/
theorem legMap_id {V L : Type*} (x : HalfEdge V L) : Diagram.legMap id x = x := by
  rcases x with a | l <;> rfl

/-- Property. Gluing nothing closes no circle. -/
theorem glueLoops_id {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L]
    (D : Diagram V L) : D.glueLoops id = 0 := by
  unfold Diagram.glueLoops
  rw [Finset.filter_false_of_mem fun l _ h => h (legMap_id _), Finset.image_empty,
    Finset.card_empty]

/-- Property. Gluing nothing gives the graph back. -/
theorem glue_id {V L : Type*} [DecidableEq V] [Finite V] [DecidableEq L] [Fintype L]
    (D : Diagram V L) :
    (D.glue id (D.glueValid_of_involutive fun _ => rfl)).relabelLegs (allLegs L) = D := by
  apply Diagram.ext
  intro x
  obtain ⟨y, rfl⟩ := (Diagram.legEquiv V (allLegs L)).surjective x
  rw [Diagram.relabelLegs, Diagram.map_pair_apply]
  have h : ∀ z : HalfEdge V {l : L // id l = l},
      Diagram.legEquiv V (allLegs L) z = Diagram.glueIncl id z := by
    rintro (a | l) <;> rfl
  rw [h, h, Diagram.glueIncl_glue_pair, Diagram.glueEnd, D.chase_of_fixed id _ (legMap_id _)]

/-- Property. Contraction along the identity, which glues nothing, is the identity: this gives
the space of diagrams back. -/
theorem contract_id {L : Type*} [DecidableEq L] [Fintype L] (δ : R) (x : Space R L) :
    Space.relabelLegs R (allLegs L) (Space.contract R δ id (fun _ => rfl) x) = x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n D =>
    rw [Space.contract_of, glueLoops_id, pow_zero, one_smul, Space.relabelLegs_cls, glue_id,
      Diagram.cls_fin]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- The number of graphs without trivalent vertices in a combination of graphs without legs. -/
def aug : Space R Empty →ₗ[R] R :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])
    (fun n _ v _ _ _ => by
      have hn : n ≠ 0 := fun h => (h ▸ v).elim0
      simp [hn])

/-- The empty graph counts as one. -/
theorem aug_one : aug R 1 = 1 := by
  rw [Space.one_def, Diagram.cls_fin]
  exact Space.lift_of _ _ _ _ 0 _

/-- Example. With circles counted as zero, a strut closed up to a circle is zero. -/
theorem contract_strut_zero :
    Space.contract R 0 ![1, 0] (by decide) (Space.of R 0 strut) = 0 := by
  rw [Space.contract_of, glueLoops_strut, pow_one, zero_smul]

/-- Example. With circles counted as one, a strut closed up to a circle is not zero: the value
of a circle matters. -/
theorem contract_strut_one_ne_zero [Nontrivial R] :
    Space.contract R 1 ![1, 0] (by decide) (Space.of R 0 strut) ≠ 0 := by
  intro h
  have h1 := contract_strut R (1 : R)
  rw [h, map_zero, one_smul] at h1
  have h2 := congrArg (aug R) h1
  rw [map_zero, aug_one] at h2
  exact zero_ne_one h2

end ContractSanity

end Jacobi

end
