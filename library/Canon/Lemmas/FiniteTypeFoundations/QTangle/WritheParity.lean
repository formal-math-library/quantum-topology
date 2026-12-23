import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Successor
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Beside.Picture
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Writhe
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.SlabRow

/-!
# The parity of the crossings of two components

Along the cuts of a diagram the parity of the number of pairs of points of two components that
stand in a given order changes exactly at the crossings of the two. So when both lines carry
pairs of neighbouring points of one component, any two components cross an even number of times.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.writhe_symm`.
* `FiniteTypeFoundations.QTangleDecomposition.cast_writhe_eq_orderParity`: the parity of the writhe.
* `FiniteTypeFoundations.QTangleDecomposition.even_writhe`: components cross evenly.
-/

noncomputable section

namespace FiniteTypeFoundations

open Diagram (Elementary simpleThrough simpleEnds)

variable {X : Type}

/-- The parity of the pairs in a list of an `a` before a `b`. -/
def orderParity [DecidableEq X] (a b : X) : List X → ZMod 2
  | [] => 0
  | c :: l => (if c = a then (l.count b : ZMod 2) else 0) + orderParity a b l

/-- The parity of the crossings of a row at which a point of `a` meets one of `b`, the components
being read on the upper side. -/
def crossParity [DecidableEq X] (a b : X) : List Elementary → List X → ZMod 2
  | [], _ => 0
  | e :: s, U =>
    (if e.isCross ∧ (U.take 2 = [a, b] ∨ U.take 2 = [b, a]) then 1 else 0) +
      crossParity a b s (U.drop (e.ends true))

variable [DecidableEq X] {a b : X}

theorem orderParity_append (l l' : List X) :
    orderParity a b (l ++ l') =
      orderParity a b l + orderParity a b l' + (l.count a : ZMod 2) * (l'.count b : ZMod 2) := by
  induction l with
  | nil => simp [orderParity]
  | cons c l ih =>
    rw [List.cons_append, orderParity, orderParity, ih, List.count_append, List.count_cons]
    by_cases h : c = a <;> simp [h]; all_goals ring

/-- Neighbouring pairs have no parity. -/
theorem orderParity_pairs (hab : a ≠ b) (l : List X) :
    orderParity a b (l.flatMap fun x => [x, x]) = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, orderParity_append, ih]
    by_cases h : c = a
    · subst h
      simp [orderParity, hab]
      exact Or.inl (by decide)
    · simp [orderParity, h]

/-- Strands of a row keep the parities of the two components except at their crossings. -/
theorem row_parity (hab : a ≠ b) : ∀ (s : List Elementary) (U V : List X),
    U.length = simpleEnds s true → V.length = simpleEnds s false →
    (∀ x : Bool × ℕ, x.2 < simpleEnds s x.1 →
      (if (simpleThrough s x).1 then U else V)[(simpleThrough s x).2]? =
        (if x.1 then U else V)[x.2]?) →
    (U.count a : ZMod 2) = V.count a ∧ (U.count b : ZMod 2) = V.count b ∧
      orderParity a b U + orderParity a b V = crossParity a b s U
  | [], U, V, hU, hV, _ => by
    obtain rfl : U = [] := List.eq_nil_of_length_eq_zero hU
    obtain rfl : V = [] := List.eq_nil_of_length_eq_zero hV
    simp [orderParity, crossParity]
  | e :: s, U, V, hU, hV, hc => by
    simp only [Diagram.simpleEnds_cons] at hU hV hc
    have hU' : (U.drop (e.ends true)).length = simpleEnds s true := by
      rw [List.length_drop]; omega
    have hV' : (V.drop (e.ends false)).length = simpleEnds s false := by
      rw [List.length_drop]; omega
    obtain ⟨ha, hb, hp⟩ := row_parity hab s _ _ hU' hV' fun x hx => by
      have h := hc (x.1, x.2 + e.ends x.1) (by dsimp only; omega)
      have he : simpleThrough (e :: s) (x.1, x.2 + e.ends x.1) =
          ((simpleThrough s x).1, (simpleThrough s x).2 + e.ends (simpleThrough s x).1) := by
        simp [simpleThrough]
      rw [he] at h
      dsimp only at h
      obtain ⟨d, i⟩ := x
      dsimp only at h ⊢
      generalize simpleThrough s (d, i) = y at h
      obtain ⟨d', i'⟩ := y
      cases d <;> cases d' <;> simpa [Nat.add_comm] using h
    -- the first piece
    have hl : ∀ x : Bool × ℕ, x.2 < e.ends x.1 →
        (if (e.through x).1 then U else V)[(e.through x).2]? = (if x.1 then U else V)[x.2]? :=
      fun x hx => by
        have h := hc x (by omega)
        rwa [show simpleThrough (e :: s) x = e.through x by simp [simpleThrough, hx]] at h
    have hloc : ((U.take (e.ends true)).count a : ZMod 2) = (V.take (e.ends false)).count a ∧
        ((U.take (e.ends true)).count b : ZMod 2) = (V.take (e.ends false)).count b ∧
        orderParity a b (U.take (e.ends true)) + orderParity a b (V.take (e.ends false)) =
          if e.isCross ∧ (U.take 2 = [a, b] ∨ U.take 2 = [b, a]) then 1 else 0 := by
      cases e with
      | id =>
        rcases U with - | ⟨x, U⟩
        · simp [Elementary.ends] at hU; omega
        rcases V with - | ⟨y, V⟩
        · simp [Elementary.ends] at hV; omega
        have hv := hl (true, 0) (by simp [Elementary.ends])
        simp [Elementary.through] at hv
        subst hv
        simp [Elementary.ends, Elementary.isCross, orderParity]
      | crossPos | crossNeg =>
        rcases U with - | ⟨x, - | ⟨x', U⟩⟩
        all_goals try (simp [Elementary.ends] at hU; omega)
        rcases V with - | ⟨y, - | ⟨y', V⟩⟩
        all_goals try (simp [Elementary.ends] at hV; omega)
        have hv := hl (true, 0) (by simp [Elementary.ends])
        have hv' := hl (true, 1) (by simp [Elementary.ends])
        simp [Elementary.through] at hv hv'
        subst hv hv'
        simp only [Elementary.ends, List.take_succ_cons, List.take_zero]
        clear hl hU hV hU' hV' hc ha hb hp
        by_cases h1 : y' = a <;> by_cases h2 : y = b <;> by_cases h3 : y' = b <;>
          by_cases h4 : y = a <;>
            simp [orderParity, Elementary.isCross, h1, h2, h3, h4, hab,
              Ne.symm hab] at *
      | max =>
        rcases V with - | ⟨y, - | ⟨y', V⟩⟩
        all_goals try (simp [Elementary.ends] at hV; omega)
        have hv := hl (false, 0) (by simp [Elementary.ends])
        simp [Elementary.through] at hv
        subst hv
        simp only [Elementary.ends, List.take_succ_cons, List.take_zero]
        clear hl hU hV hU' hV' hc ha hb hp
        by_cases h1 : y' = a <;> by_cases h2 : y' = b <;>
          simp [orderParity, Elementary.isCross, h1, h2, hab, Ne.symm hab] at * <;>
            decide
      | min =>
        rcases U with - | ⟨x, - | ⟨x', U⟩⟩
        all_goals try (simp [Elementary.ends] at hU; omega)
        have hv := hl (true, 0) (by simp [Elementary.ends])
        simp [Elementary.through] at hv
        subst hv
        simp only [Elementary.ends, List.take_succ_cons, List.take_zero]
        clear hl hU hV hU' hV' hc ha hb hp
        by_cases h1 : x' = a <;> by_cases h2 : x' = b <;>
          simp [orderParity, Elementary.isCross, h1, h2, hab, Ne.symm hab] at * <;>
            decide
    obtain ⟨la, lb, lp⟩ := hloc
    have two : (2 : ZMod 2) = 0 := by decide
    rw [crossParity, ← lp, ← hp]
    have eU := List.take_append_drop (e.ends true) U
    have eV := List.take_append_drop (e.ends false) V
    generalize U.take (e.ends true) = Up, U.drop (e.ends true) = U' at eU la lb ha hb
    generalize V.take (e.ends false) = Vp, V.drop (e.ends false) = V' at eV la lb ha hb
    subst eU eV
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.count_append, Nat.cast_add, la, ha]
    · simp only [List.count_append, Nat.cast_add, lb, hb]
    · rw [orderParity_append, orderParity_append, la, hb]
      linear_combination ((Vp.count a : ZMod 2) * (V'.count b : ZMod 2)) * two

/-- Vertical strands have no crossings. -/
theorem crossParity_replicate_id (n : ℕ) (s : List Elementary) (U : List X) :
    crossParity a b (List.replicate n Elementary.id ++ s) U = crossParity a b s (U.drop n) := by
  induction n generalizing U with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, crossParity, ih]
    simp [Elementary.ends, Elementary.isCross, add_comm]

omit [DecidableEq X] in
/-- Two neighbouring entries of a list. -/
theorem take_two_drop_eq (l : List X) (i : ℕ) (x y : X) :
    (l.drop i).take 2 = [x, y] ↔ l[i]? = some x ∧ l[i + 1]? = some y := by
  induction i generalizing l with
  | zero => rcases l with - | ⟨u, - | ⟨v, l⟩⟩ <;> simp
  | succ i ih =>
    rcases l with - | ⟨u, l⟩
    · simp
    · simpa using ih l

namespace QTangleDecomposition

variable (D : QTangleDecomposition X)

/-- The components along the cut `j`, from the left. -/
def cutComponents (j : Fin (D.levels.length + 1)) : List X :=
  List.ofFn fun i : Fin ((QTangle.dirs D.top D.levels).getD j []).length =>
    D.componentOf ⟨((j : ℕ), (i : ℕ)), QTangle.mem_points.mpr ⟨Nat.lt_succ_iff.mp j.2, i.2⟩⟩

omit [DecidableEq X] in
theorem mem_walk_of_getElem?_cutComponents {j : Fin (D.levels.length + 1)} {i : ℕ} {x : X}
    (h : (D.cutComponents j)[i]? = some x) : ((j : ℕ), i) ∈ D.walk x := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp h
  simp only [cutComponents, List.getElem_ofFn] at e
  exact (D.componentOf_eq_iff _ x).mp e

omit [DecidableEq X] in
theorem getElem?_cutComponents {j : Fin (D.levels.length + 1)} {i : ℕ} {x : X}
    (h : ((j : ℕ), i) ∈ D.walk x) : (D.cutComponents j)[i]? = some x := by
  have hm := QTangle.mem_points.mp ((D.walk_nodup x).2 _ h)
  rw [List.getElem?_eq_getElem (by simpa [cutComponents] using hm.2)]
  simp only [cutComponents, List.getElem_ofFn, Option.some.injEq]
  exact (D.componentOf_eq_iff _ x).mpr h

omit [DecidableEq X] in
theorem length_cutComponents (j : Fin (D.levels.length + 1)) :
    (D.cutComponents j).length = ((QTangle.dirs D.top D.levels).getD j []).length := by
  simp [cutComponents]

omit [DecidableEq X] in
/-- The two ends of a strand of a row lie on one component. -/
theorem mem_walk_exitPoint_iff {j : ℕ} (hj : j < D.levels.length) {x : Bool × ℕ}
    (hx : x.2 < simpleEnds D.levels[j].shape.row x.1) (c : X) :
    QTangle.exitPoint j (simpleThrough D.levels[j].shape.row x) ∈ D.walk c ↔
      QTangle.exitPoint j x ∈ D.walk c := by
  obtain ⟨hy, hout⟩ := QTangle.out_of_in D.joins hj hx
  obtain ⟨hmx, -, hnx, -⟩ := QTangle.exitPoint_step D.joins hj hx
  obtain ⟨hmy, -, hny, -⟩ := QTangle.exitPoint_step D.joins hj hy
  cases hu : QTangle.isUp D.top D.levels (QTangle.exitPoint j x) == x.1
  · refine (D.mem_walk_iff_of_next? hmx (hnx ?_)).symm
    revert hu
    cases x.1 <;> cases QTangle.isUp D.top D.levels (QTangle.exitPoint j x) <;> decide
  · have h := hny (by
      rw [hout]
      revert hu
      cases x.1 <;> cases (simpleThrough D.levels[j].shape.row x).1 <;>
        cases QTangle.isUp D.top D.levels (QTangle.exitPoint j x) <;> decide)
    rw [Diagram.simpleThrough_simpleThrough_of_lt hx] at h
    exact D.mem_walk_iff_of_next? hmy h

omit [DecidableEq X] in
/-- The writhe of two components is symmetric. -/
theorem writhe_symm (a b : X) : D.writhe a b = D.writhe b a := by
  refine Finset.sum_congr rfl fun j _ => ?_
  cases D.levels[j].shape <;> simp only [crossingSign, or_comm]

/-- **The parity of the crossings of two components** is that of their order on the two lines. -/
theorem cast_writhe_eq_orderParity {a b : X} (hab : a ≠ b) :
    (D.writhe a b : ZMod 2) = orderParity a b (D.cutComponents 0) +
      orderParity a b (D.cutComponents (Fin.last _)) := by
  have step : ∀ j : Fin D.levels.length,
      (D.crossingSign a b j D.levels[j].shape : ZMod 2) =
        orderParity a b (D.cutComponents j.castSucc) +
          orderParity a b (D.cutComponents j.succ) := by
    intro j
    obtain ⟨⟨h1, h2⟩, -⟩ := orientedRow_through D.levels[j].oriented
    rw [(row_parity hab D.levels[j].shape.row _ _ ?_ ?_ ?_).2.2]
    · induction hsh : D.levels[j].shape using Kontsevich.Level.Shape.kind_cases with
      | @crossing pos t i hi =>
        simp only [Kontsevich.Level.Shape.row, crossingSign, List.append_assoc,
          crossParity_replicate_id, List.singleton_append, crossParity]
        rw [← List.append_nil (List.replicate (t.length - 1 - i) Elementary.id),
          crossParity_replicate_id]
        have hw : ∀ (k : ℕ) (x : X), (D.cutComponents j.castSucc)[k]? = some x ↔
            ((j : ℕ), k) ∈ D.walk x := fun k x =>
          ⟨fun h => D.mem_walk_of_getElem?_cutComponents h, fun h => D.getElem?_cutComponents h⟩
        have htake : ∀ x y : X, ((D.cutComponents j.castSucc).drop i).take 2 = [x, y] ↔
            ((j : ℕ), i) ∈ D.walk x ∧ ((j : ℕ), i + 1) ∈ D.walk y := by
          intro x y
          rw [← hw, ← hw]
          exact take_two_drop_eq _ i x y
        simp only [htake]
        cases pos <;> simp [crossParity, Elementary.isCross]
      | @cap t i hi | @cup t i hi =>
        simp only [Kontsevich.Level.Shape.row, crossingSign, List.append_assoc,
          crossParity_replicate_id, List.singleton_append, crossParity]
        rw [← List.append_nil (List.replicate (t.length - 1 - i) Elementary.id),
          crossParity_replicate_id]
        simp [crossParity, Elementary.isCross]
      | @move rev t i A B C hi =>
        rw [show Kontsevich.Level.Shape.row _ = List.replicate _ Elementary.id ++ [] from
          (List.append_nil _).symm, crossParity_replicate_id]
        simp [crossParity, crossingSign]
    · rw [length_cutComponents, Fin.val_castSucc, QTangle.getD_dirs_top D.joins j.2]
      exact h1
    · rw [length_cutComponents, Fin.val_succ, QTangle.getD_dirs_bottom j.2]
      exact h2
    · intro x hx
      have key : ∀ (y : Bool × ℕ) (c : X),
          (if y.1 then D.cutComponents j.castSucc else D.cutComponents j.succ)[y.2]? = some c ↔
            QTangle.exitPoint j y ∈ D.walk c := by
        rintro ⟨d, k⟩ c
        cases d <;>
          exact ⟨fun h => D.mem_walk_of_getElem?_cutComponents h,
            fun h => D.getElem?_cutComponents h⟩
      refine Option.ext fun c => ?_
      rw [key, key]
      exact D.mem_walk_exitPoint_iff j.2 hx c
  have two : (2 : ZMod 2) = 0 := by decide
  rw [writhe, Int.cast_sum, Finset.sum_congr rfl fun j _ => step j]
  have tel : ∀ (n : ℕ) (f : Fin (n + 1) → ZMod 2),
      ∑ j : Fin n, (f j.castSucc + f j.succ) = f 0 + f (Fin.last n) := by
    intro n f
    have e1 := Fin.sum_univ_succ f
    have e2 := Fin.sum_univ_castSucc f
    rw [Finset.sum_add_distrib]
    linear_combination ((∑ i, f i) - f 0 - f (Fin.last n)) * two - e1 - e2
  exact tel _ fun j => orderParity a b (D.cutComponents j)

/-- **Components cross evenly** when both lines carry pairs of neighbouring points of one
component. -/
theorem even_writhe {a b : X} (hab : a ≠ b) (lt lb : List X)
    (ht : D.cutComponents 0 = lt.flatMap fun x => [x, x])
    (hb : D.cutComponents (Fin.last _) = lb.flatMap fun x => [x, x]) : Even (D.writhe a b) := by
  rw [← ZMod.intCast_eq_zero_iff_even, D.cast_writhe_eq_orderParity hab, ht, hb,
    orderParity_pairs hab, orderParity_pairs hab, add_zero]

end QTangleDecomposition

end FiniteTypeFoundations

end
