/-
Tangle words as pictures of codes of tangle diagrams.
-/
import Canon.Bridge.Proofs.Montesinos.RowWords
import Canon.Diagram.RationalTangle
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumLabelling

/-!
# Words that draw tangle codes

A word draws a tangle code when, for colours given at the slots of its crossings, the labellings
of the code with given colours at the ends are the threadings of the word that reach those ends.
This is kept by sums and turns; the numerator closure of a code that a word draws is the code of
every orientation of the closed word.

## Main definitions

* `Canon.UnorientedWord.DrawsTangle`

## Main results

* `Canon.UnorientedWord.exists_drawsTangle_rationalTangle`
* `Canon.UnorientedWord.DrawsTangle.isIso_linkDiagram`
-/

namespace Canon.UnorientedWord

open UnorientedVirtualTangleDiagram UnorientedSlicedTangle

/-- The word `A` draws the code `T`: its crossings are those of `T`, the corner `q` of each being
the slot `q + s`, with the lower strand between the slots `0` and `2`, and the labellings of `T`
are the threadings of `A`, the ends NW, NE, SE, SW standing at the places `0`, `1`, `2`, `3`. -/
def DrawsTangle (T : UnorientedVirtualTangleDiagram 4) (A : List UnorientedSlice) : Prop :=
  IsPath 0 A 4 ∧ ∃ J : List (Fin T.numCrossings × Fin 4),
    (J.map Prod.fst).Perm (List.finRange T.numCrossings) ∧
    flags A = J.map (fun x => decide (x.2 = 0 ∨ x.2 = 2)) ∧
    ∀ (F : Fin T.numCrossings → Fin 4 → ZMod 2) (e : Fin 4 → ZMod 2),
      T.labellingCount 0 (fun c v => v = F c) e =
        (threads A (J.map fun x q => F x.1 (q + x.2)) []).count [e 3, e 2, e 1, e 0]

/-- Two horizontal arcs. -/
theorem drawsTangle_zero : DrawsTangle zeroTangle (platOf []) := by
  refine ⟨isPath_platOf [], [], List.Perm.nil, rfl, fun F e => ?_⟩
  have hl : zeroTangle.labellingCount 0 (fun c v => v = F c) e =
      if e 1 = e 0 ∧ e 3 = e 2 then 1 else 0 := by
    show 2 ^ 0 * Set.ncard _ = _
    rw [pow_zero, one_mul]
    split_ifs with h
    · refine Set.ncard_eq_one.2 ⟨Sum.elim (fun y => y.1.elim0) e,
        Set.eq_singleton_iff_unique_mem.2 ⟨⟨?_, fun c => c.elim0, fun i => rfl⟩,
          fun f hf => funext ?_⟩⟩
      · rintro (⟨c, -⟩ | i)
        · exact c.elim0
        · show e (![1, 0, 3, 2] i) = e i + 0
          rw [add_zero]
          fin_cases i <;> simp [h.1, h.2]
      · rintro (⟨c, -⟩ | i)
        · exact c.elim0
        · exact hf.2.2 i
    · refine (Set.ncard_eq_zero (Set.toFinite _)).2
        (Set.eq_empty_iff_forall_notMem.2 fun f hf => h ?_)
      have h0 := hf.1 (Sum.inr 0)
      have h2 := hf.1 (Sum.inr 2)
      change f (Sum.inr 1) = f (Sum.inr 0) + 0 at h0
      change f (Sum.inr 3) = f (Sum.inr 2) + 0 at h2
      rw [hf.2.2, hf.2.2, add_zero] at h0 h2
      exact ⟨h0, h2⟩
  rw [hl, List.map_nil]
  generalize e 0 = a, e 1 = b, e 2 = c, e 3 = d
  revert a b c d
  decide

/-- One crossing. -/
theorem drawsTangle_singleCrossing (p : Bool) :
    DrawsTangle (singleCrossing p) (platOf [(1, !p)]) := by
  refine ⟨isPath_platOf _, [((⟨0, Nat.one_pos⟩ : Fin (singleCrossing p).numCrossings),
    if p then 3 else 0)], List.Perm.refl _, by cases p <;> rfl, fun F e => ?_⟩
  refine (labellingCount_singleCrossing (δ := 0) p _ e).trans ?_
  simp only [List.map_cons, List.map_nil]
  show (if (fun s => e (s + if p then 1 else 0) + 0) = F ⟨0, Nat.one_pos⟩ then 1 else 0) = _
  generalize F ⟨0, Nat.one_pos⟩ = g
  have hv : ∀ v : Fin 4 → ZMod 2, v = ![v 0, v 1, v 2, v 3] := fun v => by
    funext i
    fin_cases i <;> rfl
  rw [hv g, hv e]
  generalize g 0 = a, g 1 = b, g 2 = c, g 3 = d, e 0 = x, e 1 = y, e 2 = z, e 3 = w
  revert p a b c d x y z w
  decide

private theorem count_glue (x₀ x₁ x₂ x₃ : ZMod 2) : ∀ R S : Multiset (List (ZMod 2)),
    (∀ M ∈ R, M.length = 4) → (∀ N ∈ S, N.length = 4) →
      (R.bind fun M => S.bind fun N =>
          threads addCaps [] (M.take 2 ++ (N ++ M.drop 2))).count [x₀, x₁, x₂, x₃] =
        ∑ a, ∑ a', R.count [x₀, a', a, x₃] * S.count [a', x₁, x₂, a] := by
  intro R S hR hS
  induction R using Multiset.induction with
  | empty => simp
  | cons M R ih =>
    rw [Multiset.cons_bind, Multiset.count_add,
      ih fun M hM => hR M (Multiset.mem_cons_of_mem hM)]
    simp only [Multiset.count_cons, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    clear ih
    induction S using Multiset.induction with
    | empty => simp
    | cons N S ih =>
      rw [Multiset.cons_bind, Multiset.count_add, ih fun N hN => hS N (Multiset.mem_cons_of_mem hN)]
      simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      match M, hR M (Multiset.mem_cons_self M R) with
      | [a, b, c, d], _ =>
        match N, hS N (Multiset.mem_cons_self N S) with
        | [p, q, r, s], _ =>
          simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.cons_append, List.nil_append, threads_addCaps]
          simp only [List.cons.injEq, and_true, ite_mul, one_mul, zero_mul, ← ite_and]
          rw [Finset.sum_eq_single c, Finset.sum_eq_single b]
          · by_cases h₁ : b = p <;> by_cases h₂ : s = c <;>
              simp [h₁, h₂, Multiset.count_singleton] <;> grind
          all_goals simp +contextual

/-- Sums. -/
theorem DrawsTangle.addWord {T S : UnorientedVirtualTangleDiagram 4} {A B : List UnorientedSlice}
    (hA : DrawsTangle T A) (hB : DrawsTangle S B) : DrawsTangle (T.sum S) (addWord A B) := by
  obtain ⟨pA, J, hJ, hfJ, hcJ⟩ := hA
  obtain ⟨pB, K, hK, hfK, hcK⟩ := hB
  suffices h : ∃ J : List (Fin (T.numCrossings + S.numCrossings) × Fin 4),
      (J.map Prod.fst).Perm (List.finRange (T.numCrossings + S.numCrossings)) ∧
      flags (UnorientedWord.addWord A B) = J.map (fun x => decide (x.2 = 0 ∨ x.2 = 2)) ∧
      ∀ (F : Fin (T.numCrossings + S.numCrossings) → Fin 4 → ZMod 2) (e : Fin 4 → ZMod 2),
        (T.sum S).labellingCount 0 (fun c v => v = F c) e =
          (threads (UnorientedWord.addWord A B) (J.map fun x q => F x.1 (q + x.2)) []).count
            [e 3, e 2, e 1, e 0] from ⟨isPath_addWord pA pB, h⟩
  refine ⟨J.map (fun x => (Fin.castAdd S.numCrossings x.1, x.2)) ++
    K.map (fun x => (Fin.natAdd T.numCrossings x.1, x.2)), ?_, ?_, fun F e => ?_⟩
  · have e : List.finRange (T.numCrossings + S.numCrossings) =
        (List.finRange T.numCrossings).map (Fin.castAdd S.numCrossings) ++
          (List.finRange S.numCrossings).map (Fin.natAdd T.numCrossings) := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp only [List.getElem_finRange, List.getElem_append, List.length_map, List.length_finRange]
      split_ifs with h <;> simp [Fin.ext_iff]
      omega
    rw [List.map_append, List.map_map, List.map_map]
    refine List.Perm.trans ?_ (List.Perm.of_eq e.symm)
    refine List.Perm.append ?_ ?_
    · simpa [Function.comp_def] using hJ.map (Fin.castAdd S.numCrossings)
    · simpa [Function.comp_def] using hK.map (Fin.natAdd T.numCrossings)
  · simp [hfJ, hfK, Function.comp_def]
  · refine (labellingCount_sum (δ := 0) T S _ e).trans ?_
    rw [List.map_append, List.map_map, List.map_map,
      threads_addWord pA (by simp [hfJ]) (by simp [hfK]),
      count_glue _ _ _ _ _ _ (fun M hM => length_of_mem_threads pA hM rfl)
        fun N hN => length_of_mem_threads pB hN rfl]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    refine congrArg₂ (· * ·) ((hcJ (F ∘ Fin.castAdd S.numCrossings) _).trans ?_)
      ((hcK (F ∘ Fin.natAdd T.numCrossings) _).trans ?_) <;>
      simp [Function.comp_def]

/-- Turns. -/
theorem DrawsTangle.turnWord {T : UnorientedVirtualTangleDiagram 4} {A : List UnorientedSlice}
    (hA : DrawsTangle T A) : DrawsTangle T.quarterTurn (turnWord A) := by
  obtain ⟨pA, J, hJ, hfJ, hcJ⟩ := hA
  refine ⟨isPath_turnWord pA, J, hJ, (flags_turnWord A).trans hfJ, fun F e => ?_⟩
  refine (labellingCount_renumberEnds (D := T) _ e).trans ((hcJ F _).trans ?_)
  have hc : (J.map fun x q => F x.1 (q + x.2)).length = (flags A).length := by simp [hfJ]
  refine Eq.trans ?_ (congrArg (Multiset.count [e 3, e 2, e 1, e 0])
    (threads_turnWord (K := ZMod 2) pA hc)).symm
  show _ = Multiset.count _ _
  generalize hR : threads A (J.map fun x q => F x.1 (q + x.2)) ([] : List (ZMod 2)) = R
  have hlen : ∀ M ∈ R, M.length = 4 := fun M hM => length_of_mem_threads pA (hR ▸ hM) rfl
  clear hR
  induction R using Multiset.induction with
  | empty => simp
  | cons M R ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons,
      ih fun M hM => hlen M (Multiset.mem_cons_of_mem hM)]
    congr 1
    match M, hlen M (Multiset.mem_cons_self M R) with
    | [a, b, c, d], _ =>
      refine if_congr ?_ rfl rfl
      simp [and_comm, and_assoc]

/-- A clockwise turn. -/
theorem DrawsTangle.turnBack {T : UnorientedVirtualTangleDiagram 4} {A : List UnorientedSlice}
    (hA : DrawsTangle T A) : DrawsTangle T.quarterTurnBack
      (UnorientedWord.turnWord (UnorientedWord.turnWord (UnorientedWord.turnWord A))) := by
  obtain ⟨p, J, hJ, hfJ, hcJ⟩ := hA.turnWord.turnWord.turnWord
  refine ⟨p, J, hJ, hfJ, fun F e => ?_⟩
  refine Eq.trans ?_ (hcJ F e)
  refine (labellingCount_renumberEnds (D := T) _ _).trans (Eq.trans ?_
    ((labellingCount_renumberEnds (D := T.quarterTurn.quarterTurn) _ _).trans
      ((labellingCount_renumberEnds (D := T.quarterTurn) _ _).trans
        (labellingCount_renumberEnds (D := T) _ _))).symm)
  refine congrArg _ (funext fun i => ?_)
  simp only [Function.comp_apply, Equiv.coe_addRight]
  exact congrArg e ((by decide : ∀ i : Fin 4, i + -1 = i + 1 + 1 + 1) i)

private theorem exists_band (a : ℤ) :
    ∃ A, DrawsTangle (integerTangle a) A ∧ IsTangleOf a A := by
  suffices h : DrawsTangle (integerTangle a) (bandWord a) from ⟨_, h, isTangleOf_bandWord a⟩
  rw [integerTangle, bandWord]
  rcases eq_or_ne a 0 with rfl | ha
  · exact drawsTangle_zero
  rw [show decide (a < 0) = !decide (0 < a) by
    rw [← decide_not]
    exact decide_eq_decide.2 (by omega)]
  generalize a.natAbs = k
  induction k with
  | zero => exact drawsTangle_zero
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.addWord (drawsTangle_singleCrossing _)

/-- The tangle of a continued fraction is drawn by a word of the tangle of its value. -/
theorem exists_drawsTangle_rationalTangleAux : ∀ (b : Bool) (l : List ℤ),
    ∃ A, DrawsTangle (rationalTangleAux b l) A ∧
      IsRational (bif b then ((Diagram.fraction l).2, (Diagram.fraction l).1)
        else Diagram.fraction l) A
  | true, [] => ⟨_, drawsTangle_zero.turnWord, by simpa [Diagram.fraction] using
      isRational_zero.turnWord.neg⟩
  | false, [] => ⟨_, drawsTangle_zero, by simpa [Diagram.fraction] using isRational_zero⟩
  | true, a :: l => by
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux false l
    obtain ⟨B, hB, hb⟩ := exists_band a
    refine ⟨_, hA.addWord hB, ?_⟩
    have h := ((IsRational.addWord_bandWord (q := (Diagram.fraction l).1)
      (p := (Diagram.fraction l).2) hr hA.1 a).1).of_same
      (Same.addWord (.refl _ _) ((isTangleOf_bandWord a).same hb) hA.1 (isPath_bandWord a))
    simpa [Diagram.fraction, add_comm] using h
  | false, a :: l => by
    obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux true l
    obtain ⟨B, hB, hb⟩ := exists_band (-a)
    refine ⟨_, (hA.turnBack.addWord hB).turnWord, ?_⟩
    have h₃ : IsRational (-(Diagram.fraction l).1, (Diagram.fraction l).2)
        (UnorientedWord.turnWord (UnorientedWord.turnWord (UnorientedWord.turnWord A))) := by
      simpa using (hr : IsRational ((Diagram.fraction l).2, (Diagram.fraction l).1) A).turnWord
        |>.turnWord.turnWord
    have h := (((h₃.addWord_bandWord hA.turnBack.1 (-a)).1).of_same
      (Same.addWord (.refl _ _) ((isTangleOf_bandWord (-a)).same hb) hA.turnBack.1
        (isPath_bandWord (-a)))).turnWord
    simpa [Diagram.fraction, add_comm] using h

/-- A tangle of the value of a continued fraction draws its rational tangle. -/
theorem exists_drawsTangle_rationalTangle {x : ℚ} {l : List ℤ}
    (hl : Diagram.fraction l = (x.num, (x.den : ℤ)) ∨ Diagram.fraction l = (-x.num, -(x.den : ℤ))) :
    ∃ A, DrawsTangle (rationalTangle l) A ∧ IsTangleOf x A := by
  obtain ⟨A, hA, hr⟩ := exists_drawsTangle_rationalTangleAux true l
  refine ⟨A, hA, hA.1, ?_⟩
  rcases hl with h | h
  · simpa [h] using hr
  · simpa [h] using hr.neg

end Canon.UnorientedWord

namespace Canon.UnorientedDiagram

/-- The labellings of a closed code with colours given at all slots. -/
def pinCount (D : UnorientedDiagram) (F : Fin D.numCrossings × Fin 4 → ZMod 2) : ℕ :=
  if ∀ x, F (D.edge x) = F x then 2 ^ D.numFreeCircles else 0

/-- Codes with the same labellings under a renaming of crossings and half turns are the same. -/
theorem isIso_of_pinCount {D D' : UnorientedDiagram}
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool)
    (h : ∀ F, D.pinCount (F ∘ slotEquiv e r) = D'.pinCount F) : D.IsIso D' := by
  classical
  set φ := slotEquiv (D' := D') e r
  have hfree : D.numFreeCircles = D'.numFreeCircles :=
    Nat.pow_right_injective le_rfl (by simpa [pinCount] using h fun _ => 0)
  refine isIso_iff.2 ⟨hfree, e, r, fun x => ?_⟩
  let F : Fin D'.numCrossings × Fin 4 → ZMod 2 := fun z =>
    if z = φ x ∨ z = φ (D.edge x) then 1 else 0
  have hF : ∀ y, F (φ y) = if y = x ∨ y = D.edge x then 1 else 0 := fun y => by
    simp only [F, φ.apply_eq_iff_eq]
  have hkeep : ∀ y, (F ∘ φ) (D.edge y) = (F ∘ φ) y := fun y => by
    simp only [Function.comp_apply, hF]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro (h₁ | h₁)
      · exact Or.inr (by rw [← h₁, D.edge_edge])
      · exact Or.inl (D.edge.injective h₁)
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl (D.edge_edge x)
  have hkeep' : ∀ z, F (D'.edge z) = F z := by
    by_contra hn
    have := h F
    simp only [pinCount, hkeep, implies_true, if_true, hn, if_false] at this
    exact pow_ne_zero _ two_ne_zero this
  have := hkeep' (φ x)
  simp only [F, true_or, if_true, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at this
  rcases this with h₁ | h₁
  · exact absurd h₁ (D'.edge_ne _)
  · exact h₁.symm

end Canon.UnorientedDiagram

namespace Canon.UnorientedWord

open UnorientedVirtualTangleDiagram SlicedTangle

private theorem pinCount_numeratorClosure (T : UnorientedVirtualTangleDiagram 4)
    (F : Fin T.numCrossings × Fin 4 → ZMod 2) :
    T.numeratorClosure.pinCount F =
      ∑ a, ∑ a', T.labellingCount 0 (fun c v => v = fun q => F (c, q)) ![a, a, a', a'] := by
  have h := labellingCount_numeratorClosure (δ := 0) T fun c v => v = fun q => F (c, q)
  simp only [add_zero] at h
  rw [← h]
  set D := (T.joinLastEnds (b := 2)).joinLastEnds
  show D.toUnorientedDiagram.pinCount F = 2 ^ D.numFreeCircles * _
  have hedge : ∀ x, D.edge (Sum.inl x) = Sum.inl (D.toUnorientedDiagram.edge x) := fun x => by
    show _ = Sum.inl (Equiv.sumEmpty _ _ (D.edge (Sum.inl x)))
    rcases D.edge (Sum.inl x) with y | i
    exacts [rfl, i.elim0]
  by_cases hk : ∀ x, F (D.toUnorientedDiagram.edge x) = F x
  · refine (if_pos hk).trans ?_
    refine (mul_one _).symm.trans (congrArg _ ?_)
    symm
    refine Set.ncard_eq_one.2 ⟨(Sum.elim F fun i : Fin 0 => i.elim0 : D.Place → ZMod 2),
      Set.eq_singleton_iff_unique_mem.2
      ⟨⟨?_, fun c => rfl, fun i => i.elim0⟩, fun f hf => funext ?_⟩⟩
    · rintro (x | i)
      · exact ((congrArg (Sum.elim F _) (hedge x)).trans (hk x)).trans (add_zero _).symm
      · exact i.elim0
    · rintro (⟨c, q⟩ | i)
      · exact congrFun (hf.2.1 c) q
      · exact i.elim0
  · refine (if_neg hk).trans ?_
    rw [(Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_iff_forall_notMem.2 fun f hf => ?_),
      mul_zero]
    refine hk fun (x : Fin D.numCrossings × Fin 4) => ?_
    have hx : f (D.edge (Sum.inl x)) = f (Sum.inl x) + 0 := hf.1 _
    replace hx := (congrArg f (hedge x)).symm.trans (hx.trans (add_zero _))
    exact (congrFun (hf.2.1 _) _).symm.trans (hx.trans (congrFun (hf.2.1 _) _))

private def zmodBool : ZMod 2 ≃ Bool := finTwoEquiv

private theorem threads_zmod (W : List UnorientedSlice) (C : List (Fin 4 → ZMod 2)) :
    (threads W C []).count [] =
      (threads W (C.map (zmodBool ∘ ·)) []).count [] := by
  have h := threads_map (K := ZMod 2) (K' := Bool) zmodBool W C []
  rw [List.map_nil] at h
  rw [h]
  exact (Multiset.count_map_eq_count' (List.map zmodBool) (threads W C [])
    (List.map_injective_iff.2 (Equiv.injective _)) []).symm

/-- The numerator closure of a code is the code of every orientation of the closed word that
draws it. -/
theorem DrawsTangle.isIso_linkDiagram {T : UnorientedVirtualTangleDiagram 4}
    {A : List UnorientedSlice} (hA : DrawsTangle T A)
    (d : SlicedTangle Unit (NoCoupon Unit) [] []) (hd : forget d.slices = closeWord A) :
    T.numeratorClosure.IsIso d.linkDiagram.toUnorientedDiagram := by
  obtain ⟨pA, J, hJ, hfJ, hcJ⟩ := hA
  set v := d.slices
  have hfl : flags (closeWord A) = (slots v).map fun s => decide (s = 0 ∨ s = 2) := by
    rw [← hd, flags_forget]
  rw [flags_closeWord, hfJ] at hfl
  have hlen : J.length = (slots v).length := by simpa using congrArg List.length hfl
  have hnum : d.linkDiagram.numCrossings = (slots v).length := numCrossings_linkDiagram d
  have hnd : (J.map Prod.fst).Nodup := hJ.nodup_iff.2 (List.nodup_finRange _)
  have hJn : J.length = T.numCrossings := by simpa using hJ.length_eq
  let f : Fin d.linkDiagram.numCrossings → Fin T.numCrossings := fun j =>
    (J[(j : ℕ)]'(by omega)).1
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun a b e => Fin.ext ((hnd.getElem_inj_iff (hi := by simp; omega) (hj := by simp; omega)).1
      (by simpa using e)), by simp; omega⟩
  set e := (Equiv.ofBijective f hf).symm
  have hev : ∀ j : Fin d.linkDiagram.numCrossings, e (f j) = j :=
    fun j => Equiv.ofBijective_symm_apply_apply _ _ _
  let k : Fin d.linkDiagram.numCrossings → Fin 4 := fun j =>
    0 - (J[(j : ℕ)]'(by omega)).2 - (slots v).getD j 0
  have hk : ∀ j, k j = 0 ∨ k j = 2 := fun j => by
    have hj : (j : ℕ) < J.length := by omega
    have := congrArg (fun l : List Bool => l[(j : ℕ)]?) hfl
    simp [hj, hlen ▸ hj] at this
    simp only [k, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hj),
      Option.getD_some]
    revert this
    generalize (J[(j : ℕ)]).2 = x
    generalize (slots v)[(j : ℕ)] = y
    revert x y
    decide
  refine UnorientedDiagram.isIso_of_pinCount (D := T.numeratorClosure) e
    (fun c : Fin T.numCrossings => decide (k (e c) = 2)) fun F => ?_
  have hφ : ∀ (j : Fin d.linkDiagram.numCrossings) (q : Fin 4),
      (UnorientedDiagram.slotEquiv (D := T.numeratorClosure) e
        (fun c : Fin T.numCrossings => decide (k (e c) = 2))) (f j, q) = (j, q + k j) := fun j q => by
    show (e (f j), q + if decide (k (e (f j)) = 2) then 2 else 0) = _
    rw [hev]
    rcases hk j with h | h <;> simp [h]
  refine (pinCount_numeratorClosure T _).trans ?_
  simp only [hcJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set C : List (Fin 4 → ZMod 2) := J.map fun x q =>
    (F ∘ UnorientedDiagram.slotEquiv (D := T.numeratorClosure) e
      (fun c : Fin T.numCrossings => decide (k (e c) = 2))) (x.1, q + x.2) with hC
  have hCl : C.length = (flags A).length := by simp [C, hfJ]
  have hsum : ∑ a : ZMod 2, ∑ a' : ZMod 2, (threads A C []).count [a', a', a, a] =
      (threads (closeWord A) C []).count [] := by
    rw [threads_closeWord hCl]
    generalize hR : threads A C ([] : List (ZMod 2)) = R
    have hlenR : ∀ M ∈ R, M.length = 4 := fun M hM => length_of_mem_threads pA (hR ▸ hM) rfl
    clear hR
    induction R using Multiset.induction with
    | empty => simp
    | cons M R ih =>
      rw [Multiset.cons_bind, Multiset.count_add,
        ← ih fun M hM => hlenR M (Multiset.mem_cons_of_mem hM)]
      simp only [Multiset.count_cons, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      match M, hlenR M (Multiset.mem_cons_self M R) with
      | [a, b, c, d], _ =>
        rw [threads_closeCaps]
        exact (by decide : ∀ a b c d : ZMod 2,
          (∑ x : ZMod 2, ∑ y : ZMod 2, if [y, y, x, x] = [a, b, c, d] then 1 else 0) =
            Multiset.count [] (if a = b ∧ c = d then ({[]} : Multiset (List (ZMod 2))) else 0))
          a b c d
  refine hsum.trans ?_
  rw [threads_zmod, ← hd]
  let G : ℕ → Fin 4 → Bool := fun i s =>
    if hi : i < d.linkDiagram.numCrossings then zmodBool (F (⟨i, hi⟩, s)) else false
  have hCG : C.map (zmodBool ∘ ·) = corners v 0 G := by
    refine List.ext_getElem (by simp [C, corners, hlen]) fun j h₁ h₂ => funext fun q => ?_
    have hj : j < d.linkDiagram.numCrossings := by simp [corners] at h₂; omega
    simp only [C, List.getElem_map, Function.comp_apply]
    refine Eq.trans ?_ (congrFun (List.getElem_map (l := List.range (slots v).length)
      (fun j q => G (0 + j) (q - (slots v).getD j 0))) q).symm
    simp only [List.getElem_range, zero_add, G, hj, dite_true]
    refine congrArg (fun z => zmodBool (F z)) ((hφ ⟨j, hj⟩ _).trans ?_)
    refine Prod.ext rfl ?_
    exact (by decide : ∀ q s b : Fin 4, q + s + (0 - s - b) = q - b) q _ _
  rw [hCG, count_threads_linkDiagram d G]
  refine if_congr (Iff.intro (fun h x => ?_) fun h x => ?_) rfl rfl
  · have := h x
    simp only [G, (d.linkDiagram.edge x).1.2, x.1.2, dite_true, EmbeddingLike.apply_eq_iff_eq] at this
    exact this
  · simp only [G, (d.linkDiagram.edge x).1.2, x.1.2, dite_true, EmbeddingLike.apply_eq_iff_eq]
    exact h x

end Canon.UnorientedWord
