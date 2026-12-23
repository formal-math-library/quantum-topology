import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Diagram.TangleSum

/-!
# Sums of tangle diagrams in the two parts of the library

The sum of two tangle diagrams, read as an unoriented code, is the sum of their codes, provided
the right summand has no arc between its two left ends.

## Main results

* `Diagram.exists_thread_tangleSum`: both summands map into the sum, edges going to edges.
* `Diagram.edge_sum_tangleSum`, `Diagram.isIso_sum_tangleSum`: sums commute with the
  translation of codes, the crossings of the left summand staying first.
-/

namespace Diagram

open Sum Canon.UnorientedVirtualTangleDiagram
open TangleB.PD (boundaryEquiv)

/-- The darts of two summands map into the darts of their sum: edges go to edges, the slots and
the four outer ends keep their names, and the ends that are joined go to partners. -/
theorem exists_thread_tangleSum (S T : TangleB.PD 2 2)
    (hT : T.edge (inr endNW) ≠ inr endSW) :
    ∃ K : S.Dart ⊕ T.Dart → (tangleSum S T).Dart,
      (∀ y, (tangleSum S T).edge (K y) = K (Sum.map S.edge T.edge y)) ∧
      (∀ c i, K (inl (inl (c, i))) = inl (Fin.castAdd _ c, i)) ∧
      (∀ c i, K (inr (inl (c, i))) = inl (Fin.natAdd _ c, i)) ∧
      K (inl (inr endNW)) = inr endNW ∧ K (inl (inr endSW)) = inr endSW ∧
      K (inr (inr endNE)) = inr endNE ∧ K (inr (inr endSE)) = inr endSE ∧
      (tangleSum S T).edge (K (inl (inr endNE))) = K (inr (inr endNW)) ∧
      (tangleSum S T).edge (K (inl (inr endSE))) = K (inr (inr endSW)) := by
  classical
  set a : S.Dart ⊕ T.Dart := inl (inr endNE)
  set b : S.Dart ⊕ T.Dart := inr (inr endNW)
  set c : S.Dart ⊕ T.Dart := inl (inr endSE)
  set d : S.Dart ⊕ T.Dart := inr (inr endSW)
  set e : S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart := Sum.map S.edge T.edge with he
  set e₁ := detach e a b
  have h2 : ∀ x, e (e x) = x := by
    rintro (x | x) <;> simp [he, S.edge_edge, T.edge_edge]
  have hne : ∀ x, e x ≠ x := by
    rintro (x | x) <;> simp [he, S.edge_ne, T.edge_ne]
  have i1 : ∀ x, e₁ (e₁ x) = x := detach_detach h2 a b
  have f1 : ∀ x, e₁ x ≠ x := detach_ne hne a b
  have hab : a ≠ b := by simp [a, b]
  have hcd : c ≠ d := by simp [c, d]
  have hac : a ≠ c := by simp [a, c]
  have had : a ≠ d := by simp [a, d]
  have hbc : b ≠ c := by simp [b, c]
  have hbd : b ≠ d := by simp [b, d]
  set P : S.Dart ⊕ T.Dart → Prop := fun x => x = a ∨ x = b ∨ x = c ∨ x = d with hP
  have hmem : ∀ x, ¬ P x → ¬ P (detach e₁ c d x) := fun x hx h =>
    hx (detach_detach_mem h2 hne hab hcd hac had hbc hbd h)
  let K₀ : S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart := fun y => threadPair e₁ c d (threadPair e a b y)
  have hK₀ : ∀ y, detach e₁ c d (K₀ y) = K₀ (e y) := fun y =>
    (detach_threadPair i1 f1 hcd _).trans (congrArg _ (detach_threadPair h2 hne hab _))
  have hfix : ∀ y, ¬ P y → K₀ y = y := fun y hy => by
    simp only [hP, not_or] at hy
    show threadPair e₁ c d (threadPair e a b y) = y
    rw [threadPair_of_ne hy.1 hy.2.1, threadPair_of_ne hy.2.2.1 hy.2.2.2]
  have hm₁ : detach e₁ c d (K₀ a) = K₀ b :=
    (detach_threadPair i1 f1 hcd _).trans (congrArg _ (detach_threadPair_pair h2 hne hab))
  have hm₂ : detach e₁ c d (K₀ c) = K₀ d := by
    show detach e₁ c d (threadPair e₁ c d (threadPair e a b c)) =
      threadPair e₁ c d (threadPair e a b d)
    rw [threadPair_of_ne hac.symm hbc.symm, threadPair_of_ne had.symm hbd.symm]
    exact detach_threadPair_pair i1 f1 hcd
  have hTsw : ∀ x, x = T.edge (inr endNW) ∨ x = T.edge (inr endSW) →
      x ≠ inr endNW ∧ x ≠ inr endSW := by
    rintro x (rfl | rfl)
    · exact ⟨T.edge_ne _, hT⟩
    · exact ⟨fun h => hT (by rw [← h, T.edge_edge]), T.edge_ne _⟩
  have hPT : ∀ x : T.Dart, x ≠ inr endNW → x ≠ inr endSW → ¬ P (inr x) := fun x h h' => by
    simp [hP, a, b, c, d, h, h']
  have hPa : ¬ P (K₀ a) := by
    have hx := hTsw _ (Or.inl rfl)
    show ¬ P (threadPair e₁ c d (threadPair e a b a))
    rw [threadPair_left hab, show e b = inr (T.edge (inr endNW)) from rfl,
      threadPair_of_ne (by simp [c]) (by simpa [d] using hx.2)]
    exact hPT _ hx.1 hx.2
  have hPc : ¬ P (K₀ c) := by
    have hx := hTsw _ (Or.inr rfl)
    show ¬ P (threadPair e₁ c d (threadPair e a b c))
    rw [threadPair_of_ne hac.symm hbc.symm, threadPair_left hcd,
      show e₁ d = inr (T.edge (inr endSW)) from detach_of_pair h2
        (show e d = inr (T.edge (inr endSW)) from rfl) had.symm (by simp [a]) hbd.symm
        (by simpa [b] using hx.1)]
    exact hPT _ hx.1 hx.2
  have hall : ∀ y, ¬ P (K₀ y) := fun y => by
    by_cases hy : P y
    · rcases hy with rfl | rfl | rfl | rfl
      · exact hPa
      · exact hm₁ ▸ hmem _ hPa
      · exact hPc
      · exact hm₂ ▸ hmem _ hPc
    · rw [hfix y hy]
      exact hy
  choose K hK using fun y => exists_sumIncl S.numCrossings T.numCrossings (K₀ y) (hall y)
  have hinj : ∀ {x y}, sumIncl S.numCrossings T.numCrossings x = sumIncl _ _ y → x = y :=
    fun h => Option.some_injective _
      ((sumProj_sumIncl _ _ _).symm.trans ((congrArg _ h).trans (sumProj_sumIncl _ _ _)))
  have hedge : ∀ {u v}, detach e₁ c d (K₀ u) = K₀ v → (tangleSum S T).edge (K u) = K v :=
    fun {u v} h => pull_eq (sumProj_sumIncl _ _)
      ((congrArg (detach e₁ c d) (hK u).symm).trans (h.trans (hK v)))
  have hval : ∀ y x, ¬ P y → sumIncl S.numCrossings T.numCrossings x = y → K y = x :=
    fun y x hy hx => hinj ((hK y).symm.trans ((hfix y hy).trans hx.symm))
  refine ⟨K, fun y => hedge (hK₀ y), fun c' i => ?_, fun c' i => ?_, ?_, ?_, ?_, ?_,
    hedge hm₁, hedge hm₂⟩
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])
  · exact hval _ _ (by simp [hP, a, b, c, d]) (by simp [sumIncl])

/-- Sums commute with the translation of codes by a renumbering that puts the crossings of the
left summand first and follows the renumberings of the summands. -/
theorem edge_sum_tangleSum {S T : TangleB.PD 2 2}
    {U V : Canon.UnorientedVirtualTangleDiagram 4}
    (eU : Fin U.numCrossings ≃ Fin S.numCrossings) (rU : Fin U.numCrossings → Bool)
    (hfU : U.numFreeCircles = S.loops)
    (hedgeU : ∀ x, placeEquiv (D' := S.toUnoriented) eU rU (U.edge x) =
      S.toUnoriented.edge (placeEquiv eU rU x))
    (eV : Fin V.numCrossings ≃ Fin T.numCrossings) (rV : Fin V.numCrossings → Bool)
    (hfV : V.numFreeCircles = T.loops)
    (hedgeV : ∀ x, placeEquiv (D' := T.toUnoriented) eV rV (V.edge x) =
      T.toUnoriented.edge (placeEquiv eV rV x))
    (hV0 : V.edge (inr 0) ≠ inr 3) :
    let e : Fin (U.sum V).numCrossings ≃ Fin (tangleSum S T).numCrossings :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr eU eV).trans finSumFinEquiv)
    let r : Fin (U.sum V).numCrossings → Bool := Fin.addCases (motive := fun _ => Bool) rU rV
    (U.sum V).numFreeCircles = (tangleSum S T).loops ∧
      ∀ x, placeEquiv (D' := (tangleSum S T).toUnoriented) e r ((U.sum V).edge x) =
        (tangleSum S T).toUnoriented.edge (placeEquiv e r x) := by
  intro e r
  let gU : U.Place → S.Dart := fun z => S.placeMap (placeEquiv (D' := S.toUnoriented) eU rU z)
  let gV : V.Place → T.Dart := fun z => T.placeMap (placeEquiv (D' := T.toUnoriented) eV rV z)
  have hgU : ∀ z, gU (U.edge z) = S.edge (gU z) := fun z =>
    (congrArg S.placeMap (hedgeU z)).trans (S.placeMap_edge_toUnoriented _)
  have hgV : ∀ z, gV (V.edge z) = T.edge (gV z) := fun z =>
    (congrArg T.placeMap (hedgeV z)).trans (T.placeMap_edge_toUnoriented _)
  have hgUend : ∀ i, gU (inr i) = inr ((boundaryEquiv 2 2).symm i) := fun i => rfl
  have hgVend : ∀ i, gV (inr i) = inr ((boundaryEquiv 2 2).symm i) := fun i => rfl
  have ends : (boundaryEquiv 2 2).symm 0 = endSW ∧ (boundaryEquiv 2 2).symm 1 = endSE ∧
      (boundaryEquiv 2 2).symm 2 = endNE ∧ (boundaryEquiv 2 2).symm 3 = endNW := by decide
  have hgVinj : Function.Injective gV :=
    T.placeMap.injective.comp (placeEquiv (D' := T.toUnoriented) eV rV).injective
  have hT : T.edge (inr endNW) ≠ inr endSW := fun h => hV0 (hgVinj (by
    rw [hgV, hgVend, hgVend, ends.1, ends.2.2.2, ← h, T.edge_edge]))
  obtain ⟨K, hK, hKS, hKT, hNW, hSW, hNE, hSE, m₁, m₂⟩ := exists_thread_tangleSum S T hT
  let D := tangleSum S T
  let L : U.Place → D.Dart := fun z => K (inl (gU z))
  let M : V.Place → D.Dart := fun z => K (inr (gV z))
  have hL : U.IsLabelling D.edge L := fun z => by
    show K (inl (gU (U.edge z))) = D.edge (K (inl (gU z)))
    rw [hK, hgU]
    rfl
  have hM : V.IsLabelling D.edge M := fun z => by
    show K (inr (gV (V.edge z))) = D.edge (K (inr (gV z)))
    rw [hK, hgV]
    rfl
  have meet : ∀ {u v}, D.edge u = v → LabelsMeet D.edge u v := fun h =>
    ⟨h.symm, by rw [← h, D.edge_edge]⟩
  suffices hlabel : ∀ x, sumLabel L M x =
      D.placeMap (placeEquiv (D' := D.toUnoriented) e r x) by
    refine ⟨?_, fun x => D.placeMap.injective ?_⟩
    · rw [numFreeCircles_sum hV0, hfU, hfV]
      show S.loops + T.loops = S.loops + T.loops + if _ then 1 else 0
      rw [if_neg fun h => hT h.2]
      rfl
    · refine Eq.trans ?_ (D.placeMap_edge_toUnoriented _).symm
      rw [← hlabel, ← hlabel]
      refine hL.sum hM ?_ ?_ x
      · show LabelsMeet D.edge (K (inl (gU (inr 1)))) (K (inr (gV (inr 0))))
        rw [hgUend, hgVend, ends.2.1, ends.1]
        exact meet m₂
      · show LabelsMeet D.edge (K (inl (gU (inr 2)))) (K (inr (gV (inr 3))))
        rw [hgUend, hgVend, ends.2.2.1, ends.2.2.2]
        exact meet m₁
  rintro (⟨c, s⟩ | i)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) c
    · refine ((sumLabel_castAdd L M k s).trans (hKS _ _)).trans (congrArg inl (Prod.ext ?_ ?_))
      · exact ((congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
          (finSumFinEquiv_symm_apply_castAdd k))).trans (finSumFinEquiv_apply_left _)).symm
      · have hc : (finSumFinEquiv.symm.trans ((Equiv.sumCongr eU eV).trans finSumFinEquiv))
            (Fin.castAdd V.numCrossings k) = Fin.castAdd T.numCrossings (eU k) :=
          (congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
            (finSumFinEquiv_symm_apply_castAdd k))).trans (finSumFinEquiv_apply_left _)
        have hsh : D.slotShift (Fin.castAdd T.numCrossings (eU k)) = S.slotShift (eU k) := by
          show (if (if h : (eU k).val < S.numCrossings then S.oddOver ⟨(eU k).val, h⟩ else _)
            then (0 : ZMod 4) else 1) = _
          rw [dif_pos (show (eU k).val < S.numCrossings from (eU k).isLt)]
          rfl
        refine congrArg₂ (fun (u : Fin 4) (v : ZMod 4) => (id u : ZMod 4) + v) ?_
          (hsh.symm.trans (congrArg D.slotShift hc.symm))
        exact congrArg (fun t : Bool => s + if t then (2 : Fin 4) else 0)
          (Fin.addCases_left (motive := fun _ => Bool) (left := rU) (right := rV) k).symm
    · refine ((sumLabel_natAdd L M k s).trans (hKT _ _)).trans (congrArg inl (Prod.ext ?_ ?_))
      · exact ((congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
          (finSumFinEquiv_symm_apply_natAdd k))).trans (finSumFinEquiv_apply_right _)).symm
      · have hc : (finSumFinEquiv.symm.trans ((Equiv.sumCongr eU eV).trans finSumFinEquiv))
            (Fin.natAdd U.numCrossings k) = Fin.natAdd S.numCrossings (eV k) :=
          (congrArg finSumFinEquiv (congrArg (Sum.map eU eV)
            (finSumFinEquiv_symm_apply_natAdd k))).trans (finSumFinEquiv_apply_right _)
        have hsh : D.slotShift (Fin.natAdd S.numCrossings (eV k)) = T.slotShift (eV k) := by
          show (if (if h : S.numCrossings + (eV k).val < S.numCrossings then
            S.oddOver ⟨_, h⟩ else T.oddOver ⟨S.numCrossings + (eV k).val - S.numCrossings, _⟩)
              then (0 : ZMod 4) else 1) = _
          rw [dif_neg (by omega)]
          congr 2
          exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))
        refine congrArg₂ (fun (u : Fin 4) (v : ZMod 4) => (id u : ZMod 4) + v) ?_
          (hsh.symm.trans (congrArg D.slotShift hc.symm))
        exact congrArg (fun t : Bool => s + if t then (2 : Fin 4) else 0)
          (Fin.addCases_right (motive := fun _ => Bool) (left := rU) (right := rV) k).symm
  · fin_cases i
    · exact (congrArg (fun x => K (inl (inr x))) ends.1).trans (hSW.trans (congrArg inr ends.1.symm))
    · exact (congrArg (fun x => K (inr (inr x))) ends.2.1).trans (hSE.trans (congrArg inr ends.2.1.symm))
    · exact (congrArg (fun x => K (inr (inr x))) ends.2.2.1).trans
        (hNE.trans (congrArg inr ends.2.2.1.symm))
    · exact (congrArg (fun x => K (inl (inr x))) ends.2.2.2).trans
        (hNW.trans (congrArg inr ends.2.2.2.symm))

/-- **Sums commute with the translation of codes**, when the right summand has no arc between its
two left ends. -/
theorem isIso_sum_tangleSum {S T : TangleB.PD 2 2} {U V : Canon.UnorientedVirtualTangleDiagram 4}
    (hU : U.IsIso S.toUnoriented) (hV : V.IsIso T.toUnoriented)
    (hV0 : V.edge (inr 0) ≠ inr 3) : (U.sum V).IsIso (tangleSum S T).toUnoriented :=
  let ⟨hfU, eU, rU, hedgeU⟩ := Canon.UnorientedVirtualTangleDiagram.isIso_iff.1 hU
  let ⟨hfV, eV, rV, hedgeV⟩ := Canon.UnorientedVirtualTangleDiagram.isIso_iff.1 hV
  let ⟨hfree, hedge⟩ := edge_sum_tangleSum eU rU hfU hedgeU eV rV hfV hedgeV hV0
  Canon.UnorientedVirtualTangleDiagram.isIso_iff.2 ⟨hfree, _, _, hedge⟩

end Diagram
