/-
The entries of a second move inside a diagram, in both forms.
-/
import Canon.Bridge.Proofs.BarNatan.BigonStates
import Canon.Bridge.Proofs.ClarkMorrisonWalker.BigonJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkEntries
import Canon.Lemmas.ClarkMorrisonWalker.BigonAllowed

/-!
# The entries of a second move on the codes

The entries of a second move inside a diagram are, read on the codes with fixed slots, exactly
the entries of a second move of the codes between the entries of the two renumberings, once the
unit of the codes against the directions is known.  The units of the two forms agree: the
renumbering reverses an even number of pairs of disoriented crossings.

## Main results

* `ClarkMorrisonWalker.exists_isActEntry_of_isBigonEntry`;
* `ClarkMorrisonWalker.exists_isBigonEntry_of_isActEntry`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open Function

/-- A pairing carried along a bijection of marks that keeps entries is a pairing. -/
theorem IsSeamPairing.conj {S T S' T' : DisorientedSmoothing}
    {mate : S.Mark ⊕ T.Mark → S.Mark ⊕ T.Mark} (h : IsSeamPairing mate)
    (e : S.Mark ⊕ T.Mark ≃ S'.Mark ⊕ T'.Mark)
    (he : ∀ m, isEntry S' T' (e m) = isEntry S T m)
    {mate' : S'.Mark ⊕ T'.Mark → S'.Mark ⊕ T'.Mark} (hm : ∀ m, mate' (e m) = e (mate m)) :
    IsSeamPairing mate' := by
  refine ⟨fun z => ?_, fun z => ?_⟩ <;> obtain ⟨m, rfl⟩ := e.surjective z
  · rw [hm, hm, h.1 m]
  · rw [hm, he, he, h.2]

end Canon.ClarkMorrisonWalker

namespace Diagram.PD

open ClarkMorrisonWalker

variable {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {s : P.State} {s' : P'.State}
  {B : Finset P.Crossing} {B' : Finset P'.Crossing}
  {mate : P.StateMark o s ⊕ P'.StateMark o' s' → P.StateMark o s ⊕ P'.StateMark o' s'}

/-- Seams on the codes with fixed slots are seams of the states. -/
theorem isSeamPairing_of_codeMate (hB : ∀ c, c ∈ B ↔ s c = true)
    (hB' : ∀ c, c ∈ B' ↔ s' c = true)
    (h : Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B)
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (P'.toLinkDiagram o') B')
      (codeMate hB hB' mate)) :
    IsSeamPairing (stateMate mate) := by
  constructor
  · intro m
    refine (codeEndMark hB hB').injective ?_
    rw [← codeMate_codeEndMark, ← codeMate_codeEndMark, h.1]
  · intro m
    have e := h.2 (codeEndMark hB hB' m)
    rwa [codeMate_codeEndMark, isEntry_codeEndMark, isEntry_codeEndMark] at e

end Diagram.PD

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory
open BarNatan.OrientedTangleDiagram (bigon parallel)
open Canon.ClarkMorrisonWalker (EndPoint IsBigonCap IsBigonEntry IsDisorientedAt IsVerticalOn
  StateHom StateMark bigonJoin copyMark dottedMap pointEquiv stateHom)
open Canon.LinkHomology (identityRelabelling inversionsOn)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

/-- Two entries carried past every one of a set reverse twice as many pairs as the set has. -/
theorem inversionsOn_insert_pair {p q r : ℕ} (e : Fin p → Fin q) {A B : Fin p} (hAB : A < B)
    (hAB' : e A < e B) {f : Fin r → Fin p} (U : Finset (Fin r))
    (hlt : ∀ y, f y < A ∧ f y < B ∧ e A < e (f y) ∧ e B < e (f y))
    (hmono : ∀ y y', f y < f y' → e (f y) < e (f y')) (hf : Function.Injective f) :
    inversionsOn e (insert A (insert B (U.image f))) = 2 * U.card := by
  have hBU : B ∉ U.image f := fun h => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
    exact (hlt y).2.1.ne hy
  have hAU : A ∉ insert B (U.image f) := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact hAB.ne h
    · obtain ⟨y, -, hy⟩ := Finset.mem_image.1 h
      exact (hlt y).1.ne hy
  unfold inversionsOn
  rw [Finset.sum_insert hAU, Finset.sum_insert hBU, Finset.sum_image hf.injOn]
  simp_rw [Finset.sum_insert hAU, Finset.sum_insert hBU, Finset.sum_image hf.injOn]
  rw [if_neg fun h => lt_irrefl _ h.1, if_neg fun h => h.2.asymm hAB',
    Finset.sum_eq_zero fun y _ => if_neg fun h => h.1.asymm (hlt y).1,
    if_neg fun h => h.1.asymm hAB, if_neg fun h => lt_irrefl _ h.1,
    Finset.sum_eq_zero fun y _ => if_neg fun h => h.1.asymm (hlt y).2.1]
  rw [Finset.sum_congr rfl (g := fun _ => 2) fun y _ => ?_]
  · simp [mul_comm]
  · rw [if_pos ⟨(hlt y).1, (hlt y).2.2.1⟩, if_pos ⟨(hlt y).2.1, (hlt y).2.2.2⟩,
      Finset.sum_eq_zero fun y' _ => if_neg fun h => h.2.asymm (hmono y y' h.1)]
    rfl

variable {d : ℕ} {ss : Fin d → List Bool} {a c : Bool}

/-- The local state has one crossing of each smoothing. -/
abbrev IsMixedIn (T : ∀ j, OrientedTangleDiagram (ss j))
    (t : Fin (∑ j, (withActive (bigon a c) T j).numCrossings) → Bool) : Prop :=
  ∀ i, holeState (bigon a c) T t (Fin.rev i) = !holeState (bigon a c) T t i

/-- The pair of states that a second move allows. -/
abbrev BigonAgree (T : ∀ j, OrientedTangleDiagram (ss j))
    (s : Fin (∑ j, (withActive (parallel a c) T j).numCrossings) → Bool)
    (t : Fin (∑ j, (withActive (bigon a c) T j).numCrossings) → Bool) : Prop :=
  AgreesOutside (parallel a c) (bigon a c) T s t ∧ IsMixedIn T t

/-- At a mixed state the two corners are disoriented together. -/
theorem isDisorientedIn_rev_iff {T : ∀ j, OrientedTangleDiagram (ss j)}
    {t : Fin (∑ j, (withActive (bigon a c) T j).numCrossings) → Bool} (h : IsMixedIn T t)
        (i : Fin 2) :
    IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) (Fin.rev i) ↔
      IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) i := by
  have hsign : decide ((bigon a c).sign (Fin.rev i) = 1) = !decide ((bigon a c).sign i = 1) :=
    (show ∀ (a c : Bool) (i : Fin 2),
      decide ((bigon a c).sign (Fin.rev i) = 1) = !decide ((bigon a c).sign i = 1) by
        decide +kernel) a c i
  unfold IsDisorientedIn
  rw [h i, hsign]
  exact ⟨fun e => Bool.not_inj e, congrArg _⟩

/-- At a mixed state both crossings follow the directions when the first one does. -/
theorem forall_oriented_iff {T : ∀ j, OrientedTangleDiagram (ss j)}
    {t : Fin (∑ j, (withActive (bigon a c) T j).numCrossings) → Bool} (h : IsMixedIn T t) :
    (∀ i, holeState (bigon a c) T t i = decide ((bigon a c).sign i ≠ 1)) ↔
      ¬IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) (0 : Fin 2) := by
  have e : ∀ i, holeState (bigon a c) T t i = decide ((bigon a c).sign i ≠ 1) ↔
      ¬IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) i := fun i => by
    unfold IsDisorientedIn
    by_cases hs : (bigon a c).sign i = 1 <;> simp [hs]
  refine ⟨fun hall => (e _).1 (hall _), fun h₀ i => (e i).2 ?_⟩
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = Fin.rev 0) i with rfl | rfl
  · exact h₀
  · exact mt (isDisorientedIn_rev_iff h 0).1 h₀

variable
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, c, !c, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (parallel a c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (parallel a c) T))) ≃
    D.SeamLoop (withActive (parallel a c) T))
  (hJ : D.IsRegionGluing (withActive (parallel a c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (bigon a c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (bigon a c) T))) ≃
    D.SeamLoop (withActive (bigon a c) T))
  (hJ' : D.IsRegionGluing (withActive (bigon a c) T) J')
  (s : (D.flatComposite T J ν hJ).State) (t : (D.bigonComposite T J' ν' hJ').State)

/-- The state of the composite with the bigon on the renumbered code. -/
abbrev bigonStates : Finset (Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings) :=
  ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t).image (D.bigonLast T J ν hJ J' ν' hJ')


theorem stateFinset_eq_stateSet (X : OrientedTangleDiagram []) (x : X.State) :
    X.toCode.1.stateFinset x = X.stateSet x :=
  Finset.ext fun k =>
    (X.toCode.1.mem_stateFinset x k).trans (OrientedTangleDiagram.mem_stateSet _).symm

/-- A mixed pair of a two crossing state. -/
theorem forall_rev_iff {w : Fin 2 → Bool} :
    (∀ i, w (Fin.rev i) = !w i) ↔ w = ![false, true] ∨ w = ![true, false] := by
  revert w
  decide

/-- The move of the codes goes into the renumbered state exactly from the states it allows. -/
theorem bigonStates_iff :
    (bigonStates D T J ν hJ J' ν' hJ' t =
          insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB
            (((D.flatComposite T J ν hJ).toCode.1.stateFinset s).image
              (D.bigonTwoData T J ν hJ J' ν' hJ').old) ∨
        bigonStates D T J ν hJ J' ν' hJ' t =
          insert (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA
            (((D.flatComposite T J ν hJ).toCode.1.stateFinset s).image
              (D.bigonTwoData T J ν hJ J' ν' hJ').old)) ↔
      BigonAgree T s t := by
  unfold bigonStates
  rw [stateFinset_eq_stateSet, stateFinset_eq_stateSet]
  refine (or_congr (D.image_stateSet_straight_iff T J ν hJ J' ν' hJ' t s)
    (D.image_stateSet_small_iff T J ν hJ J' ν' hJ' t s)).trans
    (and_or_left.symm.trans (and_congr ?_ forall_rev_iff.symm))
  exact ⟨fun h ⟨j, e⟩ => (congrFun (h j) e).symm, fun h j => funext fun e => (h ⟨j, e⟩).symm⟩

variable {s t} in
theorem BigonAgree.agreeOutside (h : BigonAgree T s t) :
    D.AgreeOutside T J ν hJ J' ν' hJ' s t :=
  fun j => funext fun e => h.1 ⟨j, e⟩

theorem crossing_post_mem (k : Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings) :
    ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')).crossing k ∈
        (D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t ↔
      k ∈ bigonStates D T J ν hJ J' ν' hJ' t := by
  refine (Finset.mem_map_equiv (f := D.bigonLast T J ν hJ J' ν' hJ')).symm.trans ?_
  rw [Finset.map_eq_image]
  rfl

theorem stateFinset_eq_image_post :
    (D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t =
      (bigonStates D T J ν hJ J' ν' hJ' t).image
        ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
          (D.bigonLast T J ν hJ J' ν' hJ')).crossing := by
  refine ((Finset.image_image ..).trans ((Finset.image_congr fun x _ => ?_).trans
    Finset.image_id)).symm
  exact Equiv.symm_apply_apply _ x

/-- A corner of the renumbered code is disoriented exactly when it is in the hole. -/
theorem isDisorientedAt_bigonStates_corner (i : Fin 2) :
    IsDisorientedAt (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t)
        (D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' i)) ↔
      IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) i := by
  refine (Canon.ClarkMorrisonWalker.isDisorientedAt_crossing
    ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t) _).symm.trans ?_
  rw [stateFinset_eq_stateSet]
  show IsDisorientedAt (D.bigonComposite T J' ν' hJ').linkCode _
      ((D.bigonLast T J ν hJ J' ν' hJ').symm _) ↔ _
  rw [Equiv.symm_apply_apply]
  exact isDisorientedAt_hole_iff D T J' ν' hJ' t i

variable {T t} in
/-- The condition on the coefficient of the two forms. -/
theorem isDisorientedAt_crossingA_iff (h : IsMixedIn T t) :
    (∀ i, holeState (bigon a c) T t i = decide ((bigon a c).sign i ≠ 1)) ↔
      ¬IsDisorientedAt (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t)
        (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA := by
  rw [forall_oriented_iff h, ← isDisorientedAt_bigonStates_corner D T J ν hJ J' ν' hJ' t 0,
    D.bigonLast_corner T J ν hJ J' ν' hJ' 0]
  rfl

/-- A crossing of the renumbered code is a corner or a kept one. -/
theorem exists_corner_or_old (k : Fin (D.bigonCode T J ν hJ J' ν' hJ').numCrossings) :
    (∃ i, D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' i) = k) ∨
      ∃ y, (D.bigonTwoData T J ν hJ J' ν' hJ').old y = k := by
  obtain ⟨k, rfl⟩ := (D.bigonLast T J ν hJ J' ν' hJ').surjective k
  rcases D.exists_corner_or_kept T J ν hJ J' ν' hJ' k with ⟨i, rfl⟩ | ⟨y, rfl⟩
  exacts [.inl ⟨i, rfl⟩, .inr ⟨y, (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' y).symm⟩]

variable {s t} in
/-- The renumbering reverses an even number of pairs of disoriented crossings. -/
theorem relabelSign_post (h : BigonAgree T s t) :
    Canon.LinkHomology.MovieStep.relabelSign
        ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')).crossing (bigonStates D T J ν hJ J' ν' hJ' t) = 1 := by
  set M := D.bigonTwoData T J ν hJ J' ν' hJ'
  set σ := D.bigonLast T J ν hJ J' ν' hJ'
  set S := Finset.univ.filter (IsDisorientedAt (D.bigonCode T J ν hJ J' ν' hJ')
    (bigonStates D T J ν hJ J' ν' hJ' t)) with hS
  show (-1 : ℤ) ^ inversionsOn σ.symm S = 1
  have hold : ∀ y, (M.old y : ℕ) = y ∧ (σ.symm (M.old y) : ℕ) = 2 + y := fun y =>
    ⟨rfl, (congrArg Fin.val (D.bigonLast_symm_old T J ν hJ J' ν' hJ' y)).trans
      (D.val_keptCrossing T J ν hJ J' ν' hJ' y)⟩
  have hcorner : ∀ i : Fin 2, (σ (D.bigonCorner T J' ν' hJ' i) : ℕ) =
      (D.flatComposite T J ν hJ).numCrossings + i ∧
        (σ.symm (σ (D.bigonCorner T J' ν' hJ' i)) : ℕ) = i := fun i =>
    ⟨congrArg Fin.val (D.bigonLast_corner T J ν hJ J' ν' hJ' i),
      (congrArg Fin.val (σ.symm_apply_apply _)).trans (finSigmaFinEquiv_zero_val _)⟩
  by_cases hd : IsDisorientedIn (bigon a c) (holeState (bigon a c) T t) (0 : Fin 2)
  swap
  · rw [inversionsOn_eq_zero, pow_zero]
    have hmem : ∀ x ∈ S, ∃ y, M.old y = x := fun x hx => by
      rcases exists_corner_or_old D T J ν hJ J' ν' hJ' x with ⟨i, rfl⟩ | hy
      · have hi := (isDisorientedAt_bigonStates_corner D T J ν hJ J' ν' hJ' t i).1
          (Finset.mem_filter.1 hx).2
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = Fin.rev 0) i with rfl | rfl
        · exact absurd hi hd
        · exact absurd ((isDisorientedIn_rev_iff h.2 0).1 hi) hd
      · exact hy
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := hmem x hx
    obtain ⟨j, rfl⟩ := hmem y hy
    have := hold i
    have := hold j
    rw [Fin.lt_def] at hxy ⊢
    omega
  · set A := σ (D.bigonCorner T J' ν' hJ' 0)
    set B := σ (D.bigonCorner T J' ν' hJ' 1)
    set U := Finset.univ.filter fun y => IsDisorientedAt (D.bigonCode T J ν hJ J' ν' hJ')
      (bigonStates D T J ν hJ J' ν' hJ' t) (M.old y)
    have hA : (A : ℕ) = (D.flatComposite T J ν hJ).numCrossings ∧ (σ.symm A : ℕ) = 0 :=
      hcorner 0
    have hB : (B : ℕ) = (D.flatComposite T J ν hJ).numCrossings + 1 ∧ (σ.symm B : ℕ) = 1 :=
      hcorner 1
    have hlt : ∀ y, M.old y < A ∧ M.old y < B ∧ σ.symm A < σ.symm (M.old y) ∧
        σ.symm B < σ.symm (M.old y) := fun y => by
      have hy : (y : ℕ) < (D.flatComposite T J ν hJ).numCrossings := y.isLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (lt_of_eq_of_lt (hold y).1 (hA.1.symm ▸ hy) : (M.old y : ℕ) < (A : ℕ))
      · exact (lt_of_eq_of_lt (hold y).1 (hB.1.symm ▸ Nat.lt_succ_of_lt hy) :
          (M.old y : ℕ) < (B : ℕ))
      · show (σ.symm A : ℕ) < (σ.symm (M.old y) : ℕ)
        rw [hA.2, (hold y).2]
        omega
      · show (σ.symm B : ℕ) < (σ.symm (M.old y) : ℕ)
        rw [hB.2, (hold y).2]
        omega
    have hSeq : S = insert A (insert B (U.image M.old)) := by
      refine Finset.ext fun x => ?_
      simp only [hS, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, U]
      rcases exists_corner_or_old D T J ν hJ J' ν' hJ' x with ⟨i, rfl⟩ | ⟨y, rfl⟩
      · refine iff_of_true ((isDisorientedAt_bigonStates_corner D T J ν hJ J' ν' hJ' t i).2 ?_)
          ?_
        · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = Fin.rev 0) i with rfl | rfl
          exacts [hd, (isDisorientedIn_rev_iff h.2 0).2 hd]
        · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
          exacts [.inl rfl, .inr (.inl rfl)]
      · refine ⟨fun hy => .inr (.inr ⟨y, hy, rfl⟩), ?_⟩
        rintro (e | e | ⟨y', hy', e⟩)
        · exact absurd e (hlt y).1.ne
        · exact absurd e (hlt y).2.1.ne
        · exact e ▸ hy'
    have hcard : inversionsOn σ.symm S = 2 * U.card := by
      refine (congrArg (inversionsOn σ.symm) hSeq).trans
        (inversionsOn_insert_pair σ.symm (f := M.old) ?_ ?_ U hlt (fun y y' hy => ?_)
          fun y y' e => ?_)
      · show (A : ℕ) < (B : ℕ)
        rw [hA.1, hB.1]
        exact Nat.lt_succ_self _
      · show (σ.symm A : ℕ) < (σ.symm B : ℕ)
        rw [hA.2, hB.2]
        exact Nat.one_pos
      · show (σ.symm (M.old y) : ℕ) < (σ.symm (M.old y') : ℕ)
        rw [(hold y).2, (hold y').2]
        have hy' : (M.old y : ℕ) < (M.old y' : ℕ) := hy
        rw [(hold y).1, (hold y').1] at hy'
        omega
      · exact Fin.ext ((hold y).1.symm.trans ((congrArg Fin.val e).trans (hold y').1))
    rw [hcard, pow_mul, neg_one_sq, one_pow]

/-- The marks of the renumbered codes as those of the composites. -/
abbrev bigonMarks :
    StateMark (D.flatComposite T J ν hJ).linkCode
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ⊕
      StateMark (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t) ≃
    StateMark (D.flatComposite T J ν hJ).linkCode
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ⊕
      StateMark (D.bigonComposite T J' ν' hJ').linkCode
        ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t) :=
  Equiv.sumCongr (copyMark (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
      (B := (D.flatComposite T J ν hJ).toCode.1.stateFinset s)
      (B₁ := (D.flatComposite T J ν hJ).toCode.1.stateFinset s) fun _ => Iff.rfl).symm
    (copyMark ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t))

/-- The seams of the second move inside a diagram, on the codes. -/
abbrev bigonCodeMate :=
  Diagram.PD.codeMate ((D.flatComposite T J ν hJ).toCode.1.mem_stateFinset s)
    ((D.bigonComposite T J' ν' hJ').toCode.1.mem_stateFinset t)
    (actMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2)) (a := s) (a' := t))

section Seams

variable {s t}
variable (h : BigonAgree T s t)
include h

/-- Old marks go to their copies. -/
theorem exists_bigonCodeMate_old (n : StateMark (D.flatComposite T J ν hJ).linkCode
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)) :
    ∃ n', bigonCodeMate D T J ν hJ J' ν' hJ' s t (bigonMarks D T J ν hJ J' ν' hJ' s t (.inl n)) =
        bigonMarks D T J ν hJ J' ν' hJ' s t (.inr n') ∧
      n'.1.1 = (D.bigonTwoData T J ν hJ J' ν' hJ').old n.1.1 ∧ n'.2 = n.2 := by
  obtain ⟨j, e, he⟩ := exists_outsideIndex D T J ν hJ (o := n.1.1)
    fun ⟨i, _⟩ => Fin.elim0 (show Fin 0 from i)
  obtain ⟨n₁, h₁, hk, h₂⟩ := exists_codeMate_outside D T J ν hJ J' ν' hJ'
    (h.agreeOutside D T J ν hJ J' ν' hJ') (Sum.map id fun x => (Fin.rev x.1, !x.2))
    (n := (copyMark (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
      (B := (D.flatComposite T J ν hJ).toCode.1.stateFinset s)
      (B₁ := (D.flatComposite T J ν hJ).toCode.1.stateFinset s) fun _ => Iff.rfl).symm n)
    (j := j) (c := e) he
  refine ⟨(copyMark ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
    (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t)).symm n₁,
    h₁.trans (congrArg Sum.inr (Equiv.apply_symm_apply _ _).symm), ?_, h₂⟩
  show D.bigonLast T J ν hJ J' ν' hJ' n₁.1.1 = _
  rw [hk, he]
  refine Eq.trans ?_ (D.bigonLast_keptCrossing T J ν hJ J' ν' hJ' _)
  exact congrArg _ (D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j e).symm

/-- New marks go to the marks of the other kind at the other corner. -/
theorem exists_bigonCodeMate_corner {i : Fin 2}
    (n : StateMark (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t))
    (hn : n.1.1 = D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' i)) :
    ∃ n', bigonCodeMate D T J ν hJ J' ν' hJ' s t (bigonMarks D T J ν hJ J' ν' hJ' s t (.inr n)) =
        bigonMarks D T J ν hJ J' ν' hJ' s t (.inr n') ∧
      n'.1.1 = D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' (Fin.rev i)) ∧
        n'.2 = !n.2 := by
  have hd := n.1.2
  rw [hn] at hd
  let n' : StateMark (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t) :=
    (⟨_, (isDisorientedAt_bigonStates_corner D T J ν hJ J' ν' hJ' t (Fin.rev i)).2
      ((isDisorientedIn_rev_iff h.2 i).2
        ((isDisorientedAt_bigonStates_corner D T J ν hJ J' ν' hJ' t i).1 hd))⟩, !n.2)
  refine ⟨n', ?_, rfl, rfl⟩
  refine isHoleMark_codeMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2))
    (μ := Sum.inr (i, n.2))
    (n := Sum.inr (copyMark ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t) n))
    (n' := Sum.inr (copyMark ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t) n'))
    ⟨?_, rfl⟩ ⟨?_, rfl⟩
  · show (D.bigonLast T J ν hJ J' ν' hJ').symm n.1.1 = _
    rw [hn, Equiv.symm_apply_apply]
    rfl
  · exact (D.bigonLast T J ν hJ J' ν' hJ').symm_apply_apply _

variable {mate : StateMark (D.flatComposite T J ν hJ).linkCode
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ⊕
      StateMark (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t) →
    StateMark (D.flatComposite T J ν hJ).linkCode
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ⊕
      StateMark (D.bigonCode T J ν hJ J' ν' hJ') (bigonStates D T J ν hJ J' ν' hJ' t)}
  (hm : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonCode T J ν hJ J' ν' hJ')
      (bigonStates D T J ν hJ J' ν' hJ' t)) mate)
  (hv : IsVerticalOn (D.bigonTwoData T J ν hJ J' ν' hJ').old Set.univ mate)
  (hc : IsBigonCap (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA
    (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB mate)
include hm hv hc

/-- **The seams of the two forms are the same.** -/
theorem bigonCodeMate_bigonMarks (z) :
    bigonCodeMate D T J ν hJ J' ν' hJ' s t (bigonMarks D T J ν hJ J' ν' hJ' s t z) =
      bigonMarks D T J ν hJ J' ν' hJ' s t (mate z) := by
  rcases z with n | n
  · obtain ⟨n₁, h₁, hk, h₂⟩ := exists_bigonCodeMate_old D T J ν hJ J' ν' hJ' h n
    obtain ⟨n', hn', hk', hn₂⟩ := hv n trivial
    rw [h₁, hn', show n₁ = n' from Prod.ext (Subtype.ext (hk.trans hk'.symm))
      (h₂.trans hn₂.symm)]
  rcases exists_corner_or_old D T J ν hJ J' ν' hJ' n.1.1 with ⟨i, hi⟩ | ⟨y, hy⟩
  · obtain ⟨n', h', hk', h₂⟩ := exists_bigonCodeMate_corner D T J ν hJ J' ν' hJ' h n hi.symm
    rw [h']
    refine congrArg _ (Eq.symm ?_)
    have hA : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 0) =
        (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA :=
      D.bigonLast_corner T J ν hJ J' ν' hJ' 0
    have hB : D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 1) =
        (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB :=
      D.bigonLast_corner T J ν hJ J' ν' hJ' 1
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · exact hc n n' (hi.symm.trans hA) (hk'.trans hB) h₂
    · rw [← hc n' n (hk'.trans hA) (hi.symm.trans hB) (by rw [h₂, Bool.not_not])]
      exact hm.1 _
  · obtain ⟨j, e, he⟩ := exists_outsideIndex D T J ν hJ (o := y)
      fun ⟨i, _⟩ => Fin.elim0 (show Fin 0 from i)
    obtain ⟨n₁, h₁, hk, h₂⟩ := exists_codeMate_outside' D T J ν hJ J' ν' hJ'
      (h.agreeOutside D T J ν hJ J' ν' hJ') (Sum.map id fun x => (Fin.rev x.1, !x.2))
      (n := copyMark ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
        (D.bigonLast T J ν hJ J' ν' hJ')) (crossing_post_mem D T J ν hJ J' ν' hJ' t) n)
      (j := j) (c := e) (by
        show (D.bigonLast T J ν hJ J' ν' hJ').symm n.1.1 = _
        rw [← hy, D.bigonLast_symm_old, he]
        exact D.crossIncl_succ (bigonRetraction a c) T J ν hJ J' ν' hJ' j e)
    set m₀ := copyMark (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
      (B := (D.flatComposite T J ν hJ).toCode.1.stateFinset s)
      (B₁ := (D.flatComposite T J ν hJ).toCode.1.stateFinset s) (fun _ => Iff.rfl) n₁ with hm₀
    obtain ⟨n', hn', hk', hn₂⟩ := hv m₀ trivial
    obtain rfl : n' = n := by
      refine Prod.ext (Subtype.ext (hk'.trans (Eq.trans ?_ hy))) (hn₂.trans h₂)
      exact congrArg _ (hk.trans he.symm)
    rw [show mate (Sum.inr n') = Sum.inl m₀ by rw [← hn']; exact hm.1 _]
    refine h₁.trans (congrArg Sum.inl ?_)
    rw [hm₀, Equiv.symm_apply_apply]

/-- The seams inside the diagram form a pairing. -/
theorem isSeamPairing_bigonCodeMate :
    Canon.ClarkMorrisonWalker.IsSeamPairing
      (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
      (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonComposite T J' ν' hJ').linkCode
        ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t))
      (bigonCodeMate D T J ν hJ J' ν' hJ' s t) :=
  hm.conj
    (S' := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
    (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonComposite T J' ν' hJ').linkCode
      ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t))
    (bigonMarks D T J ν hJ J' ν' hJ' s t) (by rintro (n | n) <;> rfl)
    (bigonCodeMate_bigonMarks D T J ν hJ J' ν' hJ' h hm hv hc)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A multiple of the surface inside the diagram is that multiple of the surface of the codes
between the renumberings. -/
theorem recordHom_bigonSurface (k : R)
    (hp : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2))
        (a := s) (a' := t)))) :
    recordHom R ω (D.flatComposite T J ν hJ) (D.bigonComposite T J' ν' hJ') s t
        (k • DisCob.ofSurface (Diagram.PD.stateSurface hp
          (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))) =
      dottedMap
        (disorientedRelabelEntry R ω (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
            ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
            ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ≫
          (k • stateHom R ω hm (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ'))) ≫
          disorientedRelabelEntry R ω ((D.bigonComposite T J' ν'
            hJ').linkCode.renumberRelabellingBack
              (D.bigonLast T J ν hJ J' ν' hJ'))
            (bigonStates D T J ν hJ J' ν' hJ' t)
            ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t)) := by
  have hcode := Diagram.PD.isSeamPairing_codeMate
    ((D.flatComposite T J ν hJ).toCode.1.mem_stateFinset s)
    ((D.bigonComposite T J' ν' hJ').toCode.1.mem_stateFinset t)
    (mate := actMate D T J ν hJ J' ν' hJ' (Sum.map id fun x => (Fin.rev x.1, !x.2))
      (a := s) (a' := t)) hp
  have hj : ∀ p q : EndPoint (D.flatComposite T J ν hJ).linkCode
      (D.bigonCode T J ν hJ J' ν' hJ'),
      bigonLink D T J ν hJ J' ν' hJ'
          (Sum.map (pointEquiv (identityRelabelling (D.flatComposite T J ν hJ).linkCode)).symm
            (pointEquiv ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
              (D.bigonLast T J ν hJ J' ν' hJ'))) p)
          (Sum.map (pointEquiv (identityRelabelling (D.flatComposite T J ν hJ).linkCode)).symm
            (pointEquiv ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
              (D.bigonLast T J ν hJ J' ν' hJ'))) q) ↔
        bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ') p q := by
    have e : ∀ p : EndPoint (D.flatComposite T J ν hJ).linkCode
        (D.bigonCode T J ν hJ J' ν' hJ'),
        Sum.map id (D.renumberedPoint T J ν hJ J' ν' hJ')
          (Sum.map (pointEquiv (identityRelabelling (D.flatComposite T J ν hJ).linkCode)).symm
            (pointEquiv ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
              (D.bigonLast T J ν hJ J' ν' hJ'))) p) = p := by
      rintro ((x | n) | (⟨x, v⟩ | n)) <;> try rfl
      exact congrArg (fun z => Sum.inr (Sum.inl z))
        (Prod.ext ((D.bigonLast T J ν hJ J' ν' hJ').apply_symm_apply x) rfl)
    intro p q
    unfold bigonLink
    rw [e, e]
  have hval := Canon.ClarkMorrisonWalker.relabelEntry_comp_smul_comp (R := R) (ω := ω)
    (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
    ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
      (D.bigonLast T J ν hJ J' ν' hJ'))
    (B := (D.flatComposite T J ν hJ).toCode.1.stateFinset s) Finset.image_id.symm
    (stateFinset_eq_image_post D T J ν hJ J' ν' hJ' t) k hcode hm
    (bigonCodeMate_bigonMarks D T J ν hJ J' ν' hJ' h hm hv hc) hj
  rw [hval, relabelSign_post D T J ν hJ J' ν' hJ' h,
    show Canon.LinkHomology.MovieStep.relabelSign
        (identityRelabelling (D.flatComposite T J ν hJ).linkCode).crossing
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) = 1 by
        rw [Canon.LinkHomology.MovieStep.relabelSign, inversionsOn_eq_zero, pow_zero]
        exact fun x _ y _ hxy => hxy]
  simp only [Int.cast_one, one_mul, mul_one]
  rw [Canon.ClarkMorrisonWalker.dottedMap_smul]
  refine (map_smul _ _ _).trans ?_
  refine congrArg (k • ·) ((homEquivOfRelabellings_ofSurface _ _ _).trans
    (congrArg otherClass (Quotient.sound ?_)))
  refine (congrArg _ ?_).mp (Diagram.PD.toOther_stateSurface_isHomeomorphic _ _ _ hp)
  exact Canon.ClarkMorrisonWalker.stateSurface_congr_regionPoints hcode
    (fun p q hpq => regionPoints_of_actJoin_bigon D T J ν hJ J' ν' hJ' hpq)
    fun p q hpq => regionPoints_of_bigonLink D T J ν hJ J' ν' hJ' hpq

end Seams

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- An entry of the move of the codes between the entries of the two renumberings. -/
abbrev dressedBigonEntry
    (y : StateHom (D := (D.flatComposite T J ν hJ).linkCode)
      (D' := D.bigonCode T J ν hJ J' ν' hJ') R ω
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
      (bigonStates D T J ν hJ J' ν' hJ' t)) :=
  dottedMap
    (disorientedRelabelEntry R ω (identityRelabelling (D.flatComposite T J ν hJ).linkCode)
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s) ≫
      y ≫
      disorientedRelabelEntry R ω ((D.bigonComposite T J' ν' hJ').linkCode.renumberRelabellingBack
          (D.bigonLast T J ν hJ J' ν' hJ'))
        (bigonStates D T J ν hJ J' ν' hJ' t)
        ((D.bigonComposite T J' ν' hJ').toCode.1.stateFinset t))

/-- The first new crossing of the renumbered code is positive exactly for `a = c`. -/
theorem isPositive_bigonTwoData_crossingA :
    (D.bigonCode T J ν hJ J' ν' hJ').isPositive (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA =
      decide (a = c) := by
  refine (congrArg _ (D.bigonLast_corner T J ν hJ J' ν' hJ' 0).symm).trans ?_
  show (D.bigonComposite T J' ν' hJ').linkCode.isPositive ((D.bigonLast T J ν hJ J' ν' hJ').symm
    (D.bigonLast T J ν hJ J' ν' hJ' (D.bigonCorner T J' ν' hJ' 0))) = _
  rw [Equiv.symm_apply_apply]
  refine (D.isPositive_composite (withActive (bigon a c) T) J' ν' hJ' 0 (0 : Fin 2)).trans ?_
  exact (show ∀ a c : Bool, positiveBit ((bigon a c).oddOver (0 : Fin 2))
      ((bigon a c).start (Sum.inr ⟨(0 : Fin 2), 0⟩))
      ((bigon a c).start (Sum.inr ⟨(0 : Fin 2), 1⟩)) = decide (a = c) by decide +kernel) a c

/-- **Each entry of the move of the codes** is, between the renumberings, an entry of the second
move inside the diagram, when against the directions it is one for `a ≠ c` and minus one for
`a = c` times its surface. -/
theorem exists_isActEntry_of_isBigonEntry {y}
    (hy : IsBigonEntry R ω (D.bigonTwoData T J ν hJ J' ν' hJ')
      ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
      (bigonStates D T J ν hJ J' ν' hJ' t) y)
    (hsign : BigonAgree T s t → IsDisorientedAt (D.bigonCode T J ν hJ J' ν' hJ')
        (bigonStates D T J ν hJ J' ν' hJ' t) (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA →
      ∀ mate, ∀ hm : Canon.ClarkMorrisonWalker.IsSeamPairing
          (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
            ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
          (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonCode T J ν hJ J' ν' hJ')
            (bigonStates D T J ν hJ J' ν' hJ' t)) mate,
        IsVerticalOn (D.bigonTwoData T J ν hJ J' ν' hJ').old Set.univ mate →
        IsBigonCap (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA
          (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB mate →
        y = (if a = c then -1 else 1 : R) •
          stateHom R ω hm (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ'))) :
    ∃ x, IsActEntry D T J ν hJ J' ν' hJ' (BigonAllowed (R := R) a c) s t x ∧
      recordHom R ω (D.flatComposite T J ν hJ) (D.bigonComposite T J' ν' hJ') s t x =
        dressedBigonEntry D T J ν hJ J' ν' hJ' s t y := by
  unfold IsBigonEntry at hy
  by_cases h : BigonAgree T s t
  · rw [if_pos ((bigonStates_iff D T J ν hJ J' ν' hJ' s t).2 h)] at hy
    obtain ⟨u, -, mate, hm, hv, hc, hone, rfl⟩ := hy
    have hp := Diagram.PD.isSeamPairing_of_codeMate _ _
      (isSeamPairing_bigonCodeMate D T J ν hJ J' ν' hJ' h hm hv hc)
    have hiff := isDisorientedAt_crossingA_iff D J ν hJ J' ν' hJ' h.2
    obtain ⟨k, hk, e⟩ : ∃ k, k = bigonCoeff R a c (holeState (bigon a c) T t) ∧
        u • stateHom R ω hm (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ')) =
          k • stateHom R ω hm (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ')) := by
      refine ⟨_, rfl, ?_⟩
      rw [bigonCoeff_of_mixed a c h.2]
      by_cases ho : ∀ i, holeState (bigon a c) T t i = decide ((bigon a c).sign i ≠ 1)
      · rw [if_pos ho, hone (hiff.1 ho)]
      · rw [if_neg ho]
        exact hsign h (not_not.1 (mt hiff.2 ho)) mate hm hv hc
    exact ⟨_, .inl ⟨h.1, k, _, _, ⟨h.2, hk, rfl, rfl⟩, hp, rfl⟩,
      (recordHom_bigonSurface D T J ν hJ J' ν' hJ' h hm hv hc k hp).trans
        (congrArg (dressedBigonEntry D T J ν hJ J' ν' hJ' s t) e.symm)⟩
  · rw [if_neg (mt (bigonStates_iff D T J ν hJ J' ν' hJ' s t).1 h)] at hy
    subst hy
    refine ⟨0, .inr ⟨fun ha k mate join hk => h ⟨ha, hk.1⟩, rfl⟩, (map_zero _).trans ?_⟩
    rw [dressedBigonEntry, Limits.zero_comp, Limits.comp_zero,
      Canon.ClarkMorrisonWalker.dottedMap_zero]

/-- **Each entry of a second move inside the diagram** is, between the renumberings, an entry of
the move of the codes. -/
theorem exists_isBigonEntry_of_isActEntry
    {x : stateObject R ω (D.flatComposite T J ν hJ) s ⟶
      stateObject R ω (D.bigonComposite T J' ν' hJ') t}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' (BigonAllowed a c) s t x) :
    ∃ y, IsBigonEntry R ω (D.bigonTwoData T J ν hJ J' ν' hJ')
        ((D.flatComposite T J ν hJ).toCode.1.stateFinset s)
        (bigonStates D T J ν hJ J' ν' hJ' t) y ∧
      recordHom R ω (D.flatComposite T J ν hJ) (D.bigonComposite T J' ν' hJ') s t x =
        dressedBigonEntry D T J ν hJ J' ν' hJ' s t y := by
  rcases hx with ⟨hout, k, mate, join, ⟨hw, hk, rfl, rfl⟩, hp, rfl⟩ | ⟨hno, rfl⟩
  · have h : BigonAgree T s t := ⟨hout, hw⟩
    set e := bigonMarks D T J ν hJ J' ν' hJ' s t
    set mate' := fun z => e.symm (bigonCodeMate D T J ν hJ J' ν' hJ' s t (e z))
    have hm : Canon.ClarkMorrisonWalker.IsSeamPairing
        (S := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
          ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
        (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonCode T J ν hJ J' ν' hJ')
          (bigonStates D T J ν hJ J' ν' hJ' t)) mate' :=
      (Diagram.PD.isSeamPairing_codeMate ((D.flatComposite T J ν hJ).toCode.1.mem_stateFinset s)
        ((D.bigonComposite T J' ν' hJ').toCode.1.mem_stateFinset t) hp).conj
        (S' := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.flatComposite T J ν hJ).linkCode
          ((D.flatComposite T J ν hJ).toCode.1.stateFinset s))
        (T' := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.bigonCode T J ν hJ J' ν' hJ')
          (bigonStates D T J ν hJ J' ν' hJ' t))
        e.symm
        (fun z => by
          obtain ⟨z, rfl⟩ := e.surjective z
          refine (congrArg _ (e.symm_apply_apply z)).trans ?_
          rcases z with n | n <;> rfl)
        fun z => congrArg (fun w => e.symm (bigonCodeMate D T J ν hJ J' ν' hJ' s t w))
          (e.apply_symm_apply z)
    have hv : IsVerticalOn (D.bigonTwoData T J ν hJ J' ν' hJ').old Set.univ mate' := fun n _ => by
      obtain ⟨n', h', hk', h₂⟩ := exists_bigonCodeMate_old D T J ν hJ J' ν' hJ' h n
      exact ⟨n', (congrArg e.symm h').trans (e.symm_apply_apply _), hk', h₂⟩
    have hc : IsBigonCap (D.bigonTwoData T J ν hJ J' ν' hJ').crossingA
        (D.bigonTwoData T J ν hJ J' ν' hJ').crossingB mate' := fun n n' hn hn' h₂ => by
      obtain ⟨n₁, h', hk', h₁⟩ := exists_bigonCodeMate_corner D T J ν hJ J' ν' hJ' h n (i := 0)
        (hn.trans (D.bigonLast_corner T J ν hJ J' ν' hJ' 0).symm)
      obtain rfl : n₁ = n' := Prod.ext (Subtype.ext (hk'.trans
        ((D.bigonLast_corner T J ν hJ J' ν' hJ' 1).trans hn'.symm))) (h₁.trans h₂.symm)
      exact (congrArg e.symm h').trans (e.symm_apply_apply _)
    refine ⟨k • stateHom R ω hm (bigonJoin (D.bigonTwoData T J ν hJ J' ν' hJ')), ?_,
      recordHom_bigonSurface D T J ν hJ J' ν' hJ' h hm hv hc k hp⟩
    unfold IsBigonEntry
    rw [if_pos ((bigonStates_iff D T J ν hJ J' ν' hJ' s t).2 h)]
    refine ⟨k, hk ▸ ?_, mate', hm, hv, hc, fun hA => hk.trans ((bigonCoeff_of_mixed a c h.2).trans
      (if_pos ((isDisorientedAt_crossingA_iff D J ν hJ J' ν' hJ' h.2).2 hA))), rfl⟩
    rw [bigonCoeff_of_mixed a c h.2]
    split_ifs
    exacts [isUnit_one, isUnit_one.neg, isUnit_one]
  · have hb : ¬BigonAgree T s t := fun h => hno h.1 _
      (Sum.map id fun x => (Fin.rev x.1, !x.2)) (fun _ _ => False) ⟨h.2, rfl, rfl, rfl⟩
    refine ⟨0, ?_, (map_zero _).trans ?_⟩
    · unfold IsBigonEntry
      rw [if_neg (mt (bigonStates_iff D T J ν hJ J' ν' hJ' s t).1 hb)]
    · rw [dressedBigonEntry, Limits.zero_comp, Limits.comp_zero,
        Canon.ClarkMorrisonWalker.dottedMap_zero]

end ClarkMorrisonWalker
