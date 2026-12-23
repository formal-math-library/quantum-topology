/-
The entries of a first move inside a diagram, in both forms.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedSurfaces
import Canon.Bridge.Proofs.ClarkMorrisonWalker.JoinClasses
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseEntries
import Canon.Lemmas.ClarkMorrisonWalker.KinkSplit

/-!
# The entries of a first move on the codes

An entry of a first move inside a diagram is, read on the codes with fixed slots, the entry of a
first move of the codes between the entries of the two renumberings.

## Main results

* `ClarkMorrisonWalker.recordHom_of_isActEntry_kink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory
open BarNatan.OrientedTangleDiagram (kink strand)
open Canon.ClarkMorrisonWalker (EndPoint IsDisorientedAt IsKinkEntry IsVerticalOn StateHom
  StateMark copyMark dottedMap pointEquiv stateHom)
open Canon.LinkHomology (MarkedPoint)
open Canon.LinkHomology.MovieStep (disorientedRelabelEntry)

/-- A map that keeps the order on a set reverses no pair in it. -/
theorem inversionsOn_eq_zero {m n : ℕ} (e : Fin m → Fin n) (S : Finset (Fin m))
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → e x < e y) : Canon.LinkHomology.inversionsOn e S = 0 :=
  Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg fun hxy =>
    hxy.2.asymm (h x hx y hy hxy.1)

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')
  (s : (D.composite (withActive (strand a) T) J ν hJ).State)
  (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State)

/-- A crossing outside the hole of the composite with the curl is a kept one. -/
theorem outsideIndex_kink (j : Fin d) (c : Fin (T j).numCrossings) :
    D.keptKinkCrossing T J ν hJ J' ν' hJ' (outsideIndex D T J ν hJ j c) =
      outsideIndex D T J' ν' hJ' j c :=
  D.crossIncl_succ (kinkRetraction b a) T J ν hJ J' ν' hJ' j c

/-- The states that a first move allows are those that agree outside and cut off the loop. -/
theorem kinkAgree_iff :
    D.KinkAgree T J ν hJ J' ν' hJ' s t ↔ AgreesOutside (strand a) (kink b a) T s t ∧
      ∀ c, holeState (kink b a) T t c = decide ((kink b a).sign c ≠ 1) := by
  have hsign : decide ((kink b a).sign (0 : Fin 1) ≠ 1) = b :=
    (show ∀ b a : Bool, decide ((kink b a).sign (0 : Fin 1) ≠ 1) = b by decide +kernel) b a
  constructor
  · rintro ⟨hout, hb⟩
    refine ⟨fun ⟨j, c⟩ => ?_, fun c => ?_⟩
    · have h := hout (outsideIndex D T J ν hJ j c)
      rw [outsideIndex_kink] at h
      exact h.symm
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
      exact hb.trans hsign.symm
  · rintro ⟨hout, hb⟩
    refine ⟨fun k => ?_, (hb (0 : Fin 1)).trans hsign⟩
    obtain ⟨j, c, rfl⟩ := D.exists_succ_eq (kinkRetraction b a) T J ν hJ k
    erw [outsideIndex_kink]
    exact (hout ⟨j, c⟩).symm

/-- The state of the composite with the curl on the renumbered code. -/
abbrev kinkStates : Finset (Fin (D.kinkCode T J ν hJ J' ν' hJ').numCrossings) :=
  ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t).image
    (D.kinkOrder T J ν hJ J' ν' hJ').symm

/-- The copy of the state before the move. -/
abbrev strandStates : Finset (Fin (D.composite (withActive (strand a) T) J ν hJ).numCrossings) :=
  ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s).image
    (D.circleRelabelling T J ν hJ J' ν' hJ').crossing

theorem mem_kinkStates_iff (k : Fin (D.kinkCode T J ν hJ J' ν' hJ').numCrossings) :
    k ∈ kinkStates D T J ν hJ J' ν' hJ' t ↔ t (D.kinkOrder T J ν hJ J' ν' hJ' k) = true := by
  refine Iff.trans ?_ ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.mem_stateFinset
    t _)
  rw [Finset.mem_image]
  exact ⟨fun ⟨_, hc, e⟩ => (Equiv.symm_apply_eq _).1 e ▸ hc,
    fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩⟩

theorem mem_strandStates_iff
    (c : Fin (D.composite (withActive (strand a) T) J ν hJ).numCrossings) :
    c ∈ strandStates D T J ν hJ J' ν' hJ' s ↔ s c = true := by
  refine Iff.trans ?_ ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.mem_stateFinset s c)
  rw [Finset.mem_image]
  exact ⟨fun ⟨_, hc, e⟩ => e ▸ hc, fun h => ⟨_, h, rfl⟩⟩

theorem isPositive_kinkData_crossing :
    (D.kinkCode T J ν hJ J' ν' hJ').isPositive (D.kinkData T J ν hJ J' ν' hJ').crossing = !b :=
  (congrArg (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode.isPositive
    (D.kinkOrder_last T J ν hJ J' ν' hJ')).trans (D.isPositive_kinkCrossing T J' ν' hJ')

/-- The move of the codes goes into the renumbered state exactly from the states it allows. -/
theorem kinkStates_eq_iff :
    kinkStates D T J ν hJ J' ν' hJ' t =
      (if (D.kinkCode T J ν hJ J' ν' hJ').isPositive
          (D.kinkData T J ν hJ J' ν' hJ').crossing = true
        then (strandStates D T J ν hJ J' ν' hJ' s).image (D.kinkData T J ν hJ J' ν' hJ').old
        else insert (D.kinkData T J ν hJ J' ν' hJ').crossing
          ((strandStates D T J ν hJ J' ν' hJ' s).image (D.kinkData T J ν hJ J' ν' hJ').old)) ↔
      D.KinkAgree T J ν hJ J' ν' hJ' s t := by
  set K := D.kinkData T J ν hJ J' ν' hJ'
  set S := (strandStates D T J ν hJ J' ν' hJ' s).image K.old
  have hne : ∀ c, K.old c ≠ K.crossing := fun c h =>
    (Fin.castSucc_lt_last c).ne (Fin.cast_injective _ h)
  have hold : ∀ c, K.old c ∈ S ↔ s c = true := fun c =>
    (Function.Injective.mem_finset_image fun x y h =>
      Fin.castSucc_injective _ (Fin.cast_injective _ h)).trans
      (mem_strandStates_iff D T J ν hJ J' ν' hJ' s c)
  have hnew : K.crossing ∉ S := fun h => by
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
    exact hne c hc
  have hk : ∀ c, (K.old c ∈ kinkStates D T J ν hJ J' ν' hJ' t ↔
      t (D.keptKinkCrossing T J ν hJ J' ν' hJ' c) = true) := fun c =>
    (mem_kinkStates_iff D T J ν hJ J' ν' hJ' t _).trans
      (by erw [D.kinkOrder_castSucc T J ν hJ J' ν' hJ' c])
  have hl : (K.crossing ∈ kinkStates D T J ν hJ J' ν' hJ' t ↔
      t (D.kinkCrossing T J' ν' hJ') = true) :=
    (mem_kinkStates_iff D T J ν hJ J' ν' hJ' t _).trans
      (by erw [D.kinkOrder_last T J ν hJ J' ν' hJ'])
  rw [isPositive_kinkData_crossing]
  constructor
  · intro h
    constructor
    · intro c
      have e := hk c
      rw [h] at e
      refine Bool.eq_iff_iff.2 (e.symm.trans (Iff.trans ?_ (hold c)))
      cases b <;> simp [hne]
    · rw [h] at hl
      refine Bool.eq_iff_iff.2 (hl.symm.trans ?_)
      cases b <;> simp [hnew]
  · rintro ⟨hs, hb⟩
    ext k
    obtain ⟨c, rfl⟩ | rfl : (∃ c, K.old c = k) ∨ k = K.crossing := by
      induction k using Fin.lastCases with
      | last => exact .inr rfl
      | cast c => exact .inl ⟨c, rfl⟩
    · rw [hk c, hs c]
      refine (hold c).symm.trans ?_
      cases b <;> simp [hne]
    · rw [hl, hb]
      cases b <;> simp [hnew]

variable {s t}

/-- The crossing of the curl follows the directions in such a state. -/
theorem not_isDisorientedAt_kink (h : D.KinkAgree T J ν hJ J' ν' hJ' s t) :
    ¬IsDisorientedAt (D.composite (withActive (kink b a) T) J' ν' hJ').linkCode
      ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t)
      (D.kinkCrossing T J' ν' hJ') := by
  rw [IsDisorientedAt]
  have e : decide (D.kinkCrossing T J' ν' hJ' ∈
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t) = b := by
    refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ?_)
    rw [Diagram.PD.mem_stateFinset]
    exact iff_of_eq (congrArg (· = true) h.2)
  intro h'
  have := e.symm.trans (h'.trans (D.isPositive_kinkCrossing T J' ν' hJ'))
  exact Bool.not_ne_self b this.symm

/-- Only old crossings are disoriented in such a state of the renumbered code. -/
theorem exists_old_eq (h : D.KinkAgree T J ν hJ J' ν' hJ' s t)
    (k : {k // IsDisorientedAt (D.kinkCode T J ν hJ J' ν' hJ')
      (kinkStates D T J ν hJ J' ν' hJ' t) k}) :
    ∃ c, (D.kinkData T J ν hJ J' ν' hJ').old c = k.1 := by
  obtain ⟨k, hk⟩ := k
  induction k using Fin.lastCases with
  | last =>
    refine absurd ((Canon.ClarkMorrisonWalker.isDisorientedAt_crossing
      (D.orderBack T J ν hJ J' ν' hJ') (fun c => ?_) (Fin.last _)).2 hk)
      (fun h' => not_isDisorientedAt_kink D T J ν hJ J' ν' hJ' h
        (D.kinkOrder_last T J ν hJ J' ν' hJ' ▸ h'))
    exact ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.mem_stateFinset t _).trans
      (mem_kinkStates_iff D T J ν hJ J' ν' hJ' t c).symm
  | cast c => exact ⟨c, rfl⟩

/-- The renumbering of the curl puts no two disoriented crossings out of order. -/
theorem relabelSign_orderBack (h : D.KinkAgree T J ν hJ J' ν' hJ' s t) :
    Canon.LinkHomology.MovieStep.relabelSign (D.orderBack T J ν hJ J' ν' hJ').crossing
      (kinkStates D T J ν hJ J' ν' hJ' t) = 1 := by
  rw [Canon.LinkHomology.MovieStep.relabelSign, inversionsOn_eq_zero, pow_zero]
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := exists_old_eq D T J ν hJ J' ν' hJ' h ⟨x, (Finset.mem_filter.1 hx).2⟩
  obtain ⟨j, rfl⟩ := exists_old_eq D T J ν hJ J' ν' hJ' h ⟨y, (Finset.mem_filter.1 hy).2⟩
  show D.kinkOrder T J ν hJ J' ν' hJ' i.castSucc < D.kinkOrder T J ν hJ J' ν' hJ' j.castSucc
  rw [D.kinkOrder_castSucc, D.kinkOrder_castSucc]
  exact (D.strictMono_crossIncl (kinkRetraction b a) T J ν hJ J' ν' hJ')
    (Fin.castSucc_lt_castSucc_iff.1 hxy)

section Seams

variable (h : D.KinkAgree T J ν hJ J' ν' hJ' s t)
  {mate : StateMark (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (strandStates D T J ν hJ J' ν' hJ' s) ⊕
      StateMark (D.kinkCode T J ν hJ J' ν' hJ') (kinkStates D T J ν hJ J' ν' hJ' t) →
    StateMark (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (strandStates D T J ν hJ J' ν' hJ' s) ⊕
      StateMark (D.kinkCode T J ν hJ J' ν' hJ') (kinkStates D T J ν hJ J' ν' hJ' t)}
  (hm : Canon.ClarkMorrisonWalker.IsSeamPairing
    (S := Canon.ClarkMorrisonWalker.disorientedSmoothing
      (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (strandStates D T J ν hJ J' ν' hJ' s))
    (T := Canon.ClarkMorrisonWalker.disorientedSmoothing (D.kinkCode T J ν hJ J' ν' hJ')
      (kinkStates D T J ν hJ J' ν' hJ' t)) mate)
  (hv : IsVerticalOn (D.kinkData T J ν hJ J' ν' hJ').old Set.univ mate)
  (hp : IsSeamPairing (Diagram.PD.stateMate
    (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))))

include h hm hv hp

/-- **The seams of the two forms are the same.** -/
theorem codeMate_kink (hB) (hC) (z) :
    Diagram.PD.codeMate ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.mem_stateFinset s)
        ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.mem_stateFinset t)
        (actMate D T J ν hJ J' ν' hJ' id)
        (Sum.map (copyMark (D.circleRelabelling T J ν hJ J' ν' hJ')
            (B := (D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s) hB).symm
          (copyMark (D.orderBack T J ν hJ J' ν' hJ') hC) z) =
      Sum.map (copyMark (D.circleRelabelling T J ν hJ J' ν' hJ') hB).symm
        (copyMark (D.orderBack T J ν hJ J' ν' hJ') hC) (mate z) := by
  have hout : D.AgreeOutside T J ν hJ J' ν' hJ' s t :=
    D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h
  set g := Diagram.PD.codeMate
    ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.mem_stateFinset s)
    ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.mem_stateFinset t)
    (actMate D T J ν hJ J' ν' hJ' id)
  set e := Sum.map (copyMark (D.circleRelabelling T J ν hJ J' ν' hJ')
    (B := (D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s) hB).symm
    (copyMark (D.orderBack T J ν hJ J' ν' hJ') hC)
  have hlow : ∀ n, g (e (Sum.inl n)) = e (mate (Sum.inl n)) := by
    intro n
    obtain ⟨n', hn', hk, hn₂⟩ := hv n trivial
    obtain ⟨j, c, hc⟩ := D.exists_succ_eq (kinkRetraction b a) T J ν hJ n.1.1
    obtain ⟨m', hm', hmk, hm₂⟩ := exists_codeMate_outside D T J ν hJ J' ν' hJ' hout id
      (n := (copyMark (D.circleRelabelling T J ν hJ J' ν' hJ')
        (B := (D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s) hB).symm n)
      (j := j) (c := c) hc.symm
    rw [hn']
    refine hm'.trans (congrArg Sum.inr (Prod.ext (Subtype.ext ?_) ?_))
    · refine hmk.trans ?_
      show _ = D.kinkOrder T J ν hJ J' ν' hJ' n'.1.1
      rw [hk]
      refine Eq.trans ?_ (D.kinkOrder_castSucc T J ν hJ J' ν' hJ' n.1.1).symm
      exact (outsideIndex_kink D T J ν hJ J' ν' hJ' j c).symm.trans (congrArg _ hc)
    · exact hm₂.trans hn₂.symm
  rcases z with n | n
  · exact hlow n
  obtain ⟨c, hc⟩ := exists_old_eq D T J ν hJ J' ν' hJ' h n.1
  have hcd : IsDisorientedAt (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (strandStates D T J ν hJ J' ν' hJ' s) c := by
    have hn := n.1.2
    rw [← hc] at hn
    unfold IsDisorientedAt at hn ⊢
    rw [(D.kinkData T J ν hJ J' ν' hJ').isPositive_eq c]
    refine Eq.trans ?_ hn
    refine decide_eq_decide.2 ?_
    rw [mem_strandStates_iff, mem_kinkStates_iff]
    erw [D.kinkOrder_castSucc T J ν hJ J' ν' hJ' c, h.1 c]
  obtain ⟨n', hn', hk, hn₂⟩ := hv (⟨c, hcd⟩, n.2) trivial
  obtain rfl : n' = n := Prod.ext (Subtype.ext (hk.trans hc)) hn₂
  rw [← hn', hm.1, ← hlow]
  exact (Diagram.PD.isSeamPairing_codeMate _ _ hp).1 _

end Seams

/-- The joins of the codes, read at the outer codes. -/
theorem kinkLink_iff (p q : EndPoint (D.composite (withActive (strand a) T) J ν hJ).linkCode
      (D.kinkCode T J ν hJ J' ν' hJ')) :
    kinkLink D T J ν hJ J' ν' hJ'
        (Sum.map (pointEquiv (D.circleRelabelling T J ν hJ J' ν' hJ')).symm
          (pointEquiv (D.orderBack T J ν hJ J' ν' hJ')) p)
        (Sum.map (pointEquiv (D.circleRelabelling T J ν hJ J' ν' hJ')).symm
          (pointEquiv (D.orderBack T J ν hJ J' ν' hJ')) q) ↔
      Canon.ClarkMorrisonWalker.alongMap (Canon.LinkHomology.mapPoint
          (D.kinkData T J ν hJ J' ν' hJ').old
          (Canon.LinkHomology.kinkPoint (D.kinkData T J ν hJ J' ν' hJ').crossing
            (D.kinkData T J ν hJ J' ν' hJ').s)) p q ∨
        ((D.kinkCode T J ν hJ J' ν' hJ').isPositive
            (D.kinkData T J ν hJ J' ν' hJ').crossing = true ∧
          p = Sum.inr (Sum.inl ((D.kinkData T J ν hJ J' ν' hJ').crossing,
            (D.kinkData T J ν hJ J' ν' hJ').s)) ∧
          q = Sum.inr (Sum.inl ((D.kinkCode T J ν hJ J' ν' hJ').opposite
            ((D.kinkData T J ν hJ J' ν' hJ').crossing,
              (D.kinkData T J ν hJ J' ν' hJ').s)))) := by
  set α := pointEquiv (D.circleRelabelling T J ν hJ J' ν' hJ')
  set β := pointEquiv (D.orderBack T J ν hJ J' ν' hJ')
  have e : ∀ x, D.kinkImage T J ν hJ J' ν' hJ' x = β (Canon.LinkHomology.mapPoint
      (D.kinkData T J ν hJ J' ν' hJ').old
      (Canon.LinkHomology.kinkPoint (D.kinkData T J ν hJ J' ν' hJ').crossing
        (D.kinkData T J ν hJ J' ν' hJ').s) (α x)) := fun x => by
    rw [show α x = _ from Canon.ClarkMorrisonWalker.pointEquiv_apply _ _,
      show ∀ y, β y = _ from Canon.ClarkMorrisonWalker.pointEquiv_apply _]
    rfl
  have h₁ : β (Sum.inl ((D.kinkData T J ν hJ J' ν' hJ').crossing,
      (D.kinkData T J ν hJ J' ν' hJ').s)) = Sum.inl ((D.composite (withActive (kink b a) T)
        J' ν' hJ').dartSlot (D.kinkCrossing T J' ν' hJ') 1) :=
    (Canon.ClarkMorrisonWalker.pointEquiv_apply _ _).trans (D.point_loopPoint T J ν hJ J' ν' hJ')
  have h₃ : β (Sum.inl ((D.kinkCode T J ν hJ J' ν' hJ').opposite
      ((D.kinkData T J ν hJ J' ν' hJ').crossing, (D.kinkData T J ν hJ J' ν' hJ').s))) =
      Sum.inl ((D.composite (withActive (kink b a) T) J' ν' hJ').dartSlot
        (D.kinkCrossing T J' ν' hJ') 3) :=
    (Canon.ClarkMorrisonWalker.pointEquiv_apply _ _).trans (D.point_strandPoint T J ν hJ J' ν' hJ')
  have hsum : Function.Injective (Sum.map α.symm β) := α.symm.injective.sumMap β.injective
  refine or_congr ⟨?_, ?_⟩ (and_congr ?_ (and_congr ?_ ?_))
  · rintro ⟨x, hp, hq⟩
    refine ⟨α x, hsum (hp.trans ?_), hsum (hq.trans ?_)⟩
    · exact congrArg Sum.inl (α.symm_apply_apply x).symm
    · exact congrArg Sum.inr (e x)
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨α.symm x, rfl, congrArg Sum.inr (by rw [e, α.apply_symm_apply])⟩
  · rw [isPositive_kinkData_crossing]
    cases b <;> simp
  · exact ⟨fun hp => hsum (hp.trans (congrArg Sum.inr h₁).symm),
      fun hp => hp ▸ congrArg Sum.inr h₁⟩
  · exact ⟨fun hq => hsum (hq.trans (congrArg Sum.inr h₃).symm),
      fun hq => hq ▸ congrArg Sum.inr h₃⟩

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **An entry of a first move inside a diagram** is, on the codes, the entry of the first move of
the codes between those of the renumberings. -/
theorem recordHom_of_isActEntry_kink
    {x : stateObject R ω (D.composite (withActive (strand a) T) J ν hJ) s ⟶
      stateObject R ω (D.composite (withActive (kink b a) T) J' ν' hJ') t}
    (hx : IsActEntry D T J ν hJ J' ν' hJ' (KinkAllowed b a) s t x)
    {y : StateHom (D := (D.composite (withActive (strand a) T) J ν hJ).linkCode)
      (D' := D.kinkCode T J ν hJ J' ν' hJ') R ω (strandStates D T J ν hJ J' ν' hJ' s)
      (kinkStates D T J ν hJ J' ν' hJ' t)}
    (hy : IsKinkEntry R ω (D.kinkData T J ν hJ J' ν' hJ')
      (strandStates D T J ν hJ J' ν' hJ' s) (kinkStates D T J ν hJ J' ν' hJ' t) y) :
    recordHom R ω _ _ s t x = dottedMap
      (disorientedRelabelEntry R ω (D.circleRelabelling T J ν hJ J' ν' hJ')
          ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s)
          (strandStates D T J ν hJ J' ν' hJ' s) ≫ y ≫
        disorientedRelabelEntry R ω (D.orderBack T J ν hJ J' ν' hJ')
          (kinkStates D T J ν hJ J' ν' hJ' t)
          ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t)) := by
  unfold IsKinkEntry at hy
  rcases hx with ⟨hout, k, mate, join, ⟨hw, rfl, rfl, rfl⟩, hp, rfl⟩ | ⟨hno, rfl⟩
  · have h := (kinkAgree_iff D T J ν hJ J' ν' hJ' s t).2 ⟨hout, hw⟩
    rw [if_pos ((kinkStates_eq_iff D T J ν hJ J' ν' hJ' s t).2 h)] at hy
    obtain ⟨mate', hm, hv, rfl⟩ := hy
    have hcode := Diagram.PD.isSeamPairing_codeMate
      ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.mem_stateFinset s)
      ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.mem_stateFinset t)
      (mate := actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t)) hp
    have himg : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.stateFinset t =
        (kinkStates D T J ν hJ J' ν' hJ' t).image
        (D.orderBack T J ν hJ J' ν' hJ').crossing := by
      refine ((Finset.image_image ..).trans ((Finset.image_congr fun x _ => ?_).trans
        Finset.image_id)).symm
      exact Equiv.apply_symm_apply _ x
    have hd := not_isDisorientedAt_kink D T J ν hJ J' ν' hJ' h
    have hj := fun p q => (kinkLink_iff D T J ν hJ J' ν' hJ' p q)
    have hval := Canon.ClarkMorrisonWalker.relabelEntry_comp_smul_comp (R := R) (ω := ω)
      (D.circleRelabelling T J ν hJ J' ν' hJ') (D.orderBack T J ν hJ J' ν' hJ') rfl himg 1
      hcode hm (codeMate_kink D T J ν hJ J' ν' hJ' h hm hv hp _ _) hj
    rw [one_smul] at hval
    rw [hval, relabelSign_orderBack D T J ν hJ J' ν' hJ' h,
      show Canon.LinkHomology.MovieStep.relabelSign
          (D.circleRelabelling T J ν hJ J' ν' hJ').crossing
        ((D.composite (withActive (strand a) T) J ν hJ).toCode.1.stateFinset s) = 1 by
          rw [Canon.LinkHomology.MovieStep.relabelSign, inversionsOn_eq_zero, pow_zero]
          exact fun x _ y _ hxy => hxy]
    simp only [Int.cast_one, one_mul, one_smul]
    refine (homEquivOfRelabellings_ofSurface _ _ _).trans (congrArg otherClass (Quotient.sound ?_))
    refine (congrArg _ ?_).mp (Diagram.PD.toOther_stateSurface_isHomeomorphic _ _ _ hp)
    exact Canon.ClarkMorrisonWalker.stateSurface_congr_regionPoints hcode
      (fun p q hpq => regionPoints_of_actJoin_kink D T J ν hJ J' ν' hJ' hd hpq)
      fun p q hpq => regionPoints_of_kinkLink D T J ν hJ J' ν' hJ' hd hpq
  · rw [if_neg fun e => ?_] at hy
    · subst hy
      rw [Limits.zero_comp, Limits.comp_zero, Canon.ClarkMorrisonWalker.dottedMap_zero]
      exact map_zero _
    · obtain ⟨hout, hw⟩ := (kinkAgree_iff D T J ν hJ J' ν' hJ' s t).1
        ((kinkStates_eq_iff D T J ν hJ J' ν' hJ' s t).1 e)
      exact hno hout 1 id _ ⟨hw, rfl, rfl, rfl⟩

end ClarkMorrisonWalker
