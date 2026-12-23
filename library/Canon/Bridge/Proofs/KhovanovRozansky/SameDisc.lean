import Canon.Bridge.Proofs.KhovanovRozansky.ReidemeisterInside

/-!
# Other marks on the disc of a move

A matching with the crossings outside of one that a Reidemeister move makes, with marks at the
places that the latter matches and as many marks and arcs inside, is made by the move too, as
soon as its boundary is distinct and it matches the marks at the slots as the latter does.

## Main definitions

* `DiagramMatching.SharesDisc`: the same disc, whatever the marks.

## Main results

* `DiagramMatching.IsPrescribed.of_sharesDisc`, `DiagramMatching.IsMove.of_sharesDisc`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching

variable {D D' : LinkDiagram}

/-- The two matchings have one disc: the same crossings outside, matched marks at the same places,
slots that leave alike matched alike, and as many marks and arcs inside. -/
structure SharesDisc (L' L : DiagramMatching D D') : Prop where
  crossings : ∀ c c', c' ∈ L'.crossings c ↔ c' ∈ L.crossings c
  places : ∀ v v', v' ∈ L'.marks v → ∃ w w', w' ∈ L.marks w ∧
    L.marking.toMark w = L'.marking.toMark v ∧ L.marking'.toMark w' = L'.marking'.toMark v'
  slots : ∀ x x', D.isOutgoing x = D'.isOutgoing x' → ∀ w w',
    L.marking.slotVariable x = X w → L.marking'.slotVariable x' = X w' → w' ∈ L.marks w →
    ∀ v v', L'.marking.slotVariable x = X v → L'.marking'.slotVariable x' = X v' → v' ∈ L'.marks v
  marks_card : Nat.card {v // L'.marks v = none} = Nat.card {v // L.marks v = none}
  marks_card' : Nat.card {v // L'.marks.symm v = none} = Nat.card {v // L.marks.symm v = none}
  arcs_card : Nat.card {j // L'.arcs j = none} = Nat.card {j // L.arcs j = none}
  arcs_card' : Nat.card {j // L'.arcs.symm j = none} = Nat.card {j // L.arcs.symm j = none}
  boundary : L'.HasDistinctBoundary
  boundary' : L'.symm.HasDistinctBoundary

/-- Sharing a disc survives reversing both matchings, which exchanges their roles. -/
theorem SharesDisc.symm {L' L : DiagramMatching D D'} (h : L'.SharesDisc L) :
    L'.symm.SharesDisc L.symm where
  crossings c c' := by
    show c' ∈ L'.crossings.symm c ↔ c' ∈ L.crossings.symm c
    rw [PEquiv.mem_iff_mem, PEquiv.mem_iff_mem]
    exact h.crossings c' c
  places v v' hv := by
    obtain ⟨w, w', hw, e, e'⟩ := h.places v' v ((PEquiv.mem_iff_mem L'.marks).1 hv)
    exact ⟨w', w, (PEquiv.mem_iff_mem L.marks).2 hw, e', e⟩
  slots x x' he w w' hw hw' hm v v' hv hv' := (PEquiv.mem_iff_mem L'.marks).2
    (h.slots x' x he.symm w' w hw' hw ((PEquiv.mem_iff_mem L.marks).1 hm) v' v hv' hv)
  marks_card := h.marks_card'
  marks_card' := by
    show Nat.card {v // L'.marks.symm.symm v = none} = Nat.card {v // L.marks.symm.symm v = none}
    simpa only [PEquiv.symm_symm] using h.marks_card
  arcs_card := h.arcs_card'
  arcs_card' := by
    show Nat.card {v // L'.arcs.symm.symm v = none} = Nat.card {v // L.arcs.symm.symm v = none}
    simpa only [PEquiv.symm_symm] using h.arcs_card
  boundary := h.boundary'
  boundary' := h.boundary

variable {L L' : DiagramMatching D D'}

/-- The marks inside are those on the sides, one on each. -/
theorem SharesDisc.marks_eq_none (h : L'.SharesDisc L) {P : Mark D → Prop}
    (hL : ∀ w, L.marks w = none ↔ P (L.marking.toMark w))
    (hone : ∀ w w', P (L.marking.toMark w) → L.marking.toMark w = L.marking.toMark w' → w = w') :
    (∀ v, L'.marks v = none ↔ P (L'.marking.toMark v)) ∧
      ∀ v v', P (L'.marking.toMark v) → L'.marking.toMark v = L'.marking.toMark v' → v = v' := by
  have hnone : ∀ v, P (L'.marking.toMark v) → L'.marks v = none := fun v hv => by
    by_contra hn
    obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨w, w', hw, e, -⟩ := h.places v v' hv'
    rw [(hL w).2 (e ▸ hv)] at hw
    cases hw
  let f : {w // L.marks w = none} → {v // L'.marks v = none} := fun w =>
    ⟨L'.marking.firstMark L'.circleMarks_pos (L.marking.toMark w.1), hnone _ (by
      rw [LinkMarking.toMark_firstMark]; exact (hL w.1).1 w.2)⟩
  have hinj : Function.Injective f := fun w w' e => Subtype.ext (hone _ _ ((hL w.1).1 w.2) (by
    simpa [f, LinkMarking.toMark_firstMark] using
      congrArg (fun v => L'.marking.toMark v.1) e))
  have hsurj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).2 ⟨hinj, h.marks_card.symm⟩).2
  have hfirst : ∀ v, L'.marks v = none →
      P (L'.marking.toMark v) ∧
        v = L'.marking.firstMark L'.circleMarks_pos (L'.marking.toMark v) := by
    intro v hv
    obtain ⟨w, hw⟩ := hsurj ⟨v, hv⟩
    obtain rfl := congrArg Subtype.val hw
    simp only [f, LinkMarking.toMark_firstMark, and_true]
    exact (hL w.1).1 w.2
  exact ⟨fun v => ⟨fun hv => (hfirst v hv).1, hnone v⟩, fun v v' hv e =>
    ((hfirst v (hnone v hv)).2.trans (congrArg _ e)).trans
      (hfirst v' (hnone v' (e ▸ hv))).2.symm⟩

/-- A matching with the disc of a prescribed one is prescribed alike. -/
theorem IsPrescribed.of_sharesDisc {S₀ : Finset (Fin D.numCrossings)}
    {old : Fin D.numCrossings → Fin D'.numCrossings}
    {point : Fin D.numFreeCircles → (Fin D'.numCrossings × Fin 4) ⊕ Fin D'.numFreeCircles → Prop}
    {sides sides' k k'} (h : L.IsPrescribed S₀ old point sides sides' k k')
    (hs : L'.SharesDisc L) : L'.IsPrescribed S₀ old point sides sides' k k' := by
  obtain ⟨hc, hp, -, -, hm, hm', hone, hone', hk, hk'⟩ := h
  simp only [LinkMarking.markLiesOn_iff] at hp hm hm' hone hone'
  obtain ⟨a, b⟩ := hs.marks_eq_none (P := fun z => ∃ p ∈ sides, z = pointMark D p) hm
    fun w w' ⟨p, hp, e⟩ e' => hone p hp w w' e (e'.symm.trans e)
  obtain ⟨a', b'⟩ := hs.symm.marks_eq_none (P := fun z => ∃ p ∈ sides', z = pointMark D' p) hm'
    fun w w' ⟨p, hp, e⟩ e' => hone' p hp w w' e (e'.symm.trans e)
  refine ⟨fun c c' => (hs.crossings c c').trans (hc c c'), fun i v v' hv hvv => ?_, hs.boundary,
    hs.boundary', ?_, ?_, ?_, ?_, hs.arcs_card.trans hk, hs.arcs_card'.trans hk'⟩
  · rw [LinkMarking.markLiesOn_iff] at hv
    obtain ⟨w, w', hw, e, e'⟩ := hs.places v v' hvv
    obtain ⟨z, hz, hz'⟩ := hp i w w' (e.trans hv) hw
    exact ⟨z, hz, (LinkMarking.markLiesOn_iff _ _ _).2 (e'.symm.trans hz')⟩
  · simp only [LinkMarking.markLiesOn_iff]
    exact a
  · simp only [LinkMarking.markLiesOn_iff]
    exact a'
  · simp only [LinkMarking.markLiesOn_iff]
    exact fun z hz v l hv hl => b v l ⟨z, hz, hv⟩ (hv.trans hl.symm)
  · simp only [LinkMarking.markLiesOn_iff]
    exact fun z hz v l hv hl => b' v l ⟨z, hz, hv⟩ (hv.trans hl.symm)

/-- A slot keeps its direction in the slide of a triangle. -/
theorem isOutgoing_slideMove (z : Fin 3 → Fin D.numCrossings × Fin 4)
    (x : Fin D.numCrossings × Fin 4) : D.isOutgoing (D.slideMove z x) = D.isOutgoing x := by
  unfold LinkDiagram.slideMove
  split_ifs <;> simp [LinkDiagram.isOutgoing_edge, LinkDiagram.isOutgoing_opposite]

/-- The slide clause of a third move for a matching with the disc of one that has it. -/
theorem SharesDisc.slide (hs : L'.SharesDisc L) {P : Mark D → Prop}
    (hL : ∀ w, L.marks w = none ↔ P (L.marking.toMark w))
    (hL' : ∀ v, L'.marks v = none ↔ P (L'.marking.toMark v))
    {r : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    {r' : Fin D.numCrossings × Fin 4 → Fin D'.numCrossings × Fin 4}
    (hout : ∀ x, D.isOutgoing (r x) = D'.isOutgoing (r' x))
    (h : ∀ x m m' l, m' ∈ L.marks m → L.marking.slotVariable (r x) = X m →
      L.marking'.slotVariable (r' x) = X l → m' = l)
    (x : Fin D.numCrossings × Fin 4) (v : L'.marking.InternalMark) (v' l : L'.marking'.InternalMark)
    (hv : v' ∈ L'.marks v) (hx : L'.marking.slotVariable (r x) = X v)
    (hl : L'.marking'.slotVariable (r' x) = X l) : v' = l := by
  obtain ⟨w, hw⟩ : ∃ w, L.marking.slotVariable (r x) = X w :=
    L.marking.exists_endVariable_eq (.inl (r x))
  obtain ⟨w₁, hw₁⟩ : ∃ w, L.marking'.slotVariable (r' x) = X w :=
    L.marking'.exists_endVariable_eq (.inl (r' x))
  obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 fun hn : L.marks w = none => by
    rw [hL, LinkMarking.toMark_of_slotVariable hw, ← LinkMarking.toMark_of_slotVariable hx,
      ← hL'] at hn
    rw [hn] at hv
    cases hv
  obtain rfl := h x w w' w₁ hw' hw hw₁
  exact Option.some.inj (hv.symm.trans (hs.slots _ _ (hout x) w _ hw hw₁ hw' v l hx hl))

/-- A matching with the disc of one that a move makes is made by it. -/
theorem IsMove.of_sharesDisc {m : ReidemeisterMove D D'} (h : L.IsMove m)
    (hs : L'.SharesDisc L) : L'.IsMove m := by
  cases m with
  | one M => exact IsPrescribed.of_sharesDisc h hs
  | two M => exact IsPrescribed.of_sharesDisc h hs
  | three M =>
    have h' := IsPrescribed.of_sharesDisc h.1 hs
    refine ⟨h', fun x v v' l hv hx hl => hs.slide h.1.marks_eq_none_iff h'.marks_eq_none_iff
      (P := fun z => ∃ y ∈ (ReidemeisterMove.three M).oldSides, z = markAt D y) (r := id)
      (fun x => ?_) h.2 x v v' l hv hx hl⟩
    rw [(M.slidSlot_eq x).trans (congrArg (Prod.map M.slidCrossing id)
      (M.slidePerm_eq_slideMove x))]
    refine (isOutgoing_slideMove M.sideStart x).symm.trans ?_
    exact (congrArg (fun b : Bool => ![false, b, true, !b] (D.slideMove M.sideStart x).2)
      (M.isPositive_eq _).symm)
  | mirrorThree M =>
    have h' := IsPrescribed.of_sharesDisc h.1 hs
    refine ⟨h', fun x v v' l hv hx hl => hs.slide h.1.marks_eq_none_iff h'.marks_eq_none_iff
      (P := fun z => ∃ y ∈ (ReidemeisterMove.mirrorThree M).oldSides, z = markAt D y)
      (r := D.rotateSlots (ReidemeisterMove.mirrorTurn D)) (fun x => ?_) h.2 x v v' l hv hx hl⟩
    have turned : ∀ (E : LinkDiagram) (y : Fin E.mirror.numCrossings × Fin 4),
        E.isOutgoing (E.rotateSlots (ReidemeisterMove.mirrorTurn E) y) =
          E.mirror.isOutgoing y := fun E ⟨c, t⟩ =>
      (by decide : ∀ (b : Bool) (t : Fin 4),
        ![false, b, true, !b] (t + if b then 3 else 1) = ![false, !b, true, b] t) _ t
          |>.trans (congrArg (fun b : Bool => ![false, !E.isPositive c, true, b] t)
            (Bool.not_not _).symm)
    refine (turned D x).trans (Eq.trans ?_ (turned D' _).symm)
    refine Eq.trans ?_ (congrArg D'.mirror.isOutgoing ((M.slidSlot_eq x).trans
      (congrArg (Prod.map M.slidCrossing id) (M.slidePerm_eq_slideMove x)))).symm
    refine (isOutgoing_slideMove M.sideStart x).symm.trans ?_
    exact (congrArg (fun b : Bool => ![false, b, true, !b] (D.mirror.slideMove M.sideStart x).2)
      (M.isPositive_eq _).symm)

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching

end
