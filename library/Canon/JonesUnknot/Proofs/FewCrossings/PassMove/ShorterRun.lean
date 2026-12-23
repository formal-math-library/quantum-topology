import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.Planar
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.Sweep
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.VirtualCrossings

/-!
# A run with a shorter way

If a knot runs over some crossings in a row, and a way through the faces from the edge before this
run to the edge behind it crosses fewer edges, then the code is equivalent to a planar code with
fewer crossings.

## Main result

* `RefinedNotions.PassMove.exists_isPlanar_lt`
-/

open Canon Canon.UnorientedDiagram

namespace RefinedNotions.PassMove

variable {D : LinkDiagram} {run run' : List (Fin D.numCrossings)}
  {rest : List (Fin D.numCrossings × Bool)} {c c' : Fin D.numCrossings}

/-- The slot by which the upper strand enters a crossing. -/
abbrev upperIn (D : LinkDiagram) (c : Fin D.numCrossings) : Fin D.numCrossings × Fin 4 :=
  (c, D.inSlot c true)

/-- The slot by which the upper strand leaves a crossing. -/
abbrev upperOut (D : LinkDiagram) (c : Fin D.numCrossings) : Fin D.numCrossings × Fin 4 :=
  (c, D.outSlot c true)

/-- The visits of a diagram on one circle, from a given one on. -/
theorem exists_visits {G : GaussDiagram} (hG : G.numCircles = 1) (x : Fin G.numArrows × Bool) :
    ∃ l, (x :: l).Nodup ∧ (∀ y, y ∈ x :: l) ∧ G.next = (x :: l).formPerm := by
  have : Nonempty (Quotient G.circleSetoid) := ⟨Quotient.mk _ x⟩
  have hq : 0 < Nat.card (Quotient G.circleSetoid) := Nat.card_pos
  rw [GaussDiagram.numCircles_eq_card_quotient] at hG
  have hsub : Subsingleton (Quotient G.circleSetoid) :=
    (Nat.card_eq_one_iff_unique.1 (by omega)).1
  have hrel : ∀ y, G.next.SameCycle x y := fun y => by
    obtain ⟨k, hk⟩ := GaussDiagram.circleSetoid_iff.1
      (Quotient.exact (Subsingleton.elim (Quotient.mk G.circleSetoid x) (Quotient.mk _ y)))
    exact ⟨k, by rw [zpow_natCast, Equiv.Perm.coe_pow, hk]⟩
  have hx : x ∈ G.next.support := by
    rw [Equiv.Perm.mem_support]
    intro hfix
    obtain ⟨k, hk⟩ := hrel (x.1, !x.2)
    rw [Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hk
    simpa using congrArg Prod.snd hk
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_mem (Equiv.Perm.mem_toList_iff.2 ⟨hrel x, hx⟩))
  obtain rfl : a = x := by
    have := Equiv.Perm.toList_getElem_zero G.next x hx
    simpa only [hl, List.getElem_cons_zero] using this
  refine ⟨l, hl ▸ G.next.nodup_toList a, fun y => hl ▸ Equiv.Perm.mem_toList_iff.2 ⟨hrel y, hx⟩,
    Equiv.ext fun y => ?_⟩
  rw [← hl, Equiv.Perm.formPerm_toList, (hrel y).cycleOf_apply]

namespace IsRun

/-- **Upper visits in a row make a run** in a diagram on one circle. -/
theorem exists_of_isChain (hD : D.gaussDiagram.numCircles = 1) (hne : run ≠ []) (hn : run.Nodup)
    (hc : run.IsChain fun c c' => D.edge (upperOut D c) = upperIn D c') :
    ∃ rest, IsRun D run rest := by
  induction run using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton run c ih =>
    rcases eq_or_ne run [] with rfl | hr
    · obtain ⟨l, hl, hm, he⟩ := exists_visits hD (c, true)
      exact ⟨l, by simp, hl, hm, he, hD⟩
    · obtain ⟨run, b, rfl⟩ := List.eq_nil_or_concat' run |>.resolve_left hr
      obtain ⟨rest, h⟩ := ih hr (List.nodup_append.1 hn).1 (List.isChain_append.1 hc).1
      have hb : D.edge (upperOut D b) = upperIn D c :=
        (List.isChain_append.1 hc).2.2 b (by simp) c (by simp)
      have hv : D.gaussDiagram.next (b, true) = (c, true) := by
        have := next_visitOfSlot (D := D) (D.isOutgoing_outSlot b true)
        rwa [D.visitOfSlot_outSlot, show D.edge (b, D.outSlot b true) = _ from hb,
          D.visitOfSlot_inSlot] at this
      have hm : (c, true) ∈ rest := (List.mem_append.1 (h.mem (c, true))).resolve_left fun e =>
        (List.nodup_append.1 hn).2.2 c (by simpa using e) c (by simp) rfl
      obtain ⟨p, rfl⟩ := h.exists_cons (List.ne_nil_of_mem hm) (by simp) hv
      exact ⟨p, by simp, by simpa using h.nodup, by simpa using h.mem, by simpa using h.next_eq,
        h.numCircles_eq⟩

/-- The first part of a run. -/
theorem take (h : IsRun D (run ++ run') rest) (hr : run ≠ []) :
    IsRun D run (run'.map (·, true) ++ rest) where
  ne_nil := hr
  nodup := by simpa using h.nodup
  mem := by simpa using h.mem
  next_eq := by simpa using h.next_eq
  numCircles_eq := h.numCircles_eq

/-- The last part of a run. -/
theorem drop (h : IsRun D (run ++ run') rest) (hr : run' ≠ []) :
    IsRun D run' (rest ++ run.map (·, true)) := by
  have hrot : (run ++ run').map (·, true) ++ rest ~r
      run'.map (·, true) ++ (rest ++ run.map (·, true)) := by
    simpa using List.isRotated_append (l := run.map (·, true)) (l' := run'.map (·, true) ++ rest)
  exact ⟨hr, hrot.nodup_iff.1 h.nodup, fun v => hrot.mem_iff.1 (h.mem v),
    h.next_eq.trans (List.formPerm_eq_of_isRotated h.nodup hrot), h.numCircles_eq⟩

/-- The edge between two neighbours on a run. -/
theorem edge_upperOut (h : IsRun D (run ++ c :: c' :: run') rest) :
    D.edge (upperOut D c) = upperIn D c' ∧ D.edge (upperIn D c') = upperOut D c := by
  refine LinkDiagram.edge_of_next (v := (c, true)) (w := (c', true)) ?_
  have hrot : (run ++ c :: c' :: run').map (·, true) ++ rest ~r
      (c, true) :: (c', true) :: (run'.map (·, true) ++ (rest ++ run.map (·, true))) := by
    simpa using List.isRotated_append (l := run.map (·, true))
      (l' := (c, true) :: (c', true) :: (run'.map (·, true) ++ rest))
  rw [h.next_eq, List.formPerm_eq_of_isRotated h.nodup hrot]
  exact List.formPerm_apply_head _ _ _ (hrot.nodup_iff.1 h.nodup)

end IsRun

/-- The upper strand goes straight on. -/
theorem outSlot_eq (D : LinkDiagram) (c : Fin D.numCrossings) :
    D.outSlot c true = D.inSlot c true + 2 := by
  simp only [LinkDiagram.outSlot, LinkDiagram.inSlot]
  cases D.isPositive c <;> rfl

/-- Drawing a run gives the line that passes it on the left and comes back on the right. -/
theorem peelInvariant_run (hn : run.Nodup)
    (hc : run.IsChain fun c c' => D.edge (upperOut D c) = upperIn D c') {a b : Fin D.numCrossings}
    (ha : run.head? = some a) (hb : run.getLast? = some b) :
    D.PeelInvariant run.toFinset (upperIn D a :: ((run.map fun c => (c, D.inSlot c true + 3)) ++
      upperOut D b :: (run.map fun c => (c, D.inSlot c true + 1)).reverse)) := by
  induction run using List.reverseRecOn generalizing b with
  | nil => simp at ha
  | append_singleton R d ih =>
    obtain rfl : d = b := by simpa using hb
    rcases List.eq_nil_or_concat' R with rfl | ⟨R', b', rfl⟩
    · obtain rfl : d = a := by simpa using ha
      have h₀ : D.PeelInvariant ∅ [] :=
        ⟨by simp, by simp, by simp, fun w _ => ⟨0, by simp⟩, fun _ _ _ _ => Cycle.Chain.nil _⟩
      simpa [clockwiseSlots, upperOut, outSlot_eq] using h₀.born (c := d) (by simp)
        (D.inSlot d true)
    · have hd : d ∉ R' ++ [b'] := fun e => (List.nodup_append.1 hn).2.2 d e d (by simp) rfl
      have hbd : D.edge (upperOut D b') = upperIn D d := by
        rw [List.append_assoc, List.singleton_append, List.isChain_append_cons_cons] at hc
        exact hc.2.1
      have hj := (ih (List.nodup_append.1 hn).1 (List.isChain_append.1 hc).1 (b := b')
        (by simpa [List.head?_append] using ha) (by simp)).join (A := upperIn D a ::
          ((R' ++ [b']).map fun c => (c, D.inSlot c true + 3)))
      rw [hbd] at hj
      convert hj (fun e => hd (List.mem_toFinset.1 e)) using 1
      · ext; simp; tauto
      · simp [outSlot_eq]

section Sweep

variable {P : Fin D.numCrossings × Fin 4} {A B X : List (Fin D.numCrossings × Fin 4)}

/-- The diagram with the run laid over the edges at some slots off the run is virtually equivalent
to the given one. -/
def IsSwept (D : LinkDiagram) (run : List (Fin D.numCrossings))
    (rest : List (Fin D.numCrossings × Bool)) (X : List (Fin D.numCrossings × Fin 4)) : Prop :=
  (∀ x ∈ X, D.visitOfSlot x ∈ rest) ∧ ∀ (G : GaussDiagram) (e : _),
    IsOfWord G (sweptWord D run rest X) (sweptSign D) e → D.gaussDiagram.IsVirtuallyEquivalent G

/-- A virtual move of the moved run. -/
theorem IsSwept.trans {X X' : List (Fin D.numCrossings × Fin 4)} (h : IsRun D run rest)
    (hX : IsSwept D run rest X) (hn : X.Nodup) (hr : ∀ x ∈ X', D.visitOfSlot x ∈ rest)
    (hm : ∀ (G H : GaussDiagram) (e : _) (e' : _),
      IsOfWord G (sweptWord D run rest X) (sweptSign D) e →
      IsOfWord H (sweptWord D run rest X') (sweptSign D) e' → G.IsVirtuallyEquivalent H) :
    IsSwept D run rest X' := by
  obtain ⟨G, e, hG, -⟩ := exists_isOfWord_swept h hn hX.1
  exact ⟨hr, fun H e' hH => .trans _ _ _ (hX.2 G e hG) (hm G H e e' hG hH)⟩

/-- At the start the run lies over the edges on one of its sides. -/
theorem IsRun.isSwept (h : IsRun D run rest) :
    IsSwept D run rest (run.map fun c => (c, D.inSlot c true + 3)) := by
  refine ⟨fun x hx => ?_, fun G e hG => .rel _ _ (Or.inl (isIso_start h hG))⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  have hv : D.visitOfSlot (c, D.inSlot c true + 3) = (c, false) := by
    simp only [LinkDiagram.visitOfSlot, LinkDiagram.inSlot]
    cases D.isPositive c <;> rfl
  have := h.mem (c, false)
  rw [List.mem_append, List.mem_map] at this
  exact hv ▸ this.resolve_left fun ⟨_, _, e⟩ => Bool.false_ne_true (congrArg Prod.snd e).symm

/-- The slots at a crossing off the run belong to later visits. -/
theorem IsRun.visitOfSlot_mem (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hx : x.1 ∉ run) : D.visitOfSlot x ∈ rest := by
  have := h.mem (D.visitOfSlot x)
  rw [List.mem_append, List.mem_map] at this
  exact this.resolve_left fun ⟨c, hc, e⟩ => hx (by
    rwa [← show c = x.1 from congrArg Prod.fst e])

/-- A line that passes the edge at a slot and then round the next crossing passes no slot twice. -/
theorem nodup_around {x : Fin D.numCrossings × Fin 4} (hn : (A ++ x :: B).Nodup)
    (hm : ∀ y ∈ A ++ x :: B, y.1 ≠ (D.edge x).1) :
    ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)).Nodup := by
  have hperm : ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)).Perm
      ((A ++ x :: B) ++ D.clockwiseSlots (D.edge x).1 (D.edge x).2) := by
    rw [show A ++ x :: B = (A ++ [x]) ++ B by simp, List.append_assoc (A ++ [x])]
    exact List.perm_append_comm.append_left _
  exact hperm.nodup_iff.2 (List.nodup_append.2 ⟨hn, nodup_clockwiseSlots _ _,
    fun y hy z hz e => hm y hy (mem_clockwiseSlots.1 (e ▸ hz))⟩)

/-- The run is pushed over the next crossing. -/
theorem IsSwept.join (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hc : (D.edge x).1 ∉ run) (hn : (A ++ x :: B).Nodup)
    (hm : ∀ y ∈ A ++ x :: B, y.1 ≠ (D.edge x).1) (hp : IsSwept D run rest (A ++ x :: B)) :
    IsSwept D run rest (A ++ ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
      ((D.edge x).1, (D.edge x).2 + 1)] ++ B)) := by
  have hb : IsSwept D run rest ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)) :=
    hp.trans h hn (fun y hy => by
      by_cases hy' : y ∈ D.clockwiseSlots (D.edge x).1 (D.edge x).2
      · exact h.visitOfSlot_mem (by rwa [mem_clockwiseSlots.1 hy'])
      · exact hp.1 y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto))
      fun G H e e' hG hH => isVirtuallyEquivalent_born h (D.edge x).2 hc (by simpa using hG) hH
  refine hb.trans h (nodup_around hn hm) (fun y hy => hb.1 y ?_) fun G H e e' hG hH =>
    isVirtuallyEquivalent_cap h (x := x) (hb.1 x (by simp))
      (hb.1 (D.edge x) (by simp [clockwiseSlots])) (by simpa [clockwiseSlots] using hG) hH
  simp only [clockwiseSlots, List.mem_append, List.mem_cons] at hy ⊢
  tauto

/-- The run is pulled back from an edge that it passes there and back. -/
theorem IsSwept.cap (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hn : (A ++ x :: D.edge x :: B).Nodup) (hp : IsSwept D run rest (A ++ x :: D.edge x :: B)) :
    IsSwept D run rest (A ++ B) :=
  hp.trans h hn
    (fun y hy => hp.1 y (by simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto))
    fun G H e e' hG hH => isVirtuallyEquivalent_cap h (hp.1 x (by simp))
      (hp.1 (D.edge x) (by simp)) hG hH

/-- The run does not pass the edge from which it comes. -/
theorem IsSwept.first (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hc : run.head? = some c) (hx : D.edge x = upperIn D c) (hn : (x :: B).Nodup)
    (hp : IsSwept D run rest (x :: B)) : IsSwept D run rest B :=
  hp.trans h hn (fun y hy => hp.1 y (List.mem_cons_of_mem _ hy)) fun G H e e' hG hH =>
    isVirtuallyEquivalent_first h (hp.1 _ (by simp)) hc hx hG hH

/-- The run does not pass the edge to which it goes. -/
theorem IsSwept.last (h : IsRun D run rest) {x : Fin D.numCrossings × Fin 4}
    (hc : run.getLast? = some c) (hx : D.edge x = upperOut D c) (hn : (A ++ [x]).Nodup)
    (hp : IsSwept D run rest (A ++ [x])) : IsSwept D run rest A :=
  hp.trans h hn (fun y hy => hp.1 y (List.mem_append_left _ hy)) fun G H e e' hG hH =>
    isVirtuallyEquivalent_last h (hp.1 _ (by simp)) hc hx hG hH

end Sweep

/-- **A clean shorter way.**  A run with a way of fewer edges, all different and none of them on the
run, can be laid along this way. -/
theorem exists_isPlanar_lt_of_clean (hD : D.IsPlanar) (h : IsRun D run rest)
    {a b : Fin D.numCrossings} (ha : run.head? = some a) (hb : run.getLast? = some b)
    {F : List (Fin D.numCrossings × Fin 4)} {s t : Fin D.numCrossings × Fin 4}
    (hs : s = upperIn D a ∨ s = D.edge (upperIn D a))
    (ht : t = upperOut D b ∨ t = D.edge (upperOut D b)) (hF : IsWay D.toUnorientedDiagram s F t)
    (hl : F.length < run.length) (hdis : F.Pairwise fun f g => g ≠ f ∧ g ≠ D.edge f)
    (hclean : ∀ f ∈ F, ∀ c ∈ run, f ≠ upperIn D c ∧ f ≠ D.edge (upperIn D c) ∧
      f ≠ upperOut D c ∧ f ≠ D.edge (upperOut D c)) :
    ∃ D' : LinkDiagram, D'.IsPlanar ∧ D'.numCrossings < D.numCrossings ∧
      D.ReidemeisterEquiv D' := by
  have haR : a ∈ run := List.mem_of_mem_head? ha
  have hbR : b ∈ run := List.mem_of_getLast? hb
  have hnr : run.Nodup := (List.nodup_append.1 h.nodup).1.of_map _
  have hchain : run.IsChain fun c c' => D.edge (upperOut D c) = upperIn D c' :=
    List.isChain_iff_forall_rel_of_append_cons_cons.2 fun {c c' R R'} e => by
      subst e
      exact h.edge_upperOut.1
  have h₀ := peelInvariant_run hnr hchain ha hb
  have hopen : ∀ f ∈ F, f.1 ∈ run.toFinset → f ∈ upperIn D a ::
      ((run.map fun c => (c, D.inSlot c true + 3)) ++ upperOut D b ::
        (run.map fun c => (c, D.inSlot c true + 1)).reverse) := fun f hf hfS => by
    obtain ⟨c, u⟩ := f
    have hc : c ∈ run := List.mem_toFinset.1 hfS
    obtain ⟨h₁, -, h₃, -⟩ := hclean _ hf c hc
    have hu : ∀ k u : Fin 4, u = k ∨ u = k + 1 ∨ u = k + 2 ∨ u = k + 3 := by decide
    rcases hu (D.inSlot c true) u with rfl | rfl | rfl | rfl
    · exact absurd rfl h₁
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_reverse.2 (List.mem_map.2 ⟨c, hc, rfl⟩))))
    · exact absurd (by rw [upperOut, outSlot_eq]) h₃
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
  obtain ⟨S, A, X, B, hI, ⟨-, hp⟩, hA, hB, hX⟩ := exists_swept hD hs ht hF
    (fun f hf => ⟨(hclean f hf a haR).1, (hclean f hf a haR).2.1, (hclean f hf b hbR).2.2.1,
      (hclean f hf b hbR).2.2.2⟩) hdis
    (p := fun S X => run.toFinset ⊆ S ∧ IsSwept D run rest X)
    (fun S A x B hI hx hp => ⟨hp.1.trans (Finset.subset_insert _ _),
      hp.2.join h (fun e => hx (hp.1 (List.mem_toFinset.2 e))) (hI.nodup.sublist
        ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _))) fun y hy e =>
          hx (e ▸ hI.fst_mem y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))⟩)
    (fun S A x B hI hp => ⟨hp.1, hp.2.cap h (hI.nodup.sublist
      ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)))⟩)
    h₀ hopen ⟨subset_rfl, h.isSwept⟩
  have hn : (A ++ (X ++ B)).Nodup := hI.nodup.sublist
    ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _))
  have h₁ : IsSwept D run rest (X ++ B) := by
    rcases hA with rfl | rfl
    · exact hp
    · exact IsSwept.first h ha (D.edge_edge _) hn hp
  have hn' : (X ++ B).Nodup := (List.nodup_append.1 hn).2.1
  have h₂ : IsSwept D run rest X := by
    rcases hB with rfl | rfl
    · simpa using h₁
    · exact h₁.last h hb (D.edge_edge _) hn'
  obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept h (List.nodup_append.1 hn').1 h₂.1
  obtain ⟨D', hD', hle, heq⟩ := exists_isPlanar_of_isVirtuallyEquivalent hD (h₂.2 G e hG)
  exact ⟨D', hD', by omega, heq⟩

/-- **Pass moves.**  If a way from the edge before a run to the edge behind it crosses fewer edges
than the run, then the code is equivalent to a planar one with fewer crossings. -/
theorem exists_isPlanar_lt (hD : D.IsPlanar) (h : IsRun D run rest)
    {a b : Fin D.numCrossings} (ha : run.head? = some a) (hb : run.getLast? = some b)
    {F : List (Fin D.numCrossings × Fin 4)} {s t : Fin D.numCrossings × Fin 4}
    (hs : s = upperIn D a ∨ s = D.edge (upperIn D a))
    (ht : t = upperOut D b ∨ t = D.edge (upperOut D b)) (hF : IsWay D.toUnorientedDiagram s F t)
    (hl : F.length < run.length) :
    ∃ D' : LinkDiagram, D'.IsPlanar ∧ D'.numCrossings < D.numCrossings ∧
      D.ReidemeisterEquiv D' := by
  induction hm : F.length using Nat.strong_induction_on generalizing run rest a b F s t with
  | _ m ih =>
  subst hm
  -- a way that meets an edge of the run is shorter than one of the two parts of the run
  by_cases hin : ∃ f ∈ F, ∃ c ∈ run, f = upperIn D c ∨ f = D.edge (upperIn D c)
  · obtain ⟨f, hf, c, hc, hfc⟩ := hin
    obtain ⟨F₁, F₂, rfl⟩ := List.append_of_mem hf
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hc
    obtain ⟨w₁, w₂⟩ := isWay_append.1 hF
    simp only [List.length_append, List.length_cons] at hl ih
    rcases lt_or_ge F₁.length R₁.length with hlt | hge
    · obtain ⟨R', c', rfl⟩ := (List.eq_nil_or_concat' R₁).resolve_left fun e => by simp [e] at hlt
      have he := IsRun.edge_upperOut (run := R') (c := c') (c' := c) (run' := R₂) (by simpa using h)
      refine ih _ (by omega) (h.take (by simp)) (by simpa [List.head?_append] using ha) (b := c')
        (by simp) hs ?_ w₁ hlt rfl
      rw [he.1, or_comm]
      rwa [he.2] at hfc
    · refine ih _ (by omega) (h.drop (by simp)) rfl (b := b) (by simpa using hb) ?_ ht w₂
        (by simp only [List.length_cons]; omega) rfl
      rcases hfc with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (D.edge_edge _)
  by_cases hout : ∃ f ∈ F, ∃ c ∈ run, f = upperOut D c ∨ f = D.edge (upperOut D c)
  · obtain ⟨f, hf, c, hc, hfc⟩ := hout
    obtain ⟨R₁, R₂, rfl⟩ := List.append_of_mem hc
    rcases R₂ with _ | ⟨c', R₂⟩
    · obtain ⟨F₁, F₂, rfl⟩ := List.append_of_mem hf
      obtain rfl : c = b := by simpa using hb
      simp only [List.length_append, List.length_cons] at hl ih
      exact ih _ (by omega) h ha hb hs hfc (isWay_append.1 hF).1
        (by simp only [List.length_append, List.length_cons]; omega) rfl
    · have he := h.edge_upperOut
      exact absurd ⟨f, hf, c', by simp, by rwa [he.2, or_comm, ← he.1]⟩ hin
  by_cases hdis : F.Pairwise fun f g => g ≠ f ∧ g ≠ D.edge f
  · push Not at hin hout
    exact exists_isPlanar_lt_of_clean hD h ha hb hs ht hF hl hdis fun f hf c hc =>
      ⟨(hin f hf c hc).1, (hin f hf c hc).2, hout f hf c hc⟩
  · rw [List.pairwise_iff_forall_sublist] at hdis
    push Not at hdis
    obtain ⟨f, g, hfg, hne⟩ := hdis
    obtain ⟨r₁, r₂, rfl, hf, hg⟩ := List.cons_sublist_iff.1 hfg
    obtain ⟨F₁, F₂, rfl⟩ := List.append_of_mem hf
    obtain ⟨F₃, F₄, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 hg)
    have w := hF
    rw [← List.append_assoc, isWay_append] at w
    have w₁ := w.1
    rw [List.append_assoc, List.cons_append, isWay_append] at w₁
    simp only [List.length_append, List.length_cons] at hl ih
    by_cases hgf : g = f
    · subst hgf
      exact ih (F₁ ++ g :: F₄).length (by simp only [List.length_append, List.length_cons]; omega) h
        ha hb hs ht (isWay_append.2 ⟨w₁.1, w.2⟩)
        (by simp only [List.length_append, List.length_cons]; omega) rfl
    · obtain rfl := hne hgf
      rw [D.edge_edge] at w
      exact ih (F₁ ++ F₄).length (by simp only [List.length_append]; omega) h
        ha hb hs ht (w₁.1.trans w.2) (by simp only [List.length_append]; omega) rfl

end RefinedNotions.PassMove
