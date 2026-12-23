import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.SweptEdges
import Canon.JonesUnknot.Proofs.Halves.OrientedHalves
import Canon.JonesUnknot.Proofs.Halves.Passed
import Canon.JonesUnknot.Proofs.Halves.SweepDisc
import Canon.JonesUnknot.Proofs.Halves.Words

/-!
# A strand along the rim of a disc has another way

Let a strand of a knot diagram cross some neighbouring arcs that leave a disc, always above them or
always below.  Then it may be laid along the other side of the disc, where it crosses the other arcs
on the rim.  If these are fewer, then the diagram does not have the least number of crossings.

## Main results

* `RefinedNotions.JonesUnknot.isSwept_of_isCrossedAt`: the other way of the strand.
* `RefinedNotions.JonesUnknot.Disc.IsGrown.shrinks_passed`: a strand that crosses more than half of the
  arcs.
-/

open Canon Diagram RefinedNotions.PassMove

namespace RefinedNotions.JonesUnknot

variable {D : LinkDiagram} {hD : D.IsPlanar} {X : Disc} {p m : ℕ}
  {φ : ℕ → Fin D.numCrossings × Fin 4}

/-- The slots at a crossing whose upper strand leaves it by the slot before a given one. -/
theorem upper_slots {x : Fin D.numCrossings × Fin 4}
    (hx : (PD.ofUnoriented D.toUnorientedDiagram hD).isOver
      (show Fin D.numCrossings × Fin 4 from (x.1, x.2 + 1)) = true)
    (ho : D.isOutgoing (x.1, x.2 + 3) = true) :
    (x.1, x.2 + 3) = upperOut D x.1 ∧ (x.1, x.2 + 1) = upperIn D x.1 ∧
      x = (x.1, D.inSlot x.1 true + 3) ∧ D.visitOfSlot x = (x.1, false) := by
  obtain ⟨c, s⟩ := x
  have key : ∀ (q : Bool) (s : Fin 4), (decide (s + 1 = 1 ∨ s + 1 = 3) == true) = true →
      ![false, q, true, !q] (s + 3) = true →
      s + 3 = (if q then 1 else 3) ∧ s + 1 = (if q then 3 else 1) ∧
        s = (if q then 3 else 1) + 3 ∧ ![false, true, false, true] s = false := by decide
  obtain ⟨h1, h2, h3, h4⟩ := key (D.isPositive c) s hx ho
  exact ⟨Prod.ext rfl h1, Prod.ext rfl h2, Prod.ext rfl h3, Prod.ext rfl h4⟩

/-- `Disc.IsGrown.sweep` for the slots of an oriented diagram. -/
theorem sweep_slots (hX : X.IsGrown m)
    (hφ : X.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) φ)
    {q : Set (Fin D.numCrossings) → List (Fin D.numCrossings × Fin 4) → Prop}
    (hjoin : ∀ S A x B, (D.edge x).1 ∉ S → q S (A ++ x :: B) →
      q (insert (D.edge x).1 S) (A ++ ([((D.edge x).1, (D.edge x).2 + 3),
        ((D.edge x).1, (D.edge x).2 + 2), ((D.edge x).1, (D.edge x).2 + 1)] ++ B)))
    (hcap : ∀ S A x B, q S (A ++ x :: D.edge x :: B) → q S (A ++ B))
    {S : Set (Fin D.numCrossings)} (hS : ∀ a < X.size, (φ (4 * a)).1 ∉ S)
    {L Y : List (Fin D.numCrossings × Fin 4)} (hL : L ≠ [])
    (hx : X.rim.map φ = L.map D.edge ++ Y) (h : q S L) :
    ∃ S', q S' Y.reverse := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hL
  have key := hX.sweep (P := PD.ofUnoriented D.toUnorientedDiagram hD) (p := q) hφ hjoin hcap
    (S := S) (Set.disjoint_left.2 fun c hc ⟨a, ha, e⟩ => hS a ha (e ▸ hc)) (A := []) (B := [])
    (X := []) (Y := Y) hx ((congrArg (q S) (List.append_nil _)).mpr h)
  exact ⟨_, (congrArg (q _) (show [] ++ ((Y ++ []).reverse ++ []) = Y.reverse by simp)).mp key⟩

section Arc

variable (hc : ∀ i ≤ p, X.IsCrossedAt true (PD.ofUnoriented D.toUnorientedDiagram hD) φ i)
  (ho : D.isOutgoing (φ (4 * X.size + 3)) = true)
include hc ho

/-- The strand leaves all crossings in the same direction. -/
theorem isOutgoing_of_isCrossedAt {i : ℕ} (hi : i ≤ p) :
    D.isOutgoing (φ (4 * (X.size + i) + 3)) = true := by
  induction i with
  | zero => exact ho
  | succ i ih =>
    have h1 := (hc (i + 1) hi).turn 1 (by norm_num)
    have h3 := (hc (i + 1) hi).turn 3 (by norm_num)
    have he : D.edge (φ (4 * (X.size + i) + 3)) = φ (4 * (X.size + (i + 1)) + 1) :=
      (hc (i + 1) hi).edge_one i rfl
    have h4 : φ (4 * (X.size + (i + 1)) + 3) = D.opposite (φ (4 * (X.size + (i + 1)) + 1)) := by
      rw [h1, h3]
      exact Prod.ext rfl (add_assoc _ 1 2).symm
    rw [h4, D.isOutgoing_opposite, ← he, D.isOutgoing_edge, ih (by omega)]
    rfl

/-- The slots at a crossing of the strand. -/
theorem slots_of_isCrossedAt {i : ℕ} (hi : i ≤ p) :
    φ (4 * (X.size + i) + 3) = upperOut D (φ (4 * (X.size + i))).1 ∧
      φ (4 * (X.size + i) + 1) = upperIn D (φ (4 * (X.size + i))).1 ∧
      φ (4 * (X.size + i)) = ((φ (4 * (X.size + i))).1,
        D.inSlot (φ (4 * (X.size + i))).1 true + 3) ∧
      D.visitOfSlot (φ (4 * (X.size + i))) = ((φ (4 * (X.size + i))).1, false) := by
  have h1 := (hc i hi).turn 1 (by norm_num)
  have h3 := (hc i hi).turn 3 (by norm_num)
  have h := upper_slots (hD := hD) (x := φ (4 * (X.size + i)))
    ((congrArg _ h1).symm.trans (hc i hi).isOver)
    ((congrArg _ h3).symm.trans (isOutgoing_of_isCrossedAt hc ho hi))
  exact ⟨h3.trans h.1, h1.trans h.2.1, h.2.2⟩

/-- The strand is a run over the crossings. -/
theorem exists_isRun_of_isCrossedAt (h1 : D.gaussDiagram.numCircles = 1) :
    ∃ rest, IsRun D ((List.range (p + 1)).map fun i => (φ (4 * (X.size + i))).1) rest := by
  refine IsRun.exists_of_isChain h1 (by simp) ?_ ?_
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    rw [List.mem_range, Nat.lt_succ_iff] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact ((hc j hj).ne (X.size + i) (by omega) e).elim
    · exact h
    · exact ((hc i hi).ne (X.size + j) (by omega) e.symm).elim
  · rw [List.isChain_map, List.isChain_range_succ]
    intro i hi
    rw [← (slots_of_isCrossedAt hc ho hi.le).1, ← (slots_of_isCrossedAt hc ho hi).2.1]
    exact (hc (i + 1) hi).edge_one i rfl

/-- The strand may be laid along the other side of the disc. -/
theorem isSwept_of_isCrossedAt (hX : X.IsGrown m) (hp : p < X.rim.length)
    (hφ : X.IsPlaced (PD.ofUnoriented D.toUnorientedDiagram hD) φ)
    {rest : List (Fin D.numCrossings × Bool)}
    (h : IsRun D ((List.range (p + 1)).map fun i => (φ (4 * (X.size + i))).1) rest) :
    ((X.rim.drop (p + 1)).map φ).reverse.Nodup ∧ IsSwept D
      ((List.range (p + 1)).map fun i => (φ (4 * (X.size + i))).1) rest
        ((X.rim.drop (p + 1)).map φ).reverse := by
  set run := (List.range (p + 1)).map fun i => (φ (4 * (X.size + i))).1 with hrun
  have hrim : X.rim.map φ = ((List.range (p + 1)).map fun i =>
      φ (4 * (X.size + i))).map D.edge ++ (X.rim.drop (p + 1)).map φ := by
    conv_lhs => rw [← List.take_append_drop (p + 1) X.rim, List.map_append]
    rw [List.append_left_inj]
    refine List.ext_getElem (by simpa using hp) fun i h1 h2 => ?_
    have hi : i ≤ p := by
      simp only [List.length_map, List.length_range] at h2
      omega
    have : D.edge (φ X.rim[i]) = φ (4 * (X.size + i)) :=
      (hc i hi).edge _ (List.getElem?_eq_getElem (by omega))
    simp [← this, D.edge_edge]
  have e : (List.range (p + 1)).map (fun i => φ (4 * (X.size + i))) =
      run.map fun c => (c, D.inSlot c true + 3) := by
    rw [hrun, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range, Nat.lt_succ_iff] at hi
    exact (slots_of_isCrossedAt hc ho hi).2.2.1
  have key := sweep_slots hX hφ
    (q := fun S L => L.Nodup ∧ (∀ x ∈ L, x.1 ∈ S) ∧ (∀ c ∈ run, c ∈ S) ∧ IsSwept D run rest L)
    ?_ ?_ (S := {c | c ∈ run}) ?_ (by simp) hrim ⟨.of_map Prod.fst ?_, ?_, fun c hc => hc,
      e ▸ h.isSwept⟩
  · obtain ⟨S, hn, -, -, hs⟩ := key
    exact ⟨hn, hs⟩
  · rintro S A x B hx ⟨hn, hm, hr, hs⟩
    have hm' : ∀ y ∈ A ++ x :: B, y.1 ≠ (D.edge x).1 := fun y hy e => hx (e ▸ hm y hy)
    have hsub : (A ++ ([((D.edge x).1, (D.edge x).2 + 3), ((D.edge x).1, (D.edge x).2 + 2),
        ((D.edge x).1, (D.edge x).2 + 1)] ++ B)).Sublist
        ((A ++ [x]) ++ (D.clockwiseSlots (D.edge x).1 (D.edge x).2 ++ B)) := by
      simp [UnorientedDiagram.clockwiseSlots]
    refine ⟨(nodup_around hn hm').sublist hsub, fun y hy => ?_, fun c hc => .inr (hr c hc),
      hs.join h (fun e => hx (hr _ e)) hn hm'⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy hm
    rcases hy with hy | (rfl | rfl | rfl) | hy
    exacts [.inr (hm y (.inl hy)), .inl rfl, .inl rfl, .inl rfl, .inr (hm y (.inr (.inr hy)))]
  · rintro S A x B ⟨hn, hm, hr, hs⟩
    refine ⟨hn.sublist (by simp), fun y hy => hm y ?_, hr, hs.cap h hn⟩
    simp only [List.mem_append, List.mem_cons] at hy ⊢
    tauto
  · intro c hlt hi
    obtain ⟨i, hi, e⟩ := List.mem_map.1 hi
    rw [List.mem_range, Nat.lt_succ_iff] at hi
    exact (hc i hi).ne c (by omega) e.symm
  · rw [List.map_map]
    exact (List.nodup_append.1 h.nodup).1.of_map _
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact List.mem_map.2 ⟨i, hi, rfl⟩

end Arc

/-- The mirror image of a disc with a strand on its rim. -/
theorem Disc.mirror_passed (X : Disc) (b : Bool) :
    ∀ p, (X.passed b p).mirror = X.mirror.passed (!b) p
  | 0 => rfl
  | 1 => congrArg (·.rotate 1) (X.mirror_attach 1 b)
  | p + 2 => by
    rw [Disc.passed, Disc.mirror_attach, Disc.mirror_rotate, mirror_passed X b (p + 1)]
    rfl

/-- **A strand that crosses more than half of the arcs on the rim of a disc** has a shorter way on
the other side. -/
theorem Disc.IsGrown.shrinks_passed (hX : X.IsGrown m) (hp : p ≤ X.rim.length)
    (hlt : X.rim.length < 2 * p) (b : Bool) : (X.passed b p).Shrinks := by
  obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : ∀ {X : Disc}, X.IsGrown m → p + 1 ≤ X.rim.length → X.rim.length < 2 * (p + 1) →
      (X.passed true (p + 1)).Shrinks := fun {X} hX hp hlt K B hK => by
    obtain ⟨K', -, D, hD, φ, ψ, ho, hKD, hh, hmin⟩ := hK.exists_linkDiagram (4 * X.size + 3)
    obtain ⟨hφ, hc⟩ := (Disc.isPlaced_passed_iff hX.isWellFormed hp).1 hh.left
    obtain ⟨rest, hr⟩ := exists_isRun_of_isCrossedAt hc ho (numCircles_gaussDiagram_eq_one hKD)
    obtain ⟨hn, hs⟩ := isSwept_of_isCrossedAt hc ho hX hp hφ hr
    obtain ⟨G, e, hG, hcard⟩ := exists_isOfWord_swept hr hn hs.1
    have := numCrossings_le_of_isVirtuallyEquivalent hKD hmin (hs.2 G e hG)
    simp only [List.length_map, List.length_range, List.length_reverse, List.length_drop] at hcard
    omega
  cases b
  · have := (key hX.mirror hp hlt).mirror
    rwa [Disc.mirror_passed, X.mirror_mirror] at this
  · exact key hX hp hlt

end RefinedNotions.JonesUnknot
