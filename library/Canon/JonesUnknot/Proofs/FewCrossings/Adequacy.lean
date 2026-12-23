/-
Semi-adequate signed Gauss words, found in the kernel.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.WordColouring
import Canon.JonesUnknot.Proofs.SemiAdequate

/-!
# Semi-adequate words

The smoothing of every crossing of a word turns the arcs between its visits into circles.  In the
all-`A` state a positive crossing is smoothed along the orientation and a negative one across it,
in the all-`B` state it is the other way round.  A word is semi-adequate when in one of the two
states no circle touches itself at a crossing, that is, the arcs before and after a visit lie on
different circles.

The kernel follows the circles, names them and checks the names, so a table needs no data for a
semi-adequate word.  The knot of such a word is the unknot if its Jones polynomial is `1`.

* `RefinedNotions.JonesUnknot.adequateTest`: the test of a word.
* `RefinedNotions.JonesUnknot.isotopic_unknot_of_adequateTest`: what it says.
-/

open scoped Manifold

noncomputable section

namespace RefinedNotions.JonesUnknot

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open VolumeConjecture.Expansion.SignedWord.KernelChecker
open ConjectureProofs.JonesUnknot
open Diagram LinkPoly

/-- The arcs before and after a visit, as positions: the arc `k` follows the position `k`. -/
def arcBefore (m k : ℕ) : ℕ := Nat.mod (Nat.add k (Nat.sub m 1)) m

/-- Whether the names `L` of the arcs, packed into one number, are names of the circles of a
state in which no circle touches itself.  The state smooths the crossings of the sign `b` along
the orientation and the others across it; `Q` are the positions of the visits. -/
def circleTest (b : Bool) (s : List Bool) (n m Q L : ℕ) : Bool :=
  every (fun a =>
    forceNat (entry Q (Nat.mul 2 a)) fun l =>
    forceNat (entry Q (Nat.add (Nat.mul 2 a) 1)) fun u =>
    forceNat (entry L l) fun lo =>
    forceNat (entry L (arcBefore m l)) fun li =>
    forceNat (entry L u) fun uo =>
    forceNat (entry L (arcBefore m u)) fun ui =>
    cond (Nat.beq li lo) false
      (cond (sameBool (boolAt s a) b)
        (cond (Nat.beq li uo) (Nat.beq ui lo) false)
        (cond (Nat.beq li ui) (Nat.beq lo uo) false))) (below n)

/-- The next arc on a circle, with the direction in which it is run through: `2 k` stands for the
arc `k` forwards, `2 k + 1` for the arc `k` backwards.  `P` are the positions of the other visits
and `S` the smoothings, `1` along the orientation, at all positions. -/
def nextArc (P S m x : ℕ) : ℕ :=
  forceNat (Nat.mod (Nat.add (Nat.div x 2) (Nat.sub 1 (Nat.mod x 2))) m) fun p =>
  forceNat (entry P p) fun q =>
  cond (Nat.beq (Nat.mod x 2) (entry S p)) (Nat.add (Nat.mul 2 (arcBefore m q)) 1) (Nat.mul 2 q)

/-- Give the name `a` to the arcs of a circle that have none yet, from the arc `x` on. -/
def nameCircle (P S m a fuel : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ L => L)
    (fun _ r x L => cond (Nat.beq (entry L (Nat.div x 2)) 0)
      (forceNat (Nat.add L (Nat.shiftLeft a (Nat.mul 6 (Nat.div x 2)))) fun L =>
        forceNat (nextArc P S m x) fun x => r x L) L) fuel

/-- Names for all circles: each gets the number of its first arc, counted from `1`. -/
def circleNames (P S m : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ L => L)
    (fun _ r k L => forceNat (nameCircle P S m (Nat.add k 1) m (Nat.mul 2 k) L) fun L =>
      r (Nat.add k 1) L) m 0 0

/-- The test of one of the two states: the crossings of the sign `b` are smoothed along the
orientation. -/
def stateTest (b : Bool) (W : SignedWord) : Bool :=
  forceNat (count W.signs) fun n => forceNat (Nat.mul 2 n) fun m =>
  cond (Nat.ble m 62)
    (forceNat (positions W.word 0) fun Q =>
      forceNat (packed (image (fun x => entry Q
        (cond (Nat.beq (Nat.mod x 2) 0) (Nat.add x 1) (Nat.sub x 1))) W.word)) fun P =>
      forceNat (packed (image (fun x => bit (sameBool (boolAt W.signs (Nat.div x 2)) b))
        W.word)) fun S =>
      forceNat (circleNames P S m) fun L => circleTest b W.signs n m Q L)
    false

/-- **The test of a semi-adequate word**, without any data. -/
def adequateTest (W : SignedWord) : Bool := cond (stateTest true W) true (stateTest false W)

/-! ### The names of the circles -/

/-- Names that agree along the arcs and along the arcs of a smoothing agree on its circles. -/
theorem eq_of_dartCircle_eq {P : PD} {s : P.State} {f : P.Dart → ℕ}
    (he : ∀ d, f (P.edge d) = f d) (hs : ∀ d, f (P.smooth s d) = f d) {d d' : P.Dart}
    (h : P.dartCircle s d = P.dartCircle s d') : f d = f d' := by
  replace h := (P.dartCircle_eq_iff_circleSetoid s d d').1 h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    exacts [(he x).symm, (hs x).symm]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable {W : SignedWord} {c : ℕ → ℕ}

/-- The name of the arc at a slot: the arc after a visit at an outgoing slot, the arc before it
else. -/
def slotName (c : ℕ → ℕ) (W : SignedWord) (x : Fin W.size × Fin 4) : ℕ :=
  if x = W.gauss.outEnd (slotVisit x) then c (W.position (slotVisit x))
  else c (W.position (W.gauss.next.symm (slotVisit x)))

/-- The name at an outgoing slot. -/
theorem slotName_outEnd (v : Fin W.size × Bool) :
    slotName c W (W.gauss.outEnd v) = c (W.position v) := by
  have hv : slotVisit (W.gauss.outEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.outEnd]
  rw [slotName, hv, if_pos rfl]

/-- The name at an incoming slot. -/
theorem slotName_inEnd (v : Fin W.size × Bool) :
    slotName c W (W.gauss.inEnd v) = c (W.position (W.gauss.next.symm v)) := by
  have hv : slotVisit (W.gauss.inEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.inEnd]
  rw [slotName, hv, if_neg (W.gauss.inEnd_ne_outEnd v v)]

/-- The arc before a visit follows the visit before it. -/
theorem position_symm_next (hv : W.Valid) (v : Fin W.size × Bool) :
    W.position (W.gauss.next.symm v) = arcBefore (2 * W.size) (W.position v) := by
  have h := hv.position_next (W.gauss.next.symm v)
  rw [Equiv.apply_symm_apply] at h
  have h1 := hv.position_lt (W.gauss.next.symm v)
  show _ = (W.position v + (2 * W.size - 1)) % (2 * W.size)
  rw [h]
  rcases Nat.lt_or_ge (W.position (W.gauss.next.symm v) + 1) (2 * W.size) with hl | hl
  · rw [Nat.mod_eq_of_lt hl, show W.position (W.gauss.next.symm v) + 1 + (2 * W.size - 1) =
      W.position (W.gauss.next.symm v) + 2 * W.size by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h1]
  · rw [show W.position (W.gauss.next.symm v) + 1 = 2 * W.size by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : 2 * W.size - 1 < 2 * W.size)]
    omega

/-- What the names of the circles satisfy at the crossings of a word. -/
def AreNames (b : Bool) (c : ℕ → ℕ) (W : SignedWord) : Prop :=
  ∀ a : Fin W.size,
    c (arcBefore (2 * W.size) (W.position (a, false))) ≠ c (W.position (a, false)) ∧
    if W.gauss.isPositive a = b then
      c (arcBefore (2 * W.size) (W.position (a, false))) = c (W.position (a, true)) ∧
      c (arcBefore (2 * W.size) (W.position (a, true))) = c (W.position (a, false))
    else
      c (arcBefore (2 * W.size) (W.position (a, false))) =
        c (arcBefore (2 * W.size) (W.position (a, true))) ∧
      c (W.position (a, false)) = c (W.position (a, true))

/-- **A word with names for the circles of a state is adequate on that side.** -/
theorem dartCircle_ne_of_areNames (hv : W.Valid) {b : Bool} (h : AreNames b c W)
    (hP : W.diagram.IsPlanar) (a : Fin W.size) :
    (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).dartCircle (fun _ => !b) (a, 0) ≠
      (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).dartCircle (fun _ => !b) (a, 2) := by
  have h0 : ∀ a : Fin W.size, slotName c W (a, 0) =
      c (arcBefore (2 * W.size) (W.position (a, false))) := fun a => by
    rw [← position_symm_next hv, ← slotName_inEnd (c := c)]
    rfl
  have h2 : ∀ a : Fin W.size, slotName c W (a, 2) = c (W.position (a, false)) := fun a => by
    rw [← slotName_outEnd (c := c)]
    rfl
  have hout : ∀ a : Fin W.size, slotName c W (a, if W.gauss.isPositive a then 1 else 3) =
      c (W.position (a, true)) := fun a => slotName_outEnd (c := c) (a, true)
  have hin : ∀ a : Fin W.size, slotName c W (a, if W.gauss.isPositive a then 3 else 1) =
      c (arcBefore (2 * W.size) (W.position (a, true))) := fun a =>
    (slotName_inEnd (c := c) (a, true)).trans (by rw [position_symm_next hv])
  intro he
  refine (h a).1 ?_
  rw [← h0, ← h2]
  refine eq_of_dartCircle_eq (f := slotName c W) (fun d => ?_) (fun d => ?_) he
  · show slotName c W (W.gauss.edgeFun d) = slotName c W d
    rcases W.gauss.eq_inEnd_or_outEnd d with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [W.gauss.edgeFun_inEnd, slotName_outEnd, slotName_inEnd]
    · rw [W.gauss.edgeFun_outEnd, slotName_outEnd, slotName_inEnd, Equiv.symm_apply_apply]
  · change Fin W.size × Fin 4 at d
    obtain ⟨a, i⟩ := d
    have hout := hout a
    have hin := hin a
    have h := (h a).2
    have key : slotName c W (a, if b = true then 1 else 3) = slotName c W (a, 0) ∧
        slotName c W (a, if b = true then 3 else 1) = slotName c W (a, 2) := by
      rw [h0, h2]
      generalize W.gauss.isPositive a = p at h hout hin
      cases p <;> cases b <;> simp_all
    show slotName c W (if PD.overOfOdd (fun _ : Fin W.size => true) (a, i) = !b then (a, i + 1)
      else (a, i - 1)) = slotName c W (a, i)
    rcases fin_four i with rfl | rfl | rfl | rfl <;> cases b
    exacts [key.1, key.1, key.2.symm, key.1.symm, key.2, key.2, key.1.symm, key.2.symm]

/-- An accepted state has names for its circles. -/
theorem exists_areNames_of_stateTest (hv : W.Valid) {b : Bool} (h : stateTest b W = true) :
    ∃ c, AreNames b c W := by
  simp only [stateTest, forceNat_eq, count_eq, Bool.cond_false_right, Bool.and_eq_true,
    Nat.ble_eq] at h
  obtain ⟨hm, h⟩ := h
  generalize circleNames _ _ _ = L at h
  rw [circleTest, every_eq, below_eq, List.all_eq_true] at h
  have hlen : 0 + W.word.length ≤ 64 := by
    rw [hv.length_word]
    exact (Nat.zero_add _).le.trans (hm.trans (by decide))
  have hpos : ∀ v : Fin W.size × Bool, entry (positions W.word 0) (visitCode v) = W.position v :=
    fun v => by rw [entry_positions _ _ _ hv.nodup hlen, if_pos (hv.visitCode_mem v), zero_add,
      SignedWord.position]
  refine ⟨entry L, fun a => ?_⟩
  have h := h a (List.mem_range.2 a.isLt)
  have hl : entry (positions W.word 0) (Nat.mul 2 a) = W.position (a, false) := hpos (a, false)
  have hu : entry (positions W.word 0) (Nat.add (Nat.mul 2 a) 1) = W.position (a, true) :=
    hpos (a, true)
  have hs : boolAt W.signs a = W.gauss.isPositive a := by
    rw [boolAt_eq, List.getD_eq_getElem _ _ a.isLt]
    rfl
  simp only [forceNat_eq, hl, hu, hs, sameBool_eq, Bool.cond_false_left, Bool.cond_false_right,
    Bool.and_eq_true, Bool.not_eq_true', beq_eq_decide, decide_eq_false_iff_not] at h
  refine ⟨h.1, ?_⟩
  replace h := h.2
  show if W.signs[a] = b then _ else _
  by_cases hb : W.signs[a] = b
  · rw [if_pos hb]
    rw [beq_iff_eq.2 hb, cond_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
    exact h
  · rw [if_neg hb]
    rw [beq_eq_false_iff_ne.2 hb, cond_false, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at h
    exact h

/-- **An accepted word is a semi-adequate diagram.** -/
theorem isAAdequate_or_isBAdequate_of_adequateTest (hv : W.Valid) (h : adequateTest W = true)
    (hP : W.diagram.IsPlanar) :
    (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).IsAAdequate ∨
      (PD.ofUnoriented W.diagram.toUnorientedDiagram hP).IsBAdequate := by
  rw [adequateTest, Bool.cond_true_left, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨c, hc⟩ := exists_areNames_of_stateTest hv h
    exact .inl ((PD.isAAdequate_iff_dartCircle_ne _).2 (dartCircle_ne_of_areNames hv hc hP))
  · obtain ⟨c, hc⟩ := exists_areNames_of_stateTest hv h
    exact .inr ((PD.isBAdequate_iff_dartCircle_ne _).2 (dartCircle_ne_of_areNames hv hc hP))

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}

/-- **The Jones polynomial `1` makes the knot of an accepted word trivial.** -/
theorem isotopic_unknot_of_adequateTest (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K)
    (hW : adequateTest W = true) (hP : P.IsDiagramOf o K₀) (hV : jones P o = 1) :
    K.IsotopicB Knot.unknot.toSphere := by
  obtain ⟨hv, L, hL, hK⟩ := h
  have hpl : W.diagram.IsPlanar := hL.isPlanar
  have hLP : (PD.ofUnoriented W.diagram.toUnorientedDiagram hpl).IsDiagramOf
      (PD.ofLinkOrientation W.diagram hpl) L :=
    PD.isDiagramOf_iff_represents.2
      (hL.of_isIso (W.diagram.isIso_toLinkDiagram_ofUnoriented hpl).symm)
  have hs := isAAdequate_or_isBAdequate_of_adequateTest hv hW hpl
  rcases hK with hK | hK
  · exact FurtherProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_isSemiAdequate
      ⟨K₀, h₀.symm, hP⟩ hV ⟨L, hK.symm, hLP⟩ hs
  · let o' : (PD.ofUnoriented W.diagram.toUnorientedDiagram hpl).Orientation :=
      ⟨fun x => !(PD.ofLinkOrientation W.diagram hpl).out x,
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_edge],
        fun x => by rw [(PD.ofLinkOrientation W.diagram hpl).out_opp],
        (PD.ofLinkOrientation W.diagram hpl).loopDir⟩
    exact FurtherProofs.JonesUnknot.isotopic_unknot_of_jones_eq_one_of_isSemiAdequate
      ⟨K₀, h₀.symm, hP⟩ hV ⟨L.reverse, by rw [Knot.Link.toSphere_reverse]; exact hK.symm,
        hLP.reverse (o' := o') fun _ => rfl⟩ hs

/-- The knot of an accepted word with Jones polynomial `1` has crossing number `0`. -/
theorem crossingNumber_eq_zero_of_adequateTest (h : W.IsCodeOf K) (h₀ : K₀.toSphere.IsotopicB K)
    (hW : adequateTest W = true) (hP : P.IsDiagramOf o K₀) (hV : jones P o = 1) :
    Knot.crossingNumber K₀ = 0 := by
  obtain ⟨D, hD, h0⟩ := Knot.exists_isDiagramOf_unknot_crossingNumber_eq_zero
  have hiso := Knot.Link.isotopic_of_isotopic_toSphere
    (h₀.trans (isotopic_unknot_of_adequateTest h h₀ hW hP hV))
  exact Nat.le_zero.1 (Nat.sInf_le ⟨D, hD.of_isotopic hiso.symm, h0⟩)

end RefinedNotions.JonesUnknot
