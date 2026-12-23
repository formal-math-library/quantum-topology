/-
From the strings of a network, as a pairing of points, to relations between diagram codes.
-/
import Canon.Lemmas.BMWPlanar.Model
import Canon.Lemmas.Diagram.MoveCircles
import Canon.Lemmas.Diagram.StraightenedPath

/-!
# From pairings of points to relations between diagram codes

A diagram code has the arcs of a state of `Canon.Lemmas.BMWPlanar.Model` when its crossings are
the boxes of the state and its arcs join the darts as the pairing of the state does
(`PlanarAlgebraB.BMW.Model.Presents`).  Such a code is determined by the state.  This file turns
relations between two states into relations between the codes:

* `PlanarAlgebraB.BMW.Model.Presents.iso`: states whose pairings agree on the darts, up to the
  order of the boxes and half turns of boxes, have codes that differ by a relabelling.

It also contains the first application, which serves as a pattern for the others: a zigzag in a
list of slices does not change the code (`PlanarAlgebraB.BMW.Model.Presents.iso_snake`).
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

/-! ### Diagram codes with the arcs of a state -/

/-- The diagram code `D` has the arcs of the state `S`: its crossings are the boxes with the
names `bn`, in this order, the arc of `D` at a dart ends at the partner of the dart in `S`, the
components of `D` without crossings are the closed strings of `S`, and the strand through the
darts `1` and `3` of a crossing passes over exactly if the flag of its box in the list `fl` is
`true`. -/
structure Presents (bn : List ℕ) (fl : List Bool) (S : St) (D : PD) : Prop where
  num : D.numCrossings = bn.length
  edge : ∀ d : D.Dart, S.e (Pt.dart (bn.getD (d.1 : ℕ) 0) d.2) =
    Pt.dart (bn.getD ((D.edge d).1 : ℕ) 0) (D.edge d).2
  loops : D.loops = S.loops
  isOver : ∀ d : D.Dart, D.isOver d = PD.overOfOdd (fun c : D.Crossing => fl.getD (c : ℕ) false) d

theorem Presents.apply_pt {bn : List ℕ} {fl : List Bool} {S : St} {D : PD}
    (h : Presents bn fl S D) (d : D.Dart) : S.e (pt bn d) = pt bn (D.edge d) :=
  h.edge d

/-- The darts of the boxes turned: the dart `k` of the box named `c` becomes its dart
`k + rn c`. -/
def turn (rn : ℕ → ZMod 4) : Pt → Pt
  | .dart c k => .dart c (k + rn c)
  | x => x

theorem turn_zero (x : Pt) : turn (fun _ => 0) x = x := by
  cases x <;> simp [turn]

/-- Two codes that have the arcs of two states differ by a relabelling when the boxes of the
states correspond, with the same names and flags, and the pairings agree on their darts after
half turns of some boxes. -/
theorem Presents.iso {bn bn' : List ℕ} {fl fl' : List Bool} {S S' : St} {D D' : PD}
    (h : Presents bn fl S D) (h' : Presents bn' fl' S' D') (hnd' : bn'.Nodup)
    (σ : Fin bn.length ≃ Fin bn'.length) (hσ : ∀ c, bn'.getD (σ c) 0 = bn.getD c 0)
    (hfl : ∀ c, fl'.getD (σ c) false = fl.getD c false)
    (rn : ℕ → ZMod 4) (hrn : ∀ c, rn c = 0 ∨ rn c = 2)
    (he : ∀ (c : Fin bn.length) (k : ZMod 4),
      S'.e (turn rn (Pt.dart (bn.getD c 0) k)) = turn rn (S.e (Pt.dart (bn.getD c 0) k)))
    (hl : S.loops = S'.loops) : D.Iso D' := by
  refine ⟨by rw [h.loops, h'.loops, hl], ?_⟩
  let ε : D.Crossing ≃ D'.Crossing :=
    (finCongr h.num).trans (σ.trans (finCongr h'.num.symm))
  have hε : ∀ c : D.Crossing, bn'.getD (ε c) 0 = bn.getD c 0 := fun c => hσ (finCongr h.num c)
  refine ⟨ε, fun c => rn (bn.getD c 0), fun c i => ?_, fun c i => ?_⟩
  · have h1 := h.edge (c, i)
    have h2 := he (finCongr h.num c) i
    simp only [finCongr_apply, Fin.val_cast] at h2
    rw [h1] at h2
    apply pt_injective hnd' (le_of_eq h'.num)
    rw [← h'.apply_pt]
    simp only [pt, hε]
    exact h2
  · rw [h'.isOver, h.isOver]
    have hfl' : fl'.getD (ε c) false = fl.getD c false := hfl (finCongr h.num c)
    have key : ∀ (j r : ZMod 4) (t : Bool), r = 0 ∨ r = 2 →
        (decide (j + r = 1 ∨ j + r = 3) == t) = (decide (j = 1 ∨ j = 3) == t) := by decide
    simp only [PD.overOfOdd]
    rw [hfl']
    exact key i _ _ (hrn _)

/-- Two codes that have the arcs of two states with the same boxes differ by a relabelling when
the states correspond on the darts of the boxes, up to a permutation that fixes all darts. -/
theorem Presents.iso_of_sim {bn : List ℕ} {fl : List Bool} {F F' : St} {D D' : PD}
    (hD : Presents bn fl F D) (hD' : Presents bn fl F' D') (hnd : bn.Nodup)
    {π : Equiv.Perm Pt} {L : Set Pt} (hsim : Sim π L F F')
    (hdart : ∀ c ∈ bn, ∀ k, Pt.dart c k ∈ L) (hπ : ∀ c k, π (Pt.dart c k) = Pt.dart c k)
    (hl : F.loops = F'.loops) : D.Iso D' := by
  refine hD.iso hD' hnd (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => 0)
    (fun _ => Or.inl rfl) (fun c k => ?_) hl
  rw [turn_zero, turn_zero]
  have hc : bn.getD c 0 ∈ bn := by
    rw [List.getD_eq_getElem _ _ c.2]
    exact List.getElem_mem _
  have h1 := hsim.agree _ (hdart _ hc k)
  have h2 := hD'.edge (finCongr hD'.num.symm c, k)
  simp only [finCongr_apply, Fin.val_cast] at h2
  rw [hπ, h2, hπ] at h1
  rw [h2, h1]

theorem exists_row_eq_one {S : St} {i : ℕ} (h : i < S.row.length) :
    ∃ (l r : List Pt) (p : Pt), S.row = l ++ p :: r ∧ l.length = i := by
  have h0 : S.row = S.row.take i ++ S.row.drop i := (List.take_append_drop i S.row).symm
  have hlen : (S.row.drop i).length = S.row.length - i := List.length_drop
  rcases hd : S.row.drop i with _ | ⟨p, r⟩
  · rw [hd] at hlen; simp at hlen; omega
  · exact ⟨S.row.take i, r, p, by rw [← hd]; exact h0, by simp; omega⟩

/-! ### A zigzag -/

/-- A cap and a cup that share a leg: the point that hung at the place of the zigzag is replaced
by the free leg of the cap, and nothing else changes. -/
theorem sim_snake {S : St} (hS : WF S) {m : ℕ} {i : ℕ} (hf : Fresh S (m, Slice.cap i))
    {l r : List Pt} {p : Pt} (hrow : S.row = l ++ p :: r) (b : Bool) :
    Sim (Equiv.swap p (Pt.leg m b)) {x | ∀ b', x ≠ Pt.leg m b'}
      ⟨detach S.e (Pt.leg m !b) p, l ++ Pt.leg m b :: r, S.loops⟩ S := by
  have he := hS.pairing.1
  have hne := hS.pairing.2
  have hleg : ∀ b', S.e (Pt.leg m b') = Pt.leg m (!b') ∧ Pt.leg m b' ∉ S.row :=
    fun b' => hf _ ⟨b', rfl⟩
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hpl : ∀ b', p ≠ Pt.leg m b' := fun b' h => (hleg b').2 (h ▸ hp)
  have hab : Pt.leg m (!b) ≠ p := fun h => hpl _ h.symm
  have hep : ∀ b', S.e p ≠ Pt.leg m b' := by
    intro b' h
    have h' : p = Pt.leg m (!b') := by rw [← he p, h, (hleg b').1]
    exact hpl _ h'
  have hnd := hS.nodup
  rw [hrow] at hnd
  refine
    { pairing := hS.pairing.detach _ _
      pairing' := hS.pairing
      closed := fun x hx b' h => hx (!b') (by rw [← he x, h, (hleg b').1])
      agree := fun x hx => ?_
      nodup' := hS.nodup
      marker' := hS.marker
      row := ?_
      row_mem := fun x hx b' h => (hleg b').2 (h ▸ hx) }
  · show detach S.e (Pt.leg m !b) p (Equiv.swap p (Pt.leg m b) x) =
      Equiv.swap p (Pt.leg m b) (S.e x)
    have hxl : ∀ b', x ≠ Pt.leg m b' := hx
    have hexl : ∀ b', S.e x ≠ Pt.leg m b' := fun b' h =>
      hxl (!b') (by rw [← he x, h, (hleg b').1])
    by_cases hxp : x = p
    · subst hxp
      rw [Equiv.swap_apply_left, detach_apply_eq_ite he hne hab,
        if_neg (by cases b <;> simp), if_neg (fun h => hpl _ h.symm), if_pos (hleg b).1,
        Equiv.swap_apply_of_ne_of_ne (hne x) (hep b)]
    · rw [Equiv.swap_apply_of_ne_of_ne hxp (hxl b), detach_apply_eq_ite he hne hab,
        if_neg (hxl _), if_neg hxp, if_neg (hexl _)]
      by_cases hexp : S.e x = p
      · rw [if_pos hexp, hexp, Equiv.swap_apply_left, (hleg (!b)).1, Bool.not_not]
      · rw [if_neg hexp, Equiv.swap_apply_of_ne_of_ne hexp (hexl b)]
  · show l ++ Pt.leg m b :: r = (S.row).map (Equiv.swap p (Pt.leg m b))
    rw [hrow, List.map_append, List.map_cons, Equiv.swap_apply_left]
    have hfix : ∀ y ∈ l ++ r, Equiv.swap p (Pt.leg m b) y = y := by
      intro y hy
      have hy' : y ∈ S.row := by
        rw [hrow]
        rcases List.mem_append.1 hy with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) (fun h => (hleg b).2 (h ▸ hy'))
      subst h
      have := List.nodup_middle.1 hnd
      exact (List.nodup_cons.1 this).1 hy
    have hl' : l.map (Equiv.swap p (Pt.leg m b)) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun y hy => hfix y (List.mem_append_left _ hy)
    have hr' : r.map (Equiv.swap p (Pt.leg m b)) = r := by
      conv_rhs => rw [← List.map_id r]
      exact List.map_congr_left fun y hy => hfix y (List.mem_append_right _ hy)
    rw [hl', hr']

/-- The states read off a list of named slices with a zigzag, a cap with a cup at its right leg,
and off the list without the zigzag. -/
theorem runWord_snake_left {S : St} {m m' i : ℕ} (hf : Fresh S (m, Slice.cap i))
    {l r : List Pt} {p : Pt} (hrow : S.row = l ++ p :: r) (hl : l.length = i) :
    runWord [(m, Slice.cap i), (m', Slice.cup (i + 1))] S =
      ⟨detach S.e (Pt.leg m true) p, l ++ Pt.leg m false :: r, S.loops⟩ := by
  have h1 : runWord [(m, Slice.cap i), (m', Slice.cup (i + 1))] S =
      cupStep (i + 1) (capStep m i S) := rfl
  have hleg : S.e (Pt.leg m true) = Pt.leg m false := (hf _ ⟨true, rfl⟩).1
  have hp : Pt.leg m false ≠ p := fun h =>
    (hf _ ⟨false, rfl⟩).2 (by rw [hrow, h]; simp)
  rw [h1, capStep_of_row m hrow hl,
    cupStep_of_row (l := l ++ [Pt.leg m false]) (p := Pt.leg m true) (q := p) (r := r)
      (by simp) (by simp [hl])]
  simp only [hleg, if_neg hp, List.append_assoc, List.singleton_append, Nat.add_zero]

/-- The states read off a list of named slices with a zigzag, a cap with a cup at its left leg,
and off the list without the zigzag. -/
theorem runWord_snake_right {S : St} (hS : WF S) {m m' i : ℕ}
    (hf : Fresh S (m, Slice.cap (i + 1))) {l r : List Pt} {p : Pt} (hrow : S.row = l ++ p :: r)
    (hl : l.length = i) :
    runWord [(m, Slice.cap (i + 1)), (m', Slice.cup i)] S =
      ⟨detach S.e (Pt.leg m false) p, l ++ Pt.leg m true :: r, S.loops⟩ := by
  have h1 : runWord [(m, Slice.cap (i + 1)), (m', Slice.cup i)] S =
      cupStep i (capStep m (i + 1) S) := rfl
  have he := hS.pairing.1
  have hne := hS.pairing.2
  have hp : Pt.leg m false ≠ p := fun h =>
    (hf _ ⟨false, rfl⟩).2 (by rw [hrow, h]; simp)
  have hleg : S.e (Pt.leg m true) = Pt.leg m false := (hf _ ⟨true, rfl⟩).1
  have hep : S.e p ≠ Pt.leg m false := fun h => by
    have : p = Pt.leg m true := by rw [← he p, h, (hf _ ⟨false, rfl⟩).1]; rfl
    exact (hf _ ⟨true, rfl⟩).2 (by rw [hrow, ← this]; simp)
  rw [h1, capStep_of_row (l := l ++ [p]) (r := r) m (by simp [hrow]) (by simp [hl]),
    cupStep_of_row (l := l) (p := p) (q := Pt.leg m false) (r := Pt.leg m true :: r)
      (by simp) hl]
  have hcomm : detach S.e p (Pt.leg m false) = detach S.e (Pt.leg m false) p :=
    detach_comm he hne (fun h => hp h.symm)
  simp only [hcomm, if_neg hep, Nat.add_zero]

/-- **A zigzag does not change the code.**  Codes that have the arcs of the states read off a
list of named slices with a zigzag and off the list without it differ by a relabelling.  The
zigzag is a cap with a cup at its right leg (`b = false`: the slices `cap i`, `cup (i + 1)`) or
at its left leg (`b = true`: the slices `cap (i + 1)`, `cup i`). -/
theorem Presents.iso_snake {nu nv nl : List (ℕ × Slice Label)} {m m' i : ℕ} (b : Bool)
    (hnl : nl = if b then [(m, Slice.cap (i + 1)), (m', Slice.cup i)]
      else [(m, Slice.cap i), (m', Slice.cup (i + 1))])
    (hadm : Admissible (nu ++ nl ++ nv)) (hi : i < (runWord nu init).row.length)
    {fl : List Bool} {D D' : PD}
    (hD : Presents (boxNames (nu ++ nv)) fl (runWord (nu ++ nl ++ nv) init) D)
    (hD' : Presents (boxNames (nu ++ nv)) fl (runWord (nu ++ nv) init) D') : D.Iso D' := by
  have hadm₀ : Admissible (nu ++ nv) :=
    List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu nl)
      (List.Sublist.refl nv)) hadm
  have hS₀ : WF (runWord nu init) := wf_runWord_init hadm.left.left
  obtain ⟨l, r, p, hrow, hl⟩ := exists_row_eq_one hi
  have hp : p ∈ (runWord nu init).row := by rw [hrow]; simp
  have hmem : (m, (if b then Slice.cap (i + 1) else Slice.cap i : Slice Label)) ∈ nl := by
    rw [hnl]; cases b <;> simp
  have hfm : ∀ j, Fresh (runWord nu init) (m, (Slice.cap j : Slice Label)) := fun j x hx =>
    fresh_runWord_init hadm.left hmem x (by cases b <;> exact hx)
  have hrun : runWord (nu ++ nl ++ nv) init =
      runWord nv ⟨detach (runWord nu init).e (Pt.leg m !b) p, l ++ Pt.leg m b :: r,
        (runWord nu init).loops⟩ := by
    rw [runWord_append, runWord_append, hnl]
    cases b
    · rw [if_neg (by simp), runWord_snake_left (hfm i) hrow hl]
      rfl
    · rw [if_pos rfl, runWord_snake_right hS₀ (hfm (i + 1)) hrow hl]
      rfl
  have hsim := sim_snake hS₀ (hfm i) hrow b
  have hf : ∀ ng ∈ nv, ∀ x ∈ named ng, x ∈ {x | ∀ b', x ≠ Pt.leg m b'} ∧
      Equiv.swap p (Pt.leg m b) x = x ∧ x ∉ (runWord nu init).row := by
    intro ng hng x hx
    have hfr := fresh_runWord_init hadm₀ hng x hx
    have hdis : ∀ b', x ≠ Pt.leg m b' := by
      rintro b' rfl
      refine Set.disjoint_left.1 (hadm.disjoint (List.mem_append_right _ hmem) hng) ?_ hx
      cases b <;> exact ⟨b', rfl⟩
    exact ⟨hdis, Equiv.swap_apply_of_ne_of_ne (fun h => hfr.2 (h ▸ hp)) (hdis b), hfr.2⟩
  obtain ⟨L', -, hdart, hsim', hloops⟩ := hsim.runWord hadm.right hf
  rw [hrun] at hD
  rw [runWord_append] at hD'
  refine hD.iso_of_sim hD' (nodup_boxNames hadm₀) hsim'
    (fun c _ k => hdart c k fun b' => by simp) (fun c k => ?_) (by simpa using hloops)
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hS₀.marker p hp c k h.symm) (by simp)

end Model

end BMW

end PlanarAlgebraB
