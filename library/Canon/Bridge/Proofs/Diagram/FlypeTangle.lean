import Canon.Other.Proofs.Knot.Diagram.Flype
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SumPlanarity

/-!
# Labels and colourings of tangle codes

A labelling of a tangle code gives a value to every slot and end and goes with the edges through a
map of the values. Labellings pass through joins, so a labelling of three tangles in a row that
matches at the joins describes the numerator closure of their sum edge by edge.

A colouring is constant along edges and round crossings. On a planar tangle code with four ends
the colourings separate opposite ends only together with neighbours, and two neighbouring ends
that no colouring separates bound one face: the value of a function of faces is the same from
both ends.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.label_edge_closure`
* `Canon.UnorientedVirtualTangleDiagram.IsColouring.pairs`
* `Canon.UnorientedVirtualTangleDiagram.face_gap`
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum Function

variable {b b' : ℕ} {α : Type*} {E : α → α}

/-- Values at the slots and ends that go with the edges through the map `E`. -/
def IsLabelling (T : UnorientedVirtualTangleDiagram b) (E : α → α) (L : T.Place → α) : Prop :=
  ∀ x, L (T.edge x) = E (L x)

/-- Two values may meet at a join: each is the image of the other. -/
def LabelsMeet (E : α → α) (u v : α) : Prop := v = E u ∧ u = E v

/-- A labelling passes through a join of two ends whose values meet. -/
theorem IsLabelling.joinLastEnds {J : UnorientedVirtualTangleDiagram (b + 2)} {L : J.Place → α}
    (hL : J.IsLabelling E L)
    (h : LabelsMeet E (L (inr ⟨b, by omega⟩)) (L (inr ⟨b + 1, by omega⟩))) :
    J.joinLastEnds.IsLabelling E fun x => L (keepEnds _ x) := by
  intro x
  refine (congrArg L (keepEnds_edge_joinLastEnds (J := J) x)).trans ?_
  unfold throughJoin
  dsimp only
  split_ifs with h₁ h₂
  · rw [hL (inr ⟨b + 1, by omega⟩), ← h.2, ← h₁, hL]
  · rw [hL (inr ⟨b, by omega⟩), ← h.1, ← h₂, hL]
  · exact hL _

/-- A labelling of a code is one of the code with its ends renumbered. -/
theorem IsLabelling.renumberEnds {T : UnorientedVirtualTangleDiagram b} {L : T.Place → α}
    (hL : T.IsLabelling E L) (σ : Fin b ≃ Fin b') :
    (T.renumberEnds σ).IsLabelling E fun x => L (Sum.map id σ.symm x) := by
  intro x
  show L (Sum.map id σ.symm (Sum.map id σ (T.edge (Sum.map id σ.symm x)))) = _
  rw [← hL]
  rcases T.edge _ with c | j <;> simp

/-- Labellings of two codes label the codes drawn apart. -/
theorem IsLabelling.juxtapose {T : UnorientedVirtualTangleDiagram b}
    {S : UnorientedVirtualTangleDiagram b'} {L : T.Place → α} {M : S.Place → α}
    (hL : T.IsLabelling E L) (hM : S.IsLabelling E M) :
    (T.juxtapose S).IsLabelling E fun x => Sum.elim L M ((juxtaposeEquiv _ _ b b').symm x) := by
  intro x
  show Sum.elim L M ((juxtaposeEquiv _ _ b b').symm
    (juxtaposeEquiv _ _ b b' (Sum.map T.edge S.edge ((juxtaposeEquiv _ _ b b').symm x)))) =
      E (Sum.elim L M ((juxtaposeEquiv _ _ b b').symm x))
  rw [Equiv.symm_apply_apply]
  generalize (juxtaposeEquiv _ _ b b').symm x = y
  cases y <;> simp [hL _, hM _]

/-- The values of a sum of two labelled tangles. -/
def sumLabel {T S : UnorientedVirtualTangleDiagram 4} (L : T.Place → α) (M : S.Place → α) :
    (T.sum S).Place → α
  | inl z => Fin.addCases (motive := fun _ => α) (fun a => L (inl (a, z.2)))
      (fun a => M (inl (a, z.2))) z.1
  | inr i => ![L (inr 0), M (inr 1), M (inr 2), L (inr 3)] i

/-- Two labelled tangles whose values meet at the joins give a labelled sum. -/
theorem IsLabelling.sum {T S : UnorientedVirtualTangleDiagram 4} {L : T.Place → α}
    {M : S.Place → α} (hL : T.IsLabelling E L) (hM : S.IsLabelling E M)
    (h₁ : LabelsMeet E (L (inr 1)) (M (inr 0))) (h₂ : LabelsMeet E (L (inr 2)) (M (inr 3))) :
    (T.sum S).IsLabelling E (sumLabel L M) := by
  have h₀ := (hL.juxtapose hM).renumberEnds sumOrder
  let L₀ : ((T.juxtapose S).renumberEnds sumOrder).Place → α := fun x =>
    Sum.elim L M ((juxtaposeEquiv _ _ 4 4).symm (Sum.map id sumOrder.symm x))
  have val : ∀ (k : Fin 8) (i : Fin 4),
      (sumOrder.symm k = Fin.castAdd 4 i → L₀ (inr k) = L (inr i)) ∧
      (sumOrder.symm k = Fin.natAdd 4 i → L₀ (inr k) = M (inr i)) := by
    intro k i
    refine ⟨fun hk => ?_, fun hk => ?_⟩ <;>
      (show Sum.elim L M ((juxtaposeEquiv _ _ 4 4).symm (inr (sumOrder.symm k))) = _
       rw [hk])
    · rw [show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm (inr (Fin.castAdd 4 i)) =
        inl (inr i) from (Equiv.symm_apply_eq _).2 rfl]
      rfl
    · rw [show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm (inr (Fin.natAdd 4 i)) =
        inr (inr i) from (Equiv.symm_apply_eq _).2 rfl]
      rfl
  have a₁ : L₀ (inr 6) = L (inr 2) := (val 6 2).1 (by decide)
  have b₁ : L₀ (inr 7) = M (inr 3) := (val 7 3).2 (by decide)
  have a₂ : L₀ (inr 4) = L (inr 1) := (val 4 1).1 (by decide)
  have b₂ : L₀ (inr 5) = M (inr 0) := (val 5 0).2 (by decide)
  have h₃ := h₀.joinLastEnds (b := 6) (by
    show LabelsMeet E (L₀ (inr 6)) (L₀ (inr 7))
    rw [a₁, b₁]
    exact h₂)
  have h₄ := h₃.joinLastEnds (b := 4) (by
    show LabelsMeet E (L₀ (inr 4)) (L₀ (inr 5))
    rw [a₂, b₂]
    exact h₁)
  have e : ∀ x : (T.sum S).Place, sumLabel L M x =
      L₀ (keepEnds (b := 6) _ (keepEnds (b := 4) _ x)) := by
    rintro (⟨c, s⟩ | i)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) c
      · show Fin.addCases (motive := fun _ => α) (fun a => L (inl (a, s)))
            (fun a => M (inl (a, s))) (Fin.castAdd _ a) =
          Sum.elim L M ((juxtaposeEquiv _ _ 4 4).symm (inl (Fin.castAdd _ a, s)))
        rw [Fin.addCases_left, show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm
          (inl (Fin.castAdd _ a, s)) = inl (inl (a, s)) from (Equiv.symm_apply_eq _).2 rfl]
        rfl
      · show Fin.addCases (motive := fun _ => α) (fun a => L (inl (a, s)))
            (fun a => M (inl (a, s))) (Fin.natAdd _ a) =
          Sum.elim L M ((juxtaposeEquiv _ _ 4 4).symm (inl (Fin.natAdd _ a, s)))
        rw [Fin.addCases_right, show (juxtaposeEquiv T.numCrossings S.numCrossings 4 4).symm
          (inl (Fin.natAdd _ a, s)) = inr (inl (a, s)) from (Equiv.symm_apply_eq _).2 rfl]
        rfl
    · fin_cases i
      exacts [((val 0 0).1 (by decide)).symm, ((val 1 1).2 (by decide)).symm,
        ((val 2 2).2 (by decide)).symm, ((val 3 3).1 (by decide)).symm]
  intro x
  rw [e, e]
  exact h₄ x

/-- A labelling of a tangle whose values meet at the two outer joins gives the edges of its
numerator closure. -/
theorem IsLabelling.edge_numeratorClosure {T : UnorientedVirtualTangleDiagram 4} {L : T.Place → α}
    (hL : T.IsLabelling E L) (h : LabelsMeet E (L (inr 0)) (L (inr 1)))
    (h' : LabelsMeet E (L (inr 2)) (L (inr 3))) (x : Fin T.numCrossings × Fin 4) :
    L (inl (T.numeratorClosure.edge x)) = E (L (inl x)) := by
  have h₁ := hL.joinLastEnds (b := 2) h'
  have h₂ := h₁.joinLastEnds (b := 0) h
  have e := h₂ (inl x)
  rcases hy : ((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)).edge (inl x) with y | i
  · rw [hy] at e
    have : (T.numeratorClosure).edge x = y := by
      show Equiv.sumEmpty _ _ (((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)).edge (inl x)) = y
      rw [hy]
      rfl
    rw [this]
    exact e
  · exact i.elim0

/-- The values at the crossings of three tangles in a row. -/
def rowLabel {A B C : UnorientedVirtualTangleDiagram 4} (LA : A.Place → α) (LB : B.Place → α)
    (LC : C.Place → α) (z : Fin (((A.sum B).sum C).numeratorClosure).numCrossings × Fin 4) : α :=
  sumLabel (sumLabel LA LB) LC (inl z)

/-- The edges of the closure of three labelled tangles in a row whose values meet at all joins go
with the values. -/
theorem label_edge_closure {A B C : UnorientedVirtualTangleDiagram 4} {LA : A.Place → α}
    {LB : B.Place → α} {LC : C.Place → α} (hA : A.IsLabelling E LA) (hB : B.IsLabelling E LB)
    (hC : C.IsLabelling E LC) (m₁ : LabelsMeet E (LA (inr 1)) (LB (inr 0)))
    (m₂ : LabelsMeet E (LA (inr 2)) (LB (inr 3))) (m₃ : LabelsMeet E (LB (inr 1)) (LC (inr 0)))
    (m₄ : LabelsMeet E (LB (inr 2)) (LC (inr 3))) (m₅ : LabelsMeet E (LA (inr 0)) (LC (inr 1)))
    (m₆ : LabelsMeet E (LC (inr 2)) (LA (inr 3)))
    (x : Fin (((A.sum B).sum C).numeratorClosure).numCrossings × Fin 4) :
    rowLabel LA LB LC ((((A.sum B).sum C).numeratorClosure).edge x) =
      E (rowLabel LA LB LC x) :=
  ((hA.sum hB m₁ m₂).sum hC m₃ m₄).edge_numeratorClosure m₅ m₆ x

/-! ### Colourings -/

/-- Values that are constant along the edges and round each crossing. -/
structure IsColouring (T : UnorientedVirtualTangleDiagram b) (χ : T.Place → ZMod 2) : Prop where
  /-- Constant along edges. -/
  edge : ∀ x, χ (T.edge x) = χ x
  /-- Constant round crossings. -/
  slot : ∀ c s, χ (inl (c, s + 1)) = χ (inl (c, s))

/-- Two ends that no colouring separates. -/
def Linked (T : UnorientedVirtualTangleDiagram b) (i j : Fin b) : Prop :=
  ∀ χ, T.IsColouring χ → χ (inr i) = χ (inr j)

variable {T : UnorientedVirtualTangleDiagram b} {χ : T.Place → ZMod 2}

/-- A colouring gives one value to all slots of a crossing. -/
theorem IsColouring.slot_eq (h : T.IsColouring χ) (c : Fin T.numCrossings) (s : Fin 4) :
    χ (inl (c, s)) = χ (inl (c, 0)) := by
  fin_cases s
  · rfl
  · exact h.slot c 0
  · exact (h.slot c 1).trans (h.slot c 0)
  · exact (h.slot c 2).trans ((h.slot c 1).trans (h.slot c 0))

/-- A colouring is a cycle of edges. -/
theorem IsColouring.isEdgeCycle (h : T.IsColouring χ) : T.IsEdgeCycle χ :=
  ⟨h.edge, fun c => by
    rw [Fin.sum_univ_four, h.slot_eq c 1, h.slot_eq c 2, h.slot_eq c 3]
    generalize χ (inl (c, 0)) = a
    revert a
    decide⟩

/-- The colouring that singles out an edge between two ends. -/
theorem isColouring_edge {i j : Fin b} (h : T.edge (inr i) = inr j) :
    T.IsColouring fun x => if x = inr i ∨ x = inr j then 1 else 0 := by
  have h' : T.edge (inr j) = inr i := by rw [← h, T.edge_edge]
  refine ⟨fun x => ?_, fun c s => by simp⟩
  have e : ∀ y, (T.edge x = y ↔ x = T.edge y) := fun y =>
    ⟨fun e => by rw [← e, T.edge_edge], fun e => by rw [e, T.edge_edge]⟩
  simp only [e, h, h', or_comm]

/-- The ends of an edge are not linked with any other end. -/
theorem not_linked_of_edge {i j k : Fin b} (h : T.edge (inr i) = inr j) (hi : k ≠ i) (hj : k ≠ j) :
    ¬ T.Linked i k := fun hl => by
  have := hl _ (isColouring_edge h)
  simp [hi, hj] at this

variable {T : UnorientedVirtualTangleDiagram 4} {χ : T.Place → ZMod 2}

/-- The turn round the outer vertex of four ends. -/
theorem turn_inr_four : ∀ i : Fin 4, T.turn (inr i) = inr (i - 1) := by
  intro i
  refine congrArg inr (Fin.ext ?_)
  revert i
  decide

/-- On a planar code a colouring does not separate the two pairs of opposite ends. -/
theorem IsColouring.not_crossed (h : T.IsColouring χ) (hT : T.IsPlanar) (h0 : χ (inr 0) = 1)
    (h1 : χ (inr 1) = 0) (h2 : χ (inr 2) = 1) (h3 : χ (inr 3) = 0) : False := by
  obtain ⟨P, hP, hrim⟩ := hT.exists_potential h.isEdgeCycle
  have key : ∀ u v : ZMod 2, u = v → ∀ p : ZMod 2, (1 + u) * (p + v) = (1 + u) * p := by decide
  have hδ : T.IsColouring fun x => (1 + χ x) * P x := by
    refine ⟨fun x => ?_, fun c s => ?_⟩
    · show (1 + χ (T.edge x)) * P (T.edge x) = (1 + χ x) * P x
      rw [h.edge, hP.1]
      exact key _ _ rfl _
    · show (1 + χ (inl (c, s + 1))) * P (inl (c, s + 1)) = (1 + χ (inl (c, s))) * P (inl (c, s))
      rw [h.slot, hP.2]
      exact key _ _ rfl _
  have hsum := hδ.isEdgeCycle.sum_ends
  simp only [Fin.sum_univ_four, h0, h1, h2, h3] at hsum
  have e1 := hrim 3 2 (turn_inr_four 3)
  have e2 := hrim 2 1 (turn_inr_four 2)
  rw [h3] at e1
  rw [h2, e1] at e2
  revert hsum
  rw [e2]
  generalize P (inr 0) = u
  generalize P (inr 2) = v
  generalize P (inr 3) = w
  revert u v w
  decide

/-- A colouring of a planar code either gives the ends `0`, `1` one value and `2`, `3` one value,
or gives `0`, `3` one value and `1`, `2` one value. -/
theorem IsColouring.pairs (h : T.IsColouring χ) (hT : T.IsPlanar) :
    (χ (inr 0) = χ (inr 1) ∧ χ (inr 2) = χ (inr 3)) ∨
      (χ (inr 0) = χ (inr 3) ∧ χ (inr 1) = χ (inr 2)) := by
  have hsum := h.isEdgeCycle.sum_ends
  simp only [Fin.sum_univ_four] at hsum
  have hc : ∀ a : ZMod 2, T.IsColouring fun x => χ x + a := fun a =>
    ⟨fun x => by rw [h.edge], fun c s => by rw [h.slot]⟩
  have n₀ : ¬ (χ (inr 0) = 1 ∧ χ (inr 1) = 0 ∧ χ (inr 2) = 1 ∧ χ (inr 3) = 0) :=
    fun ⟨a, b, c, d⟩ => h.not_crossed hT a b c d
  have n₁ : ¬ (χ (inr 0) + 1 = 1 ∧ χ (inr 1) + 1 = 0 ∧ χ (inr 2) + 1 = 1 ∧
      χ (inr 3) + 1 = 0) :=
    fun ⟨a, b, c, d⟩ => (hc 1).not_crossed hT a b c d
  revert hsum n₀ n₁
  generalize χ (inr 0) = a
  generalize χ (inr 1) = b
  generalize χ (inr 2) = c
  generalize χ (inr 3) = d
  revert a b c d
  decide

/-- Two neighbouring linked ends with slots: a function of faces has one value between them.
The hypothesis on `F` says that it is constant round faces inside the tangle. -/
theorem face_gap (hT : T.IsPlanar) {i : Fin 4} {s s' : Fin T.numCrossings × Fin 4}
    (hs : T.edge (inr i) = inl s) (hs' : T.edge (inr (i - 1)) = inl s')
    (hl : T.Linked i (i - 1)) (F : Fin T.numCrossings × Fin 4 → ZMod 2)
    (hF : ∀ z w, T.edge (inl z) = inl w → F w = F (z.1, z.2 + 1)) :
    F (s'.1, s'.2 + 1) = F s := by
  let g : T.Place → ZMod 2 := fun x => Sum.elim (fun z => F z + F (z.1, z.2 + 1))
    (fun k => Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k))) x
  let G : T.Place → ZMod 2 := fun x => Sum.elim F
    (fun k => Sum.elim (fun z => F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k))) x
  have hinl : ∀ {z : Fin T.numCrossings × Fin 4} {k : Fin 4}, T.edge (inl z) = inr k →
      T.edge (inr k) = inl z := fun e => by rw [← e, T.edge_edge]
  have hg : T.IsEdgeCycle g := by
    refine ⟨?_, fun c => ?_⟩
    · rintro (z | k)
      · rcases hw : T.edge (inl z) with w | k
        · have h₁ := hF z w hw
          have h₂ := hF w z (by rw [← hw, T.edge_edge])
          show F w + F (w.1, w.2 + 1) = F z + F (z.1, z.2 + 1)
          rw [h₁, ← h₂, add_comm]
        · show Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k)) = _
          rw [hinl hw]
          rfl
      · rcases hw : T.edge (inr k) with w | l
        · show F w + F (w.1, w.2 + 1) =
            Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k))
          rw [hw]
          rfl
        · have hl' : T.edge (inr l) = inr k := by rw [← hw, T.edge_edge]
          show Sum.elim _ _ (T.edge (inr l)) =
            Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => (0 : ZMod 2)) (T.edge (inr k))
          rw [hw, hl']
          rfl
    · show ∑ t, (F (c, t) + F (c, t + 1)) = 0
      simp only [Fin.sum_univ_four]
      show F (c, 0) + F (c, 1) + (F (c, 1) + F (c, 2)) + (F (c, 2) + F (c, 3)) +
        (F (c, 3) + F (c, 0)) = 0
      generalize F (c, 0) = a
      generalize F (c, 1) = b
      generalize F (c, 2) = d
      generalize F (c, 3) = e
      revert a b d e
      decide
  have hG : T.IsPotential g G := by
    refine ⟨?_, fun c t => ?_⟩
    · have e : ∀ u v : ZMod 2, v = u + (u + v) ∧ u = v + (u + v) := by decide
      rintro (z | k)
      · rcases hw : T.edge (inl z) with w | k
        · show F w = F z + (F z + F (z.1, z.2 + 1))
          rw [hF z w hw]
          exact (e _ _).1
        · show Sum.elim (fun z => F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k)) =
            F z + (F z + F (z.1, z.2 + 1))
          rw [hinl hw]
          exact (e _ _).1
      · rcases hw : T.edge (inr k) with w | l
        · show F w = Sum.elim (fun z => F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k)) +
            Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k))
          rw [hw]
          exact (e _ _).2
        · have hl' : T.edge (inr l) = inr k := by rw [← hw, T.edge_edge]
          show Sum.elim _ _ (T.edge (inr l)) =
            Sum.elim (fun z => F (z.1, z.2 + 1)) (fun _ => (0 : ZMod 2)) (T.edge (inr k)) +
            Sum.elim (fun z => F z + F (z.1, z.2 + 1)) (fun _ => 0) (T.edge (inr k))
          rw [hw, hl']
          exact (add_zero 0).symm
    · show F (c, t + 1) = F (c, t) + (F (c, t) + F (c, t + 1))
      generalize F (c, t + 1) = a
      generalize F (c, t) = b
      revert a b
      decide
  obtain ⟨P, hP, hrim⟩ := hT.exists_potential hg
  have hδ : T.IsColouring fun x => G x + P x := by
    have e : ∀ a b g : ZMod 2, a + g + (b + g) = a + b := by decide
    exact ⟨fun x => by rw [hG.1, hP.1]; exact e _ _ _,
      fun c t => by rw [hG.2, hP.2]; exact e _ _ _⟩
  have key := hl _ hδ
  have hr := hrim i (i - 1) (turn_inr_four i)
  have gi : g (inr i) = F s + F (s.1, s.2 + 1) := by
    show Sum.elim _ _ (T.edge (inr i)) = _
    rw [hs]
    rfl
  have Gi : G (inr i) = F (s.1, s.2 + 1) := by
    show Sum.elim _ _ (T.edge (inr i)) = _
    rw [hs]
    rfl
  have Gj : G (inr (i - 1)) = F (s'.1, s'.2 + 1) := by
    show Sum.elim _ _ (T.edge (inr (i - 1))) = _
    rw [hs']
    rfl
  rw [hr, gi, Gi, Gj] at key
  revert key
  generalize F (s'.1, s'.2 + 1) = a
  generalize F (s.1, s.2 + 1) = b
  generalize F s = d
  generalize P (inr i) = p
  revert a b d p
  decide

end Canon.UnorientedVirtualTangleDiagram
