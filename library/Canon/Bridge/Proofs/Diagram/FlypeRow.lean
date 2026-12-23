import Canon.Bridge.Proofs.Diagram.FlypeTangle
import Canon.Other.Proofs.Lemmas.Knot.FlypeInvariance

/-!
# Two tangles and a crossing in a row

A flype of `Canon.UnorientedDiagram` takes the closure of a tangle, a crossing and a tangle in a
row to the closure of the first tangle, the second one turned over and the crossing.  For a
connected reduced closure no colouring of either tangle separates the ends `0`, `1` or the ends
`2`, `3`, and the ends `0`, `3` of the first or the ends `1`, `2` of the second are linked.  So an
end goes to a slot or straight to the end beside it on its level, one of the tangles has all four
ends at slots, and the edges of the two closures are read off the tangles.

## Main results

* `Canon.FlypeRow.rowShape`: what connectedness and reducedness give.
* `Canon.FlypeRow.edge_before`, `Canon.FlypeRow.edge_after`: the edges of the two closures.
-/

namespace Canon

open Sum UnorientedVirtualTangleDiagram

namespace UnorientedDiagram

/-- On a connected code whose crossing `c` is not nugatory, values that are constant along edges
and round the other crossings are constant. -/
theorem eq_of_turnExcept_invariant {α : Type*} {D : UnorientedDiagram} (hc : D.IsConnected)
    {c : Fin D.numCrossings} (hr : ¬ D.IsNugatory c) (φ : Fin D.numCrossings × Fin 4 → α)
    (he : ∀ x, φ (D.edge x) = φ x) (ht : ∀ x, x.1 ≠ c → φ (D.turn x) = φ x)
    (x y : Fin D.numCrossings × Fin 4) : φ x = φ y := by
  classical
  have hturn : D.turn.Injective := fun a b hab => by
    simpa [turn, Prod.ext_iff] using hab
  have hexc : (D.turnExcept c).Injective := fun a b hab => by
    unfold turnExcept turn at hab
    split_ifs at hab with ha hb hb
    · exact hab
    · exact absurd ((congrArg Prod.fst hab).symm.trans ha) hb
    · exact absurd ((congrArg Prod.fst hab).trans hb) ha
    · simpa [Prod.ext_iff] using hab
  have hle : generatedSetoid D.edge (D.turnExcept c) ≤ Setoid.ker φ := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    · exact (he a).symm
    · show φ a = φ (D.turnExcept c a)
      unfold turnExcept
      split_ifs with h
      · rfl
      · exact (ht a h).symm
  have h₁ : numClassesUnder D.edge (D.turnExcept c) ≤ 1 := by
    have := not_lt.1 hr
    unfold IsConnected numPieces at hc
    omega
  rw [numClassesUnder_eq_card_quotient D.edge.injective hexc] at h₁
  have : Subsingleton (Quotient (generatedSetoid D.edge (D.turnExcept c))) :=
    Finite.card_le_one_iff_subsingleton.1 h₁
  exact hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))

end UnorientedDiagram

namespace FlypeRow

/-- Three functions on three blocks, as one function. -/
def cases3 {β : Type*} {n m k : ℕ} (f : Fin n → β) (g : Fin m → β) (h : Fin k → β) :
    Fin (n + m + k) → β :=
  Fin.addCases (Fin.addCases f g) h

theorem cases3_first {β : Type*} {n m k : ℕ} (f : Fin n → β) (g : Fin m → β) (h : Fin k → β)
    (a : Fin n) : cases3 f g h (Fin.castAdd k (Fin.castAdd m a)) = f a :=
  (Fin.addCases_left _).trans (Fin.addCases_left _)

theorem cases3_second {β : Type*} {n m k : ℕ} (f : Fin n → β) (g : Fin m → β) (h : Fin k → β)
    (a : Fin m) : cases3 f g h (Fin.castAdd k (Fin.natAdd n a)) = g a :=
  (Fin.addCases_left _).trans (Fin.addCases_right _)

theorem cases3_third {β : Type*} {n m k : ℕ} (f : Fin n → β) (g : Fin m → β) (h : Fin k → β)
    (a : Fin k) : cases3 f g h (Fin.natAdd (n + m) a) = h a :=
  Fin.addCases_right _

section Row

variable {β : Type*} {T U W : UnorientedVirtualTangleDiagram 4} (L : T.Place → β) (M : U.Place → β)
  (N : W.Place → β)

theorem sumLabel_castAdd (a : Fin T.numCrossings) (s : Fin 4) :
    sumLabel L M (inl (Fin.castAdd _ a, s)) = L (inl (a, s)) :=
  Fin.addCases_left (motive := fun _ => β) (left := fun a => L (inl (a, s)))
    (right := fun a => M (inl (a, s))) a

theorem sumLabel_natAdd (a : Fin U.numCrossings) (s : Fin 4) :
    sumLabel L M (inl (Fin.natAdd _ a, s)) = M (inl (a, s)) :=
  Fin.addCases_right (motive := fun _ => β) (left := fun a => L (inl (a, s)))
    (right := fun a => M (inl (a, s))) a

theorem rowLabel_first (a : Fin T.numCrossings) (s : Fin 4) :
    rowLabel L M N (Fin.castAdd _ (Fin.castAdd _ a), s) = L (inl (a, s)) :=
  (sumLabel_castAdd (sumLabel L M) N (Fin.castAdd _ a) s).trans (sumLabel_castAdd L M a s)

theorem rowLabel_second (a : Fin U.numCrossings) (s : Fin 4) :
    rowLabel L M N (Fin.castAdd _ (Fin.natAdd _ a), s) = M (inl (a, s)) :=
  (sumLabel_castAdd (sumLabel L M) N (Fin.natAdd _ a) s).trans (sumLabel_natAdd L M a s)

theorem rowLabel_third (a : Fin W.numCrossings) (s : Fin 4) :
    rowLabel L M N (Fin.natAdd _ a, s) = N (inl (a, s)) :=
  sumLabel_natAdd (sumLabel L M) N a s

end Row

variable (A C : UnorientedVirtualTangleDiagram 4) (p : Bool)

/-- The code before the flype. -/
def before : UnorientedDiagram where
  numCrossings := A.numCrossings + 1 + C.numCrossings
  numFreeCircles := ((A.sum (singleCrossing p)).sum C).numeratorClosure.numFreeCircles
  edge := ((A.sum (singleCrossing p)).sum C).numeratorClosure.edge
  edge_edge := ((A.sum (singleCrossing p)).sum C).numeratorClosure.edge_edge
  edge_ne := ((A.sum (singleCrossing p)).sum C).numeratorClosure.edge_ne

/-- The code after the flype. -/
def after : UnorientedDiagram where
  numCrossings := A.numCrossings + C.numCrossings + 1
  numFreeCircles := ((A.sum C.turnOver).sum (singleCrossing p)).numeratorClosure.numFreeCircles
  edge := ((A.sum C.turnOver).sum (singleCrossing p)).numeratorClosure.edge
  edge_edge := ((A.sum C.turnOver).sum (singleCrossing p)).numeratorClosure.edge_edge
  edge_ne := ((A.sum C.turnOver).sum (singleCrossing p)).numeratorClosure.edge_ne

/-- The code before the flype is the closure of the row. -/
theorem before_eq : before A C p = ((A.sum (singleCrossing p)).sum C).numeratorClosure := rfl

/-- The code after the flype is the closure of the row with the second tangle turned over. -/
theorem after_eq :
    after A C p = ((A.sum C.turnOver).sum (singleCrossing p)).numeratorClosure := rfl

/-- The slot of the crossing between the tangles at its end `i`. -/
def slot (i : Fin 4) : Fin 4 := i - if p then 1 else 0

/-- The slot before the flype of a slot of the left tangle. -/
def inA (z : Fin A.numCrossings × Fin 4) : Fin (before A C p).numCrossings × Fin 4 :=
  (Fin.castAdd _ (Fin.castAdd _ z.1), z.2)

/-- The crossing between the tangles. -/
def mid : Fin (before A C p).numCrossings := Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1))

/-- The slot before the flype of a slot of the right tangle. -/
def inC (z : Fin C.numCrossings × Fin 4) : Fin (before A C p).numCrossings × Fin 4 :=
  (Fin.natAdd _ z.1, z.2)

/-- The slot before the flype of the end `i` of the crossing between the tangles. -/
def atMid (i : Fin 4) : Fin (before A C p).numCrossings × Fin 4 := (mid A C p, slot p i)

/-- The slot after the flype of a slot of the left tangle. -/
def inA' (z : Fin A.numCrossings × Fin 4) : Fin (after A C p).numCrossings × Fin 4 :=
  (Fin.castAdd _ (Fin.castAdd _ z.1), z.2)

/-- The slot after the flype of a slot of the right tangle, which is turned over. -/
def inC' (z : Fin C.numCrossings × Fin 4) : Fin (after A C p).numCrossings × Fin 4 :=
  (Fin.castAdd _ (Fin.natAdd _ z.1), 1 - z.2)

/-- The crossing after the flype. -/
def mid' : Fin (after A C p).numCrossings := Fin.natAdd _ (0 : Fin 1)

/-- The slot after the flype of the end `i` of the crossing. -/
def atMid' (i : Fin 4) : Fin (after A C p).numCrossings × Fin 4 := (mid' A C p, slot p i)

/-- An end goes straight to the end beside it on its level, or both go to slots. -/
def Level (T : UnorientedVirtualTangleDiagram 4) (i k : Fin 4) : Prop :=
  (T.edge (inr i) = inr k ∧ T.edge (inr k) = inr i) ∨
    ∃ z w, T.edge (inr i) = inl z ∧ T.edge (inr k) = inl w

/-- All four ends go to slots. -/
def EndsAtSlots (T : UnorientedVirtualTangleDiagram 4) : Prop :=
  ∀ i, ∃ z, T.edge (inr i) = inl z

theorem slot_add (i : Fin 4) : slot p i + (if p then 1 else 0) = i := by
  revert i p
  decide

theorem slot_sub (s : Fin 4) : slot p (s + if p then 1 else 0) = s := by
  revert s p
  decide

theorem one_sub_one_sub (s : Fin 4) : 1 - (1 - s) = s := by
  revert s
  decide

/-! ### What connectedness and reducedness give -/

section Linked

variable {A C p}

/-- Colourings of the two tangles and values at the ends of the crossing between them that agree
at all joins give one value to all four ends of the crossing. -/
theorem mid_values_eq (hc : (before A C p).IsConnected) (hr : (before A C p).IsReduced)
    {χA : A.Place → ZMod 2} (hA : A.IsColouring χA) {χC : C.Place → ZMod 2}
    (hC : C.IsColouring χC) (v : Fin 4 → ZMod 2) (m₀ : v 0 = χA (inr 1)) (m₃ : v 3 = χA (inr 2))
    (m₁ : v 1 = χC (inr 0)) (m₂ : v 2 = χC (inr 3)) (mb : χA (inr 0) = χC (inr 1))
    (mt : χC (inr 2) = χA (inr 3)) (i j : Fin 4) : v i = v j := by
  let χX : (singleCrossing p).Place → ZMod 2 :=
    Sum.elim (fun z => v (z.2 + if p then 1 else 0)) v
  have lA : A.IsLabelling id χA := hA.edge
  have lC : C.IsLabelling id χC := hC.edge
  have lX : (singleCrossing p).IsLabelling id χX := by
    rintro (⟨c, s⟩ | i)
    · rfl
    · exact congrArg v (slot_add p i)
  have he := label_edge_closure lA lX lC ⟨m₀, m₀.symm⟩ ⟨m₃, m₃.symm⟩ ⟨m₁.symm, m₁⟩
    ⟨m₂.symm, m₂⟩ ⟨mb.symm, mb⟩ ⟨mt.symm, mt⟩
  have ht : ∀ x : Fin (before A C p).numCrossings × Fin 4, x.1 ≠ mid A C p →
      rowLabel χA χX χC ((before A C p).turn x) = rowLabel χA χX χC x := by
    rintro ⟨c, s⟩ hne
    revert hne
    refine Fin.addCases (fun d => ?_) (fun a => ?_) c
    · refine Fin.addCases (fun a => ?_) (fun u => ?_) d
      · intro _
        exact (rowLabel_first χA χX χC a (s + 1)).trans
          ((hA.slot a s).trans (rowLabel_first χA χX χC a s).symm)
      · intro h
        refine absurd ?_ h
        obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
    · intro _
      exact (rowLabel_third χA χX χC a (s + 1)).trans
        ((hC.slot a s).trans (rowLabel_third χA χX χC a s).symm)
  have hall := UnorientedDiagram.eq_of_turnExcept_invariant hc (hr (mid A C p))
    (rowLabel χA χX χC) he ht (atMid A C p i) (atMid A C p j)
  have val : ∀ k, rowLabel χA χX χC (atMid A C p k) = v k := fun k =>
    (rowLabel_second χA χX χC (0 : Fin 1) (slot p k)).trans (congrArg v (slot_add p k))
  exact (val i).symm.trans (hall.trans (val j))

variable (hA : A.IsPlanar) (hC : C.IsPlanar) (hc : (before A C p).IsConnected)
  (hr : (before A C p).IsReduced)
include hc hr

include hC in
/-- The two lower ends of the right tangle are linked, and so are the two upper ones. -/
theorem linked_right : C.Linked 0 1 ∧ C.Linked 2 3 := by
  have key : ∀ χ, C.IsColouring χ → χ (inr 0) = χ (inr 1) ∧ χ (inr 2) = χ (inr 3) := by
    intro χ h
    rcases h.pairs hC with hp | ⟨h03, h12⟩
    · exact hp
    · have hA' : A.IsColouring fun _ => χ (inr 1) := ⟨fun _ => rfl, fun _ _ => rfl⟩
      have e := mid_values_eq hc hr hA' h ![χ (inr 1), χ (inr 0), χ (inr 0), χ (inr 1)] rfl rfl rfl
        h03 rfl h12.symm 1 0
      change χ (inr 0) = χ (inr 1) at e
      exact ⟨e, h12.symm.trans (e.symm.trans h03)⟩
  exact ⟨fun χ h => (key χ h).1, fun χ h => (key χ h).2⟩

include hA in
/-- The two lower ends of the left tangle are linked, and so are the two upper ones. -/
theorem linked_left : A.Linked 0 1 ∧ A.Linked 2 3 := by
  have key : ∀ χ, A.IsColouring χ → χ (inr 0) = χ (inr 1) ∧ χ (inr 2) = χ (inr 3) := by
    intro χ h
    rcases h.pairs hA with hp | ⟨h03, h12⟩
    · exact hp
    · have hC' : C.IsColouring fun _ => χ (inr 0) := ⟨fun _ => rfl, fun _ _ => rfl⟩
      have e := mid_values_eq hc hr h hC' ![χ (inr 1), χ (inr 0), χ (inr 0), χ (inr 1)] rfl h12 rfl
        rfl rfl h03 1 0
      change χ (inr 0) = χ (inr 1) at e
      exact ⟨e, h12.symm.trans (e.symm.trans h03)⟩
  exact ⟨fun χ h => (key χ h).1, fun χ h => (key χ h).2⟩

include hA hC in
/-- The two left ends of the left tangle or the two right ends of the right tangle are linked. -/
theorem linked_outer : A.Linked 0 3 ∨ C.Linked 1 2 := by
  by_contra hne
  rw [not_or] at hne
  simp only [Linked, not_forall] at hne
  obtain ⟨⟨χ, hχ, nA⟩, ⟨ψ, hψ, nC⟩⟩ := hne
  obtain ⟨a01, a23⟩ := linked_left hA hc hr
  obtain ⟨c01, c23⟩ := linked_right hC hc hr
  have eA := a01 χ hχ
  have eA' := a23 χ hχ
  have eC := c01 ψ hψ
  have eC' := c23 ψ hψ
  have shift : ∀ a : ZMod 2, C.IsColouring fun x => ψ x + a := fun a =>
    ⟨fun x => by rw [hψ.edge], fun c s => by rw [hψ.slot]⟩
  have key : ∀ a b c d : ZMod 2, a ≠ b → c ≠ d → c + (a + c) = a ∧ d + (a + c) = b := by decide
  obtain ⟨k1, k2⟩ := key (χ (inr 1)) (χ (inr 2)) (ψ (inr 1)) (ψ (inr 2))
    (fun h => nA (eA.trans (h.trans eA'))) nC
  have e := mid_values_eq hc hr hχ (shift (χ (inr 1) + ψ (inr 1)))
    ![χ (inr 1), χ (inr 1), χ (inr 2), χ (inr 2)] rfl rfl
    (by show χ (inr 1) = ψ (inr 0) + _; rw [eC, k1])
    (by show χ (inr 2) = ψ (inr 3) + _; rw [← eC', k2])
    (eA.trans k1.symm) (k2.trans eA') 0 2
  exact nA (eA.trans (e.trans eA'))

end Linked

/-- Linked ends on one level go to slots or to each other. -/
theorem level_of_linked {T : UnorientedVirtualTangleDiagram 4} {i k : Fin 4} (hik : i ≠ k)
    (h : T.Linked i k) : Level T i k := by
  have h' : T.Linked k i := fun χ hχ => (h χ hχ).symm
  rcases hi : T.edge (inr i) with z | l
  · rcases hk : T.edge (inr k) with w | l
    · exact .inr ⟨z, w, hi, hk⟩
    · by_cases hl : l = i
      · subst hl
        have e : T.edge (inr l) = inr k := by rw [← hk, T.edge_edge]
        rw [hi] at e
        simp at e
      · exact absurd h' (not_linked_of_edge hk hik (Ne.symm hl))
  · by_cases hl : l = k
    · subst hl
      exact .inl ⟨hi, by rw [← hi, T.edge_edge]⟩
    · exact absurd h (not_linked_of_edge hi hik.symm (Ne.symm hl))

/-- Linked ends that are not on one level leave no straight edge on a level. -/
theorem endsAtSlots_of_linked {T : UnorientedVirtualTangleDiagram 4} {i i' k k' : Fin 4}
    (hL : Level T i i') (hM : Level T k k') (hcover : ∀ l, l = i ∨ l = i' ∨ l = k ∨ l = k')
    (hki : k ≠ i) (hki' : k ≠ i') (hk' : i ≠ k') (h : T.Linked i k) : EndsAtSlots T := by
  rcases hL with ⟨e, -⟩ | ⟨z, w, ez, ew⟩
  · exact absurd h (not_linked_of_edge e hki hki')
  rcases hM with ⟨e, -⟩ | ⟨u, v, eu, ev⟩
  · exact absurd (fun χ hχ => (h χ hχ).symm) (not_linked_of_edge e hki.symm hk')
  intro l
  rcases hcover l with rfl | rfl | rfl | rfl
  exacts [⟨z, ez⟩, ⟨w, ew⟩, ⟨u, eu⟩, ⟨v, ev⟩]

/-! ### The edges before and after the flype -/

/-- The values at the places of the left tangle before the flype: an end carries the slot that
lies beyond it. -/
def labA : A.Place → Fin (before A C p).numCrossings × Fin 4 :=
  Sum.elim (inA A C p) ![Sum.elim (inC A C p) (fun _ => atMid A C p 1) (C.edge (inr 1)),
    atMid A C p 0, atMid A C p 3, Sum.elim (inC A C p) (fun _ => atMid A C p 2) (C.edge (inr 2))]

/-- The values at the places of the right tangle before the flype. -/
def labC : C.Place → Fin (before A C p).numCrossings × Fin 4 :=
  Sum.elim (inC A C p) ![atMid A C p 1,
    Sum.elim (inA A C p) (fun _ => atMid A C p 0) (A.edge (inr 0)),
    Sum.elim (inA A C p) (fun _ => atMid A C p 3) (A.edge (inr 3)), atMid A C p 2]

/-- The values at the places of the left tangle after the flype. -/
def labA' : A.Place → Fin (after A C p).numCrossings × Fin 4 :=
  Sum.elim (inA' A C p) ![atMid' A C p 1,
    Sum.elim (inC' A C p) (fun _ => atMid' A C p 0) (C.edge (inr 3)),
    Sum.elim (inC' A C p) (fun _ => atMid' A C p 3) (C.edge (inr 0)), atMid' A C p 2]

/-- The values at the places of the right tangle, read before turning it over, after the flype. -/
def labC' : C.Place → Fin (after A C p).numCrossings × Fin 4 :=
  Sum.elim (inC' A C p) ![Sum.elim (inA' A C p) (fun _ => atMid' A C p 2) (A.edge (inr 2)),
    atMid' A C p 3, atMid' A C p 0,
    Sum.elim (inA' A C p) (fun _ => atMid' A C p 1) (A.edge (inr 1))]

variable {A C p}

/-- The edges before the flype. -/
theorem edge_before (hA₀ : Level A 0 1) (hA₁ : Level A 2 3) (hC₀ : Level C 0 1)
    (hC₁ : Level C 2 3) :
    (∀ z, (before A C p).edge (inA A C p z) = labA A C p (A.edge (inl z))) ∧
    (∀ z, (before A C p).edge (inC A C p z) = labC A C p (C.edge (inl z))) ∧
    ∀ i, (before A C p).edge (atMid A C p i) = ![labA A C p (A.edge (inr 1)),
      labC A C p (C.edge (inr 0)), labC A C p (C.edge (inr 3)), labA A C p (A.edge (inr 2))] i := by
  let v : Fin 4 → Fin (before A C p).numCrossings × Fin 4 := ![labA A C p (A.edge (inr 1)),
      labC A C p (C.edge (inr 0)), labC A C p (C.edge (inr 3)), labA A C p (A.edge (inr 2))]
  let E : Fin (before A C p).numCrossings × Fin 4 → Fin (before A C p).numCrossings × Fin 4 :=
    fun x => cases3 (fun a => labA A C p (A.edge (inl (a, x.2))))
      (fun _ : Fin 1 => v (x.2 + if p then 1 else 0))
      (fun c => labC A C p (C.edge (inl (c, x.2)))) x.1
  let LX : (singleCrossing p).Place → Fin (before A C p).numCrossings × Fin 4 :=
    Sum.elim (fun z => (mid A C p, z.2)) v
  have EA : ∀ z, E (inA A C p z) = labA A C p (A.edge (inl z)) := fun z =>
    cases3_first _ _ _ z.1
  have EC : ∀ z, E (inC A C p z) = labC A C p (C.edge (inl z)) := fun z =>
    cases3_third _ _ _ z.1
  have EX : ∀ i, E (atMid A C p i) = v i := fun i =>
    (cases3_second _ _ _ (0 : Fin 1)).trans (congrArg v (slot_add p i))
  have e0 : A.edge (inr 0) = inr 1 ∧ A.edge (inr 1) = inr 0 ∨
      ∃ z w, A.edge (inr 0) = inl z ∧ A.edge (inr 1) = inl w := hA₀
  have lA : A.IsLabelling E (labA A C p) := by
    rintro (z | i)
    · exact (EA z).symm
    fin_cases i
    · show labA A C p (A.edge (inr 0)) = E (labA A C p (inr 0))
      show _ = E (Sum.elim (inC A C p) (fun _ => atMid A C p 1) (C.edge (inr 1)))
      rcases hC₀ with ⟨c0, c1⟩ | ⟨u, w, c0, c1⟩
      · rw [c1, Sum.elim_inr, EX]
        show _ = labC A C p (C.edge (inr 0))
        rw [c0]
        rcases e0 with ⟨a0, -⟩ | ⟨z, -, a0, -⟩ <;> simp [labA, labC, a0]
      · rw [c1, Sum.elim_inl, EC, show C.edge (inl w) = inr 1 by rw [← c1, C.edge_edge]]
        rcases e0 with ⟨a0, -⟩ | ⟨z, -, a0, -⟩ <;> simp [labA, labC, a0]
    · exact (EX 0).symm
    · exact (EX 3).symm
    · show labA A C p (A.edge (inr 3)) = E (labA A C p (inr 3))
      show _ = E (Sum.elim (inC A C p) (fun _ => atMid A C p 2) (C.edge (inr 2)))
      rcases hC₁ with ⟨c2, c3⟩ | ⟨u, w, c2, c3⟩
      · rw [c2, Sum.elim_inr, EX]
        show _ = labC A C p (C.edge (inr 3))
        rw [c3]
        rcases hA₁ with ⟨-, a3⟩ | ⟨-, z, -, a3⟩ <;> simp [labA, labC, a3]
      · rw [c2, Sum.elim_inl, EC, show C.edge (inl u) = inr 2 by rw [← c2, C.edge_edge]]
        rcases hA₁ with ⟨-, a3⟩ | ⟨-, z, -, a3⟩ <;> simp [labA, labC, a3]
  have lC : C.IsLabelling E (labC A C p) := by
    rintro (z | i)
    · exact (EC z).symm
    fin_cases i
    · exact (EX 1).symm
    · show labC A C p (C.edge (inr 1)) = E (labC A C p (inr 1))
      show _ = E (Sum.elim (inA A C p) (fun _ => atMid A C p 0) (A.edge (inr 0)))
      rcases e0 with ⟨a0, a1⟩ | ⟨u, w, a0, a1⟩
      · rw [a0, Sum.elim_inr, EX]
        show _ = labA A C p (A.edge (inr 1))
        rw [a1]
        rcases hC₀ with ⟨-, c1⟩ | ⟨-, z, -, c1⟩ <;> simp [labA, labC, c1]
      · rw [a0, Sum.elim_inl, EA, show A.edge (inl u) = inr 0 by rw [← a0, A.edge_edge]]
        rcases hC₀ with ⟨-, c1⟩ | ⟨-, z, -, c1⟩ <;> simp [labA, labC, c1]
    · show labC A C p (C.edge (inr 2)) = E (labC A C p (inr 2))
      show _ = E (Sum.elim (inA A C p) (fun _ => atMid A C p 3) (A.edge (inr 3)))
      rcases hA₁ with ⟨a2, a3⟩ | ⟨u, w, a2, a3⟩
      · rw [a3, Sum.elim_inr, EX]
        show _ = labA A C p (A.edge (inr 2))
        rw [a2]
        rcases hC₁ with ⟨c2, -⟩ | ⟨z, -, c2, -⟩ <;> simp [labA, labC, c2]
      · rw [a3, Sum.elim_inl, EA, show A.edge (inl w) = inr 3 by rw [← a3, A.edge_edge]]
        rcases hC₁ with ⟨c2, -⟩ | ⟨z, -, c2, -⟩ <;> simp [labA, labC, c2]
    · exact (EX 2).symm
  have hv : ∀ i, atMid A C p i = E (v i) := by
    intro i
    fin_cases i
    · exact (congrArg (labA A C p) (A.edge_edge (inr 1))).symm.trans (lA (A.edge (inr 1)))
    · exact (congrArg (labC A C p) (C.edge_edge (inr 0))).symm.trans (lC (C.edge (inr 0)))
    · exact (congrArg (labC A C p) (C.edge_edge (inr 3))).symm.trans (lC (C.edge (inr 3)))
    · exact (congrArg (labA A C p) (A.edge_edge (inr 2))).symm.trans (lA (A.edge (inr 2)))
  have lX : (singleCrossing p).IsLabelling E LX := by
    rintro (⟨c, s⟩ | i)
    · show v (s + if p then 1 else 0) = E (mid A C p, s)
      rw [← EX, atMid, slot_sub]
    · exact hv i
  have m₅ : LabelsMeet E (labA A C p (inr 0)) (labC A C p (inr 1)) := by
    refine ⟨?_, ?_⟩
    · rw [← lA (inr 0)]
      rcases e0 with ⟨a0, -⟩ | ⟨z, -, a0, -⟩ <;> simp [labA, labC, a0]
    · rw [← lC (inr 1)]
      rcases hC₀ with ⟨-, c1⟩ | ⟨-, z, -, c1⟩ <;> simp [labA, labC, c1]
  have m₆ : LabelsMeet E (labC A C p (inr 2)) (labA A C p (inr 3)) := by
    refine ⟨?_, ?_⟩
    · rw [← lC (inr 2)]
      rcases hC₁ with ⟨c2, -⟩ | ⟨z, -, c2, -⟩ <;> simp [labA, labC, c2]
    · rw [← lA (inr 3)]
      rcases hA₁ with ⟨-, a3⟩ | ⟨-, z, -, a3⟩ <;> simp [labA, labC, a3]
  have hrow := label_edge_closure lA lX lC ⟨(EX 0).symm, hv 0⟩ ⟨(EX 3).symm, hv 3⟩
    ⟨hv 1, (EX 1).symm⟩ ⟨hv 2, (EX 2).symm⟩ m₅ m₆
  have hid : ∀ x, rowLabel (labA A C p) LX (labC A C p) x = x := by
    rintro ⟨c, s⟩
    refine Fin.addCases (fun d => ?_) (fun a => ?_) c
    · refine Fin.addCases (fun a => ?_) (fun u => ?_) d
      · exact rowLabel_first _ _ _ a s
      · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact rowLabel_second (labA A C p) LX (labC A C p) (0 : Fin 1) s
    · exact rowLabel_third _ _ _ a s
  have hedge : ∀ x, (before A C p).edge x = E x := fun x =>
    (hid _).symm.trans ((hrow x).trans (congrArg E (hid x)))
  exact ⟨fun z => (hedge _).trans (EA z), fun z => (hedge _).trans (EC z),
    fun i => (hedge _).trans (EX i)⟩

/-- The edges after the flype. -/
theorem edge_after (hA₀ : Level A 0 1) (hA₁ : Level A 2 3) (hC₀ : Level C 0 1)
    (hC₁ : Level C 2 3) :
    (∀ z, (after A C p).edge (inA' A C p z) = labA' A C p (A.edge (inl z))) ∧
    (∀ z, (after A C p).edge (inC' A C p z) = labC' A C p (C.edge (inl z))) ∧
    ∀ i, (after A C p).edge (atMid' A C p i) = ![labC' A C p (C.edge (inr 2)),
      labA' A C p (A.edge (inr 0)), labA' A C p (A.edge (inr 3)),
      labC' A C p (C.edge (inr 1))] i := by
  let v : Fin 4 → Fin (after A C p).numCrossings × Fin 4 := ![labC' A C p (C.edge (inr 2)),
      labA' A C p (A.edge (inr 0)), labA' A C p (A.edge (inr 3)), labC' A C p (C.edge (inr 1))]
  let E : Fin (after A C p).numCrossings × Fin 4 → Fin (after A C p).numCrossings × Fin 4 :=
    fun x => cases3 (fun a => labA' A C p (A.edge (inl (a, x.2))))
      (fun c => labC' A C p (C.edge (inl (c, 1 - x.2))))
      (fun _ : Fin 1 => v (x.2 + if p then 1 else 0)) x.1
  let LX : (singleCrossing p).Place → Fin (after A C p).numCrossings × Fin 4 :=
    Sum.elim (fun z => (mid' A C p, z.2)) v
  let τ : C.Place → C.Place := Sum.map (fun z => (z.1, 1 - z.2)) Fin.rev
  let LT : C.turnOver.Place → Fin (after A C p).numCrossings × Fin 4 := fun x => labC' A C p (τ x)
  have EA : ∀ z, E (inA' A C p z) = labA' A C p (A.edge (inl z)) := fun z =>
    cases3_first _ _ _ z.1
  have EC : ∀ z, E (inC' A C p z) = labC' A C p (C.edge (inl z)) := fun z =>
    (cases3_second _ _ _ z.1).trans (congrArg (fun s => labC' A C p (C.edge (inl (z.1, s))))
      (one_sub_one_sub z.2))
  have EX : ∀ i, E (atMid' A C p i) = v i := fun i =>
    (cases3_third _ _ _ (0 : Fin 1)).trans (congrArg v (slot_add p i))
  have lA : A.IsLabelling E (labA' A C p) := by
    rintro (z | i)
    · exact (EA z).symm
    fin_cases i
    · exact (EX 1).symm
    · show labA' A C p (A.edge (inr 1)) = E (labA' A C p (inr 1))
      show _ = E (Sum.elim (inC' A C p) (fun _ => atMid' A C p 0) (C.edge (inr 3)))
      rcases hC₁ with ⟨c2, c3⟩ | ⟨u, w, c2, c3⟩
      · rw [c3, Sum.elim_inr, EX]
        show _ = labC' A C p (C.edge (inr 2))
        rw [c2]
        rcases hA₀ with ⟨-, a1⟩ | ⟨-, z, -, a1⟩ <;> simp [labA', labC', a1]
      · rw [c3, Sum.elim_inl, EC, show C.edge (inl w) = inr 3 by rw [← c3, C.edge_edge]]
        rcases hA₀ with ⟨-, a1⟩ | ⟨-, z, -, a1⟩ <;> simp [labA', labC', a1]
    · show labA' A C p (A.edge (inr 2)) = E (labA' A C p (inr 2))
      show _ = E (Sum.elim (inC' A C p) (fun _ => atMid' A C p 3) (C.edge (inr 0)))
      rcases hC₀ with ⟨c0, c1⟩ | ⟨u, w, c0, c1⟩
      · rw [c0, Sum.elim_inr, EX]
        show _ = labC' A C p (C.edge (inr 1))
        rw [c1]
        rcases hA₁ with ⟨a2, -⟩ | ⟨z, -, a2, -⟩ <;> simp [labA', labC', a2]
      · rw [c0, Sum.elim_inl, EC, show C.edge (inl u) = inr 0 by rw [← c0, C.edge_edge]]
        rcases hA₁ with ⟨a2, -⟩ | ⟨z, -, a2, -⟩ <;> simp [labA', labC', a2]
    · exact (EX 2).symm
  have lC₀ : C.IsLabelling E (labC' A C p) := by
    rintro (z | i)
    · exact (EC z).symm
    fin_cases i
    · show labC' A C p (C.edge (inr 0)) = E (labC' A C p (inr 0))
      show _ = E (Sum.elim (inA' A C p) (fun _ => atMid' A C p 2) (A.edge (inr 2)))
      rcases hA₁ with ⟨a2, a3⟩ | ⟨u, w, a2, a3⟩
      · rw [a2, Sum.elim_inr, EX]
        show _ = labA' A C p (A.edge (inr 3))
        rw [a3]
        rcases hC₀ with ⟨c0, -⟩ | ⟨z, -, c0, -⟩ <;> simp [labA', labC', c0]
      · rw [a2, Sum.elim_inl, EA, show A.edge (inl u) = inr 2 by rw [← a2, A.edge_edge]]
        rcases hC₀ with ⟨c0, -⟩ | ⟨z, -, c0, -⟩ <;> simp [labA', labC', c0]
    · exact (EX 3).symm
    · exact (EX 0).symm
    · show labC' A C p (C.edge (inr 3)) = E (labC' A C p (inr 3))
      show _ = E (Sum.elim (inA' A C p) (fun _ => atMid' A C p 1) (A.edge (inr 1)))
      rcases hA₀ with ⟨a0, a1⟩ | ⟨u, w, a0, a1⟩
      · rw [a1, Sum.elim_inr, EX]
        show _ = labA' A C p (A.edge (inr 0))
        rw [a0]
        rcases hC₁ with ⟨-, c3⟩ | ⟨-, z, -, c3⟩ <;> simp [labA', labC', c3]
      · rw [a1, Sum.elim_inl, EA, show A.edge (inl w) = inr 1 by rw [← a1, A.edge_edge]]
        rcases hC₁ with ⟨-, c3⟩ | ⟨-, z, -, c3⟩ <;> simp [labA', labC', c3]
  have lT : C.turnOver.IsLabelling E LT := fun x =>
    (congrArg (labC' A C p) ((Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin C.numCrossings))
      (Equiv.subLeft 1)) Fin.revPerm).apply_symm_apply _)).trans (lC₀ (τ x))
  have hv : ∀ i, atMid' A C p i = E (v i) := by
    intro i
    fin_cases i
    · exact (congrArg (labC' A C p) (C.edge_edge (inr 2))).symm.trans (lC₀ (C.edge (inr 2)))
    · exact (congrArg (labA' A C p) (A.edge_edge (inr 0))).symm.trans (lA (A.edge (inr 0)))
    · exact (congrArg (labA' A C p) (A.edge_edge (inr 3))).symm.trans (lA (A.edge (inr 3)))
    · exact (congrArg (labC' A C p) (C.edge_edge (inr 1))).symm.trans (lC₀ (C.edge (inr 1)))
  have lX : (singleCrossing p).IsLabelling E LX := by
    rintro (⟨c, s⟩ | i)
    · show v (s + if p then 1 else 0) = E (mid' A C p, s)
      rw [← EX, atMid', slot_sub]
    · exact hv i
  have m₁ : LabelsMeet E (labA' A C p (inr 1)) (LT (inr 0)) := by
    show LabelsMeet E _ (labC' A C p (inr 3))
    refine ⟨?_, ?_⟩
    · rw [← lA (inr 1)]
      rcases hA₀ with ⟨-, a1⟩ | ⟨-, z, -, a1⟩ <;> simp [labA', labC', a1]
    · rw [← lC₀ (inr 3)]
      rcases hC₁ with ⟨-, c3⟩ | ⟨-, z, -, c3⟩ <;> simp [labA', labC', c3]
  have m₂ : LabelsMeet E (labA' A C p (inr 2)) (LT (inr 3)) := by
    show LabelsMeet E _ (labC' A C p (inr 0))
    refine ⟨?_, ?_⟩
    · rw [← lA (inr 2)]
      rcases hA₁ with ⟨a2, -⟩ | ⟨z, -, a2, -⟩ <;> simp [labA', labC', a2]
    · rw [← lC₀ (inr 0)]
      rcases hC₀ with ⟨c0, -⟩ | ⟨z, -, c0, -⟩ <;> simp [labA', labC', c0]
  have hrow := label_edge_closure lA lT lX m₁ m₂ ⟨(EX 0).symm, hv 0⟩ ⟨(EX 3).symm, hv 3⟩
    ⟨(EX 1).symm, hv 1⟩ ⟨hv 2, (EX 2).symm⟩
  have hid : ∀ x, rowLabel (labA' A C p) LT LX x = x := by
    rintro ⟨c, s⟩
    refine Fin.addCases (fun d => ?_) (fun u => ?_) c
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) d
      · exact rowLabel_first _ _ _ a s
      · exact (rowLabel_second (labA' A C p) LT LX a s).trans
          (congrArg (Prod.mk _) (one_sub_one_sub s))
    · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact rowLabel_third (labA' A C p) LT LX (0 : Fin 1) s
  have hedge : ∀ x, (after A C p).edge x = E x := fun x =>
    (hid _).symm.trans ((hrow x).trans (congrArg E (hid x)))
  exact ⟨fun z => (hedge _).trans (EA z), fun z => (hedge _).trans (EC z),
    fun i => (hedge _).trans (EX i)⟩

/-! ### The slots of the two closures -/

theorem slot_injective : Function.Injective (slot p) := fun i k => by
  revert i k p
  decide

theorem fst_inA_ne_mid (z : Fin A.numCrossings × Fin 4) : (inA A C p z).1 ≠ mid A C p := by
  intro h
  have h' : (z.1 : ℕ) = A.numCrossings := congrArg Fin.val h
  omega

theorem fst_inC_ne_mid (z : Fin C.numCrossings × Fin 4) : (inC A C p z).1 ≠ mid A C p := by
  intro h
  have h' : A.numCrossings + 1 + (z.1 : ℕ) = A.numCrossings := congrArg Fin.val h
  omega

theorem inA_ne_inC (z : Fin A.numCrossings × Fin 4) (w : Fin C.numCrossings × Fin 4) :
    inA A C p z ≠ inC A C p w := by
  intro h
  have h' : (z.1 : ℕ) = A.numCrossings + 1 + (w.1 : ℕ) := congrArg (fun x => Fin.val x.1) h
  omega

theorem inA_injective : Function.Injective (inA A C p) := fun z w h => by
  have h₁ := congrArg (fun x => Fin.val x.1) h
  exact Prod.ext (Fin.ext h₁) (congrArg Prod.snd h :)

theorem inC_injective : Function.Injective (inC A C p) := fun z w h => by
  have h₁ : A.numCrossings + 1 + (z.1 : ℕ) = A.numCrossings + 1 + (w.1 : ℕ) :=
    congrArg (fun x => Fin.val x.1) h
  exact Prod.ext (Fin.ext (by omega)) (congrArg Prod.snd h :)

theorem atMid_injective : Function.Injective (atMid A C p) := fun _ _ h =>
  slot_injective (congrArg Prod.snd h)

theorem inA_ne_atMid (z : Fin A.numCrossings × Fin 4) (i : Fin 4) :
    inA A C p z ≠ atMid A C p i := fun h => fst_inA_ne_mid z (congrArg Prod.fst h)

theorem inC_ne_atMid (z : Fin C.numCrossings × Fin 4) (i : Fin 4) :
    inC A C p z ≠ atMid A C p i := fun h => fst_inC_ne_mid z (congrArg Prod.fst h)

variable (A C p) in
/-- The crossings of the right tangle. -/
def rightCrossings : Finset (Fin (before A C p).numCrossings) :=
  Finset.univ.image fun a : Fin C.numCrossings => Fin.natAdd _ a

theorem mem_rightCrossings (z : Fin C.numCrossings × Fin 4) :
    (inC A C p z).1 ∈ rightCrossings A C p :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem mid_notMem_rightCrossings : mid A C p ∉ rightCrossings A C p := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  exact fst_inC_ne_mid (A := A) (p := p) (a, 0) ha

theorem fst_inA_notMem_rightCrossings (z : Fin A.numCrossings × Fin 4) :
    (inA A C p z).1 ∉ rightCrossings A C p := by
  intro h
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
  exact inA_ne_inC z (a, z.2) (Prod.ext ha.symm rfl)

/-- Every slot before the flype is one of the three kinds. -/
theorem before_cases (x : Fin (before A C p).numCrossings × Fin 4) :
    (∃ z, x = inA A C p z) ∨ (∃ z, x = inC A C p z) ∨ ∃ i, x = atMid A C p i := by
  obtain ⟨c, s⟩ := x
  refine Fin.addCases (fun d => ?_) (fun a => ?_) c
  · refine Fin.addCases (fun a => ?_) (fun u => ?_) d
    · exact .inl ⟨(a, s), rfl⟩
    · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact .inr (.inr ⟨s + if p then 1 else 0, Prod.ext rfl (slot_sub p s).symm⟩)
  · exact .inr (.inl ⟨(a, s), rfl⟩)


/-- The crossings before the flype, as crossings after it. -/
def crossingEquiv : Fin (before A C p).numCrossings ≃ Fin (after A C p).numCrossings where
  toFun := cases3 (fun a => Fin.castAdd _ (Fin.castAdd _ a)) (fun _ : Fin 1 => mid' A C p)
    fun c => Fin.castAdd _ (Fin.natAdd _ c)
  invFun := cases3 (fun a => Fin.castAdd _ (Fin.castAdd _ a)) (fun c => Fin.natAdd _ c)
    fun _ : Fin 1 => mid A C p
  left_inv c := by
    refine Fin.addCases (fun d => ?_) (fun a => ?_) c
    · refine Fin.addCases (fun a => ?_) (fun u => ?_) d
      · exact (congrArg (cases3 _ _ _) (cases3_first _ _ _ a)).trans (cases3_first _ _ _ a)
      · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (cases3 _ _ _) (cases3_second _ _ _ (0 : Fin 1))).trans
          (cases3_third _ _ _ (0 : Fin 1))
    · exact (congrArg (cases3 _ _ _) (cases3_third _ _ _ a)).trans (cases3_second _ _ _ a)
  right_inv c := by
    refine Fin.addCases (fun d => ?_) (fun u => ?_) c
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) d
      · exact (congrArg (cases3 _ _ _) (cases3_first _ _ _ a)).trans (cases3_first _ _ _ a)
      · exact (congrArg (cases3 _ _ _) (cases3_second _ _ _ a)).trans (cases3_third _ _ _ a)
    · obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact (congrArg (cases3 _ _ _) (cases3_third _ _ _ (0 : Fin 1))).trans
        (cases3_second _ _ _ (0 : Fin 1))

/-- The slots before the flype, as slots after it: the slots of the right tangle are reflected. -/
def moved (x : Fin (before A C p).numCrossings × Fin 4) : Fin (after A C p).numCrossings × Fin 4 :=
  (crossingEquiv x.1, if x.1 ∈ rightCrossings A C p then 1 - x.2 else x.2)

theorem moved_inA (z : Fin A.numCrossings × Fin 4) : moved (inA A C p z) = inA' A C p z :=
  Prod.ext (cases3_first (fun a : Fin A.numCrossings =>
      Fin.castAdd 1 (Fin.castAdd C.numCrossings a))
    (fun _ : Fin 1 => mid' A C p)
    (fun c : Fin C.numCrossings => Fin.castAdd 1 (Fin.natAdd A.numCrossings c)) z.1)
    (if_neg (fst_inA_notMem_rightCrossings z))

theorem moved_inC (z : Fin C.numCrossings × Fin 4) : moved (inC A C p z) = inC' A C p z :=
  Prod.ext (cases3_third (fun a : Fin A.numCrossings =>
      Fin.castAdd 1 (Fin.castAdd C.numCrossings a))
    (fun _ : Fin 1 => mid' A C p)
    (fun c : Fin C.numCrossings => Fin.castAdd 1 (Fin.natAdd A.numCrossings c)) z.1)
    (if_pos (mem_rightCrossings z))

theorem moved_atMid (i : Fin 4) : moved (atMid A C p i) = atMid' A C p i :=
  Prod.ext (cases3_second (fun a : Fin A.numCrossings =>
      Fin.castAdd 1 (Fin.castAdd C.numCrossings a))
    (fun _ : Fin 1 => mid' A C p)
    (fun c : Fin C.numCrossings => Fin.castAdd 1 (Fin.natAdd A.numCrossings c)) (0 : Fin 1))
    (if_neg mid_notMem_rightCrossings)

/-! ### The shape of a row that can be flyped -/

variable (A C) in
/-- The ends of the two tangles go to slots or to the end beside them on their level, the ends on
one level are linked, and on one of the two outer sides they are linked too and all go to
slots. -/
structure RowShape : Prop where
  /-- The lower ends of the first tangle. -/
  left₀ : Level A 0 1
  /-- The upper ends of the first tangle. -/
  left₁ : Level A 2 3
  /-- The lower ends of the second tangle. -/
  right₀ : Level C 0 1
  /-- The upper ends of the second tangle. -/
  right₁ : Level C 2 3
  /-- The upper ends of the second tangle are linked, and so are the lower ones. -/
  linked : C.Linked 0 1 ∧ C.Linked 2 3
  /-- One of the outer sides. -/
  outer : A.Linked 0 3 ∧ EndsAtSlots A ∨ C.Linked 1 2 ∧ EndsAtSlots C

/-- A connected reduced closure has that shape. -/
theorem rowShape (hA : A.IsPlanar) (hC : C.IsPlanar) (hc : (before A C p).IsConnected)
    (hr : (before A C p).IsReduced) : RowShape A C := by
  have lA := linked_left hA hc hr
  have lC := linked_right hC hc hr
  have hA₀ : Level A 0 1 := level_of_linked (by decide) lA.1
  have hA₁ : Level A 2 3 := level_of_linked (by decide) lA.2
  have hC₀ : Level C 0 1 := level_of_linked (by decide) lC.1
  have hC₁ : Level C 2 3 := level_of_linked (by decide) lC.2
  refine ⟨hA₀, hA₁, hC₀, hC₁, lC, ?_⟩
  rcases linked_outer hA hC hc hr with h | h
  · refine .inl ⟨h, ?_⟩
    exact endsAtSlots_of_linked (k := 3) (k' := 2) hA₀
      (hA₁.imp (fun h => ⟨h.2, h.1⟩) fun ⟨z, w, a, b⟩ => ⟨w, z, b, a⟩)
      (by decide) (by decide) (by decide) (by decide) h
  · refine .inr ⟨h, ?_⟩
    exact endsAtSlots_of_linked (i := 1) (i' := 0)
      (hC₀.imp (fun h => ⟨h.2, h.1⟩) fun ⟨z, w, a, b⟩ => ⟨w, z, b, a⟩) hC₁
      (by decide) (by decide) (by decide) (by decide) h

end FlypeRow

end Canon
