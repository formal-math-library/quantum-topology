import Canon.CategoryTheory.Monoidal.Traced.Flowchart
import Mathlib.Data.Finite.Prod

/-!
# Flowcharts: tests and examples

If each variable has one input, two diagrams are simulation equivalent exactly if they unwind to the
same infinite trees.  Examples are loops through any number of boxes.  An output can be fed back
into an input of the same sort; two joined wires give in this way a loop without boxes.
-/

namespace ComplementaryLemmas.FlowchartSanity

open CategoryTheory.TracedCoproduct

universe w u

variable {S : Type u} {V : Type w} {dom cod : V → List S} {Γ Δ : List S}

/-! ### Infinite trees -/

/-- The beginnings of the wires of a diagram. -/
abbrev Port (D : Diagram dom cod Γ Δ) : Type :=
  Fin Γ.length ⊕ (Σ b : D.Box, Fin (cod (D.label b)).length)

variable (V Δ) in
/-- A node of an infinite tree: an output, a box or an endless loop. -/
inductive Node : Type (max w u)
  | out (j : Fin Δ.length)
  | box (v : V)
  | loop

/-- The node at which a wire arrives. -/
def node (D : Diagram dom cod Γ Δ) (p : Port D) : Node V Δ :=
  match D.wire p with
  | none => .loop
  | some (.inl j) => .out j
  | some (.inr q) => .box (D.label q.1)

/-- The infinite tree that unwinds a diagram from a wire: the node at a sequence of outputs, taken
one after the other, if there is such a node. -/
def tree (D : Diagram dom cod Γ Δ) : List ℕ → Port D → Option (Node V Δ)
  | [], p => some (node D p)
  | n :: π, p =>
    match D.wire p with
    | some (.inr q) =>
      if h : n < (cod (D.label q.1)).length then tree D π (.inr ⟨q.1, n, h⟩) else none
    | _ => none

/-- The beginning of a wire that a simulation assigns to one. -/
def onPort {D E : Diagram dom cod Γ Δ} (σ : D.Simulation E) (p : Port D) : Port E :=
  p.map id fun p => ⟨σ.map p.1, Fin.cast (by rw [σ.label_map]) p.2⟩

theorem node_onPort {D E : Diagram dom cod Γ Δ} (σ : D.Simulation E) (p : Port D) :
    node E (onPort σ p) = node D p := by
  have h := σ.wire_map p
  unfold node onPort
  rw [h]
  rcases D.wire p with _ | j | q
  · rfl
  · rfl
  · exact congrArg Node.box (σ.label_map q.1)

theorem tree_onPort {D E : Diagram dom cod Γ Δ} (σ : D.Simulation E) (π : List ℕ) (p : Port D) :
    tree E π (onPort σ p) = tree D π p := by
  induction π generalizing p with
  | nil => exact congrArg some (node_onPort σ p)
  | cons n π ih =>
    have h := σ.wire_map p
    unfold tree onPort
    rw [h]
    rcases D.wire p with _ | j | q
    · rfl
    · rfl
    · simp only [Option.map_some, Sum.map_inr]
      by_cases hn : n < (cod (D.label q.1)).length
      · rw [dif_pos hn, dif_pos (by rwa [σ.label_map])]
        exact ih (.inr ⟨q.1, n, hn⟩)
      · rw [dif_neg hn, dif_neg (by rwa [σ.label_map])]

/-- Two boxes with the same label and, after every output, the same tree. -/
def Alike (D E : Diagram dom cod Γ Δ) (b : D.Box) (c : E.Box) : Prop :=
  D.label b = E.label c ∧ ∀ n h h' π, tree D π (.inr ⟨b, n, h⟩) = tree E π (.inr ⟨c, n, h'⟩)

/-- Wires with the same tree end at the same output, in loops, or at boxes that are alike. -/
theorem exists_common_end (hdom : ∀ v, (dom v).length = 1) {D E : Diagram dom cod Γ Δ} {p : Port D}
    {p' : Port E} (h : ∀ π, tree D π p = tree E π p') :
    ∃ t : Option (Fin Δ.length ⊕ (Σ b : {b : D.Box × E.Box // Alike D E b.1 b.2},
        Fin (dom (D.label b.1.1)).length)),
      t.map (Sum.map id fun q => ⟨q.1.1.1, q.2⟩) = D.wire p ∧
        t.map (Sum.map id fun q => ⟨q.1.1.2, Fin.cast (by rw [q.1.2.1]) q.2⟩) = E.wire p' := by
  have h0 : node D p = node E p' := Option.some.inj (h [])
  unfold node at h0
  rcases hD : D.wire p with _ | j | q <;> rcases hE : E.wire p' with _ | j' | q' <;>
    simp only [hD, hE] at h0 <;> try (exfalso; cases h0; done)
  · exact ⟨none, rfl, rfl⟩
  · injection h0 with h0
    exact ⟨some (.inl j), rfl, by rw [h0]; rfl⟩
  · injection h0 with h0
    refine ⟨some (.inr ⟨⟨(q.1, q'.1), h0, fun n hn hn' π => ?_⟩, q.2⟩), rfl, ?_⟩
    · have h1 := h (n :: π)
      unfold tree at h1
      simp only [hD, hE] at h1
      rwa [dif_pos hn, dif_pos hn'] at h1
    · refine congrArg some (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
      have h1 := q'.2.2.trans_eq (hdom _)
      have h2 := q.2.2.trans_eq (hdom _)
      change q.2.1 = q'.2.1
      omega

/-- If each variable has one input, simulation equivalence of two diagrams is equality of their
infinite trees. -/
theorem simulationEquiv_iff (hdom : ∀ v, (dom v).length = 1) (D E : Diagram dom cod Γ Δ) :
    D.SimulationEquiv E ↔ ∀ (i : Fin Γ.length) (π : List ℕ),
      tree D π (.inl i) = tree E π (.inl i) := by
  constructor
  · intro h i π
    induction h with
    | rel D E h =>
      obtain ⟨σ⟩ := h
      exact (tree_onPort σ π (.inl i)).symm
    | refl D => rfl
    | symm D E _ h => exact h.symm
    | trans D E F _ _ h h' => exact h.trans h'
  · intro h
    have := D.finite
    have := E.finite
    let B := {b : D.Box × E.Box // Alike D E b.1 b.2}
    have : Finite B := Subtype.finite
    let left : Fin Γ.length ⊕ (Σ b : B, Fin (cod (D.label b.1.1)).length) → Port D :=
      Sum.map id fun p => ⟨p.1.1.1, p.2⟩
    let right : Fin Γ.length ⊕ (Σ b : B, Fin (cod (D.label b.1.1)).length) → Port E :=
      Sum.map id fun p => ⟨p.1.1.2, Fin.cast (by rw [p.1.2.1]) p.2⟩
    have hlr (p) (π) : tree D π (left p) = tree E π (right p) := by
      rcases p with i | ⟨b, n⟩
      · exact h i π
      · exact b.2.2 n n.2 _ π
    choose t ht ht' using fun p => exists_common_end hdom (hlr p)
    let R : Diagram dom cod Γ Δ :=
      { Box := B
        label := fun b => D.label b.1.1
        wire := t
        wire_sort := fun p q hq => by
          have h1 := D.wire_sort (left p) (q.map id fun q => ⟨q.1.1.1, q.2⟩)
            ((ht p).symm.trans (congrArg _ hq))
          rcases p with i | p <;> rcases q with j | q <;> exact h1 }
    let σ : R.Simulation D := ⟨fun b => b.1.1, fun _ => rfl, fun p => (ht p).symm⟩
    let τ : R.Simulation E := ⟨fun b => b.1.2, fun b => b.2.1.symm, fun p => (ht' p).symm⟩
    exact .trans _ _ _ (.symm _ _ (.rel _ _ ⟨σ⟩)) (.rel _ _ ⟨τ⟩)

/-! ### Feedback -/

section Feedback

variable {s : S}

/-- The end of a wire after the first output has been closed: one that ends at the first output goes
on to `back`. -/
def goOn {T : Type} (back : Option (Fin Δ.length ⊕ T)) :
    Fin (s :: Δ).length ⊕ T → Option (Fin Δ.length ⊕ T)
  | .inl j => Fin.cases back (fun j => some (.inl j)) j
  | .inr q => some (.inr q)

theorem eq_or_eq_of_goOn {T : Type} {back : Option (Fin Δ.length ⊕ T)} {a : Fin (s :: Δ).length ⊕ T}
    {q : Fin Δ.length ⊕ T} (h : goOn back a = some q) :
    a = q.map Fin.succ id ∨ a = .inl ⟨0, Nat.succ_pos _⟩ ∧ back = some q := by
  rcases a with ⟨_ | j, hj⟩ | a
  · exact .inr ⟨rfl, h⟩
  · obtain rfl := Option.some.inj h
    exact .inl rfl
  · obtain rfl := Option.some.inj h
    exact .inl rfl

/-- The diagram in which the first output is fed back into the first input. -/
def feedback (D : Diagram dom cod (s :: Γ) (s :: Δ)) : Diagram dom cod Γ Δ where
  Box := D.Box
  finite := D.finite
  label := D.label
  wire p := (D.wire (p.map Fin.succ id)).bind
    (goOn ((D.wire (.inl ⟨0, Nat.succ_pos _⟩)).bind (goOn none)))
  wire_sort p q h := by
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    have h1 := D.wire_sort _ _ ha
    rcases eq_or_eq_of_goOn h with rfl | ⟨rfl, h⟩
    · rcases p with i | p <;> rcases q with j | q <;> exact h1
    · obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
      have h2 := D.wire_sort _ _ hb
      rcases eq_or_eq_of_goOn h with rfl | ⟨-, h'⟩
      · rcases p with i | p <;> rcases q with j | q <;> exact h2.trans h1
      · cases h'

variable (dom cod) in
/-- Two wires that are joined. -/
def join (s : S) : Diagram dom cod [s, s] [s] where
  Box := Empty
  label := Empty.elim
  wire _ := some (.inl ⟨0, Nat.one_pos⟩)
  wire_sort p q h := by
    obtain rfl := Option.some.inj h
    rcases p with ⟨_ | _ | i, hi⟩ | ⟨p, _⟩
    · rfl
    · rfl
    · simp only [List.length_cons, List.length_nil] at hi
      omega
    · exact p.elim

/-- A wire that is fed back into itself never ends. -/
theorem wire_feedback_join (s : S) :
    (feedback (join dom cod s)).wire (.inl ⟨0, Nat.one_pos⟩) = none := rfl

/-- The program that does nothing for ever has a diagram, and it needs no box. -/
theorem exists_isEmpty_box (s : S) : ∃ D : Diagram dom cod [s] [], IsEmpty D.Box :=
  ⟨feedback (join dom cod s), inferInstanceAs (IsEmpty Empty)⟩

/-- Without boxes an input leads to no output of another sort. -/
theorem wire_eq_none {s t : S} (h : s ≠ t) (D : Diagram dom cod [s] [t]) [IsEmpty D.Box] :
    D.wire (.inl ⟨0, Nat.one_pos⟩) = none := by
  rcases hD : D.wire (.inl ⟨0, Nat.one_pos⟩) with _ | ⟨_ | j, hj⟩ | q
  · rfl
  · exact absurd (D.wire_sort _ _ hD).symm h
  · exact absurd hj (by simp)
  · exact isEmptyElim q.1

end Feedback

/-! ### Loops -/

section Loop

/-- `n + 1` boxes with the label `v`, the last of which leads back to the first. -/
def loop (v : Bool) (n : ℕ) : Diagram (fun _ : Bool => [()]) (fun _ => [()]) [()] [] where
  Box := Fin (n + 1)
  label _ := v
  wire p := some (.inr (p.elim (fun _ => ⟨0, 0, Nat.one_pos⟩) fun p => ⟨p.1 + 1, 0, Nat.one_pos⟩))
  wire_sort _ _ _ := rfl

/-- A loop can be folded onto a loop with one box. -/
def fold (v : Bool) (n : ℕ) : (loop v n).Simulation (loop v 0) where
  map _ := (0 : Fin 1)
  label_map _ := rfl
  wire_map p := by rcases p with i | p <;> rfl

/-- Loops through boxes with the same label are simulation equivalent, whatever the number of
boxes. -/
theorem loop_equiv (v : Bool) (m n : ℕ) : (loop v m).SimulationEquiv (loop v n) :=
  .trans _ _ _ (.rel _ _ ⟨fold v m⟩) (.symm _ _ (.rel _ _ ⟨fold v n⟩))

/-- So simulation equivalence is coarser than isomorphism. -/
theorem isEmpty_equiv_loop (v : Bool) {m n : ℕ} (h : m ≠ n) :
    IsEmpty ((loop v m).Box ≃ (loop v n).Box) :=
  ⟨fun e => h (Nat.succ.inj (Fin.equiv_iff_eq.1 ⟨e⟩))⟩

/-- Loops through boxes with different labels are not equivalent. -/
theorem not_loop_equiv (m n : ℕ) : ¬ (loop true m).SimulationEquiv (loop false n) := fun h => by
  have := ((simulationEquiv_iff (fun _ => rfl) _ _).1 h ⟨0, Nat.one_pos⟩ [])
  cases this

/-- A loop without boxes is not equivalent to one with boxes. -/
theorem not_feedback_join_equiv (v : Bool) (n : ℕ) :
    ¬ (feedback (join _ _ ())).SimulationEquiv (loop v n) := fun h => by
  have := ((simulationEquiv_iff (fun _ => rfl) _ _).1 h ⟨0, Nat.one_pos⟩ [])
  cases this

end Loop

end ComplementaryLemmas.FlowchartSanity
