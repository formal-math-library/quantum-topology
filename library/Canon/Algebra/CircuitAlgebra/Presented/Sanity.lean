import Canon.Algebra.CircuitAlgebra.Presented

namespace DirectedCircuitAlgebra.PresentedSanity

open DirectedCircuitAlgebra

/-- The generator inclusion: a generator of legs `t` as the class of the one-input identity
diagram with the generator at its input. -/
noncomputable def Free.of {G : ℕ → ℕ → Type} {t : ℕ × ℕ} (g : G t.1 t.2) : (Free G).C t :=
  Quot.mk _ ⟨1, fun _ => t, WiringDiagram.id t, fun _ => g⟩

/-- The quotient map from the free algebra onto the presented one. -/
def Presented.mk {G : ℕ → ℕ → Type}
    {R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)} {t : ℕ × ℕ} (a : (Free G).C t) :
    (Presented G R).C t := Quot.mk _ a

/-- The empty type of arcs at no inputs, on both sides. -/
def noInputs (f g : Fin 0 → ℕ) : (Σ i : Fin 0, Fin (f i)) ≃ (Σ i : Fin 0, Fin (g i)) where
  toFun p := p.1.elim0
  invFun p := p.1.elim0
  left_inv p := p.1.elim0
  right_inv p := p.1.elim0

/-- The bare strand: no input, legs `(1, 1)`, one arc from the incoming to the outgoing point. -/
def strand : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (1, 1) where
  arc := (Equiv.refl (Fin 1)).sumCongr (noInputs _ _)
  circles := 0

/-- One closed circle: no input, legs `(0, 0)`. -/
def circle : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (0, 0) where
  arc := (Equiv.refl (Fin 0)).sumCongr (noInputs _ _)
  circles := 1

/-- The arcs of `chain2`: outer in to input `0` in; input `0` out to input `1` in; input `1` out
to outer out. -/
def chain2Arc : Fin 1 ⊕ (Σ _ : Fin 2, Fin 1) → Fin 1 ⊕ (Σ _ : Fin 2, Fin 1)
  | Sum.inl _ => Sum.inr ⟨0, 0⟩
  | Sum.inr ⟨i, _⟩ => if i = 0 then Sum.inr ⟨1, 0⟩ else Sum.inl 0

/-- The inverse arcs of `chain2`. -/
def chain2Inv : Fin 1 ⊕ (Σ _ : Fin 2, Fin 1) → Fin 1 ⊕ (Σ _ : Fin 2, Fin 1)
  | Sum.inl _ => Sum.inr ⟨1, 0⟩
  | Sum.inr ⟨i, _⟩ => if i = 0 then Sum.inl 0 else Sum.inr ⟨0, 0⟩

/-- Two inputs of legs `(1, 1)` strung in a line, legs `(1, 1)`, no circle. -/
def chain2 : WiringDiagram (fun _ : Fin 2 => ((1, 1) : ℕ × ℕ)) (1, 1) where
  arc :=
    { toFun := chain2Arc
      invFun := chain2Inv
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- One generator, of legs `(1, 1)`. -/
abbrev G1 : ℕ → ℕ → Type := fun p q => if p = 1 ∧ q = 1 then Unit else Empty

/-- The generator of `G1` in the free algebra. -/
noncomputable def g1 : (Free G1).C (1, 1) := Free.of (G := G1) (t := (1, 1)) (cast (by simp) ())

/-- The class of the strand in the free algebra. -/
noncomputable def strandF (G : ℕ → ℕ → Type) : (Free G).C (1, 1) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i, strand, fun i => Fin.elim0 i⟩

/-- The class of a diagram with no input and legs `(0, 0)` in the free algebra. -/
noncomputable def circleF (G : ℕ → ℕ → Type)
    (D : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (0, 0)) : (Free G).C (0, 0) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i, D, fun i => Fin.elim0 i⟩

/-- The number of inputs of an element of the free algebra: renumbering keeps it. -/
def inputCount {G : ℕ → ℕ → Type} {t : ℕ × ℕ} : (Free G).C t → ℕ :=
  Quot.lift (fun a => a.1) fun _ _ h => by
    obtain ⟨e, -, -⟩ := h
    simpa using Fintype.card_congr e

/-- The number of closed circles of an element of the free algebra: renumbering keeps it. -/
def circleCount {G : ℕ → ℕ → Type} {t : ℕ × ℕ} : (Free G).C t → ℕ :=
  Quot.lift (fun a => a.2.2.1.circles) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    rfl

/-- Two terms with no input, of a type with at most one outgoing point, are equal when their
diagrams count the same circles. -/
theorem term_zero_eq {G : ℕ → ℕ → Type} {t : ℕ × ℕ} (ht : t.2 ≤ 1) {f f' : Fin 0 → ℕ × ℕ}
    (D : WiringDiagram f t) (D' : WiringDiagram f' t) (g : ∀ i, G (f i).1 (f i).2)
    (g' : ∀ i, G (f' i).1 (f' i).2) (hc : D.circles = D'.circles) :
    (⟨0, f, D, g⟩ : FreeTerm G t) = ⟨0, f', D', g'⟩ := by
  obtain rfl : f = f' := funext fun i => i.elim0
  obtain rfl : g = g' := funext fun i => i.elim0
  have hs : ∀ u v : Fin t.2 ⊕ (Σ i : Fin 0, Fin (f i).1), u = v := by
    rintro (a | ⟨i, _⟩) (b | ⟨j, _⟩)
    · exact congrArg Sum.inl (Fin.ext (by have := a.isLt; have := b.isLt; omega))
    · exact j.elim0
    · exact i.elim0
    · exact i.elim0
  obtain rfl : D = D' := WiringDiagram.eq_of_arc_circles (fun x => hs _ _) hc
  rfl

/-- A diagram with no input, legs `(0, 0)` and `n` closed circles. -/
def circlesDiagram (n : ℕ) : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (0, 0) where
  arc := (Equiv.refl (Fin 0)).sumCongr (noInputs _ _)
  circles := n

/-- With no generators, an element of legs `(0, 0)` is the class of the diagram with as many
circles as it counts. -/
theorem eq_circlesDiagram (x : (Free (fun _ _ => Empty)).C (0, 0)) :
    x = circleF _ (circlesDiagram (circleCount x)) := by
  obtain ⟨⟨n, f, D, g⟩, rfl⟩ := Quot.exists_rep x
  cases n with
  | zero =>
    exact congrArg (Quot.mk _) (term_zero_eq (G := fun _ _ => Empty) (t := (0, 0)) (by decide) D
      (circlesDiagram D.circles) g (fun i => Fin.elim0 i) rfl)
  | succ n => exact Empty.elim (g 0)

/-- The two strands glued into the chain of two make no circle. -/
theorem chain2_strand_circles : (chain2.comp fun _ => strand).circles = 0 := by
  rw [WiringDiagram.comp_circles, WiringDiagram.cycleCount_eq_zero]
  · simp [chain2, strand]
  · intro g
    exact ⟨4, by revert g; decide⟩

/-- The chain of two acting on two strands gives the strand. -/
theorem act_chain2_strand (G : ℕ → ℕ → Type) :
    (Free G).act chain2 (fun _ => strandF G) = strandF G := by
  refine (freeAct_mk chain2 (fun _ => (⟨0, fun i : Fin 0 => Fin.elim0 i, strand,
    fun i => Fin.elim0 i⟩ : FreeTerm G (1, 1)))
    ⟨fun p => p.2.elim0, fun i => i.elim0, fun p => p.2.elim0, fun i => i.elim0⟩).trans ?_
  refine congrArg (Quot.mk _) (term_zero_eq (by decide) _ _ _ _ ?_)
  exact chain2_strand_circles

/-- One input of legs `(0, 0)` and `n` closed circles beside it. -/
def addCircles (n : ℕ) : WiringDiagram (fun _ : Fin 1 => ((0, 0) : ℕ × ℕ)) (0, 0) where
  arc := Equiv.refl _
  circles := n

/-- Adding `n` circles to the diagram with `k` circles gives the diagram with `n + k`. -/
theorem act_addCircles (n k : ℕ) :
    (Free (fun _ _ => Empty)).act (addCircles n) (fun _ => circleF _ (circlesDiagram k)) =
      circleF _ (circlesDiagram (n + k)) := by
  refine (freeAct_mk (G := fun _ _ => Empty) (addCircles n) (fun _ => (⟨0,
    fun i : Fin 0 => Fin.elim0 i,
    circlesDiagram k, fun i => Fin.elim0 i⟩ : FreeTerm (fun _ _ => Empty) (0, 0)))
    (⟨fun p => p.2.elim0, fun i => i.elim0, fun p => p.2.elim0, fun i => i.elim0⟩ :
      (Σ _ : Fin 1, Fin 0) ≃ Fin 0)).trans ?_
  refine congrArg (Quot.mk _) (term_zero_eq (G := fun _ _ => Empty) (t := (0, 0)) (by decide)
    _ (circlesDiagram (n + k)) _ (fun i => Fin.elim0 i) ?_)
  show ((addCircles n).comp fun _ => circlesDiagram k).circles = n + k
  rw [WiringDiagram.comp_circles, WiringDiagram.cycleCount_eq_zero]
  · simp [addCircles, circlesDiagram]
  · rintro (⟨_, i⟩ | ⟨_, i⟩) <;> exact i.elim0

/-- When every relation is a pair of equal elements, the congruence is equality. -/
theorem eq_of_presentedRel {G : ℕ → ℕ → Type}
    {R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)} (hR : ∀ s p, p ∈ R s → p.1 = p.2)
    {t : ℕ × ℕ} {a b : (Free G).C t} (h : PresentedRel G R t a b) : a = b :=
  h (fun _ => Eq) (fun _ => eq_equivalence) hR fun D _ _ hxy =>
    congrArg ((Free G).act D) (funext hxy)

/-- The presented algebra whose relations are pairs of equal elements has the classes of the free
algebra, the map built through `Presented.mk`. -/
noncomputable def equivFree {G : ℕ → ℕ → Type}
    {R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)} (hR : ∀ s p, p ∈ R s → p.1 = p.2)
    (t : ℕ × ℕ) : (Presented G R).C t ≃ (Free G).C t where
  toFun := Quot.lift (fun a => a) fun _ _ h => eq_of_presentedRel hR h
  invFun := Presented.mk
  left_inv x := by
    obtain ⟨a, rfl⟩ := Quot.exists_rep x
    rfl
  right_inv _ := rfl

/-- The directed circuit algebra presented by the generators `G1` with a single relation in type
`(1, 1)`, identifying `g1` with the strand `strandF G1`. -/
noncomputable def oneRelation : DirectedCircuitAlgebra.{0} :=
  Presented G1 (fun t => if h : t = (1, 1) then {h ▸ (g1, strandF G1)} else ∅)

/-- The seven laws of composition of directed wiring diagrams. -/
theorem compositionLaws_stand : WiringDiagram.CompositionLaws :=
  WiringDiagram.compositionLaws

/-- On the bare carrier, each relation holds between the classes of its two sides. -/
theorem relation_holds : ∀ (G : ℕ → ℕ → Type)
    (R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)) (t : ℕ × ℕ)
    (p : (Free G).C t × (Free G).C t), p ∈ R t →
      (Quot.mk _ p.1 : (Presented G R).C t) = Quot.mk _ p.2 :=
  fun _ _ _ _ hp => Quot.sound (presentedRel_of_mem hp)

noncomputable example (G : ℕ → ℕ → Type) (t : ℕ × ℕ) :
    (Presented G (fun _ => ∅)).C t ≃ (Free G).C t :=
  equivFree (fun _ _ hp => False.elim hp) t

example (G : ℕ → ℕ → Type) (R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t))
    (t : ℕ × ℕ) (p : (Free G).C t × (Free G).C t) (hp : p ∈ R t) :
    (Presented.mk p.1 : (Presented G R).C t) = Presented.mk p.2 :=
  relation_holds G R t p hp

example (G : ℕ → ℕ → Type) (R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t))
    {ι : Type} [Fintype ι] [DecidableEq ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) (x : ∀ i, (Free G).C (ins i)) (i₀ : ι)
    (p : (Free G).C (ins i₀) × (Free G).C (ins i₀)) (hp : p ∈ R (ins i₀)) :
    (Presented.mk ((Free G).act D (Function.update x i₀ p.1)) : (Presented G R).C out) =
      Presented.mk ((Free G).act D (Function.update x i₀ p.2)) := by
  refine Quot.sound (presentedRel_act D _ _ fun i => ?_)
  by_cases h : i = i₀
  · subst h
    rw [Function.update_self, Function.update_self]
    exact presentedRel_of_mem hp
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact (presentedRel_equivalence G R _).refl _

example : ((Presented G1 (fun t => if h : t = (1, 1) then {h ▸ (g1, strandF G1)} else ∅)).act chain2
      (fun _ => Presented.mk g1) : (Presented G1 _).C (1, 1)) = Presented.mk (strandF G1) := by
  refine (presentedAct_mk chain2 fun _ => g1).trans ?_
  refine (Quot.sound (presentedRel_act chain2 _ (fun _ => strandF G1) fun _ => ?_)).trans ?_
  · exact presentedRel_of_mem (p := (g1, strandF G1)) rfl
  · exact congrArg (Quot.mk _) (act_chain2_strand G1)

example (s : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (1, 1)) :
    Free.of (G := fun _ _ => Unit) (t := (1, 1)) () ≠
      Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i, s, fun i => Fin.elim0 i⟩ :=
  fun h => Nat.one_ne_zero (congrArg inputCount h)

noncomputable example : (Free (fun _ _ => Empty)).C (0, 0) ≃ ℕ where
  toFun := circleCount
  invFun n := circleF _ (circlesDiagram n)
  left_inv x := (eq_circlesDiagram x).symm
  right_inv _ := rfl

example : IsEmpty ((Free (fun _ _ => Empty)).C (1, 0)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨⟨n, f, D, g⟩, -⟩ := Quot.exists_rep x
  cases n with
  | zero =>
    rcases D.arc (Sum.inl (0 : Fin 1)) with b | ⟨i, _⟩
    · exact b.elim0
    · exact i.elim0
  | succ n => exact Empty.elim (g 0)

/-- In `CA⟨∅ | ○ = e⟩` (no generators; one relation in legs `(0, 0)`: one closed circle equals a
diagram `e` without circles), all elements of legs `(0, 0)` are equal: each of them is a number
of closed circles, and the relation, used beside the circles that a diagram adds, removes them
one by one.
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem presented_circle_eq_subsingleton
    (e : WiringDiagram (fun i : Fin 0 => Fin.elim0 i) (0, 0)) (he : e.circles = 0) :
    Subsingleton ((Presented (fun _ _ => Empty)
      (fun t => if h : t = (0, 0) then {h ▸ (circleF _ circle, circleF _ e)} else ∅)).C
        (0, 0)) := by
  set R := fun t : ℕ × ℕ => if h : t = (0, 0) then
    ({h ▸ (circleF _ circle, circleF _ e)} : Set ((Free fun _ _ => Empty).C t × _)) else ∅
  have hE := presentedRel_equivalence (fun _ _ => Empty) R (0, 0)
  have base : PresentedRel (fun _ _ => Empty) R (0, 0) (circleF _ (circlesDiagram 1))
      (circleF _ (circlesDiagram 0)) := by
    have h0 : circleF _ e = circleF (fun _ _ => Empty) (circlesDiagram 0) :=
      congrArg (Quot.mk _) (term_zero_eq (G := fun _ _ => Empty) (t := (0, 0)) (by decide) e
        (circlesDiagram 0) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) he)
    have := presentedRel_of_mem (R := R) (p := (circleF _ circle, circleF _ e)) rfl
    rw [h0] at this
    exact this
  have step : ∀ n, PresentedRel (fun _ _ => Empty) R (0, 0) (circleF _ (circlesDiagram (n + 1)))
      (circleF _ (circlesDiagram n)) := by
    intro n
    have := presentedRel_act (R := R) (addCircles n) _ _ fun _ => base
    rw [act_addCircles, act_addCircles] at this
    exact this
  have down : ∀ n, PresentedRel (fun _ _ => Empty) R (0, 0) (circleF _ (circlesDiagram n))
      (circleF _ (circlesDiagram 0)) := by
    intro n
    induction n with
    | zero => exact hE.refl _
    | succ n ih => exact hE.trans (step n) ih
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  refine Quot.sound ?_
  rw [eq_circlesDiagram a, eq_circlesDiagram b]
  exact hE.trans (down _) (hE.symm (down _))

noncomputable example (G : ℕ → ℕ → Type) (t : ℕ × ℕ) :
    (Presented G (fun s => {p | p.1 = p.2})).C t ≃ (Free G).C t :=
  equivFree (fun _ _ hp => hp) t

noncomputable example : DirectedCircuitAlgebra := Presented (fun _ _ => ℕ) (fun _ => ∅)

/-- In the free algebra, the number of inputs of a diagram's action is the sum of the numbers of
inputs of the elements that it takes. -/
theorem inputCount_act {G : ℕ → ℕ → Type} {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ}
    {out : ℕ × ℕ} (D : WiringDiagram ins out) (x : ∀ i, (Free G).C (ins i)) :
    inputCount ((Free G).act D x) = ∑ i, inputCount (x i) := by
  show Fintype.card (Σ i, Fin (Quot.out (x i)).1) = _
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.card_fin]
  exact congrArg inputCount (Quot.out_eq (x i))

/-- In `CA⟨∅ | ○ = ∅⟩` (no generators; one relation in legs `(0, 0)`: one closed circle equals
no circle), two closed circles equal no circle: the relation is used beside a circle that a
diagram adds, so the congruence is closed under the action of diagrams, not only an equivalence
containing the relation.
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem presented_two_circles_eq_none :
    (Presented.mk (circleF _ (circlesDiagram 2)) :
      (Presented (fun _ _ => Empty) (fun t => if h : t = (0, 0) then
        {h ▸ (circleF _ circle, circleF _ (circlesDiagram 0))} else ∅)).C (0, 0)) =
      Presented.mk (circleF _ (circlesDiagram 0)) := by
  set R := fun t : ℕ × ℕ => if h : t = (0, 0) then
    ({h ▸ (circleF _ circle, circleF _ (circlesDiagram 0))} :
      Set ((Free fun _ _ => Empty).C t × _)) else ∅
  have hE := presentedRel_equivalence (fun _ _ => Empty) R (0, 0)
  have base : PresentedRel (fun _ _ => Empty) R (0, 0) (circleF _ (circlesDiagram 1))
      (circleF _ (circlesDiagram 0)) :=
    presentedRel_of_mem (R := R) (p := (circleF _ circle, circleF _ (circlesDiagram 0))) rfl
  have step : ∀ n, PresentedRel (fun _ _ => Empty) R (0, 0)
      (circleF _ (circlesDiagram (n + 1))) (circleF _ (circlesDiagram n)) := by
    intro n
    have := presentedRel_act (R := R) (addCircles n) _ _ fun _ => base
    rw [act_addCircles, act_addCircles] at this
    exact this
  exact Quot.sound (hE.trans (step 1) (step 0))

/-- In `CA⟨G | ○ = ∅⟩` with one generator in every legs, the class of the generator of legs
`(1, 1)` is not the class of the bare strand: the relation keeps the number of inputs, and the
congruence is the least one, so it keeps that number too (one input against none).
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem presented_generator_ne_strand :
    (Presented.mk (Free.of (G := fun _ _ => Unit) (t := (1, 1)) ()) :
      (Presented (fun _ _ => Unit) (fun t => if h : t = (0, 0) then
        {h ▸ (circleF _ circle, circleF _ (circlesDiagram 0))} else ∅)).C (1, 1)) ≠
      Presented.mk (strandF _) := by
  intro h
  have hrel := (presentedRel_equivalence _ _ _).eqvGen_iff.mp (Quot.eqvGen_exact h)
  refine Nat.one_ne_zero (hrel (fun _ a b => inputCount a = inputCount b)
    (fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩) ?_ ?_)
  · intro s p hp
    dsimp only at hp
    by_cases hs : s = (0, 0)
    · subst hs
      rw [dif_pos rfl, Set.mem_singleton_iff] at hp
      subst hp
      rfl
    · rw [dif_neg hs] at hp
      exact hp.elim
  · intro ι _ ins out D x y hxy
    rw [inputCount_act, inputCount_act]
    exact Finset.sum_congr rfl fun i _ => hxy i

/-- The value in `A` of an element of the free algebra under an assignment `φ` of circuits of
`A` to the generators: the diagram of a term acts in `A` on the values of its generators. -/
noncomputable def freeEval {G : ℕ → ℕ → Type} (A : DirectedCircuitAlgebra.{0})
    (φ : ∀ t : ℕ × ℕ, G t.1 t.2 → A.C t) {t : ℕ × ℕ} : (Free G).C t → A.C t :=
  Quot.lift (fun a => A.act a.2.2.1 fun i => φ (a.2.1 i) (a.2.2.2 i)) fun a b h => by
    obtain ⟨m, e, rfl⟩ := (FreeTerm.freeRel_iff a b).mp h
    exact (A.act_reindex e a.2.2.1 fun i => φ (a.2.1 i) (a.2.2.2 i)).symm

/-- A generator has the value assigned to it. -/
theorem freeEval_of {G : ℕ → ℕ → Type} (A : DirectedCircuitAlgebra.{0})
    (φ : ∀ t : ℕ × ℕ, G t.1 t.2 → A.C t) (t : ℕ × ℕ) (g : G t.1 t.2) :
    freeEval A φ (Free.of (t := t) g) = φ t g :=
  A.act_id t (φ t g)

/-- The values commute with the action of diagrams. -/
theorem freeEval_act {G : ℕ → ℕ → Type} (A : DirectedCircuitAlgebra.{0})
    (φ : ∀ t : ℕ × ℕ, G t.1 t.2 → A.C t) {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ}
    {out : ℕ × ℕ} (D : WiringDiagram ins out) (x : ∀ i, (Free G).C (ins i)) :
    freeEval A φ ((Free G).act D x) = A.act D fun i => freeEval A φ (x i) := by
  refine (A.act_reindex (Fintype.equivFin _) (D.comp fun j => (Quot.out (x j)).2.2.1)
    fun p => φ ((Quot.out (x p.1)).2.1 p.2) ((Quot.out (x p.1)).2.2.2 p.2)).trans ?_
  refine (A.act_comp D (fun j => (Quot.out (x j)).2.2.1)
    fun p => φ ((Quot.out (x p.1)).2.1 p.2) ((Quot.out (x p.1)).2.2.2 p.2)).trans ?_
  refine congrArg (A.act D) (funext fun j => ?_)
  exact congrArg (freeEval A φ) (Quot.out_eq (x j))

/-- Every element of the free algebra is a diagram acting on generators. -/
theorem free_eq_act_of {G : ℕ → ℕ → Type} {t : ℕ × ℕ} (x : (Free G).C t) :
    ∃ (n : ℕ) (ins : Fin n → ℕ × ℕ) (D : WiringDiagram ins t)
      (g : ∀ i, G (ins i).1 (ins i).2),
      x = (Free G).act D fun i => Free.of (t := ins i) (g i) := by
  obtain ⟨⟨n, ins, D, g⟩, rfl⟩ := Quot.exists_rep x
  refine ⟨n, ins, D, g, ?_⟩
  refine ((freeAct_mk D
    (fun i => (⟨1, fun _ => ins i, WiringDiagram.id (ins i), fun _ => g i⟩ :
      FreeTerm G (ins i))) (WiringDiagram.sigmaUnitRight (Fin n)).symm).trans ?_).symm
  refine congrArg (Quot.mk _) ?_
  show FreeTerm.numbered (κ := Σ _ : Fin n, Fin 1)
    (D.comp fun i => WiringDiagram.id (ins i)) _ _ = _
  rw [WiringDiagram.comp_id D]
  refine (FreeTerm.numbered_reindex_diagram D g (WiringDiagram.sigmaUnitRight (Fin n))
    (WiringDiagram.sigmaUnitRight (Fin n)).symm).trans ?_
  rw [Equiv.self_trans_symm]
  exact FreeTerm.reindex_refl ⟨n, ins, D, g⟩

/-- The universal property of `CA⟨G | R⟩`: circuits of a circuit algebra `A` assigned to the
generators and satisfying the relations `R` extend in exactly one way to maps from the presented
algebra to `A` that commute with the action of every diagram.
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem presented_existsUnique_hom (G : ℕ → ℕ → Type)
    (R : ∀ t : ℕ × ℕ, Set ((Free G).C t × (Free G).C t)) (A : DirectedCircuitAlgebra.{0})
    (φ : ∀ t : ℕ × ℕ, G t.1 t.2 → A.C t)
    (hφ : ∀ t p, p ∈ R t → freeEval A φ p.1 = freeEval A φ p.2) :
    ∃! f : ∀ t, (Presented G R).C t → A.C t,
      (∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ} (D : WiringDiagram ins out)
        (x : ∀ i, (Presented G R).C (ins i)),
          f out ((Presented G R).act D x) = A.act D fun i => f (ins i) (x i)) ∧
      ∀ t g, f t (Presented.mk (Free.of (t := t) g)) = φ t g := by
  have hwell : ∀ t (a b : (Free G).C t), PresentedRel G R t a b →
      freeEval A φ a = freeEval A φ b := fun t a b h =>
    h (fun _ a b => freeEval A φ a = freeEval A φ b)
      (fun _ => ⟨fun _ => rfl, Eq.symm, Eq.trans⟩) hφ fun D x y hxy => by
        rw [freeEval_act, freeEval_act, funext hxy]
  refine ⟨fun t => Quot.lift (fun a => freeEval A φ a) (hwell t), ⟨?_, ?_⟩, ?_⟩
  · intro ι _ ins out D x
    refine (freeEval_act A φ D fun i => (x i).out).trans ?_
    refine congrArg (A.act D) (funext fun i => ?_)
    exact congrArg (Quot.lift (fun a => freeEval A φ a) (hwell (ins i))) (Quot.out_eq (x i))
  · exact fun t g => freeEval_of A φ t g
  · rintro f ⟨hact, hgen⟩
    funext t y
    obtain ⟨a, rfl⟩ := Quot.exists_rep y
    obtain ⟨n, ins, D, g, rfl⟩ := free_eq_act_of a
    show f t (Quot.mk _ _) = freeEval A φ _
    rw [← presentedAct_mk (R := R) D fun i => Free.of (t := ins i) (g i), freeEval_act]
    refine (hact D fun i => Presented.mk (Free.of (t := ins i) (g i))).trans ?_
    exact congrArg (A.act D) (funext fun i => (hgen _ _).trans (freeEval_of A φ _ _).symm)

/-- In the free algebra on `G1` the generator is not the strand. -/
theorem g1_ne_strandF : g1 ≠ strandF G1 := fun h =>
  Nat.one_ne_zero (congrArg inputCount h)

/-- In `CA⟨g | g = strand⟩` the class of the generator is the class of the bare strand.
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem oneRelation_generator :
    (Presented.mk g1 : oneRelation.C (1, 1)) = Presented.mk (strandF G1) :=
  relation_holds G1 _ (1, 1) (g1, strandF G1) rfl

/-- In `CA⟨g | g = strand⟩` two generators strung in a line make the bare strand.
Catalogue: qt-def-circuit-algebra-given-by-generators-and-relations. -/
theorem oneRelation_chain :
    oneRelation.act chain2 (fun _ => Presented.mk g1) = Presented.mk (strandF G1) :=
  ((congrArg (oneRelation.act chain2) (funext fun _ => oneRelation_generator)).trans
    (presentedAct_mk chain2 fun _ => strandF G1)).trans
      (congrArg (Quot.mk _) (act_chain2_strand G1))

end DirectedCircuitAlgebra.PresentedSanity
