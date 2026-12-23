/-
The diagrams of the laws of partial closures.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StackPad

/-!
# The diagrams of the laws of partial closures

A tangle away from the closed strands leaves a partial closure, and a tangle on the closed
strands goes round it.  In each case the two sides are one diagram with two holes.

## Main definitions

* `BarNatan.topClosure`, `BarNatan.botClosure`: the diagrams of leaving a closure upwards and
  downwards.
* `BarNatan.cycleClosure`: the diagram of going round a closure.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-! ### Leaving a closure upwards -/

section Top

variable (a b c l : ℕ)

/-- The partner of a marked point in `topClosure`. -/
def topClosurePair :
    ArcEnd (Fin 2) ![b + c, (a + l) + (b + l)] (a + c) →
      ArcEnd (Fin 2) ![b + c, (a + l) + (b + l)] (a + c)
  | Sum.inl q =>
    Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩)
      (fun j => Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩) ((boundaryEquiv a c).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (i.castAdd l))⟩)
      (fun j => Sum.inl (boundaryEquiv a c (Sum.inr j))) ((boundaryEquiv b c).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim
      (fun u => Sum.elim (fun i => Sum.inl (boundaryEquiv a c (Sum.inl i)))
        (fun t => Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩)
        (finSumFinEquiv.symm u))
      (fun v => Sum.elim (fun j => Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩)
        (fun t => Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩)
        (finSumFinEquiv.symm v))
      ((boundaryEquiv (a + l) (b + l)).symm p)

/-- The marked points of `topClosure`. -/
theorem topClosure_cases {P : ArcEnd (Fin 2) ![b + c, (a + l) + (b + l)] (a + c) → Prop}
    (h₁ : ∀ s, P (Sum.inl (boundaryEquiv a c s)))
    (h₂ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv b c s⟩))
    (h₃ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (finSumFinEquiv s))⟩))
    (h₄ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (finSumFinEquiv s))⟩)) :
    ∀ x, P x
  | Sum.inl q => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv a c).surjective q
    exact h₁ s
  | Sum.inr ⟨⟨0, _⟩, p⟩ => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
    exact h₂ s
  | Sum.inr ⟨⟨1, _⟩, p⟩ => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv (a + l) (b + l)).surjective p
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin l ≃ _).surjective u
      exact h₃ s
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin b ⊕ Fin l ≃ _).surjective v
      exact h₄ s

/-- A tangle above a partial closure. -/
def topClosure : ArcDiagram (Fin 2) ![b + c, (a + l) + (b + l)] (a + c) where
  pair := topClosurePair a b c l
  pair_pair x := by
    induction x using topClosure_cases a b c l with
    | h₁ s => rcases s with i | j <;> simp [topClosurePair]
    | h₂ s => rcases s with i | j <;> simp [topClosurePair]
    | h₃ s => rcases s with i | t <;> simp [topClosurePair]
    | h₄ s => rcases s with i | t <;> simp [topClosurePair]
  pair_ne x := by
    induction x using topClosure_cases a b c l with
    | h₁ s => rcases s with i | j <;> simp [topClosurePair]
    | h₂ s => rcases s with i | j <;> simp [topClosurePair, Sigma.ext_iff]
    | h₃ s => rcases s with i | t <;> simp [topClosurePair, Sigma.ext_iff]
    | h₄ s => rcases s with i | t <;> simp [topClosurePair, Sigma.ext_iff]
  loops := 0

/-- An open bottom point goes to the bottom of the square. -/
theorem topClosure_open_bottom (i : Fin a) :
    (topClosure a b c l).pair
        (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inl i)) := by
  simp [topClosure, topClosurePair]

/-- An open top point goes to the upper hole. -/
theorem topClosure_open_top (j : Fin b) :
    (topClosure a b c l).pair
        (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩ := by
  simp [topClosure, topClosurePair]

/-- A closed bottom point goes to the top point of its strand. -/
theorem topClosure_closed (t : Fin l) :
    (topClosure a b c l).pair
        (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩) =
      Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩ := by
  simp [topClosure, topClosurePair]

/-- A top point of the upper hole goes to the top of the square. -/
theorem topClosure_top (j : Fin c) :
    (topClosure a b c l).pair (Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inr j)) := by
  simp [topClosure, topClosurePair]

/-- A property of all arcs, checked on one arc of each kind, holds at every point. -/
theorem topClosure_forall_arc
    {P : ArcEnd (Fin 2) ![b + c, (a + l) + (b + l)] (a + c) →
      ArcEnd (Fin 2) ![b + c, (a + l) + (b + l)] (a + c) → Prop}
    (h₁ : ∀ i : Fin a, P (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i))))
    (h₂ : ∀ j : Fin b, P (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩))
    (h₃ : ∀ t : Fin l, P (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨1, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩))
    (h₄ : ∀ j : Fin c, P (Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))) :
    ∀ x, ∃ y z, (x = y ∨ x = z) ∧ P y z ∧ (topClosure a b c l).pair y = z := fun x => by
  induction x using topClosure_cases a b c l with
  | h₁ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inr rfl, h₁ i, topClosure_open_bottom a b c l i⟩
    · exact ⟨_, _, Or.inr rfl, h₄ j, topClosure_top a b c l j⟩
  | h₂ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inr rfl, h₂ i, topClosure_open_top a b c l i⟩
    · exact ⟨_, _, Or.inl rfl, h₄ j, topClosure_top a b c l j⟩
  | h₃ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₁ i, topClosure_open_bottom a b c l i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inl rfl, h₃ t, topClosure_closed a b c l t⟩
  | h₄ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₂ i, topClosure_open_top a b c l i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inr rfl, h₃ t, topClosure_closed a b c l t⟩

/-- A tangle above a closure is the stack of it and of the closure. -/
theorem topClosure_stack_spec :
    (∀ x, (topClosure a b c l).pair (outerJoin x) = outerJoin
      (((stackArcs a b c).subst (pairParts (radial (b + c)) (traceArcs a b l))).pair x)) ∧
      (topClosure a b c l).loops =
        ((stackArcs a b c).subst (pairParts (radial (b + c)) (traceArcs a b l))).loops := by
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun i (_ : Fin 1) => ![b + c, (a + l) + (b + l)] i) (topClosure_forall_arc a b c l
    (fun i => outerJoinRel
      (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i)))
      ((substRel_arc (1 : Fin 2) (traceArcs_pair_open_bottom a b l i)).trans
        (substRel_rim_out (stackArcs_pair_lower_bottom a b c i))))
    (fun j => outerJoinRel
      (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)
      ((substRel_arc (1 : Fin 2) (traceArcs_pair_open_top a b l j)).trans
        ((substRel_rim_rim (stackArcs_pair_lower_top a b c j)).trans
          (substRel_arc (0 : Fin 2) rfl))))
    (fun t => outerJoinRel
      (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩)
      (substRel_arc (1 : Fin 2) (traceArcs_pair_closed a b l t)))
    fun j => outerJoinRel (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr j)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))
      ((substRel_arc (0 : Fin 2) rfl).trans
        (substRel_rim_out (stackArcs_pair_upper_top a b c j)))), ?_⟩
  rw [subst_loops_of_forall_exists_inner]
  · rw [Fin.sum_univ_two]
    rfl
  rintro ⟨i, hi⟩ p
  match i, hi, p with
  | 0, _, p => exact ⟨⟨0, p⟩, rfl⟩
  | 1, _, p =>
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv a b).surjective p
    · exact ⟨_, traceArcs_pair_outer_bottom a b l u⟩
    · exact ⟨_, traceArcs_pair_outer_top a b l v⟩

/-- A tangle above a closure can be drawn. -/
theorem isDrawable_topClosure : (topClosure a b c l).IsDrawable :=
  IsDrawable.of_joinEnd (ls := fun i (_ : Fin 1) => ![b + c, (a + l) + (b + l)] i)
    (isDrawable_stackArcs a b c)
    (isDrawable_pairParts (isDrawable_radial _) (isDrawable_traceArcs a b l)) outerSlot
    (fun _ => rfl) _ (topClosure_stack_spec a b c l).1 (topClosure_stack_spec a b c l).2

/-- A tangle above a closure is the closure of the stack with strands added to it. -/
theorem topClosure_closure_spec :
    (∀ x, (topClosure a b c l).pair (innerJoin x) = innerJoin (((traceArcs a c l).subst fun _ =>
      stackPadTop (a + l) (finSumFinEquiv : Fin b ⊕ Fin l ≃ _)
        (finSumFinEquiv : Fin c ⊕ Fin l ≃ _)).pair x)) ∧
      (topClosure a b c l).loops = ((traceArcs a c l).subst fun _ =>
        stackPadTop (a + l) (finSumFinEquiv : Fin b ⊕ Fin l ≃ _)
          (finSumFinEquiv : Fin c ⊕ Fin l ≃ _)).loops := by
  set σ : Fin b ⊕ Fin l ≃ Fin (b + l) := finSumFinEquiv
  set τ : Fin c ⊕ Fin l ≃ Fin (c + l) := finSumFinEquiv
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun (_ : Fin 1) j => ![b + c, (a + l) + (b + l)] j) (topClosure_forall_arc a b c l
    (fun i => innerJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i)))
      ((substRel_arc (0 : Fin 1) (stackPadTop_lower_bottom (a + l) σ τ _)).trans
        (substRel_rim_out (traceArcs_pair_open_bottom a c l i))))
    (fun j => innerJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)
      (substRel_arc (0 : Fin 1) (stackPadTop_lower_old (a + l) σ τ j)))
    (fun t => innerJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩)
      ((substRel_arc (0 : Fin 1) (stackPadTop_lower_bottom (a + l) σ τ _)).trans
        ((substRel_rim_rim (traceArcs_pair_closed a c l t)).trans
          (substRel_arc (0 : Fin 1) (stackPadTop_lower_new (a + l) σ τ t)).symm)))
    fun j => innerJoinRel (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr j)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))
      ((substRel_arc (0 : Fin 1) (stackPadTop_upper_top (a + l) σ τ j)).trans
        (substRel_rim_out (traceArcs_pair_open_top a c l j)))), ?_⟩
  rw [subst_loops_of_forall_exists_inner fun _ => stackPadTop_outer_inner (a + l) σ τ]
  rfl

end Top

/-! ### Leaving a closure downwards -/

section Bot

variable (a b c l : ℕ)

/-- The partner of a marked point in `botClosure`. -/
def botClosurePair :
    ArcEnd (Fin 2) ![(b + l) + (c + l), a + b] (a + c) →
      ArcEnd (Fin 2) ![(b + l) + (c + l), a + b] (a + c)
  | Sum.inl q =>
    Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩)
      (fun j => Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (j.castAdd l))⟩)
      ((boundaryEquiv a c).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim
      (fun u => Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv a b (Sum.inr i)⟩)
        (fun t => Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (t.natAdd c))⟩)
        (finSumFinEquiv.symm u))
      (fun v => Sum.elim (fun j => Sum.inl (boundaryEquiv a c (Sum.inr j)))
        (fun t => Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (t.natAdd b))⟩)
        (finSumFinEquiv.symm v))
      ((boundaryEquiv (b + l) (c + l)).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inl (boundaryEquiv a c (Sum.inl i)))
      (fun j => Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (j.castAdd l))⟩)
      ((boundaryEquiv a b).symm p)

/-- The marked points of `botClosure`. -/
theorem botClosure_cases {P : ArcEnd (Fin 2) ![(b + l) + (c + l), a + b] (a + c) → Prop}
    (h₁ : ∀ s, P (Sum.inl (boundaryEquiv a c s)))
    (h₂ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv a b s⟩))
    (h₃ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (finSumFinEquiv s))⟩))
    (h₄ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (finSumFinEquiv s))⟩)) :
    ∀ x, P x
  | Sum.inl q => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv a c).surjective q
    exact h₁ s
  | Sum.inr ⟨⟨1, _⟩, p⟩ => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p
    exact h₂ s
  | Sum.inr ⟨⟨0, _⟩, p⟩ => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv (b + l) (c + l)).surjective p
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin b ⊕ Fin l ≃ _).surjective u
      exact h₃ s
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin c ⊕ Fin l ≃ _).surjective v
      exact h₄ s

/-- A tangle below a partial closure. -/
def botClosure : ArcDiagram (Fin 2) ![(b + l) + (c + l), a + b] (a + c) where
  pair := botClosurePair a b c l
  pair_pair x := by
    induction x using botClosure_cases a b c l with
    | h₁ s => rcases s with i | j <;> simp [botClosurePair]
    | h₂ s => rcases s with i | j <;> simp [botClosurePair]
    | h₃ s => rcases s with i | t <;> simp [botClosurePair]
    | h₄ s => rcases s with i | t <;> simp [botClosurePair]
  pair_ne x := by
    induction x using botClosure_cases a b c l with
    | h₁ s => rcases s with i | j <;> simp [botClosurePair]
    | h₂ s => rcases s with i | j <;> simp [botClosurePair, Sigma.ext_iff]
    | h₃ s => rcases s with i | t <;> simp [botClosurePair, Sigma.ext_iff]
    | h₄ s => rcases s with i | t <;> simp [botClosurePair, Sigma.ext_iff]
  loops := 0

/-- A bottom point of the lower hole goes to the bottom of the square. -/
theorem botClosure_bottom (i : Fin a) :
    (botClosure a b c l).pair (Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inl i)) := by
  simp [botClosure, botClosurePair]

/-- An open bottom point goes to the lower hole. -/
theorem botClosure_open_bottom (j : Fin b) :
    (botClosure a b c l).pair
        (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (j.castAdd l))⟩) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inr j)⟩ := by
  simp [botClosure, botClosurePair]

/-- A closed bottom point goes to the top point of its strand. -/
theorem botClosure_closed (t : Fin l) :
    (botClosure a b c l).pair
        (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (t.natAdd b))⟩) =
      Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (t.natAdd c))⟩ := by
  simp [botClosure, botClosurePair]

/-- An open top point goes to the top of the square. -/
theorem botClosure_open_top (j : Fin c) :
    (botClosure a b c l).pair
        (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (j.castAdd l))⟩) =
      Sum.inl (boundaryEquiv a c (Sum.inr j)) := by
  simp [botClosure, botClosurePair]

/-- A property of all arcs, checked on one arc of each kind, holds at every point. -/
theorem botClosure_forall_arc
    {P : ArcEnd (Fin 2) ![(b + l) + (c + l), a + b] (a + c) →
      ArcEnd (Fin 2) ![(b + l) + (c + l), a + b] (a + c) → Prop}
    (h₁ : ∀ i : Fin a, P (Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i))))
    (h₂ : ∀ j : Fin b, P (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (j.castAdd l))⟩)
      (Sum.inr ⟨1, boundaryEquiv a b (Sum.inr j)⟩))
    (h₃ : ∀ t : Fin l, P (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inl (t.natAdd b))⟩)
      (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (t.natAdd c))⟩))
    (h₄ : ∀ j : Fin c, P (Sum.inr ⟨0, boundaryEquiv (b + l) (c + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))) :
    ∀ x, ∃ y z, (x = y ∨ x = z) ∧ P y z ∧ (botClosure a b c l).pair y = z := fun x => by
  induction x using botClosure_cases a b c l with
  | h₁ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inr rfl, h₁ i, botClosure_bottom a b c l i⟩
    · exact ⟨_, _, Or.inr rfl, h₄ j, botClosure_open_top a b c l j⟩
  | h₂ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inl rfl, h₁ i, botClosure_bottom a b c l i⟩
    · exact ⟨_, _, Or.inr rfl, h₂ j, botClosure_open_bottom a b c l j⟩
  | h₃ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₂ i, botClosure_open_bottom a b c l i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inl rfl, h₃ t, botClosure_closed a b c l t⟩
  | h₄ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₄ i, botClosure_open_top a b c l i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inr rfl, h₃ t, botClosure_closed a b c l t⟩

/-- A tangle below a closure is the stack of the closure and of it. -/
theorem botClosure_stack_spec :
    (∀ x, (botClosure a b c l).pair (outerJoin x) = outerJoin
      (((stackArcs a b c).subst (pairParts (traceArcs b c l) (radial (a + b)))).pair x)) ∧
      (botClosure a b c l).loops =
        ((stackArcs a b c).subst (pairParts (traceArcs b c l) (radial (a + b)))).loops := by
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun i (_ : Fin 1) => ![(b + l) + (c + l), a + b] i) (botClosure_forall_arc a b c l
    (fun i => outerJoinRel (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inl i)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i)))
      ((substRel_arc (1 : Fin 2) rfl).trans
        (substRel_rim_out (stackArcs_pair_lower_bottom a b c i))))
    (fun j => outerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inl (j.castAdd l))⟩)
      (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩)
      ((substRel_arc (0 : Fin 2) (traceArcs_pair_open_bottom b c l j)).trans
        ((substRel_rim_rim (stackArcs_pair_upper_bottom a b c j)).trans
          (substRel_arc (1 : Fin 2) rfl))))
    (fun t => outerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inl (t.natAdd b))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inr (t.natAdd c))⟩)
      (substRel_arc (0 : Fin 2) (traceArcs_pair_closed b c l t)))
    fun j => outerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))
      ((substRel_arc (0 : Fin 2) (traceArcs_pair_open_top b c l j)).trans
        (substRel_rim_out (stackArcs_pair_upper_top a b c j)))), ?_⟩
  rw [subst_loops_of_forall_exists_inner]
  · rw [Fin.sum_univ_two]
    rfl
  rintro ⟨i, hi⟩ p
  match i, hi, p with
  | 1, _, p => exact ⟨⟨0, p⟩, rfl⟩
  | 0, _, p =>
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv b c).surjective p
    · exact ⟨_, traceArcs_pair_outer_bottom b c l u⟩
    · exact ⟨_, traceArcs_pair_outer_top b c l v⟩

/-- A tangle below a closure can be drawn. -/
theorem isDrawable_botClosure : (botClosure a b c l).IsDrawable :=
  IsDrawable.of_joinEnd (ls := fun i (_ : Fin 1) => ![(b + l) + (c + l), a + b] i)
    (isDrawable_stackArcs a b c)
    (isDrawable_pairParts (isDrawable_traceArcs b c l) (isDrawable_radial _)) outerSlot
    (fun _ => rfl) _ (botClosure_stack_spec a b c l).1 (botClosure_stack_spec a b c l).2

/-- A tangle below a closure is the closure of the stack with strands added to it. -/
theorem botClosure_closure_spec :
    (∀ x, (botClosure a b c l).pair (innerJoin x) = innerJoin (((traceArcs a c l).subst fun _ =>
      stackPadBot (c + l) (finSumFinEquiv : Fin a ⊕ Fin l ≃ _)
        (finSumFinEquiv : Fin b ⊕ Fin l ≃ _)).pair x)) ∧
      (botClosure a b c l).loops = ((traceArcs a c l).subst fun _ =>
        stackPadBot (c + l) (finSumFinEquiv : Fin a ⊕ Fin l ≃ _)
          (finSumFinEquiv : Fin b ⊕ Fin l ≃ _)).loops := by
  set σ : Fin a ⊕ Fin l ≃ Fin (a + l) := finSumFinEquiv
  set τ : Fin b ⊕ Fin l ≃ Fin (b + l) := finSumFinEquiv
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun (_ : Fin 1) j => ![(b + l) + (c + l), a + b] j) (botClosure_forall_arc a b c l
    (fun i => innerJoinRel (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inl i)⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inl i)))
      ((substRel_arc (0 : Fin 1) (stackPadBot_lower_bottom (c + l) σ τ i)).trans
        (substRel_rim_out (traceArcs_pair_open_bottom a c l i))))
    (fun j => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inl (j.castAdd l))⟩)
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv a b (Sum.inr j)⟩)
      (substRel_arc (0 : Fin 1) (stackPadBot_upper_old (c + l) σ τ j)))
    (fun t => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inl (t.natAdd b))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inr (t.natAdd c))⟩)
      ((substRel_arc (0 : Fin 1) (stackPadBot_upper_new (c + l) σ τ t)).trans
        ((substRel_rim_rim (traceArcs_pair_closed a c l t)).trans
          (substRel_arc (0 : Fin 1) (stackPadBot_upper_top (c + l) σ τ _)).symm)))
    fun j => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (b + l) (c + l) (Sum.inr (j.castAdd l))⟩)
      (Sum.inl (boundaryEquiv a c (Sum.inr j)))
      ((substRel_arc (0 : Fin 1) (stackPadBot_upper_top (c + l) σ τ _)).trans
        (substRel_rim_out (traceArcs_pair_open_top a c l j)))), ?_⟩
  rw [subst_loops_of_forall_exists_inner fun _ => stackPadBot_outer_inner (c + l) σ τ]
  rfl

end Bot

/-! ### Going round a closure -/

section Cycle

variable (a b k k' : ℕ)

/-- The partner of a marked point in `cycleClosure`. -/
def cycleClosurePair :
    ArcEnd (Fin 2) ![(a + k') + (b + k), k + k'] (a + b) →
      ArcEnd (Fin 2) ![(a + k') + (b + k), k + k'] (a + b)
  | Sum.inl q =>
    Sum.elim (fun i => Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (i.castAdd k'))⟩)
      (fun j => Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (j.castAdd k))⟩)
      ((boundaryEquiv a b).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim
      (fun u => Sum.elim (fun i => Sum.inl (boundaryEquiv a b (Sum.inl i)))
        (fun t => Sum.inr ⟨1, boundaryEquiv k k' (Sum.inr t)⟩) (finSumFinEquiv.symm u))
      (fun v => Sum.elim (fun j => Sum.inl (boundaryEquiv a b (Sum.inr j)))
        (fun t => Sum.inr ⟨1, boundaryEquiv k k' (Sum.inl t)⟩) (finSumFinEquiv.symm v))
      ((boundaryEquiv (a + k') (b + k)).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun t => Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (t.natAdd b))⟩)
      (fun t => Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (t.natAdd a))⟩)
      ((boundaryEquiv k k').symm p)

/-- The marked points of `cycleClosure`. -/
theorem cycleClosure_cases {P : ArcEnd (Fin 2) ![(a + k') + (b + k), k + k'] (a + b) → Prop}
    (h₁ : ∀ s, P (Sum.inl (boundaryEquiv a b s)))
    (h₂ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv k k' s⟩))
    (h₃ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (finSumFinEquiv s))⟩))
    (h₄ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (finSumFinEquiv s))⟩)) :
    ∀ x, P x
  | Sum.inl q => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective q
    exact h₁ s
  | Sum.inr ⟨⟨1, _⟩, p⟩ => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv k k').surjective p
    exact h₂ s
  | Sum.inr ⟨⟨0, _⟩, p⟩ => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv (a + k') (b + k)).surjective p
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin a ⊕ Fin k' ≃ _).surjective u
      exact h₃ s
    · obtain ⟨s, rfl⟩ := (finSumFinEquiv : Fin b ⊕ Fin k ≃ _).surjective v
      exact h₄ s

/-- Two tangles one after the other round the closed strands. -/
def cycleClosure : ArcDiagram (Fin 2) ![(a + k') + (b + k), k + k'] (a + b) where
  pair := cycleClosurePair a b k k'
  pair_pair x := by
    induction x using cycleClosure_cases a b k k' with
    | h₁ s => rcases s with i | j <;> simp [cycleClosurePair]
    | h₂ s => rcases s with i | j <;> simp [cycleClosurePair]
    | h₃ s => rcases s with i | t <;> simp [cycleClosurePair]
    | h₄ s => rcases s with i | t <;> simp [cycleClosurePair]
  pair_ne x := by
    induction x using cycleClosure_cases a b k k' with
    | h₁ s => rcases s with i | j <;> simp [cycleClosurePair]
    | h₂ s => rcases s with i | j <;> simp [cycleClosurePair, Sigma.ext_iff]
    | h₃ s => rcases s with i | t <;> simp [cycleClosurePair, Sigma.ext_iff]
    | h₄ s => rcases s with i | t <;> simp [cycleClosurePair, Sigma.ext_iff]
  loops := 0

/-- An open bottom point goes to the bottom of the square. -/
theorem cycleClosure_open_bottom (i : Fin a) :
    (cycleClosure a b k k').pair
        (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (i.castAdd k'))⟩) =
      Sum.inl (boundaryEquiv a b (Sum.inl i)) := by
  simp [cycleClosure, cycleClosurePair]

/-- An open top point goes to the top of the square. -/
theorem cycleClosure_open_top (j : Fin b) :
    (cycleClosure a b k k').pair
        (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (j.castAdd k))⟩) =
      Sum.inl (boundaryEquiv a b (Sum.inr j)) := by
  simp [cycleClosure, cycleClosurePair]

/-- A closed bottom point goes to the top of the second tangle. -/
theorem cycleClosure_closed_bottom (t : Fin k') :
    (cycleClosure a b k k').pair
        (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (t.natAdd a))⟩) =
      Sum.inr ⟨1, boundaryEquiv k k' (Sum.inr t)⟩ := by
  simp [cycleClosure, cycleClosurePair]

/-- A closed top point goes to the bottom of the second tangle. -/
theorem cycleClosure_closed_top (t : Fin k) :
    (cycleClosure a b k k').pair
        (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (t.natAdd b))⟩) =
      Sum.inr ⟨1, boundaryEquiv k k' (Sum.inl t)⟩ := by
  simp [cycleClosure, cycleClosurePair]

/-- A property of all arcs, checked on one arc of each kind, holds at every point. -/
theorem cycleClosure_forall_arc
    {P : ArcEnd (Fin 2) ![(a + k') + (b + k), k + k'] (a + b) →
      ArcEnd (Fin 2) ![(a + k') + (b + k), k + k'] (a + b) → Prop}
    (h₁ : ∀ i : Fin a, P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (i.castAdd k'))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inl i))))
    (h₂ : ∀ j : Fin b, P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (j.castAdd k))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inr j))))
    (h₃ : ∀ t : Fin k', P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨1, boundaryEquiv k k' (Sum.inr t)⟩))
    (h₄ : ∀ t : Fin k, P (Sum.inr ⟨0, boundaryEquiv (a + k') (b + k) (Sum.inr (t.natAdd b))⟩)
      (Sum.inr ⟨1, boundaryEquiv k k' (Sum.inl t)⟩)) :
    ∀ x, ∃ y z, (x = y ∨ x = z) ∧ P y z ∧ (cycleClosure a b k k').pair y = z := fun x => by
  induction x using cycleClosure_cases a b k k' with
  | h₁ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inr rfl, h₁ i, cycleClosure_open_bottom a b k k' i⟩
    · exact ⟨_, _, Or.inr rfl, h₂ j, cycleClosure_open_top a b k k' j⟩
  | h₂ s =>
    rcases s with i | j
    · exact ⟨_, _, Or.inr rfl, h₄ i, cycleClosure_closed_top a b k k' i⟩
    · exact ⟨_, _, Or.inr rfl, h₃ j, cycleClosure_closed_bottom a b k k' j⟩
  | h₃ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₁ i, cycleClosure_open_bottom a b k k' i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inl rfl, h₃ t, cycleClosure_closed_bottom a b k k' t⟩
  | h₄ s =>
    rcases s with i | t
    · rw [finSumFinEquiv_apply_left]
      exact ⟨_, _, Or.inl rfl, h₂ i, cycleClosure_open_top a b k k' i⟩
    · rw [finSumFinEquiv_apply_right]
      exact ⟨_, _, Or.inl rfl, h₄ t, cycleClosure_closed_top a b k k' t⟩

/-- The second tangle below the first in a closure. -/
theorem cycleClosure_below_spec :
    (∀ x, (cycleClosure a b k k').pair (innerJoin x) = innerJoin (((traceArcs a b k).subst fun _ =>
      stackPadBot (b + k) (leftSplit a k) (leftSplit a k')).pair x)) ∧
      (cycleClosure a b k k').loops = ((traceArcs a b k).subst fun _ =>
        stackPadBot (b + k) (leftSplit a k) (leftSplit a k')).loops := by
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun (_ : Fin 1) j => ![(a + k') + (b + k), k + k'] j) (cycleClosure_forall_arc a b k k'
    (fun i => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (a + k') (b + k) (Sum.inl (i.castAdd k'))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inl i)))
      ((substRel_arc (0 : Fin 1)
          (stackPadBot_upper_new (b + k) (leftSplit a k) (leftSplit a k') i)).trans
        (substRel_rim_out (traceArcs_pair_open_bottom a b k i))))
    (fun j => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (a + k') (b + k) (Sum.inr (j.castAdd k))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inr j)))
      ((substRel_arc (0 : Fin 1)
          (stackPadBot_upper_top (b + k) (leftSplit a k) (leftSplit a k') _)).trans
        (substRel_rim_out (traceArcs_pair_open_top a b k j))))
    (fun t => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (a + k') (b + k) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv k k' (Sum.inr t)⟩)
      (substRel_arc (0 : Fin 1)
        (stackPadBot_upper_old (b + k) (leftSplit a k) (leftSplit a k') t)))
    fun t => innerJoinRel
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv (a + k') (b + k) (Sum.inr (t.natAdd b))⟩)
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv k k' (Sum.inl t)⟩)
      ((substRel_arc (0 : Fin 1)
          (stackPadBot_upper_top (b + k) (leftSplit a k) (leftSplit a k') _)).trans
        ((substRel_rim_rim (traceArcs_pair_closed' a b k t)).trans
          (substRel_arc (0 : Fin 1)
            (stackPadBot_lower_bottom (b + k) (leftSplit a k) (leftSplit a k') t)).symm))), ?_⟩
  rw [subst_loops_of_forall_exists_inner fun _ =>
    stackPadBot_outer_inner (b + k) (leftSplit a k) (leftSplit a k')]
  rfl

/-- Two tangles round closed strands can be drawn. -/
theorem isDrawable_cycleClosure : (cycleClosure a b k k').IsDrawable :=
  IsDrawable.of_joinEnd (ls := fun (_ : Fin 1) j => ![(a + k') + (b + k), k + k'] j)
    (isDrawable_traceArcs a b k)
    (fun _ => isDrawable_stackPadBot (b + k) _ _ (isDrawable_padArcs_left a k k')) innerSlot
    (fun _ => rfl) _ (cycleClosure_below_spec a b k k').1 (cycleClosure_below_spec a b k k').2

/-- The second tangle above the first in a closure. -/
theorem cycleClosure_above_spec :
    (∀ x, (cycleClosure a b k k').pair (innerSwapJoin x) = innerSwapJoin
      (((traceArcs a b k').subst fun _ =>
        stackPadTop (a + k') (leftSplit b k) (leftSplit b k')).pair x)) ∧
      (cycleClosure a b k k').loops = ((traceArcs a b k').subst fun _ =>
        stackPadTop (a + k') (leftSplit b k) (leftSplit b k')).loops := by
  refine ⟨joinEnd_pair_of_joinRel
    (ls := fun (_ : Fin 1) j => ![k + k', (a + k') + (b + k)] j) (cycleClosure_forall_arc a b k k'
    (fun i => innerSwapJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + k') (b + k) (Sum.inl (i.castAdd k'))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inl i)))
      ((substRel_arc (0 : Fin 1)
          (stackPadTop_lower_bottom (a + k') (leftSplit b k) (leftSplit b k') _)).trans
        (substRel_rim_out (traceArcs_pair_open_bottom a b k' i))))
    (fun j => innerSwapJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + k') (b + k) (Sum.inr (j.castAdd k))⟩)
      (Sum.inl (boundaryEquiv a b (Sum.inr j)))
      ((substRel_arc (0 : Fin 1)
          (stackPadTop_lower_new (a + k') (leftSplit b k) (leftSplit b k') j)).trans
        (substRel_rim_out (traceArcs_pair_open_top a b k' j))))
    (fun t => innerSwapJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + k') (b + k) (Sum.inl (t.natAdd a))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv k k' (Sum.inr t)⟩)
      ((substRel_arc (0 : Fin 1)
          (stackPadTop_lower_bottom (a + k') (leftSplit b k) (leftSplit b k') _)).trans
        ((substRel_rim_rim (traceArcs_pair_closed a b k' t)).trans
          (substRel_arc (0 : Fin 1)
            (stackPadTop_upper_top (a + k') (leftSplit b k) (leftSplit b k') t)).symm)))
    fun t => innerSwapJoinRel
      (Sum.inr ⟨⟨0, 1⟩, boundaryEquiv (a + k') (b + k) (Sum.inr (t.natAdd b))⟩)
      (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv k k' (Sum.inl t)⟩)
      (substRel_arc (0 : Fin 1)
        (stackPadTop_lower_old (a + k') (leftSplit b k) (leftSplit b k') t))), ?_⟩
  rw [subst_loops_of_forall_exists_inner fun _ =>
    stackPadTop_outer_inner (a + k') (leftSplit b k) (leftSplit b k')]
  rfl

end Cycle

end BarNatan
