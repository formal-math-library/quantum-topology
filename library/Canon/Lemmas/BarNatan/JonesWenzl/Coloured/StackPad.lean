/-
A tangle with added strands stacked on or below another one, as a diagram with two holes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StrandDiagrams

/-!
# Stacks with added strands

The stack of a tangle with straight strands added and of a second tangle is the operation of one
diagram with two holes, for any places of the added strands.

## Main definitions

* `BarNatan.stackPadTop`, `BarNatan.stackPadBot`: these diagrams, with
  `BarNatan.stackPadTop_spec` and `BarNatan.stackPadBot_spec` saying that they are the composites.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

section Top

variable {b c l M L : ℕ} (N : ℕ) (σ : Fin b ⊕ Fin l ≃ Fin M) (τ : Fin c ⊕ Fin l ≃ Fin L)

/-- The partner of a marked point in `stackPadTop`. -/
def stackPadTopPair :
    ArcEnd (Fin 2) ![b + c, N + M] (N + L) → ArcEnd (Fin 2) ![b + c, N + M] (N + L)
  | Sum.inl q =>
    Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv N M (Sum.inl i)⟩)
      (fun v => Sum.elim (fun j => Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩)
        (fun t => Sum.inr ⟨1, boundaryEquiv N M (Sum.inr (σ (Sum.inr t)))⟩) (τ.symm v))
      ((boundaryEquiv N L).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv N M (Sum.inr (σ (Sum.inl i)))⟩)
      (fun j => Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inl j))))) ((boundaryEquiv b c).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inl (boundaryEquiv N L (Sum.inl i)))
      (fun v => Sum.elim (fun j => Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩)
        (fun t => Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inr t))))) (σ.symm v))
      ((boundaryEquiv N M).symm p)

/-- The marked points of `stackPadTop`. -/
theorem stackPadTop_cases {P : ArcEnd (Fin 2) ![b + c, N + M] (N + L) → Prop}
    (h₁ : ∀ i, P (Sum.inl (boundaryEquiv N L (Sum.inl i))))
    (h₂ : ∀ s, P (Sum.inl (boundaryEquiv N L (Sum.inr (τ s)))))
    (h₃ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv b c s⟩))
    (h₄ : ∀ i, P (Sum.inr ⟨1, boundaryEquiv N M (Sum.inl i)⟩))
    (h₅ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv N M (Sum.inr (σ s))⟩)) : ∀ x, P x
  | Sum.inl q => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
    · exact h₁ u
    · obtain ⟨s, rfl⟩ := τ.surjective v
      exact h₂ s
  | Sum.inr ⟨⟨0, _⟩, p⟩ => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
    exact h₃ s
  | Sum.inr ⟨⟨1, _⟩, p⟩ => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv N M).surjective p
    · exact h₄ u
    · obtain ⟨s, rfl⟩ := σ.surjective v
      exact h₅ s

/-- A tangle with added strands on top of another tangle. -/
def stackPadTop : ArcDiagram (Fin 2) ![b + c, N + M] (N + L) where
  pair := stackPadTopPair N σ τ
  pair_pair x := by
    induction x using stackPadTop_cases N σ τ with
    | h₁ i => simp [stackPadTopPair]
    | h₂ s => rcases s with j | t <;> simp [stackPadTopPair]
    | h₃ s => rcases s with i | j <;> simp [stackPadTopPair]
    | h₄ i => simp [stackPadTopPair]
    | h₅ s => rcases s with j | t <;> simp [stackPadTopPair]
  pair_ne x := by
    induction x using stackPadTop_cases N σ τ with
    | h₁ i => simp [stackPadTopPair]
    | h₂ s => rcases s with j | t <;> simp [stackPadTopPair]
    | h₃ s => rcases s with i | j <;> simp [stackPadTopPair, Sigma.ext_iff]
    | h₄ i => simp [stackPadTopPair]
    | h₅ s => rcases s with j | t <;> simp [stackPadTopPair, Sigma.ext_iff]
  loops := 0

/-- A bottom point of the lower hole goes to its point on the square. -/
theorem stackPadTop_lower_bottom (i : Fin N) :
    (stackPadTop N σ τ).pair (Sum.inr ⟨1, boundaryEquiv N M (Sum.inl i)⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inl i)) := by
  simp [stackPadTop, stackPadTopPair]

/-- An old top point of the lower hole goes to the upper hole. -/
theorem stackPadTop_lower_old (j : Fin b) :
    (stackPadTop N σ τ).pair (Sum.inr ⟨1, boundaryEquiv N M (Sum.inr (σ (Sum.inl j)))⟩) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inl j)⟩ := by
  simp [stackPadTop, stackPadTopPair]

/-- A new top point of the lower hole goes to its point on the square. -/
theorem stackPadTop_lower_new (t : Fin l) :
    (stackPadTop N σ τ).pair (Sum.inr ⟨1, boundaryEquiv N M (Sum.inr (σ (Sum.inr t)))⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inr t)))) := by
  simp [stackPadTop, stackPadTopPair]

/-- A top point of the upper hole goes to its point on the square. -/
theorem stackPadTop_upper_top (j : Fin c) :
    (stackPadTop N σ τ).pair (Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inl j)))) := by
  simp [stackPadTop, stackPadTopPair]

/-- Every point on the square goes into a hole. -/
theorem stackPadTop_outer_inner (q : Fin (N + L)) :
    ∃ y, (stackPadTop N σ τ).pair (Sum.inl q) = Sum.inr y := by
  obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
  · exact ⟨⟨1, boundaryEquiv N M (Sum.inl u)⟩, by simp [stackPadTop, stackPadTopPair]⟩
  · obtain ⟨j | t, rfl⟩ := τ.surjective v
    · exact ⟨⟨0, boundaryEquiv b c (Sum.inr j)⟩, by simp [stackPadTop, stackPadTopPair]⟩
    · exact ⟨⟨1, boundaryEquiv N M (Sum.inr (σ (Sum.inr t)))⟩,
        by simp [stackPadTop, stackPadTopPair]⟩

/-- The diagram is the composite of stacking and adding strands above. -/
theorem stackPadTop_spec :
    (∀ x, (stackPadTop N σ τ).pair (outerJoin x) = outerJoin
      (((stackArcs N M L).subst (pairParts (padArcs σ τ) (radial (N + M)))).pair x)) ∧
      (stackPadTop N σ τ).loops =
        ((stackArcs N M L).subst (pairParts (padArcs σ τ) (radial (N + M)))).loops := by
  have e₁ : ∀ i : Fin N, SubstRel (stackArcs N M L) (pairParts (padArcs σ τ) (radial (N + M)))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv N M (Sum.inl i)⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inl i)))) := fun i =>
    (substRel_arc (1 : Fin 2) rfl).trans (substRel_rim_out (stackArcs_pair_lower_bottom N M L i))
  have e₂ : ∀ j : Fin b, SubstRel (stackArcs N M L) (pairParts (padArcs σ τ) (radial (N + M)))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv N M (Sum.inr (σ (Sum.inl j)))⟩))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inl j)⟩)) := fun j =>
    (substRel_arc (1 : Fin 2) rfl).trans ((substRel_rim_rim (stackArcs_pair_lower_top N M L _)).trans
      (substRel_arc (0 : Fin 2) (padPair_old_bottom σ τ j)))
  have e₃ : ∀ t : Fin l, SubstRel (stackArcs N M L) (pairParts (padArcs σ τ) (radial (N + M)))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv N M (Sum.inr (σ (Sum.inr t)))⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inr t)))))) := fun t =>
    (substRel_arc (1 : Fin 2) rfl).trans ((substRel_rim_rim (stackArcs_pair_lower_top N M L _)).trans
      ((substRel_arc (0 : Fin 2) (padPair_new_bottom σ τ t)).trans
        (substRel_rim_out (stackArcs_pair_upper_top N M L _))))
  have e₄ : ∀ j : Fin c, SubstRel (stackArcs N M L) (pairParts (padArcs σ τ) (radial (N + M)))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv b c (Sum.inr j)⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inr (τ (Sum.inl j)))))) := fun j =>
    (substRel_arc (0 : Fin 2) (padPair_hole_top σ τ j)).trans
      (substRel_rim_out (stackArcs_pair_upper_top N M L _))
  refine ⟨joinEnd_pair_of_rel (ls := fun i (_ : Fin 1) => ![b + c, N + M] i) ?_, ?_⟩
  · rintro (q | ⟨⟨⟨i, hi⟩, ⟨_ | _, _⟩⟩, p⟩)
    · obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
      · exact ⟨_, _, Or.inr rfl, e₁ u, stackPadTop_lower_bottom N σ τ u⟩
      · obtain ⟨j | t, rfl⟩ := τ.surjective v
        · exact ⟨_, _, Or.inr rfl, e₄ j, stackPadTop_upper_top N σ τ j⟩
        · exact ⟨_, _, Or.inr rfl, e₃ t, stackPadTop_lower_new N σ τ t⟩
    · match i, hi, p with
      | 0, _, p =>
        obtain ⟨j | j, rfl⟩ := (boundaryEquiv b c).surjective p
        · exact ⟨_, _, Or.inr rfl, e₂ j, stackPadTop_lower_old N σ τ j⟩
        · exact ⟨_, _, Or.inl rfl, e₄ j, stackPadTop_upper_top N σ τ j⟩
      | 1, _, p =>
        obtain ⟨u | v, rfl⟩ := (boundaryEquiv N M).surjective p
        · exact ⟨_, _, Or.inl rfl, e₁ u, stackPadTop_lower_bottom N σ τ u⟩
        · obtain ⟨j | t, rfl⟩ := σ.surjective v
          · exact ⟨_, _, Or.inl rfl, e₂ j, stackPadTop_lower_old N σ τ j⟩
          · exact ⟨_, _, Or.inl rfl, e₃ t, stackPadTop_lower_new N σ τ t⟩
    · exact absurd ‹_› (by omega)
  · rw [subst_loops_of_rel]
    · rw [Fin.sum_univ_two]
      rfl
    rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p =>
      obtain ⟨u | v, rfl⟩ := (boundaryEquiv M L).surjective p
      · exact ⟨Sum.inr ⟨⟨1, 0⟩, boundaryEquiv N M (Sum.inr u)⟩,
          (substRel_rim_rim (stackArcs_pair_upper_bottom N M L u)).trans
            (substRel_arc (1 : Fin 2) rfl)⟩
      · exact ⟨_, substRel_rim_out (stackArcs_pair_upper_top N M L v)⟩
    | 1, _, p => exact ⟨Sum.inr ⟨⟨1, 0⟩, p⟩, substRel_arc (1 : Fin 2) rfl⟩

/-- A stack with strands added above can be drawn when the diagram adding them can. -/
theorem isDrawable_stackPadTop (h : (padArcs σ τ).IsDrawable) :
    (stackPadTop N σ τ).IsDrawable :=
  IsDrawable.of_joinEnd (ls := fun i (_ : Fin 1) => ![b + c, N + M] i)
    (isDrawable_stackArcs N M L) (isDrawable_pairParts h (isDrawable_radial _)) outerSlot
    (fun _ => rfl) _ (stackPadTop_spec N σ τ).1 (stackPadTop_spec N σ τ).2

end Top

section Bot

variable {a b l N M : ℕ} (L : ℕ) (σ : Fin a ⊕ Fin l ≃ Fin N) (τ : Fin b ⊕ Fin l ≃ Fin M)

/-- The partner of a marked point in `stackPadBot`. -/
def stackPadBotPair :
    ArcEnd (Fin 2) ![M + L, a + b] (N + L) → ArcEnd (Fin 2) ![M + L, a + b] (N + L)
  | Sum.inl q =>
    Sum.elim (fun u => Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩)
        (fun t => Sum.inr ⟨0, boundaryEquiv M L (Sum.inl (τ (Sum.inr t)))⟩) (σ.symm u))
      (fun j => Sum.inr ⟨0, boundaryEquiv M L (Sum.inr j)⟩)
      ((boundaryEquiv N L).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim (fun u => Sum.elim (fun i => Sum.inr ⟨1, boundaryEquiv a b (Sum.inr i)⟩)
        (fun t => Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inr t))))) (τ.symm u))
      (fun j => Sum.inl (boundaryEquiv N L (Sum.inr j)))
      ((boundaryEquiv M L).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inl i)))))
      (fun j => Sum.inr ⟨0, boundaryEquiv M L (Sum.inl (τ (Sum.inl j)))⟩)
      ((boundaryEquiv a b).symm p)

/-- The marked points of `stackPadBot`. -/
theorem stackPadBot_cases {P : ArcEnd (Fin 2) ![M + L, a + b] (N + L) → Prop}
    (h₁ : ∀ s, P (Sum.inl (boundaryEquiv N L (Sum.inl (σ s)))))
    (h₂ : ∀ j, P (Sum.inl (boundaryEquiv N L (Sum.inr j))))
    (h₃ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv M L (Sum.inl (τ s))⟩))
    (h₄ : ∀ j, P (Sum.inr ⟨0, boundaryEquiv M L (Sum.inr j)⟩))
    (h₅ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv a b s⟩)) : ∀ x, P x
  | Sum.inl q => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
    · obtain ⟨s, rfl⟩ := σ.surjective u
      exact h₁ s
    · exact h₂ v
  | Sum.inr ⟨⟨0, _⟩, p⟩ => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv M L).surjective p
    · obtain ⟨s, rfl⟩ := τ.surjective u
      exact h₃ s
    · exact h₄ v
  | Sum.inr ⟨⟨1, _⟩, p⟩ => by
    obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p
    exact h₅ s

/-- A tangle with added strands below another tangle. -/
def stackPadBot : ArcDiagram (Fin 2) ![M + L, a + b] (N + L) where
  pair := stackPadBotPair L σ τ
  pair_pair x := by
    induction x using stackPadBot_cases L σ τ with
    | h₁ s => rcases s with i | t <;> simp [stackPadBotPair]
    | h₂ j => simp [stackPadBotPair]
    | h₃ s => rcases s with i | t <;> simp [stackPadBotPair]
    | h₄ j => simp [stackPadBotPair]
    | h₅ s => rcases s with i | j <;> simp [stackPadBotPair]
  pair_ne x := by
    induction x using stackPadBot_cases L σ τ with
    | h₁ s => rcases s with i | t <;> simp [stackPadBotPair]
    | h₂ j => simp [stackPadBotPair]
    | h₃ s => rcases s with i | t <;> simp [stackPadBotPair, Sigma.ext_iff]
    | h₄ j => simp [stackPadBotPair]
    | h₅ s => rcases s with i | j <;> simp [stackPadBotPair, Sigma.ext_iff]
  loops := 0

/-- A top point of the upper hole goes to its point on the square. -/
theorem stackPadBot_upper_top (j : Fin L) :
    (stackPadBot L σ τ).pair (Sum.inr ⟨0, boundaryEquiv M L (Sum.inr j)⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inr j)) := by
  simp [stackPadBot, stackPadBotPair]

/-- An old bottom point of the upper hole goes to the lower hole. -/
theorem stackPadBot_upper_old (j : Fin b) :
    (stackPadBot L σ τ).pair (Sum.inr ⟨0, boundaryEquiv M L (Sum.inl (τ (Sum.inl j)))⟩) =
      Sum.inr ⟨1, boundaryEquiv a b (Sum.inr j)⟩ := by
  simp [stackPadBot, stackPadBotPair]

/-- A new bottom point of the upper hole goes to its point on the square. -/
theorem stackPadBot_upper_new (t : Fin l) :
    (stackPadBot L σ τ).pair (Sum.inr ⟨0, boundaryEquiv M L (Sum.inl (τ (Sum.inr t)))⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inr t)))) := by
  simp [stackPadBot, stackPadBotPair]

/-- A bottom point of the lower hole goes to its point on the square. -/
theorem stackPadBot_lower_bottom (i : Fin a) :
    (stackPadBot L σ τ).pair (Sum.inr ⟨1, boundaryEquiv a b (Sum.inl i)⟩) =
      Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inl i)))) := by
  simp [stackPadBot, stackPadBotPair]

/-- Every point on the square goes into a hole. -/
theorem stackPadBot_outer_inner (q : Fin (N + L)) :
    ∃ y, (stackPadBot L σ τ).pair (Sum.inl q) = Sum.inr y := by
  obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
  · obtain ⟨i | t, rfl⟩ := σ.surjective u
    · exact ⟨⟨1, boundaryEquiv a b (Sum.inl i)⟩, by simp [stackPadBot, stackPadBotPair]⟩
    · exact ⟨⟨0, boundaryEquiv M L (Sum.inl (τ (Sum.inr t)))⟩,
        by simp [stackPadBot, stackPadBotPair]⟩
  · exact ⟨⟨0, boundaryEquiv M L (Sum.inr v)⟩, by simp [stackPadBot, stackPadBotPair]⟩

/-- The diagram is the composite of stacking and adding strands below. -/
theorem stackPadBot_spec :
    (∀ x, (stackPadBot L σ τ).pair (outerJoin x) = outerJoin
      (((stackArcs N M L).subst (pairParts (radial (M + L)) (padArcs σ τ))).pair x)) ∧
      (stackPadBot L σ τ).loops =
        ((stackArcs N M L).subst (pairParts (radial (M + L)) (padArcs σ τ))).loops := by
  have e₁ : ∀ j : Fin L, SubstRel (stackArcs N M L) (pairParts (radial (M + L)) (padArcs σ τ))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv M L (Sum.inr j)⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inr j)))) := fun j =>
    (substRel_arc (0 : Fin 2) rfl).trans (substRel_rim_out (stackArcs_pair_upper_top N M L j))
  have e₂ : ∀ j : Fin b, SubstRel (stackArcs N M L) (pairParts (radial (M + L)) (padArcs σ τ))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv M L (Sum.inl (τ (Sum.inl j)))⟩))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inr j)⟩)) := fun j =>
    (substRel_arc (0 : Fin 2) rfl).trans
      ((substRel_rim_rim (stackArcs_pair_upper_bottom N M L _)).trans
        (substRel_arc (1 : Fin 2) (padPair_old_top σ τ j)))
  have e₃ : ∀ t : Fin l, SubstRel (stackArcs N M L) (pairParts (radial (M + L)) (padArcs σ τ))
      (substIncl (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv M L (Sum.inl (τ (Sum.inr t)))⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inr t)))))) := fun t =>
    (substRel_arc (0 : Fin 2) rfl).trans
      ((substRel_rim_rim (stackArcs_pair_upper_bottom N M L _)).trans
        ((substRel_arc (1 : Fin 2) (padPair_new_top σ τ t)).trans
          (substRel_rim_out (stackArcs_pair_lower_bottom N M L _))))
  have e₄ : ∀ i : Fin a, SubstRel (stackArcs N M L) (pairParts (radial (M + L)) (padArcs σ τ))
      (substIncl (Sum.inr ⟨⟨1, 0⟩, boundaryEquiv a b (Sum.inl i)⟩))
      (substIncl (Sum.inl (boundaryEquiv N L (Sum.inl (σ (Sum.inl i)))))) := fun i =>
    (substRel_arc (1 : Fin 2) (padPair_hole_bottom σ τ i)).trans
      (substRel_rim_out (stackArcs_pair_lower_bottom N M L _))
  refine ⟨joinEnd_pair_of_rel (ls := fun i (_ : Fin 1) => ![M + L, a + b] i) ?_, ?_⟩
  · rintro (q | ⟨⟨⟨i, hi⟩, ⟨_ | _, _⟩⟩, p⟩)
    · obtain ⟨u | v, rfl⟩ := (boundaryEquiv N L).surjective q
      · obtain ⟨j | t, rfl⟩ := σ.surjective u
        · exact ⟨_, _, Or.inr rfl, e₄ j, stackPadBot_lower_bottom L σ τ j⟩
        · exact ⟨_, _, Or.inr rfl, e₃ t, stackPadBot_upper_new L σ τ t⟩
      · exact ⟨_, _, Or.inr rfl, e₁ v, stackPadBot_upper_top L σ τ v⟩
    · match i, hi, p with
      | 0, _, p =>
        obtain ⟨u | v, rfl⟩ := (boundaryEquiv M L).surjective p
        · obtain ⟨j | t, rfl⟩ := τ.surjective u
          · exact ⟨_, _, Or.inl rfl, e₂ j, stackPadBot_upper_old L σ τ j⟩
          · exact ⟨_, _, Or.inl rfl, e₃ t, stackPadBot_upper_new L σ τ t⟩
        · exact ⟨_, _, Or.inl rfl, e₁ v, stackPadBot_upper_top L σ τ v⟩
      | 1, _, p =>
        obtain ⟨j | j, rfl⟩ := (boundaryEquiv a b).surjective p
        · exact ⟨_, _, Or.inl rfl, e₄ j, stackPadBot_lower_bottom L σ τ j⟩
        · exact ⟨_, _, Or.inr rfl, e₂ j, stackPadBot_upper_old L σ τ j⟩
    · exact absurd ‹_› (by omega)
  · rw [subst_loops_of_rel]
    · rw [Fin.sum_univ_two]
      rfl
    rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p => exact ⟨Sum.inr ⟨⟨0, 0⟩, p⟩, substRel_arc (0 : Fin 2) rfl⟩
    | 1, _, p =>
      obtain ⟨u | v, rfl⟩ := (boundaryEquiv N M).surjective p
      · exact ⟨_, substRel_rim_out (stackArcs_pair_lower_bottom N M L u)⟩
      · exact ⟨Sum.inr ⟨⟨0, 0⟩, boundaryEquiv M L (Sum.inl v)⟩,
          (substRel_rim_rim (stackArcs_pair_lower_top N M L v)).trans
            (substRel_arc (0 : Fin 2) rfl)⟩

/-- A stack with strands added below can be drawn when the diagram adding them can. -/
theorem isDrawable_stackPadBot (h : (padArcs σ τ).IsDrawable) :
    (stackPadBot L σ τ).IsDrawable :=
  IsDrawable.of_joinEnd (ls := fun i (_ : Fin 1) => ![M + L, a + b] i)
    (isDrawable_stackArcs N M L) (isDrawable_pairParts (isDrawable_radial _) h) outerSlot
    (fun _ => rfl) _ (stackPadBot_spec L σ τ).1 (stackPadBot_spec L σ τ).2

end Bot

end BarNatan
