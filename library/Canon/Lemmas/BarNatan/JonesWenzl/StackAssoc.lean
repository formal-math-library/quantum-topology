/-
Stacking of shifted smoothings is associative, naturally.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Canon.Lemmas.BarNatan.JonesWenzl.ComposeSlots
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.PlanarRadial

/-!
# Associativity of stacking

Stacking three tangles in either order is the operation of one diagram with three holes, so the
two orders are naturally isomorphic.  Hence the functors that stack with a fixed tangle compose
to stacking with the stack.

## Main results

* `BarNatan.stackAssoc`, `BarNatan.stackAssoc_naturality`: associativity.
* `BarNatan.stackTopCompIso`, `BarNatan.stackBotCompIso`: the
  composites of the functors of one variable.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R] (a b c d : ℕ)

/-- The numbers of points on the three holes of a triple stack, from the top. -/
abbrev tripleSizes : Fin 3 → ℕ := ![c + d, b + c, a + b]

/-- The partner of a marked point in a triple stack. -/
def triplePair : ArcEnd (Fin 3) (tripleSizes a b c d) (a + d) →
    ArcEnd (Fin 3) (tripleSizes a b c d) (a + d)
  | Sum.inl q =>
    Sum.elim (fun i => Sum.inr ⟨2, boundaryEquiv a b (Sum.inl i)⟩)
      (fun m => Sum.inr ⟨0, boundaryEquiv c d (Sum.inr m)⟩) ((boundaryEquiv a d).symm q)
  | Sum.inr ⟨⟨0, _⟩, p⟩ =>
    Sum.elim (fun j => Sum.inr ⟨1, boundaryEquiv b c (Sum.inr j)⟩)
      (fun m => Sum.inl (boundaryEquiv a d (Sum.inr m))) ((boundaryEquiv c d).symm p)
  | Sum.inr ⟨⟨1, _⟩, p⟩ =>
    Sum.elim (fun l => Sum.inr ⟨2, boundaryEquiv a b (Sum.inr l)⟩)
      (fun j => Sum.inr ⟨0, boundaryEquiv c d (Sum.inl j)⟩) ((boundaryEquiv b c).symm p)
  | Sum.inr ⟨⟨2, _⟩, p⟩ =>
    Sum.elim (fun i => Sum.inl (boundaryEquiv a d (Sum.inl i)))
      (fun l => Sum.inr ⟨1, boundaryEquiv b c (Sum.inl l)⟩) ((boundaryEquiv a b).symm p)

/-- The partners of the points of the outer square in a triple stack. -/
theorem triplePair_outer (s : Fin a ⊕ Fin d) :
    triplePair a b c d (Sum.inl (boundaryEquiv a d s)) =
      Sum.elim (fun i => Sum.inr ⟨2, boundaryEquiv a b (Sum.inl i)⟩)
        (fun m => Sum.inr ⟨0, boundaryEquiv c d (Sum.inr m)⟩) s :=
  congrArg (Sum.elim _ _) ((boundaryEquiv a d).symm_apply_apply s)

/-- The partners of the points of the top hole in a triple stack. -/
theorem triplePair_zero (s : Fin c ⊕ Fin d) :
    triplePair a b c d (Sum.inr ⟨0, boundaryEquiv c d s⟩) =
      Sum.elim (fun j => Sum.inr ⟨1, boundaryEquiv b c (Sum.inr j)⟩)
        (fun m => Sum.inl (boundaryEquiv a d (Sum.inr m))) s :=
  congrArg (Sum.elim _ _) ((boundaryEquiv c d).symm_apply_apply s)

/-- The partners of the points of the middle hole in a triple stack. -/
theorem triplePair_one (s : Fin b ⊕ Fin c) :
    triplePair a b c d (Sum.inr ⟨1, boundaryEquiv b c s⟩) =
      Sum.elim (fun l => Sum.inr ⟨2, boundaryEquiv a b (Sum.inr l)⟩)
        (fun j => Sum.inr ⟨0, boundaryEquiv c d (Sum.inl j)⟩) s :=
  congrArg (Sum.elim _ _) ((boundaryEquiv b c).symm_apply_apply s)

/-- The partners of the points of the bottom hole in a triple stack. -/
theorem triplePair_two (s : Fin a ⊕ Fin b) :
    triplePair a b c d (Sum.inr ⟨2, boundaryEquiv a b s⟩) =
      Sum.elim (fun i => Sum.inl (boundaryEquiv a d (Sum.inl i)))
        (fun l => Sum.inr ⟨1, boundaryEquiv b c (Sum.inl l)⟩) s :=
  congrArg (Sum.elim _ _) ((boundaryEquiv a b).symm_apply_apply s)

/-- The marked points of a triple stack are the numbered points of the edges. -/
theorem triple_cases {P : ArcEnd (Fin 3) (tripleSizes a b c d) (a + d) → Prop}
    (ho : ∀ s, P (Sum.inl (boundaryEquiv a d s)))
    (h₀ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv c d s⟩))
    (h₁ : ∀ s, P (Sum.inr ⟨1, boundaryEquiv b c s⟩))
    (h₂ : ∀ s, P (Sum.inr ⟨2, boundaryEquiv a b s⟩)) (x) : P x := by
  rcases x with q | ⟨⟨i, hi⟩, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv a d).surjective q
    exact ho s
  · match i, hi, p with
    | 0, _, p => obtain ⟨s, rfl⟩ := (boundaryEquiv c d).surjective p; exact h₀ s
    | 1, _, p => obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p; exact h₁ s
    | 2, _, p => obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p; exact h₂ s

/-- The diagram with three holes that puts three tangles one on top of another. -/
def tripleArcs : ArcDiagram (Fin 3) (tripleSizes a b c d) (a + d) where
  pair := triplePair a b c d
  pair_pair := by
    refine triple_cases a b c d ?_ ?_ ?_ ?_ <;> rintro (i | i) <;>
      simp [triplePair_outer, triplePair_zero, triplePair_one, triplePair_two]
  pair_ne := by
    refine triple_cases a b c d ?_ ?_ ?_ ?_ <;> rintro (i | i) <;>
      simp [triplePair_outer, triplePair_zero, triplePair_one, triplePair_two] <;>
      exact fun h => absurd (congrArg (fun w => (w.1 : ℕ)) h) (by simp)
  loops := 0

/-- The hole sizes of the diagrams placed into `stackArcs a c d` for the order `X ⊗ (Y ⊗ Z)`. -/
def lowerNestSizes : ∀ i : Fin 2, Fin (![1, 2] i) → ℕ
  | ⟨0, _⟩, _ => c + d
  | ⟨1, _⟩, j => stackSizes a b c j

/-- The diagrams placed into `stackArcs a c d` for the order `X ⊗ (Y ⊗ Z)`. -/
def lowerNest : ∀ i, ArcDiagram (Fin (![1, 2] i)) (lowerNestSizes a b c d i) (stackSizes a c d i)
  | ⟨0, _⟩ => ArcDiagram.radial (c + d)
  | ⟨1, _⟩ => stackArcs a b c

/-- The hole sizes of the diagrams placed into `stackArcs a b d` for the order `(X ⊗ Y) ⊗ Z`. -/
def upperNestSizes : ∀ i : Fin 2, Fin (![2, 1] i) → ℕ
  | ⟨0, _⟩, j => stackSizes b c d j
  | ⟨1, _⟩, _ => a + b

/-- The diagrams placed into `stackArcs a b d` for the order `(X ⊗ Y) ⊗ Z`. -/
def upperNest : ∀ i, ArcDiagram (Fin (![2, 1] i)) (upperNestSizes a b c d i) (stackSizes a b d i)
  | ⟨0, _⟩ => stackArcs b c d
  | ⟨1, _⟩ => ArcDiagram.radial (a + b)

/-- The diagrams placed for the order `X ⊗ (Y ⊗ Z)` can be drawn. -/
theorem isDrawable_lowerNest : ∀ i, (lowerNest a b c d i).IsDrawable
  | ⟨0, _⟩ => ArcDiagram.isDrawable_radial _
  | ⟨1, _⟩ => isDrawable_stackArcs a b c

/-- The diagrams placed for the order `(X ⊗ Y) ⊗ Z` can be drawn. -/
theorem isDrawable_upperNest : ∀ i, (upperNest a b c d i).IsDrawable
  | ⟨0, _⟩ => isDrawable_stackArcs b c d
  | ⟨1, _⟩ => ArcDiagram.isDrawable_radial _

/-- The holes of the order `X ⊗ (Y ⊗ Z)` listed from the top. -/
def lowerNestSlots : (Σ i : Fin 2, Fin (![1, 2] i)) ≃ Fin 3 where
  toFun
    | ⟨⟨0, _⟩, _⟩ => 0
    | ⟨⟨1, _⟩, j⟩ => Fin.succ j
  invFun
    | ⟨0, _⟩ => ⟨0, (0 : Fin 1)⟩
    | ⟨1, _⟩ => ⟨1, (0 : Fin 2)⟩
    | ⟨2, _⟩ => ⟨1, (1 : Fin 2)⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of the order `(X ⊗ Y) ⊗ Z` listed from the top. -/
def upperNestSlots : (Σ i : Fin 2, Fin (![2, 1] i)) ≃ Fin 3 where
  toFun
    | ⟨⟨0, _⟩, j⟩ => Fin.castSucc j
    | ⟨⟨1, _⟩, _⟩ => 2
  invFun
    | ⟨0, _⟩ => ⟨0, (0 : Fin 2)⟩
    | ⟨1, _⟩ => ⟨0, (1 : Fin 2)⟩
    | ⟨2, _⟩ => ⟨1, (0 : Fin 1)⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of the order `X ⊗ (Y ⊗ Z)` have the sizes of the triple stack. -/
theorem lowerNestSizes_eq : ∀ x, lowerNestSizes a b c d (lowerNestSlots.symm x).1
    (lowerNestSlots.symm x).2 = tripleSizes a b c d x
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- The holes of the order `(X ⊗ Y) ⊗ Z` have the sizes of the triple stack. -/
theorem upperNestSizes_eq : ∀ x, upperNestSizes a b c d (upperNestSlots.symm x).1
    (upperNestSlots.symm x).2 = tripleSizes a b c d x
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

open ArcDiagram in
/-- The substitution for `X ⊗ (Y ⊗ Z)` has the arcs of the triple stack. -/
theorem tripleArcs_pair_lower (x) :
    (tripleArcs a b c d).pair (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d) x) =
      joinEnd lowerNestSlots (lowerNestSizes_eq a b c d)
        (((stackArcs a c d).subst (lowerNest a b c d)).pair x) := by
  rcases x with q | ⟨⟨⟨i, hi⟩, j⟩, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv a d).surjective q
    rcases s with u | u
    · refine (triplePair_outer a b c d (Sum.inl u)).trans (Eq.trans ?_
        (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
          (subst_pair_outer_inner (stackArcs_pair_outer_bottom a c d u)
          (stackArcs_pair_outer_bottom a b c u))).symm)
      rfl
    · refine (triplePair_outer a b c d (Sum.inr u)).trans (Eq.trans ?_
        (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
          (subst_pair_outer_inner (E := lowerNest a b c d) (stackArcs_pair_outer_top a c d u)
          rfl)).symm)
      rfl
  · match i, hi, j, p with
    | 0, _, ⟨0, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv c d).surjective p
      rcases s with u | u
      · refine (triplePair_zero a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_inner (E := lowerNest a b c d) rfl
            (stackArcs_pair_upper_bottom a c d u) (stackArcs_pair_outer_top a b c u))).symm)
        rfl
      · refine (triplePair_zero a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_outer (E := lowerNest a b c d) rfl
            (stackArcs_pair_upper_top a c d u))).symm)
        rfl
    | 1, _, ⟨0, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
      rcases s with u | u
      · refine (triplePair_one a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_self (E := lowerNest a b c d) (i := (1 : Fin 2))
            (stackArcs_pair_upper_bottom a b c u))).symm)
        rfl
      · refine (triplePair_one a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_inner (E := lowerNest a b c d) (i := (1 : Fin 2))
            (stackArcs_pair_upper_top a b c u) (stackArcs_pair_lower_top a c d u)
            rfl)).symm)
        rfl
    | 1, _, ⟨1, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p
      rcases s with u | u
      · refine (triplePair_two a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_outer (E := lowerNest a b c d) (i := (1 : Fin 2))
            (stackArcs_pair_lower_bottom a b c u) (stackArcs_pair_lower_bottom a c d u))).symm)
        rfl
      · refine (triplePair_two a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd lowerNestSlots (lowerNestSizes_eq a b c d))
            (subst_pair_inner_self (E := lowerNest a b c d) (i := (1 : Fin 2))
            (stackArcs_pair_lower_top a b c u))).symm)
        rfl

open ArcDiagram in
/-- The substitution for `(X ⊗ Y) ⊗ Z` has the arcs of the triple stack. -/
theorem tripleArcs_pair_upper (x) :
    (tripleArcs a b c d).pair (joinEnd upperNestSlots (upperNestSizes_eq a b c d) x) =
      joinEnd upperNestSlots (upperNestSizes_eq a b c d)
        (((stackArcs a b d).subst (upperNest a b c d)).pair x) := by
  rcases x with q | ⟨⟨⟨i, hi⟩, j⟩, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv a d).surjective q
    rcases s with u | u
    · refine (triplePair_outer a b c d (Sum.inl u)).trans (Eq.trans ?_
        (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
          (subst_pair_outer_inner (E := upperNest a b c d) (stackArcs_pair_outer_bottom a b d u)
          rfl)).symm)
      rfl
    · refine (triplePair_outer a b c d (Sum.inr u)).trans (Eq.trans ?_
        (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
          (subst_pair_outer_inner (stackArcs_pair_outer_top a b d u)
          (stackArcs_pair_outer_top b c d u))).symm)
      rfl
  · match i, hi, j, p with
    | 0, _, ⟨0, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv c d).surjective p
      rcases s with u | u
      · refine (triplePair_zero a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_self (E := upperNest a b c d) (i := (0 : Fin 2))
            (stackArcs_pair_upper_bottom b c d u))).symm)
        rfl
      · refine (triplePair_zero a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_outer (E := upperNest a b c d) (i := (0 : Fin 2))
            (stackArcs_pair_upper_top b c d u) (stackArcs_pair_upper_top a b d u))).symm)
        rfl
    | 0, _, ⟨1, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
      rcases s with u | u
      · refine (triplePair_one a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_inner (E := upperNest a b c d) (i := (0 : Fin 2))
            (stackArcs_pair_lower_bottom b c d u) (stackArcs_pair_upper_bottom a b d u)
            rfl)).symm)
        rfl
      · refine (triplePair_one a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_self (E := upperNest a b c d) (i := (0 : Fin 2))
            (stackArcs_pair_lower_top b c d u))).symm)
        rfl
    | 1, _, ⟨0, _⟩, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv a b).surjective p
      rcases s with u | u
      · refine (triplePair_two a b c d (Sum.inl u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_outer (E := upperNest a b c d) rfl
            (stackArcs_pair_lower_bottom a b d u))).symm)
        rfl
      · refine (triplePair_two a b c d (Sum.inr u)).trans (Eq.trans ?_
          (congrArg (joinEnd upperNestSlots (upperNestSizes_eq a b c d))
            (subst_pair_inner_inner (E := upperNest a b c d) rfl
            (stackArcs_pair_lower_top a b d u) (stackArcs_pair_outer_bottom b c d u))).symm)
        rfl

/-- The substitution for `X ⊗ (Y ⊗ Z)` closes no curve. -/
theorem tripleArcs_loops_lower :
    (tripleArcs a b c d).loops = ((stackArcs a c d).subst (lowerNest a b c d)).loops := by
  rw [ArcDiagram.subst_loops_of_forall_exists_inner]
  · exact (Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl).symm.trans (zero_add _).symm
  · rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p => exact ⟨⟨(0 : Fin 1), p⟩, rfl⟩
    | 1, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv a c).surjective p
      rcases s with u | u
      · exact ⟨_, stackArcs_pair_outer_bottom a b c u⟩
      · exact ⟨_, stackArcs_pair_outer_top a b c u⟩

/-- The substitution for `(X ⊗ Y) ⊗ Z` closes no curve. -/
theorem tripleArcs_loops_upper :
    (tripleArcs a b c d).loops = ((stackArcs a b d).subst (upperNest a b c d)).loops := by
  rw [ArcDiagram.subst_loops_of_forall_exists_inner]
  · exact (Finset.sum_eq_zero fun i _ => match i with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl).symm.trans (zero_add _).symm
  · rintro ⟨i, hi⟩ p
    match i, hi, p with
    | 0, _, p =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv b d).surjective p
      rcases s with u | u
      · exact ⟨_, stackArcs_pair_outer_bottom b c d u⟩
      · exact ⟨_, stackArcs_pair_outer_top b c d u⟩
    | 1, _, p => exact ⟨⟨(0 : Fin 1), p⟩, rfl⟩

open ArcDiagram in
/-- A triple stack can be drawn in the square: it is a substitution of stacking diagrams. -/
theorem isDrawable_tripleArcs : (tripleArcs a b c d).IsDrawable := by
  have key : ∀ (ks' : Fin 3 → ℕ) (h : ∀ x, lowerNestSizes a b c d (lowerNestSlots.symm x).1
      (lowerNestSlots.symm x).2 = ks' x) (T : ArcDiagram (Fin 3) ks' (a + d)),
      (∀ x, T.pair (joinEnd lowerNestSlots h x) =
        joinEnd lowerNestSlots h (((stackArcs a c d).subst (lowerNest a b c d)).pair x)) →
      T.loops = ((stackArcs a c d).subst (lowerNest a b c d)).loops → T.IsDrawable := by
    intro ks' h T hp hl
    obtain rfl : (fun x => lowerNestSizes a b c d (lowerNestSlots.symm x).1
      (lowerNestSlots.symm x).2) = ks' := funext h
    rw [← eq_reindex_subst_of_joinEnd _ _ lowerNestSlots T hp hl]
    exact ((isDrawable_stackArcs a c d).subst (isDrawable_lowerNest a b c d)).reindex _
  exact key _ _ _ (tripleArcs_pair_lower a b c d) (tripleArcs_loops_lower a b c d)

section Iso

variable (R)

/-- The contents of the holes of the order `X ⊗ (Y ⊗ Z)` read off a family of three. -/
noncomputable def lowerFamily :
    (∀ i, ShiftedDotted R (tripleSizes a b c d i)) ⥤
      ∀ x : Σ i, Fin (![1, 2] i), ShiftedDotted R (lowerNestSizes a b c d x.1 x.2) :=
  Functor.pi' fun x => match x with
    | ⟨⟨0, _⟩, _⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 0
    | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 1
    | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 2

/-- The contents of the holes of the order `(X ⊗ Y) ⊗ Z` read off a family of three. -/
noncomputable def upperFamily :
    (∀ i, ShiftedDotted R (tripleSizes a b c d i)) ⥤
      ∀ x : Σ i, Fin (![2, 1] i), ShiftedDotted R (upperNestSizes a b c d x.1 x.2) :=
  Functor.pi' fun x => match x with
    | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 0
    | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 1
    | ⟨⟨1, _⟩, _⟩ => Pi.eval (fun i => ShiftedDotted R (tripleSizes a b c d i)) 2

/-- The operation of the order `X ⊗ (Y ⊗ Z)` on a family of three. -/
noncomputable def lowerNestOp : (∀ i, ShiftedDotted R (tripleSizes a b c d i)) ⥤
    ShiftedDotted R (a + d) :=
  lowerFamily R a b c d ⋙ sigmaComp
    (C := fun x : Σ i, Fin (![1, 2] i) => ShiftedDotted R (lowerNestSizes a b c d x.1 x.2))
    (Equiv.refl _) (fun i => (lowerNest a b c d i).shiftedDotOp (isDrawable_lowerNest a b c d i))
    ((stackArcs a c d).shiftedDotOp (isDrawable_stackArcs a c d))

/-- The operation of the order `(X ⊗ Y) ⊗ Z` on a family of three. -/
noncomputable def upperNestOp : (∀ i, ShiftedDotted R (tripleSizes a b c d i)) ⥤
    ShiftedDotted R (a + d) :=
  upperFamily R a b c d ⋙ sigmaComp
    (C := fun x : Σ i, Fin (![2, 1] i) => ShiftedDotted R (upperNestSizes a b c d x.1 x.2))
    (Equiv.refl _) (fun i => (upperNest a b c d i).shiftedDotOp (isDrawable_upperNest a b c d i))
    ((stackArcs a b d).shiftedDotOp (isDrawable_stackArcs a b d))

/-- The order `X ⊗ (Y ⊗ Z)` is the operation of the triple stack. -/
noncomputable def lowerNestOpIso : lowerNestOp R a b c d ≅
    (tripleArcs a b c d).shiftedDotOp (isDrawable_tripleArcs a b c d) :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R _ _ _ _ lowerNestSlots
      (lowerNestSizes_eq a b c d) _ (isDrawable_tripleArcs a b c d)
      (tripleArcs_pair_lower a b c d) (tripleArcs_loops_lower a b c d)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun F => Pi.isoMk fun i => match i with
        | ⟨0, _⟩ => Iso.refl (F 0)
        | ⟨1, _⟩ => Iso.refl (F 1)
        | ⟨2, _⟩ => Iso.refl (F 2))
      (fun f => funext fun i => match i with
        | ⟨0, _⟩ => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
        | ⟨1, _⟩ => (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm
        | ⟨2, _⟩ => (Category.comp_id (f 2)).trans (Category.id_comp (f 2)).symm) :
      _ ≅ 𝟭 _) _ ≪≫ Functor.leftUnitor _

/-- The order `(X ⊗ Y) ⊗ Z` is the operation of the triple stack. -/
noncomputable def upperNestOpIso : upperNestOp R a b c d ≅
    (tripleArcs a b c d).shiftedDotOp (isDrawable_tripleArcs a b c d) :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R _ _ _ _ upperNestSlots
      (upperNestSizes_eq a b c d) _ (isDrawable_tripleArcs a b c d)
      (tripleArcs_pair_upper a b c d) (tripleArcs_loops_upper a b c d)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun F => Pi.isoMk fun i => match i with
        | ⟨0, _⟩ => Iso.refl (F 0)
        | ⟨1, _⟩ => Iso.refl (F 1)
        | ⟨2, _⟩ => Iso.refl (F 2))
      (fun f => funext fun i => match i with
        | ⟨0, _⟩ => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
        | ⟨1, _⟩ => (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm
        | ⟨2, _⟩ => (Category.comp_id (f 2)).trans (Category.id_comp (f 2)).symm) :
      _ ≅ 𝟭 _) _ ≪≫ Functor.leftUnitor _

/-- Both orders are the same operation. -/
noncomputable def nestOpIso : lowerNestOp R a b c d ≅ upperNestOp R a b c d :=
  lowerNestOpIso R a b c d ≪≫ (upperNestOpIso R a b c d).symm

end Iso

variable {a b c d}

/-- Three shifted smoothings as a family. -/
def tripleSlots (X : ShiftedDotted R (c + d)) (Y : ShiftedDotted R (b + c))
    (Z : ShiftedDotted R (a + b)) : ∀ i, ShiftedDotted R (tripleSizes a b c d i)
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => Z

/-- Three morphisms as a morphism of families. -/
def tripleSlotsHom {X X' : ShiftedDotted R (c + d)} {Y Y' : ShiftedDotted R (b + c)}
    {Z Z' : ShiftedDotted R (a + b)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tripleSlots X Y Z ⟶ tripleSlots X' Y' Z'
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => g
  | ⟨2, _⟩ => h

/-- The radial diagram keeps a shifted smoothing, up to the renaming of loops. -/
noncomputable def radialObjIso {k : ℕ} {h : (ArcDiagram.radial k).IsDrawable}
    (X : ShiftedDotted R k) :
    ((ArcDiagram.radial k).shiftedDotOp h).obj (fun _ => X) ≅ X :=
  (ArcDiagram.shiftedDotOpRadialIso R h).app fun _ => X

/-- The value of the order `X ⊗ (Y ⊗ Z)` is that stack. -/
noncomputable def lowerNestObjIso (X : ShiftedDotted R (c + d)) (Y : ShiftedDotted R (b + c))
    (Z : ShiftedDotted R (a + b)) :
    (lowerNestOp R a b c d).obj (tripleSlots X Y Z) ≅ stackObj X (stackObj Y Z) :=
  (stackOp a c d R).mapIso (Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => radialObjIso X
    | ⟨1, _⟩ => (stackOp a b c R).mapIso (Pi.isoMk fun j => match j with
      | ⟨0, _⟩ => Iso.refl Y
      | ⟨1, _⟩ => Iso.refl Z))

/-- The value of the order `(X ⊗ Y) ⊗ Z` is that stack. -/
noncomputable def upperNestObjIso (X : ShiftedDotted R (c + d)) (Y : ShiftedDotted R (b + c))
    (Z : ShiftedDotted R (a + b)) :
    (upperNestOp R a b c d).obj (tripleSlots X Y Z) ≅ stackObj (stackObj X Y) Z :=
  (stackOp a b d R).mapIso (Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => (stackOp b c d R).mapIso (Pi.isoMk fun j => match j with
      | ⟨0, _⟩ => Iso.refl X
      | ⟨1, _⟩ => Iso.refl Y)
    | ⟨1, _⟩ => radialObjIso Z)

/-- **Stacking is associative**: `X ⊗ (Y ⊗ Z) ≅ (X ⊗ Y) ⊗ Z`. -/
noncomputable def stackAssoc (X : ShiftedDotted R (c + d)) (Y : ShiftedDotted R (b + c))
    (Z : ShiftedDotted R (a + b)) : stackObj X (stackObj Y Z) ≅ stackObj (stackObj X Y) Z :=
  (lowerNestObjIso X Y Z).symm ≪≫ (nestOpIso R a b c d).app _ ≪≫ upperNestObjIso X Y Z

/-- The radial diagram keeps a morphism. -/
theorem radialObjIso_naturality {k : ℕ} {h : (ArcDiagram.radial k).IsDrawable}
    {X X' : ShiftedDotted R k} (f : X ⟶ X') :
    ((ArcDiagram.radial k).shiftedDotOp h).map
        ((fun _ => f) : (fun _ : Fin 1 => X) ⟶ fun _ => X') ≫ (radialObjIso X').hom =
      (radialObjIso X).hom ≫ f :=
  (ArcDiagram.shiftedDotOpRadialIso R h).hom.naturality _

/-- **The associativity of stacking is natural** in the three morphisms. -/
theorem stackAssoc_naturality {X X' : ShiftedDotted R (c + d)} {Y Y' : ShiftedDotted R (b + c)}
    {Z Z' : ShiftedDotted R (a + b)} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    stackMap f (stackMap g h) ≫ (stackAssoc X' Y' Z').hom =
      (stackAssoc X Y Z).hom ≫ stackMap (stackMap f g) h := by
  have h1 : (lowerNestOp R a b c d).map (tripleSlotsHom f g h) ≫ (lowerNestObjIso X' Y' Z').hom =
      (lowerNestObjIso X Y Z).hom ≫ stackMap f (stackMap g h) := by
    refine ((stackOp a c d R).map_comp _ _).symm.trans (Eq.trans (congrArg _
      (stackSlots_hom_ext ?_ ?_)) ((stackOp a c d R).map_comp _ _))
    · exact radialObjIso_naturality f
    · refine ((stackOp a b c R).map_comp _ _).symm.trans (Eq.trans (congrArg _
        (stackSlots_hom_ext ?_ ?_)) ((stackOp a b c R).map_comp _ _))
      · exact (Category.comp_id g).trans (Category.id_comp g).symm
      · exact (Category.comp_id h).trans (Category.id_comp h).symm
  have h2 : (upperNestOp R a b c d).map (tripleSlotsHom f g h) ≫ (upperNestObjIso X' Y' Z').hom =
      (upperNestObjIso X Y Z).hom ≫ stackMap (stackMap f g) h := by
    refine ((stackOp a b d R).map_comp _ _).symm.trans (Eq.trans (congrArg _
      (stackSlots_hom_ext ?_ ?_)) ((stackOp a b d R).map_comp _ _))
    · refine ((stackOp b c d R).map_comp _ _).symm.trans (Eq.trans (congrArg _
        (stackSlots_hom_ext ?_ ?_)) ((stackOp b c d R).map_comp _ _))
      · exact (Category.comp_id f).trans (Category.id_comp f).symm
      · exact (Category.comp_id g).trans (Category.id_comp g).symm
    · exact radialObjIso_naturality h
  have h3 : stackMap f (stackMap g h) = (lowerNestObjIso X Y Z).inv ≫
      (lowerNestOp R a b c d).map (tripleSlotsHom f g h) ≫ (lowerNestObjIso X' Y' Z').hom := by
    rw [h1, Iso.inv_hom_id_assoc]
  rw [h3]
  simp only [stackAssoc, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc,
    Iso.hom_inv_id_assoc]
  rw [(nestOpIso R a b c d).hom.naturality_assoc, h2]

section Composites

/-- Stacking `Y` and then `X` on top is stacking `X ⊗ Y` on top. -/
noncomputable def stackTopCompIso (X : ShiftedDotted R (c + d)) (Y : ShiftedDotted R (b + c)) :
    stackTop a Y ⋙ stackTop a X ≅ stackTop a (stackObj X Y) :=
  NatIso.ofComponents (fun Z => stackAssoc X Y Z) fun h =>
    (stackAssoc_naturality (𝟙 X) (𝟙 Y) h).trans
      (congrArg (fun u => _ ≫ stackMap u h) (stackMap_id X Y))

/-- Stacking `Y` and then `Z` below is stacking `Y ⊗ Z` below. -/
noncomputable def stackBotCompIso (Y : ShiftedDotted R (b + c)) (Z : ShiftedDotted R (a + b)) :
    stackBot d Y ⋙ stackBot d Z ≅ stackBot d (stackObj Y Z) :=
  NatIso.ofComponents (fun X => (stackAssoc X Y Z).symm) fun {X X'} f => by
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine ((Iso.eq_inv_comp _).2 ?_)
    have := stackAssoc_naturality f (𝟙 Y) (𝟙 Z)
    rw [stackMap_id] at this
    exact this.symm

end Composites

end BarNatan
