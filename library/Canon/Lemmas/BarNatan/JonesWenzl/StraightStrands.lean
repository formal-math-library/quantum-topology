/-
A crossing slides past a tangle in which its two strands run straight through.
-/
import Canon.Khovanov.JonesWenzlProjector.CrossingArcs
import Canon.Lemmas.BarNatan.JonesWenzl.ComposeSlots
import Canon.Lemmas.BarNatan.JonesWenzl.StackFunctors
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# Sliding a crossing along straight strands

Let `P` be a diagram with one hole in a square with `n` bottom and `m` top points, two
neighbouring arcs of which run from the bottom places `j`, `j + 1` to the top places `j'`,
`j' + 1`.  A crossing on the top places stacked on `P` and `P` stacked on a crossing on the bottom
places are then the same diagram with two holes, so the two stacks are naturally isomorphic in
the contents of both holes.

## Main results

* `BarNatan.ArcDiagram.subst_pair_eq_of_rel`, `BarNatan.ArcDiagram.subst_loops_of_rel`: a
  substituted diagram read off from points on one curve.
* `BarNatan.slideExchange`, `BarNatan.slideExchange_naturality`: the natural isomorphism.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}

/-- Two points of a diagram and of the diagrams placed into it that lie on one curve through the
seams. -/
abbrev SubstRel (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z w : SubstEnd ι ks k κ ls) : Prop :=
  (curveSetoid (substArc_involutive D E) substSeam_involutive).r z w

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The relation of lying on one curve is transitive. -/
theorem SubstRel.trans {u v w : SubstEnd ι ks k κ ls} (h : SubstRel D E u v)
    (h' : SubstRel D E v w) : SubstRel D E u w :=
  (curveSetoid (substArc_involutive D E) substSeam_involutive).trans' h h'

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The relation of lying on one curve is symmetric. -/
theorem SubstRel.symm {u v : SubstEnd ι ks k κ ls} (h : SubstRel D E u v) : SubstRel D E v u :=
  (curveSetoid (substArc_involutive D E) substSeam_involutive).symm' h

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The ends of an arc of an inserted diagram lie on one curve. -/
theorem substRel_arc (i : ι) {z w : ArcEnd (κ i) (ls i) (ks i)} (h : (E i).pair z = w) :
    SubstRel D E (Sum.inr ⟨i, z⟩) (Sum.inr ⟨i, w⟩) :=
  h ▸ curveSetoid_apply_arc (substArc_involutive D E) substSeam_involutive _

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A point of the rim of a hole lies on the curve of the end of its arc on the outer circle. -/
theorem substRel_rim_out {i : ι} {p : Fin (ks i)} {q : Fin k}
    (h : D.pair (Sum.inr ⟨i, p⟩) = Sum.inl q) :
    SubstRel D E (Sum.inr ⟨i, Sum.inl p⟩) (substIncl (Sum.inl q)) :=
  (show SubstRel D E (Sum.inr ⟨i, Sum.inl p⟩) (Sum.inl (Sum.inr ⟨i, p⟩)) from
    curveSetoid_apply_seam (substArc_involutive D E) substSeam_involutive _).trans
    (show SubstRel D E (Sum.inl (Sum.inr ⟨i, p⟩)) (Sum.inl (Sum.inl q)) from
      h ▸ curveSetoid_apply_arc (substArc_involutive D E) substSeam_involutive _)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The rims at the two ends of an arc between holes lie on one curve. -/
theorem substRel_rim_rim {i i' : ι} {p : Fin (ks i)} {p' : Fin (ks i')}
    (h : D.pair (Sum.inr ⟨i, p⟩) = Sum.inr ⟨i', p'⟩) :
    SubstRel D E (Sum.inr ⟨i, Sum.inl p⟩) (Sum.inr ⟨i', Sum.inl p'⟩) :=
  (show SubstRel D E (Sum.inr ⟨i, Sum.inl p⟩) (Sum.inl (Sum.inr ⟨i, p⟩)) from
    curveSetoid_apply_seam (substArc_involutive D E) substSeam_involutive _).trans
    ((show SubstRel D E (Sum.inl (Sum.inr ⟨i, p⟩)) (Sum.inl (Sum.inr ⟨i', p'⟩)) from
      h ▸ curveSetoid_apply_arc (substArc_involutive D E) substSeam_involutive _).trans
      (show SubstRel D E (Sum.inl (Sum.inr ⟨i', p'⟩)) (Sum.inr ⟨i', Sum.inl p'⟩) from
        curveSetoid_apply_seam (substArc_involutive D E) substSeam_involutive _))

/-- Two different marked points on one curve are joined by an arc of the substituted diagram. -/
theorem subst_pair_eq_of_rel {x y : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k} (hne : x ≠ y)
    (h : SubstRel D E (substIncl x) (substIncl y)) : (D.subst E).pair x = y := by
  have inj : Function.Injective (substIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)) :=
    fun u v e => by rw [← substProj_substIncl (ks := ks) u u, e, substProj_substIncl]
  rcases eq_or_eq_through_of_curveSetoid (substArc_involutive D E) substSeam_involutive
    (substSeam_substIncl x) (substSeam_substIncl y) h with e | e
  · exact absurd (inj e).symm hne
  · exact inj ((substIncl_subst_pair D E x).trans e.symm)

/-- When every rim point lies on the curve of a marked point, no closed curve arises. -/
theorem subst_loops_of_rel
    (h : ∀ i p, ∃ x, SubstRel D E (Sum.inr ⟨i, Sum.inl p⟩) (substIncl x)) :
    (D.subst E).loops = D.loops + ∑ i, (E i).loops := by
  have : IsEmpty (D.SubstLoop E) := by
    refine ⟨fun ⟨c, hc⟩ => ?_⟩
    induction c using Quotient.inductionOn with
    | _ z =>
      obtain ⟨x, hx⟩ : ∃ x, SubstRel D E z (substIncl x) := by
        rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
        · exact ⟨Sum.inl q, (curveSetoid _ _).refl' _⟩
        · obtain ⟨x, hx⟩ := h i p
          exact ⟨x, (show SubstRel D E (Sum.inl (Sum.inr ⟨i, p⟩)) (Sum.inr ⟨i, Sum.inl p⟩) from
            curveSetoid_apply_seam (substArc_involutive D E) substSeam_involutive _).trans hx⟩
        · exact h i p
        · exact ⟨Sum.inr ⟨⟨i, j⟩, p⟩, (curveSetoid _ _).refl' _⟩
      exact hc _ (Quotient.sound hx.symm) (substSeam_substIncl x)
  exact (congrArg (D.loops + ∑ i, (E i).loops + ·) Fintype.card_eq_zero).trans (add_zero _)

end ArcDiagram

/-! ### A crossing among vertical strands on the points of the edges -/

section Crossing

variable {n : ℕ} (i : ℕ) (h : i + 1 < n)

/-- The places of the four points of the hole of `crossingArcs i h`. -/
def crossPos : Fin 4 → Fin n ⊕ Fin n :=
  ![Sum.inl ⟨i, by omega⟩, Sum.inl ⟨i + 1, h⟩, Sum.inr ⟨i + 1, h⟩, Sum.inr ⟨i, by omega⟩]

/-- The points of the hole of a crossing go to their places. -/
theorem crossingArcs_pair_hole (p : Fin 4) :
    (crossingArcs i h).pair (Sum.inr ⟨0, p⟩) = Sum.inl (boundaryEquiv n n (crossPos i h p)) := by
  refine congrArg Sum.inl (Fin.ext ?_)
  have := h
  fin_cases p <;> simp [crossPos, val_boundaryEquiv, TemperleyLiebB.boundaryPos] <;> omega

/-- The places of a crossing go to the points of its hole. -/
theorem crossingArcs_pair_pos (p : Fin 4) :
    (crossingArcs i h).pair (Sum.inl (boundaryEquiv n n (crossPos i h p))) = Sum.inr ⟨0, p⟩ := by
  rw [← crossingArcs_pair_hole, (crossingArcs i h).pair_pair]

/-- A strand away from a crossing runs straight. -/
theorem crossingArcs_pair_straight (u : Fin n) (h0 : (u : ℕ) ≠ i) (h1 : (u : ℕ) ≠ i + 1) :
    (crossingArcs i h).pair (Sum.inl (boundaryEquiv n n (Sum.inl u))) =
        Sum.inl (boundaryEquiv n n (Sum.inr u)) ∧
      (crossingArcs i h).pair (Sum.inl (boundaryEquiv n n (Sum.inr u))) =
        Sum.inl (boundaryEquiv n n (Sum.inl u)) := by
  have key : (crossingArcs i h).pair (Sum.inl (boundaryEquiv n n (Sum.inl u))) =
      Sum.inl (boundaryEquiv n n (Sum.inr u)) := by
    refine holeKey_injective ?_
    change holeKey (crossingPair i h (Sum.inl (boundaryEquiv n n (Sum.inl u)))) = _
    rw [holeKey_crossingPair]
    have := u.isLt
    have := h
    simp only [holeKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos, if_true]
    simp [h0, h1, show (u : ℕ) ≠ n + n - 2 - i by omega, show (u : ℕ) ≠ n + n - 1 - i by omega]
    omega
  exact ⟨key, (congrArg _ key.symm).trans ((crossingArcs i h).pair_pair _)⟩

end Crossing

/-! ### The two stacks -/

section Slide

variable {R : Type} [CommRing R] {n m l : ℕ}

/-- Two neighbouring arcs of `P` run straight from the bottom places `j`, `j + 1` to the top
places `j'`, `j' + 1`. -/
structure IsStraightAt (P : ArcDiagram (Fin 1) (fun _ => l) (n + m)) (j j' : ℕ) : Prop where
  /-- The bottom place exists. -/
  lt_bottom : j + 1 < n
  /-- The top place exists. -/
  lt_top : j' + 1 < m
  /-- The left arc. -/
  left : P.pair (Sum.inl (boundaryEquiv n m (Sum.inl ⟨j, by omega⟩))) =
    Sum.inl (boundaryEquiv n m (Sum.inr ⟨j', by omega⟩))
  /-- The right arc. -/
  right : P.pair (Sum.inl (boundaryEquiv n m (Sum.inl ⟨j + 1, lt_bottom⟩))) =
    Sum.inl (boundaryEquiv n m (Sum.inr ⟨j' + 1, lt_top⟩))

variable {P : ArcDiagram (Fin 1) (fun _ => l) (n + m)} {j j' : ℕ} (hS : IsStraightAt P j j')

variable (l) in
/-- The sizes of the two holes of the stacks: the crossing, then that of `P`. -/
abbrev slideSizes : Fin 2 → ℕ := ![4, l]

variable (l) in
/-- The sizes of the two holes when `P` is on top. -/
abbrev slideSizes' : Fin 2 → ℕ := ![l, 4]

/-- A crossing on the top places, above `P`. -/
def crossAbove : ∀ i : Fin 2,
    ArcDiagram (Fin 1) (fun _ => slideSizes l i) (stackSizes n m m i)
  | ⟨0, _⟩ => crossingArcs j' hS.lt_top
  | ⟨1, _⟩ => P

/-- A crossing on the bottom places, below `P`. -/
def crossBelow : ∀ i : Fin 2,
    ArcDiagram (Fin 1) (fun _ => slideSizes' l i) (stackSizes n n m i)
  | ⟨0, _⟩ => P
  | ⟨1, _⟩ => crossingArcs j hS.lt_bottom

/-- The places at which the crossing is attached in both stacks. -/
def slidePos : Fin 4 → Fin n ⊕ Fin m :=
  ![Sum.inl ⟨j, by have := hS.lt_bottom; omega⟩, Sum.inl ⟨j + 1, hS.lt_bottom⟩,
    Sum.inr ⟨j' + 1, hS.lt_top⟩, Sum.inr ⟨j', by have := hS.lt_top; omega⟩]

/-- The two straight arcs of `P`. -/
theorem IsStraightAt.pair_slidePos (p : Fin 4) :
    P.pair (Sum.inl (boundaryEquiv n m (slidePos hS p))) =
      Sum.inl (boundaryEquiv n m (slidePos hS p.rev)) := by
  fin_cases p
  · exact hS.left
  · exact hS.right
  · exact (congrArg _ hS.right.symm).trans (P.pair_pair _)
  · exact (congrArg _ hS.left.symm).trans (P.pair_pair _)

/-- An end of `P` away from the two straight arcs. -/
def IsPlain (z : ArcEnd (Fin 1) (fun _ => l) (n + m)) : Prop :=
  ∀ p, z ≠ Sum.inl (boundaryEquiv n m (slidePos hS p))

/-- The other end of a plain arc is plain. -/
theorem IsPlain.pair {z : ArcEnd (Fin 1) (fun _ => l) (n + m)} (hz : IsPlain hS z) :
    IsPlain hS (P.pair z) := fun p e =>
  hz p.rev (by rw [← P.pair_pair z, e, hS.pair_slidePos])

/-- The ends of `P` in the stack with the crossing above. -/
def aboveEnd (z : ArcEnd (Fin 1) (fun _ => l) (n + m)) :
    ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => slideSizes l x.1) (n + m) :=
  Sum.map id (fun y => ⟨⟨1, y.1⟩, y.2⟩) z

/-- The ends of `P` in the stack with the crossing below. -/
def belowEnd (z : ArcEnd (Fin 1) (fun _ => l) (n + m)) :
    ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => slideSizes' l x.1) (n + m) :=
  Sum.map id (fun y => ⟨⟨0, y.1⟩, y.2⟩) z

/-- Different ends of `P` stay different in the stack with the crossing above. -/
theorem aboveEnd_injective : Function.Injective (aboveEnd (n := n) (m := m) (l := l)) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) e
  · exact congrArg Sum.inl (Sum.inl_injective e)
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · obtain rfl : i = i' := Subsingleton.elim _ _
    obtain ⟨-, h⟩ := Sigma.mk.inj (Sum.inr_injective e)
    exact congrArg Sum.inr (congrArg (Sigma.mk i) (eq_of_heq h))

open ArcDiagram in
/-- A plain end of `P` reaches its place above. -/
theorem substRel_aboveEnd {z : ArcEnd (Fin 1) (fun _ => l) (n + m)} (hz : IsPlain hS z) :
    SubstRel (stackArcs n m m) (crossAbove hS) (Sum.inr ⟨1, z⟩) (substIncl (aboveEnd z)) := by
  rcases z with q | ⟨i, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv n m).surjective q
    rcases s with u | v
    · exact substRel_rim_out (stackArcs_pair_lower_bottom n m m u)
    · have h0 : (v : ℕ) ≠ j' := fun e => hz 3 (congrArg (fun w => Sum.inl (boundaryEquiv n m w))
        (congrArg Sum.inr (Fin.ext e)))
      have h1 : (v : ℕ) ≠ j' + 1 := fun e => hz 2 (congrArg
        (fun w => Sum.inl (boundaryEquiv n m w)) (congrArg Sum.inr (Fin.ext e)))
      exact (substRel_rim_rim (stackArcs_pair_lower_top n m m v)).trans
        ((substRel_arc (0 : Fin 2) (crossingArcs_pair_straight j' hS.lt_top v h0 h1).1).trans
          (substRel_rim_out (stackArcs_pair_upper_top n m m v)))
  · exact (curveSetoid _ _).refl' _

/-- Different ends of `P` stay different in the stack with the crossing below. -/
theorem belowEnd_injective : Function.Injective (belowEnd (n := n) (m := m) (l := l)) := by
  rintro (q | ⟨i, p⟩) (q' | ⟨i', p'⟩) e
  · exact congrArg Sum.inl (Sum.inl_injective e)
  · exact absurd e Sum.inl_ne_inr
  · exact absurd e Sum.inr_ne_inl
  · obtain rfl : i = i' := Subsingleton.elim _ _
    obtain ⟨-, h⟩ := Sigma.mk.inj (Sum.inr_injective e)
    exact congrArg Sum.inr (congrArg (Sigma.mk i) (eq_of_heq h))

open ArcDiagram in
/-- A plain end of `P` reaches its place below. -/
theorem substRel_belowEnd {z : ArcEnd (Fin 1) (fun _ => l) (n + m)} (hz : IsPlain hS z) :
    SubstRel (stackArcs n n m) (crossBelow hS) (Sum.inr ⟨0, z⟩) (substIncl (belowEnd z)) := by
  rcases z with q | ⟨i, p⟩
  · obtain ⟨s, rfl⟩ := (boundaryEquiv n m).surjective q
    rcases s with u | v
    · have h0 : (u : ℕ) ≠ j := fun e => hz 0 (congrArg (fun w => Sum.inl (boundaryEquiv n m w))
        (congrArg Sum.inl (Fin.ext e)))
      have h1 : (u : ℕ) ≠ j + 1 := fun e => hz 1 (congrArg
        (fun w => Sum.inl (boundaryEquiv n m w)) (congrArg Sum.inl (Fin.ext e)))
      exact (substRel_rim_rim (stackArcs_pair_upper_bottom n n m u)).trans
        ((substRel_arc (1 : Fin 2) (crossingArcs_pair_straight j hS.lt_bottom u h0 h1).2).trans
          (substRel_rim_out (stackArcs_pair_lower_bottom n n m u)))
    · exact substRel_rim_out (stackArcs_pair_upper_top n n m v)
  · exact (curveSetoid _ _).refl' _

open ArcDiagram in
/-- The crossing above is attached at `slidePos`. -/
theorem subst_crossAbove_pair_hole (p : Fin 4) :
    ((stackArcs n m m).subst (crossAbove hS)).pair (Sum.inr ⟨⟨0, 0⟩, p⟩) =
      Sum.inl (boundaryEquiv n m (slidePos hS p)) := by
  refine subst_pair_eq_of_rel (fun e => Sum.inr_ne_inl e) ?_
  refine (substRel_arc (0 : Fin 2) (crossingArcs_pair_hole j' hS.lt_top p)).trans ?_
  fin_cases p
  · exact (substRel_rim_rim (stackArcs_pair_upper_bottom n m m _)).trans
      ((substRel_arc (1 : Fin 2) (hS.pair_slidePos 3)).trans
        (substRel_rim_out (stackArcs_pair_lower_bottom n m m _)))
  · exact (substRel_rim_rim (stackArcs_pair_upper_bottom n m m _)).trans
      ((substRel_arc (1 : Fin 2) (hS.pair_slidePos 2)).trans
        (substRel_rim_out (stackArcs_pair_lower_bottom n m m _)))
  · exact substRel_rim_out (stackArcs_pair_upper_top n m m _)
  · exact substRel_rim_out (stackArcs_pair_upper_top n m m _)

open ArcDiagram in
/-- The crossing below is attached at `slidePos`. -/
theorem subst_crossBelow_pair_hole (p : Fin 4) :
    ((stackArcs n n m).subst (crossBelow hS)).pair (Sum.inr ⟨⟨1, 0⟩, p⟩) =
      Sum.inl (boundaryEquiv n m (slidePos hS p)) := by
  refine subst_pair_eq_of_rel (fun e => Sum.inr_ne_inl e) ?_
  refine (substRel_arc (1 : Fin 2) (crossingArcs_pair_hole j hS.lt_bottom p)).trans ?_
  fin_cases p
  · exact substRel_rim_out (stackArcs_pair_lower_bottom n n m _)
  · exact substRel_rim_out (stackArcs_pair_lower_bottom n n m _)
  · exact (substRel_rim_rim (stackArcs_pair_lower_top n n m _)).trans
      ((substRel_arc (0 : Fin 2) (hS.pair_slidePos 1)).trans
        (substRel_rim_out (stackArcs_pair_upper_top n n m _)))
  · exact (substRel_rim_rim (stackArcs_pair_lower_top n n m _)).trans
      ((substRel_arc (0 : Fin 2) (hS.pair_slidePos 0)).trans
        (substRel_rim_out (stackArcs_pair_upper_top n n m _)))

open ArcDiagram in
/-- The plain arcs above are those of `P`. -/
theorem subst_crossAbove_pair {z : ArcEnd (Fin 1) (fun _ => l) (n + m)} (hz : IsPlain hS z) :
    ((stackArcs n m m).subst (crossAbove hS)).pair (aboveEnd z) = aboveEnd (P.pair z) := by
  refine subst_pair_eq_of_rel (fun e => P.pair_ne z ?_)
    ((substRel_aboveEnd hS hz).symm.trans
      ((substRel_arc (1 : Fin 2) rfl).trans (substRel_aboveEnd hS hz.pair)))
  exact (aboveEnd_injective e).symm

open ArcDiagram in
/-- The plain arcs below are those of `P`. -/
theorem subst_crossBelow_pair {z : ArcEnd (Fin 1) (fun _ => l) (n + m)} (hz : IsPlain hS z) :
    ((stackArcs n n m).subst (crossBelow hS)).pair (belowEnd z) = belowEnd (P.pair z) := by
  refine subst_pair_eq_of_rel (fun e => P.pair_ne z ?_)
    ((substRel_belowEnd hS hz).symm.trans
      ((substRel_arc (0 : Fin 2) rfl).trans (substRel_belowEnd hS hz.pair)))
  exact (belowEnd_injective e).symm

open ArcDiagram in
/-- The crossing above closes no curve. -/
theorem subst_crossAbove_loops :
    ((stackArcs n m m).subst (crossAbove hS)).loops = P.loops := by
  rw [subst_loops_of_rel]
  · rw [Fin.sum_univ_two]
    exact (zero_add _).trans (zero_add _)
  · have up : ∀ q : Fin (m + m), ∃ x, SubstRel (stackArcs n m m) (crossAbove hS)
        (Sum.inr ⟨0, Sum.inl q⟩) (substIncl x) := by
      intro q
      obtain ⟨s, rfl⟩ := (boundaryEquiv m m).surjective q
      by_cases hs : ∃ p, crossPos j' hS.lt_top p = s
      · obtain ⟨p, rfl⟩ := hs
        exact ⟨Sum.inr ⟨⟨0, 0⟩, p⟩,
          substRel_arc (0 : Fin 2) (crossingArcs_pair_pos j' hS.lt_top p)⟩
      rcases s with u | v
      · have h0 : (u : ℕ) ≠ j' := fun e => hs ⟨0, congrArg Sum.inl (Fin.ext e.symm)⟩
        have h1 : (u : ℕ) ≠ j' + 1 := fun e => hs ⟨1, congrArg Sum.inl (Fin.ext e.symm)⟩
        exact ⟨_, (substRel_arc (0 : Fin 2)
          (crossingArcs_pair_straight j' hS.lt_top u h0 h1).1).trans
            (substRel_rim_out (stackArcs_pair_upper_top n m m u))⟩
      · exact ⟨_, substRel_rim_out (stackArcs_pair_upper_top n m m v)⟩
    rintro ⟨i, hi⟩ q
    match i, hi, q with
    | 0, _, q => exact up q
    | 1, _, q =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv n m).surjective q
      rcases s with u | v
      · exact ⟨_, substRel_rim_out (stackArcs_pair_lower_bottom n m m u)⟩
      · obtain ⟨x, hx⟩ := up (boundaryEquiv m m (Sum.inl v))
        exact ⟨x, (substRel_rim_rim (stackArcs_pair_lower_top n m m v)).trans hx⟩

open ArcDiagram in
/-- The crossing below closes no curve. -/
theorem subst_crossBelow_loops :
    ((stackArcs n n m).subst (crossBelow hS)).loops = P.loops := by
  rw [subst_loops_of_rel]
  · rw [Fin.sum_univ_two]
    exact (zero_add _).trans (add_zero _)
  · have down : ∀ q : Fin (n + n), ∃ x, SubstRel (stackArcs n n m) (crossBelow hS)
        (Sum.inr ⟨1, Sum.inl q⟩) (substIncl x) := by
      intro q
      obtain ⟨s, rfl⟩ := (boundaryEquiv n n).surjective q
      by_cases hs : ∃ p, crossPos j hS.lt_bottom p = s
      · obtain ⟨p, rfl⟩ := hs
        exact ⟨Sum.inr ⟨⟨1, 0⟩, p⟩,
          substRel_arc (1 : Fin 2) (crossingArcs_pair_pos j hS.lt_bottom p)⟩
      rcases s with u | v
      · exact ⟨_, substRel_rim_out (stackArcs_pair_lower_bottom n n m u)⟩
      · have h0 : (v : ℕ) ≠ j := fun e => hs ⟨3, congrArg Sum.inr (Fin.ext e.symm)⟩
        have h1 : (v : ℕ) ≠ j + 1 := fun e => hs ⟨2, congrArg Sum.inr (Fin.ext e.symm)⟩
        exact ⟨_, (substRel_arc (1 : Fin 2)
          (crossingArcs_pair_straight j hS.lt_bottom v h0 h1).2).trans
            (substRel_rim_out (stackArcs_pair_lower_bottom n n m v))⟩
    rintro ⟨i, hi⟩ q
    match i, hi, q with
    | 1, _, q => exact down q
    | 0, _, q =>
      obtain ⟨s, rfl⟩ := (boundaryEquiv n m).surjective q
      rcases s with u | v
      · obtain ⟨x, hx⟩ := down (boundaryEquiv n n (Sum.inr u))
        exact ⟨x, (substRel_rim_rim (stackArcs_pair_upper_bottom n n m u)).trans hx⟩
      · exact ⟨_, substRel_rim_out (stackArcs_pair_upper_top n n m v)⟩

/-- The holes of the stack with the crossing above, the crossing first. -/
def aboveSlot : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 where
  toFun x := x.1
  invFun c := ⟨c, 0⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of the stack with the crossing below, the crossing first. -/
def belowSlot : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 where
  toFun x := x.1.rev
  invFun c := ⟨c.rev, 0⟩
  left_inv := by decide
  right_inv := by decide

/-- The holes of the stack with the crossing below have the common sizes. -/
theorem slideSizes_eq : ∀ c, slideSizes' l (belowSlot.symm c).1 = slideSizes l c
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- The marked points of the stack with the crossing above in the common diagram. -/
abbrev aboveJoin (x : ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => slideSizes l x.1) (n + m)) :
    ArcEnd (Fin 2) (slideSizes l) (n + m) :=
  ArcDiagram.joinEnd (ls := fun i (_ : Fin 1) => slideSizes l i) aboveSlot (fun _ => rfl) x

/-- The marked points of the stack with the crossing below in the common diagram. -/
abbrev belowJoin (x : ArcEnd (Σ _ : Fin 2, Fin 1) (fun x => slideSizes' l x.1) (n + m)) :
    ArcEnd (Fin 2) (slideSizes l) (n + m) :=
  ArcDiagram.joinEnd (ls := fun i (_ : Fin 1) => slideSizes' l i) belowSlot slideSizes_eq x

/-- The common diagram of the two stacks, with two holes. -/
def slideArcs : ArcDiagram (Fin 2) (slideSizes l) (n + m) :=
  ((stackArcs n m m).subst (crossAbove hS)).reindex aboveSlot

open ArcDiagram in
/-- The common diagram has the arcs of the stack with the crossing above. -/
theorem slideArcs_pair_above (x) :
    (slideArcs hS).pair (aboveJoin x) =
      aboveJoin (((stackArcs n m m).subst (crossAbove hS)).pair x) := by
  change reindexEnd aboveSlot (((stackArcs n m m).subst (crossAbove hS)).pair
    (reindexEndSymm aboveSlot (reindexEnd aboveSlot x))) = _
  rw [reindexEndSymm_reindexEnd]
  rfl

open ArcDiagram in
/-- The common diagram has the arcs of the stack with the crossing below. -/
theorem slideArcs_pair_below (x) :
    (slideArcs hS).pair (belowJoin x) =
      belowJoin (((stackArcs n n m).subst (crossBelow hS)).pair x) := by
  have hplain : ∀ z, IsPlain hS z →
      (slideArcs hS).pair (belowJoin (belowEnd z)) =
        belowJoin
          (((stackArcs n n m).subst (crossBelow hS)).pair (belowEnd z)) := by
    intro z hz
    have conv : ∀ w, belowJoin (belowEnd (n := n) (m := m) (l := l) w) =
        aboveJoin (aboveEnd w) := by
      rintro (q | ⟨i, p⟩)
      · rfl
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl
    rw [subst_crossBelow_pair hS hz, conv, conv, slideArcs_pair_above, subst_crossAbove_pair hS hz]
  have hhole : ∀ p, (slideArcs hS).pair (belowJoin
      (Sum.inr ⟨⟨1, 0⟩, p⟩)) =
        belowJoin (Sum.inl (boundaryEquiv n m (slidePos hS p))) := fun p =>
    (slideArcs_pair_above hS (Sum.inr ⟨⟨0, 0⟩, p⟩)).trans
      (congrArg aboveJoin (subst_crossAbove_pair_hole hS p))
  rcases x with q | ⟨⟨⟨i, hi⟩, k⟩, p⟩
  · by_cases hq : ∃ p, boundaryEquiv n m (slidePos hS p) = q
    · obtain ⟨p, rfl⟩ := hq
      rw [show ((stackArcs n n m).subst (crossBelow hS)).pair
          (Sum.inl (boundaryEquiv n m (slidePos hS p))) = Sum.inr ⟨⟨1, 0⟩, p⟩ by
        rw [← subst_crossBelow_pair_hole hS p, ArcDiagram.pair_pair]]
      rw [← hhole p, ArcDiagram.pair_pair]
    · exact hplain (Sum.inl q) fun p e => hq ⟨p, (Sum.inl_injective e).symm⟩
  · match i, hi, k, p with
    | 0, _, k, p => exact hplain (Sum.inr ⟨k, p⟩) fun p e => Sum.inr_ne_inl e
    | 1, _, ⟨0, _⟩, p =>
      exact (hhole p).trans (congrArg _ (subst_crossBelow_pair_hole hS p).symm)

/-- The common diagram closes no curve of either stack. -/
theorem slideArcs_loops :
    (slideArcs hS).loops = ((stackArcs n n m).subst (crossBelow hS)).loops :=
  (subst_crossAbove_loops hS).trans (subst_crossBelow_loops hS).symm

/-- Placing shifted smoothings into the one hole of a diagram. -/
noncomputable def oneHoleOp {k : ℕ} (Q : ArcDiagram (Fin 1) (fun _ => l) k) (hQ : Q.IsDrawable) :
    ShiftedDotted R l ⥤ ShiftedDotted R k :=
  Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R l)) ⋙ Q.shiftedDotOp hQ

/-- Placing into the one hole of a diagram is additive. -/
instance oneHoleOp_additive {k : ℕ} (Q : ArcDiagram (Fin 1) (fun _ => l) k)
    (hQ : Q.IsDrawable) : (oneHoleOp (R := R) Q hQ).Additive where
  map_add {X Y f g} := by
    have h := ArcDiagram.isSlotAdditive_shiftedDotOp (R := R) Q hQ
      (fun _ => X) (fun _ => Y) (fun _ => f) 0 f g
    have hu : ∀ u : X ⟶ Y, Function.update (fun _ : Fin 1 => f) 0 u = fun _ => u := fun u =>
      funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
    rw [hu, hu, hu] at h
    exact h

variable (hP : P.IsDrawable)

include hP in
/-- The stack with the crossing above can be drawn. -/
theorem isDrawable_crossAbove : ∀ i, (crossAbove hS i).IsDrawable
  | ⟨0, _⟩ => isDrawable_crossingArcs j' hS.lt_top
  | ⟨1, _⟩ => hP

include hP in
/-- The stack with the crossing below can be drawn. -/
theorem isDrawable_crossBelow : ∀ i, (crossBelow hS i).IsDrawable
  | ⟨0, _⟩ => hP
  | ⟨1, _⟩ => isDrawable_crossingArcs j hS.lt_bottom

include hP in
/-- The common diagram can be drawn. -/
theorem isDrawable_slideArcs : (slideArcs hS).IsDrawable :=
  ((isDrawable_stackArcs n m m).subst (isDrawable_crossAbove hS hP)).reindex _

variable (R) in
/-- The operation of the stack with the crossing above on a pair of contents. -/
noncomputable def aboveOp : (∀ c, ShiftedDotted R (slideSizes l c)) ⥤ ShiftedDotted R (n + m) :=
  Functor.pi' (fun x : Σ _ : Fin 2, Fin 1 =>
      Pi.eval (fun c => ShiftedDotted R (slideSizes l c)) x.1) ⋙
    sigmaComp (C := fun x : Σ _ : Fin 2, Fin 1 => ShiftedDotted R (slideSizes l x.1))
      (Equiv.refl _) (fun i => (crossAbove hS i).shiftedDotOp (isDrawable_crossAbove hS hP i))
      ((stackArcs n m m).shiftedDotOp (isDrawable_stackArcs n m m))

variable (R) in
/-- The contents of the holes of the stack with the crossing below. -/
noncomputable def belowFamily : (∀ c, ShiftedDotted R (slideSizes l c)) ⥤
    ∀ x : Σ _ : Fin 2, Fin 1, ShiftedDotted R (slideSizes' l x.1) :=
  Functor.pi' fun x => match x with
    | ⟨⟨0, _⟩, _⟩ => Pi.eval (fun c => ShiftedDotted R (slideSizes l c)) 1
    | ⟨⟨1, _⟩, _⟩ => Pi.eval (fun c => ShiftedDotted R (slideSizes l c)) 0

variable (R) in
/-- The operation of the stack with the crossing below on a pair of contents. -/
noncomputable def belowOp : (∀ c, ShiftedDotted R (slideSizes l c)) ⥤ ShiftedDotted R (n + m) :=
  belowFamily R ⋙ sigmaComp
      (C := fun x : Σ _ : Fin 2, Fin 1 => ShiftedDotted R (slideSizes' l x.1))
      (Equiv.refl _) (fun i => (crossBelow hS i).shiftedDotOp (isDrawable_crossBelow hS hP i))
      ((stackArcs n n m).shiftedDotOp (isDrawable_stackArcs n n m))

variable (R) in
/-- The stack with the crossing above is the operation of the common diagram. -/
noncomputable def aboveOpIso :
    aboveOp R hS hP ≅ (slideArcs hS).shiftedDotOp (isDrawable_slideArcs hS hP) :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R
      (ls := fun i (_ : Fin 1) => slideSizes l i) _ _ _ _ aboveSlot
      (fun _ => rfl) _ (isDrawable_slideArcs hS hP) (slideArcs_pair_above hS) rfl) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun F => Pi.isoMk fun i => match i with
        | ⟨0, _⟩ => Iso.refl (F 0)
        | ⟨1, _⟩ => Iso.refl (F 1))
      (fun f => funext fun i => match i with
        | ⟨0, _⟩ => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
        | ⟨1, _⟩ => (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm) :
      _ ≅ 𝟭 _) _ ≪≫ Functor.leftUnitor _

variable (R) in
/-- The stack with the crossing below is the operation of the common diagram. -/
noncomputable def belowOpIso :
    belowOp R hS hP ≅ (slideArcs hS).shiftedDotOp (isDrawable_slideArcs hS hP) :=
  Functor.isoWhiskerLeft _ (ArcDiagram.shiftedDotOpComposeIso R
      (ls := fun i (_ : Fin 1) => slideSizes' l i) _ _ _ _ belowSlot
      slideSizes_eq _ (isDrawable_slideArcs hS hP) (slideArcs_pair_below hS)
      (slideArcs_loops hS)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (NatIso.ofComponents
      (fun F => Pi.isoMk fun i => match i with
        | ⟨0, _⟩ => Iso.refl (F 0)
        | ⟨1, _⟩ => Iso.refl (F 1))
      (fun f => funext fun i => match i with
        | ⟨0, _⟩ => (Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm
        | ⟨1, _⟩ => (Category.comp_id (f 1)).trans (Category.id_comp (f 1)).symm) :
      _ ≅ 𝟭 _) _ ≪≫ Functor.leftUnitor _

variable (R) in
/-- The two stacks are the same operation. -/
noncomputable def slideOpIso : aboveOp R hS hP ≅ belowOp R hS hP :=
  aboveOpIso R hS hP ≪≫ (belowOpIso R hS hP).symm

/-- The contents of the crossing and of `P` as a pair. -/
def slidePair (B : ShiftedDotted R 4) (A : ShiftedDotted R l) :
    ∀ c, ShiftedDotted R (slideSizes l c)
  | ⟨0, _⟩ => B
  | ⟨1, _⟩ => A

/-- Morphisms of the two contents as a morphism of pairs. -/
def slidePairHom {B B' : ShiftedDotted R 4} {A A' : ShiftedDotted R l} (f : B ⟶ B')
    (g : A ⟶ A') : slidePair B A ⟶ slidePair B' A'
  | ⟨0, _⟩ => f
  | ⟨1, _⟩ => g

/-- The value of the stack with the crossing above. -/
noncomputable def aboveObjIso (B : ShiftedDotted R 4) (A : ShiftedDotted R l) :
    (aboveOp R hS hP).obj (slidePair B A) ≅
      stackObj ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).obj B)
        ((oneHoleOp P hP).obj A) :=
  (stackOp n m m R).mapIso (Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => Iso.refl _
    | ⟨1, _⟩ => Iso.refl _)

/-- The value of the stack with the crossing below. -/
noncomputable def belowObjIso (B : ShiftedDotted R 4) (A : ShiftedDotted R l) :
    (belowOp R hS hP).obj (slidePair B A) ≅
      stackObj ((oneHoleOp P hP).obj A)
        ((oneHoleOp (crossingArcs j hS.lt_bottom) (isDrawable_crossingArcs j hS.lt_bottom)).obj B) :=
  (stackOp n n m R).mapIso (Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => Iso.refl _
    | ⟨1, _⟩ => Iso.refl _)

/-- **A crossing slides along straight strands**: above `P` on the top places it gives the same
stack as below `P` on the bottom places. -/
noncomputable def slideExchange (B : ShiftedDotted R 4) (A : ShiftedDotted R l) :
    stackObj ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).obj B)
        ((oneHoleOp P hP).obj A) ≅
      stackObj ((oneHoleOp P hP).obj A)
        ((oneHoleOp (crossingArcs j hS.lt_bottom) (isDrawable_crossingArcs j hS.lt_bottom)).obj B) :=
  (aboveObjIso hS hP B A).symm ≪≫ (slideOpIso R hS hP).app _ ≪≫ belowObjIso hS hP B A

/-- **The slide is natural** in the contents of both holes. -/
theorem slideExchange_naturality {B B' : ShiftedDotted R 4} {A A' : ShiftedDotted R l}
    (f : B ⟶ B') (g : A ⟶ A') :
    stackMap ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).map f)
        ((oneHoleOp P hP).map g) ≫ (slideExchange hS hP B' A').hom =
      (slideExchange hS hP B A).hom ≫ stackMap ((oneHoleOp P hP).map g)
        ((oneHoleOp (crossingArcs j hS.lt_bottom)
          (isDrawable_crossingArcs j hS.lt_bottom)).map f) := by
  have h1 : (aboveOp R hS hP).map (slidePairHom f g) ≫ (aboveObjIso hS hP B' A').hom =
      (aboveObjIso hS hP B A).hom ≫ stackMap
        ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).map f)
        ((oneHoleOp P hP).map g) := by
    refine ((stackOp n m m R).map_comp _ _).symm.trans (Eq.trans (congrArg _
      (stackSlots_hom_ext ?_ ?_)) ((stackOp n m m R).map_comp _ _))
    · exact (Category.comp_id ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).map f)).trans
        (Category.id_comp ((oneHoleOp (crossingArcs j' hS.lt_top) (isDrawable_crossingArcs j' hS.lt_top)).map f)).symm
    · exact (Category.comp_id ((oneHoleOp P hP).map g)).trans
        (Category.id_comp ((oneHoleOp P hP).map g)).symm
  have h2 : (belowOp R hS hP).map (slidePairHom f g) ≫ (belowObjIso hS hP B' A').hom =
      (belowObjIso hS hP B A).hom ≫ stackMap ((oneHoleOp P hP).map g)
        ((oneHoleOp (crossingArcs j hS.lt_bottom)
          (isDrawable_crossingArcs j hS.lt_bottom)).map f) := by
    refine ((stackOp n n m R).map_comp _ _).symm.trans (Eq.trans (congrArg _
      (stackSlots_hom_ext ?_ ?_)) ((stackOp n n m R).map_comp _ _))
    · exact (Category.comp_id ((oneHoleOp P hP).map g)).trans
        (Category.id_comp ((oneHoleOp P hP).map g)).symm
    · exact (Category.comp_id ((oneHoleOp (crossingArcs j hS.lt_bottom)
        (isDrawable_crossingArcs j hS.lt_bottom)).map f)).trans
        (Category.id_comp ((oneHoleOp (crossingArcs j hS.lt_bottom)
        (isDrawable_crossingArcs j hS.lt_bottom)).map f)).symm
  simp only [slideExchange, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Category.assoc]
  rw [← Category.assoc (stackMap _ _), show stackMap _ _ ≫ (aboveObjIso hS hP B' A').inv =
    (aboveObjIso hS hP B A).inv ≫ (aboveOp R hS hP).map (slidePairHom f g) by
      rw [Iso.comp_inv_eq, Category.assoc, h1, Iso.inv_hom_id_assoc], Category.assoc,
    (slideOpIso R hS hP).hom.naturality_assoc, h2]

end Slide

end BarNatan
