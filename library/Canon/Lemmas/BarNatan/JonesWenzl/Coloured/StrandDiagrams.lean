/-
Partial closures and added strands as diagrams on the points of the edges.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Trace

/-!
# Closed strands and added strands

The arcs of the diagram that closes the rightmost strands of a tangle are read on the points of
the edges.  Adding straight strands to a tangle is the diagram `padArcs`, the places of the old
and of the new strands on each edge being given by bijections; with the new strands on the right
or on the left it can be drawn, being the closing diagram seen from inside, respectively turned
round.

## Main definitions

* `BarNatan.padArcs`: the diagram that adds strands.
* `BarNatan.padRight`, `BarNatan.padLeft`: its functors on shifted smoothings.
-/

open CategoryTheory

namespace BarNatan

/-! ### The arcs of a partial closure -/

section Closure

variable (a b l : ℕ)

/-- The open bottom points go to the bottom points of the square. -/
theorem traceArcs_pair_open_bottom (i : Fin a) :
    (traceArcs a b l).pair (Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩) =
      Sum.inl (boundaryEquiv a b (Sum.inl i)) := by
  refine traceKey_injective a b l ?_
  rw [show (traceArcs a b l).pair = tracePair a b l from rfl, traceKey_tracePair]
  simp [traceKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]

/-- The open top points go to the top points of the square. -/
theorem traceArcs_pair_open_top (j : Fin b) :
    (traceArcs a b l).pair (Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩) =
      Sum.inl (boundaryEquiv a b (Sum.inr j)) := by
  refine traceKey_injective a b l ?_
  rw [show (traceArcs a b l).pair = tracePair a b l from rfl, traceKey_tracePair]
  have := j.isLt
  simp [traceKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]
  split_ifs <;> simp_all <;> omega

/-- A closed bottom point goes to the top point of its strand. -/
theorem traceArcs_pair_closed (t : Fin l) :
    (traceArcs a b l).pair (Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩) =
      Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩ := by
  refine traceKey_injective a b l ?_
  rw [show (traceArcs a b l).pair = tracePair a b l from rfl, traceKey_tracePair]
  have := t.isLt
  simp [traceKey, val_boundaryEquiv, TemperleyLiebB.boundaryPos]
  split_ifs <;> simp_all <;> omega

/-- The bottom points of the square go to the open bottom points. -/
theorem traceArcs_pair_outer_bottom (i : Fin a) :
    (traceArcs a b l).pair (Sum.inl (boundaryEquiv a b (Sum.inl i))) =
      Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inl (i.castAdd l))⟩ :=
  (congrArg _ (traceArcs_pair_open_bottom a b l i).symm).trans ((traceArcs a b l).pair_pair _)

/-- The top points of the square go to the open top points. -/
theorem traceArcs_pair_outer_top (j : Fin b) :
    (traceArcs a b l).pair (Sum.inl (boundaryEquiv a b (Sum.inr j))) =
      Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inr (j.castAdd l))⟩ :=
  (congrArg _ (traceArcs_pair_open_top a b l j).symm).trans ((traceArcs a b l).pair_pair _)

/-- A closed top point goes to the bottom point of its strand. -/
theorem traceArcs_pair_closed' (t : Fin l) :
    (traceArcs a b l).pair (Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inr (t.natAdd b))⟩) =
      Sum.inr ⟨0, boundaryEquiv (a + l) (b + l) (Sum.inl (t.natAdd a))⟩ :=
  (congrArg _ (traceArcs_pair_closed a b l t).symm).trans ((traceArcs a b l).pair_pair _)

end Closure

/-! ### Added strands -/

section Pad

variable {b c l N M : ℕ}

/-- The partner of a marked point in `padArcs`. -/
def padPair (σ : Fin b ⊕ Fin l ≃ Fin N) (τ : Fin c ⊕ Fin l ≃ Fin M) :
    ArcEnd (Fin 1) (fun _ => b + c) (N + M) → ArcEnd (Fin 1) (fun _ => b + c) (N + M)
  | Sum.inl q =>
    Sum.elim
      (fun u => Sum.elim (fun i => Sum.inr ⟨0, boundaryEquiv b c (Sum.inl i)⟩)
        (fun t => Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inr t))))) (σ.symm u))
      (fun v => Sum.elim (fun j => Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩)
        (fun t => Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inr t))))) (τ.symm v))
      ((boundaryEquiv N M).symm q)
  | Sum.inr ⟨_, p⟩ =>
    Sum.elim (fun i => Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inl i)))))
      (fun j => Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inl j))))) ((boundaryEquiv b c).symm p)

/-- The marked points of `padArcs` are the numbered points of the old and new strands. -/
theorem pad_cases (σ : Fin b ⊕ Fin l ≃ Fin N) (τ : Fin c ⊕ Fin l ≃ Fin M)
    {P : ArcEnd (Fin 1) (fun _ => b + c) (N + M) → Prop}
    (h₁ : ∀ s, P (Sum.inl (boundaryEquiv N M (Sum.inl (σ s)))))
    (h₂ : ∀ s, P (Sum.inl (boundaryEquiv N M (Sum.inr (τ s)))))
    (h₃ : ∀ s, P (Sum.inr ⟨0, boundaryEquiv b c s⟩)) : ∀ x, P x
  | Sum.inl q => by
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv N M).surjective q
    · obtain ⟨s, rfl⟩ := σ.surjective u
      exact h₁ s
    · obtain ⟨s, rfl⟩ := τ.surjective v
      exact h₂ s
  | Sum.inr ⟨i, p⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨s, rfl⟩ := (boundaryEquiv b c).surjective p
    exact h₃ s

variable (σ : Fin b ⊕ Fin l ≃ Fin N) (τ : Fin c ⊕ Fin l ≃ Fin M)

/-- A bottom point of an old strand goes into the hole. -/
theorem padPair_old_bottom (i : Fin b) :
    padPair σ τ (Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inl i))))) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inl i)⟩ := by
  simp [padPair]

/-- A top point of an old strand goes into the hole. -/
theorem padPair_old_top (j : Fin c) :
    padPair σ τ (Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inl j))))) =
      Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩ := by
  simp [padPair]

/-- A bottom point of a new strand goes straight to its top point. -/
theorem padPair_new_bottom (t : Fin l) :
    padPair σ τ (Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inr t))))) =
      Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inr t)))) := by
  simp [padPair]

/-- A top point of a new strand goes straight to its bottom point. -/
theorem padPair_new_top (t : Fin l) :
    padPair σ τ (Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inr t))))) =
      Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inr t)))) := by
  simp [padPair]

/-- A bottom point of the hole goes to its place. -/
theorem padPair_hole_bottom (i : Fin b) :
    padPair σ τ (Sum.inr ⟨0, boundaryEquiv b c (Sum.inl i)⟩) =
      Sum.inl (boundaryEquiv N M (Sum.inl (σ (Sum.inl i)))) := by
  simp [padPair]

/-- A top point of the hole goes to its place. -/
theorem padPair_hole_top (j : Fin c) :
    padPair σ τ (Sum.inr ⟨0, boundaryEquiv b c (Sum.inr j)⟩) =
      Sum.inl (boundaryEquiv N M (Sum.inr (τ (Sum.inl j)))) := by
  simp [padPair]

/-- **Adding straight strands**: the diagram in a square with `N` bottom and `M` top points and
one hole with `b + c` points which joins the hole to the old places and runs the new strands
straight up, the places being given by `σ` on the bottom and `τ` on the top edge. -/
def padArcs : ArcDiagram (Fin 1) (fun _ => b + c) (N + M) where
  pair := padPair σ τ
  pair_pair x := by
    induction x using pad_cases σ τ with
    | h₁ s => rcases s with i | t <;> simp [padPair]
    | h₂ s => rcases s with j | t <;> simp [padPair]
    | h₃ s => rcases s with i | j <;> simp [padPair]
  pair_ne x := by
    induction x using pad_cases σ τ with
    | h₁ s => rcases s with i | t <;> simp [padPair]
    | h₂ s => rcases s with j | t <;> simp [padPair]
    | h₃ s => rcases s with i | j <;> simp [padPair]
  loops := 0

end Pad

/-! ### Drawability -/

section Draw

/-- The value of the successor on a circle. -/
theorem val_finRotate {n : ℕ} (p : Fin n) :
    (finRotate n p : ℕ) = if (p : ℕ) + 1 = n then 0 else (p : ℕ) + 1 := by
  rcases n with - | n
  · exact p.elim0
  · rw [coe_finRotate]
    simp [Fin.ext_iff]

/-- Reading a circle backwards exchanges the two directions of rotation. -/
theorem rev_finRotate_symm {n : ℕ} (q : Fin n) :
    ((finRotate n).symm q).rev = finRotate n q.rev := by
  obtain ⟨q, rfl⟩ := (finRotate n).surjective q
  rw [Equiv.symm_apply_apply]
  refine Fin.ext ?_
  have := q.isLt
  simp only [val_finRotate, Fin.val_rev]
  split_ifs <;> omega

/-- Reading the boundary of a square backwards exchanges its two edges. -/
theorem cast_rev_boundaryEquiv (m n : ℕ) (s : Fin m ⊕ Fin n) :
    Fin.cast (add_comm m n) (boundaryEquiv m n s).rev = boundaryEquiv n m s.swap := by
  refine Fin.ext ?_
  rw [Fin.val_cast, Fin.val_rev, val_boundaryEquiv, val_boundaryEquiv]
  rcases s with i | j
  · have := i.isLt
    simp [TemperleyLiebB.boundaryPos]
    omega
  · have := j.isLt
    simp [TemperleyLiebB.boundaryPos]
    omega

/-- Turning a square round exchanges its two edges and reverses them. -/
theorem finAddFlip_boundaryEquiv (m n : ℕ) (s : Fin m ⊕ Fin n) :
    finAddFlip (boundaryEquiv m n s) =
      boundaryEquiv n m (Sum.elim (fun i => Sum.inr i.rev) (fun j => Sum.inl j.rev) s) := by
  rcases s with i | j <;> simp [boundaryEquiv, finAddFlip]

/-- Turning a circle commutes with its rotation. -/
theorem finAddFlip_finRotate {m n : ℕ} (p : Fin (m + n)) :
    finAddFlip (finRotate (m + n) p) = finRotate (n + m) (finAddFlip p) := by
  have hflip : ∀ (q : Fin (m + n)),
      (finAddFlip q : ℕ) = if (q : ℕ) < m then n + q else q - m := by
    intro q
    induction q using Fin.addCases with
    | left i => simp
    | right j => simp
  refine Fin.ext ?_
  have := p.isLt
  rw [hflip, val_finRotate, val_finRotate, hflip]
  split_ifs <;> omega

variable (a b c l : ℕ)

/-- The marked points of a diagram that adds strands on the right as those of the closing
diagram seen from inside. -/
def insideOut : ArcEnd (Fin 1) (traceSizes c b l) (c + b) ≃
    ArcEnd (Fin 1) (fun _ => b + c) ((b + l) + (c + l)) where
  toFun := Sum.elim (fun q => Sum.inr ⟨0, Fin.cast (add_comm c b) q.rev⟩)
    fun y => Sum.inl (Fin.cast (add_comm (c + l) (b + l)) y.2.rev)
  invFun := Sum.elim (fun q => Sum.inr ⟨0, (Fin.cast (add_comm (b + l) (c + l)) q).rev⟩)
    fun y => Sum.inl (Fin.cast (add_comm b c) y.2).rev
  left_inv := by
    rintro (q | ⟨i, p⟩)
    · simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
  right_inv := by
    rintro (q | ⟨i, p⟩)
    · simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp

/-- **Strands added on the right can be drawn.** -/
theorem isDrawable_padArcs_right :
    (padArcs (finSumFinEquiv : Fin b ⊕ Fin l ≃ _)
      (finSumFinEquiv : Fin c ⊕ Fin l ≃ _)).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (D := traceArcs c b l) (insideOut b c l) ?_ ?_).1
    (isDrawable_traceArcs c b l)
  · rintro (q | ⟨i, p⟩)
    · refine congrArg Sum.inr (congrArg (Sigma.mk 0) ?_)
      rw [rev_finRotate_symm, ArcDiagram.cast_finRotate]
    · refine congrArg Sum.inl ?_
      change Fin.cast _ (finRotate ((c + l) + (b + l)) p).rev = (finRotate _).symm _
      rw [Equiv.eq_symm_apply, ← ArcDiagram.cast_finRotate, ← rev_finRotate_symm,
        Equiv.symm_apply_apply]
  · have hout : ∀ s, insideOut b c l (Sum.inl (boundaryEquiv c b s)) =
        Sum.inr ⟨0, boundaryEquiv b c s.swap⟩ := fun s =>
      congrArg Sum.inr (congrArg (Sigma.mk 0) (cast_rev_boundaryEquiv c b s))
    have hin : ∀ s, insideOut b c l (Sum.inr ⟨0, boundaryEquiv (c + l) (b + l) s⟩) =
        Sum.inl (boundaryEquiv (b + l) (c + l) s.swap) := fun s =>
      congrArg Sum.inl (cast_rev_boundaryEquiv (c + l) (b + l) s)
    rintro (q | ⟨i, p⟩)
    · obtain ⟨s, rfl⟩ := (boundaryEquiv c b).surjective q
      rcases s with j | i
      · rw [traceArcs_pair_outer_bottom, hin, hout]
        simp [padArcs, padPair]
      · rw [traceArcs_pair_outer_top, hin, hout]
        simp [padArcs, padPair]
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨s, rfl⟩ := (boundaryEquiv (c + l) (b + l)).surjective p
      rcases s with u | u
      · induction u using Fin.addCases with
        | left j =>
          rw [traceArcs_pair_open_bottom, hin, hout]
          simp [padArcs, padPair]
        | right t =>
          rw [traceArcs_pair_closed, hin, hin]
          simp [padArcs, padPair]
      · induction u using Fin.addCases with
        | left j =>
          rw [traceArcs_pair_open_top, hin, hout]
          simp [padArcs, padPair]
        | right t =>
          rw [traceArcs_pair_closed', hin, hin]
          simp [padArcs, padPair]

/-- The places of old strands with new ones to their left. -/
def leftSplit : Fin b ⊕ Fin a ≃ Fin (a + b) := (Equiv.sumComm _ _).trans finSumFinEquiv

/-- An old strand stands after the new ones. -/
theorem leftSplit_inl (i : Fin b) : leftSplit a b (Sum.inl i) = i.natAdd a := rfl

/-- A new strand keeps its place. -/
theorem leftSplit_inr (t : Fin a) : leftSplit a b (Sum.inr t) = t.castAdd b := rfl

/-- The marked points of a diagram that adds strands on the left as those of one that adds them
on the right, turned round. -/
def turnAround : ArcEnd (Fin 1) (fun _ => c + b) ((c + a) + (b + a)) ≃
    ArcEnd (Fin 1) (fun _ => b + c) ((a + b) + (a + c)) :=
  Equiv.sumCongr
    (finAddFlip.trans (finCongr (by rw [add_comm b, add_comm c])))
    (Equiv.sigmaCongrRight fun _ => finAddFlip)

/-- **Strands added on the left can be drawn.** -/
theorem isDrawable_padArcs_left : (padArcs (leftSplit a b) (leftSplit a c)).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (turnAround a b c) ?_ ?_).1
    (isDrawable_padArcs_right c b a)
  · rintro (q | ⟨i, p⟩)
    · refine congrArg Sum.inl ?_
      change Fin.cast (show b + a + (c + a) = a + b + (a + c) by omega)
        (finAddFlip ((finRotate _).symm q)) = (finRotate _).symm _
      rw [Equiv.eq_symm_apply, ← ArcDiagram.cast_finRotate, ← finAddFlip_finRotate,
        Equiv.apply_symm_apply]
      rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (finAddFlip_finRotate p))
  · have hout : ∀ s, turnAround a b c (Sum.inl (boundaryEquiv (c + a) (b + a) s)) =
        Sum.inl (boundaryEquiv (a + b) (a + c) (Sum.elim
          (fun u => Sum.inr (Fin.cast (add_comm c a) u.rev))
          (fun u => Sum.inl (Fin.cast (add_comm b a) u.rev)) s)) := by
      intro s
      refine congrArg Sum.inl (Fin.ext ?_)
      change ((finAddFlip (boundaryEquiv (c + a) (b + a) s) : Fin _) : ℕ) = _
      rw [finAddFlip_boundaryEquiv]
      rcases s with u | u <;> simp [val_boundaryEquiv, TemperleyLiebB.boundaryPos] <;> omega
    have hin : ∀ s, turnAround a b c (Sum.inr ⟨0, boundaryEquiv c b s⟩) =
        Sum.inr ⟨0, boundaryEquiv b c
          (Sum.elim (fun i => Sum.inr i.rev) (fun j => Sum.inl j.rev) s)⟩ := fun s =>
      congrArg Sum.inr (congrArg (Sigma.mk 0) (finAddFlip_boundaryEquiv c b s))
    have hold : ∀ (m : ℕ) (i : Fin m),
        Fin.cast (add_comm m a) (i.castAdd a).rev = leftSplit a m (Sum.inl i.rev) := by
      intro m i
      have := i.isLt
      refine Fin.ext ?_
      simp [leftSplit_inl]
      omega
    have hnew : ∀ (m : ℕ) (t : Fin a),
        Fin.cast (add_comm m a) (t.natAdd m).rev = leftSplit a m (Sum.inr t.rev) := by
      intro m t
      have := t.isLt
      refine Fin.ext ?_
      simp [leftSplit_inr]
      omega
    intro x
    induction x using pad_cases (finSumFinEquiv : Fin c ⊕ Fin a ≃ _)
      (finSumFinEquiv : Fin b ⊕ Fin a ≃ _) with
    | h₁ s =>
      rcases s with i | t
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_old_bottom, hin, hout]
        simp only [Sum.elim_inl, finSumFinEquiv_apply_left, hold]
        exact (padPair_old_top _ _ _).symm
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_new_bottom, hout, hout]
        simp only [Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_right, hnew]
        exact (padPair_new_top _ _ _).symm
    | h₂ s =>
      rcases s with i | t
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_old_top, hin, hout]
        simp only [Sum.elim_inr, finSumFinEquiv_apply_left, hold]
        exact (padPair_old_bottom _ _ _).symm
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_new_top, hout, hout]
        simp only [Sum.elim_inl, Sum.elim_inr, finSumFinEquiv_apply_right, hnew]
        exact (padPair_new_bottom _ _ _).symm
    | h₃ s =>
      rcases s with i | i
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_hole_bottom, hin, hout]
        simp only [Sum.elim_inl, finSumFinEquiv_apply_left, hold]
        exact (padPair_hole_top _ _ _).symm
      · rw [show (padArcs _ _).pair = padPair _ _ from rfl, padPair_hole_top, hin, hout]
        simp only [Sum.elim_inr, finSumFinEquiv_apply_left, hold]
        exact (padPair_hole_bottom _ _ _).symm

end Draw

/-! ### The functors -/

section Functors

variable (R : Type) [CommRing R] (a b c l : ℕ)

/-- `l` straight strands added on the right. -/
noncomputable def padRight :
    ShiftedDotted R (b + c) ⥤ ShiftedDotted R ((b + l) + (c + l)) :=
  oneHoleOp (padArcs (finSumFinEquiv : Fin b ⊕ Fin l ≃ _) (finSumFinEquiv : Fin c ⊕ Fin l ≃ _))
    (isDrawable_padArcs_right b c l)

/-- `a` straight strands added on the left. -/
noncomputable def padLeft :
    ShiftedDotted R (b + c) ⥤ ShiftedDotted R ((a + b) + (a + c)) :=
  oneHoleOp (padArcs (leftSplit a b) (leftSplit a c)) (isDrawable_padArcs_left a b c)

instance padRight_additive : (padRight R b c l).Additive := oneHoleOp_additive _ _

instance padLeft_additive : (padLeft R a b c).Additive := oneHoleOp_additive _ _

end Functors

end BarNatan
