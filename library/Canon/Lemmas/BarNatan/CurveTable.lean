import Canon.Lemmas.BarNatan.ClosedCurveSearch
import Canon.Lemmas.BarNatan.CurveLabel
import Canon.Lemmas.BarNatan.DegreeRigid

/-!
# The curves of a state of a diagram, by tables

The marked points of a diagram with `k` ends and `n` crossings have numbers: first the ends, then
the four darts of each crossing in turn.  Two tables describe the curves of a state of the diagram
(`BarNatan.IsCurveTable`): one tells the points of different curves apart, the other leads from
every point to an end of its curve, or to a given dart.  All conditions are equations and
inequalities between numbers.  They determine the arcs of the smoothing
(`BarNatan.IsCurveTable.smoothing_pair`) and the number of its loops
(`BarNatan.IsCurveTable.card_loop_eq_zero`, `BarNatan.IsCurveTable.card_loop_eq_one`).

The loop passes through the darts of its label, and a saddle at the crossing of such a dart joins
it to the other strand there (`BarNatan.IsCurveTable.map_rel_bot`,
`BarNatan.IsCurveTable.map_rel_top`).
-/

namespace BarNatan

open TangleDiagram

/-- The entry number `i` of a list of numbers less than `256`, read off from one number. -/
def tableEntry (l : List ℕ) (i : ℕ) : ℕ := l.foldr (fun x y => x + 256 * y) 0 / 256 ^ i % 256

/-- The number of the dart that a smoothing of a crossing joins to the dart number `p`: the pairs
are `0`, `3` and `1`, `2` if `e` is true, and `0`, `1` and `2`, `3` otherwise. -/
def joinedDart (e : Bool) (p : ℕ) : ℕ := bif e then 3 - p else p ^^^ 1

/-- The arcs of the smoothings of a crossing, by numbers. -/
theorem val_crossingSmoothing_pair (ov b : Bool) (p : Fin 4) :
    ((crossingSmoothing ov b).pair p : ℕ) = joinedDart (ov == b) p := by
  revert ov b p
  decide

/-- A saddle is connected. -/
theorem crossingCob_rel (ov : Bool) {b b' : Bool} (h : b ≠ b') (p p' : Fin 4) :
    (crossingCob ov b b').rel.r (Sum.inl p) (Sum.inl p') :=
  (if_neg h : crossingLabel ov b b' (Sum.inl p) = 0).trans (if_neg h).symm

variable {k n : ℕ}

/-- **Tables for the curves of a state.**  The diagram has `k` ends and `n` crossings, its arcs join
the points number `y` and `T y`, the odd strand is over at the crossings `c` with `ov c = true`, and
the state is `b`.  The label `t` is constant along the arcs and across the crossings, and it is the
smaller end at the two ends of a curve.  From every dart other than the dart number `l` an arc leads
to a point of smaller rank `r`. -/
structure IsCurveTable (T : ℕ → ℕ) (ov b : Fin n → Bool) (P : Fin k → Fin k) (t r : ℕ → ℕ)
    (l : ℕ) : Prop where
  /-- The ends are joined in pairs. -/
  involutive : ∀ q, P (P q) = q
  /-- The label is constant along the arcs of the diagram. -/
  arc : ∀ y < k + n * 4, t (T y) = t y
  /-- The label is constant along the arcs of the smoothed crossings. -/
  turn : ∀ c : Fin n, ∀ p < 4, t (k + (joinedDart (ov c == b c) p + 4 * c)) = t (k + (p + 4 * c))
  /-- The label of an end is the smaller end of its curve. -/
  outer : ∀ q : Fin k, t q = min (q : ℕ) (P q)
  /-- An arc leads to a point of smaller rank. -/
  rank : ∀ c : Fin n, ∀ p < 4, k + (p + 4 * c) = l ∨
    r (T (k + (p + 4 * c))) < r (k + (p + 4 * c)) ∨
      r (k + (joinedDart (ov c == b c) p + 4 * c)) < r (k + (p + 4 * c))

namespace IsCurveTable

variable {D : ArcDiagram (Fin n) (fun _ => 4) k} {T : ℕ → ℕ} {ov b : Fin n → Bool}
  {P : Fin k → Fin k} {t r : ℕ → ℕ} {l : ℕ}

/-- The number of the dart that the smoothing of a crossing joins to a dart. -/
theorem val_turn (c : Fin n) (p : Fin 4) :
    (pointEquiv k n (Sum.inr ⟨c, (crossingSmoothing (ov c) (b c)).pair p⟩) : ℕ) =
      k + (joinedDart (ov c == b c) p + 4 * c) := by
  rw [← val_crossingSmoothing_pair]
  rfl

variable (h : IsCurveTable T ov b P t r l)
include h

/-- The label is constant along the arcs of the smoothed crossings. -/
theorem label_turn (c : Fin n) (p : Fin 4) :
    t (pointEquiv k n (Sum.inr ⟨c, (crossingSmoothing (ov c) (b c)).pair p⟩)) =
      t (pointEquiv k n (Sum.inr ⟨c, p⟩)) := by
  rw [val_turn]
  exact h.turn c p p.isLt

variable (hT : ∀ x, (pointEquiv k n (D.pair x) : ℕ) = T (pointEquiv k n x))
include hT

/-- The label is constant along the arcs of the diagram. -/
theorem label_arc (x : ArcEnd (Fin n) (fun _ => 4) k) :
    t (pointEquiv k n (D.pair x)) = t (pointEquiv k n x) := by
  rw [hT, h.arc _ (pointEquiv k n x).isLt]

/-- Every loop passes through the dart number `l`. -/
theorem exists_mem (γ : D.SubstLoop fun c => (crossingSmoothing (ov c) (b c)).toArcDiagram) :
    ∃ x, (pointEquiv k n x : ℕ) = l ∧ Quotient.mk _ (Sum.inl x) = γ.1 :=
  D.exists_mem_of_rank (fun c => crossingSmoothing (ov c) (b c))
    {x | (pointEquiv k n x : ℕ) = l} (fun x => r (pointEquiv k n x)) (fun c p => by
      rw [hT, val_turn]
      exact h.rank c p p.isLt) γ

/-- **The arcs of a state from its tables.** -/
theorem smoothing_pair (hD : D.IsDrawable) (q : Fin k) :
    (D.smoothing fun c => crossingSmoothing (ov c) (b c)).pair q = P q := by
  refine D.smoothing_pair_eq_of_label _ hD
    (fun x => t (pointEquiv k n x)) (h.label_arc hT) h.label_turn _ (fun q q' hq => ?_) q
  refine (min_apply_eq_iff h.involutive q q').1 (Fin.ext ?_)
  rw [Fin.coe_min, Fin.coe_min]
  exact (h.outer q).symm.trans (Eq.trans hq.symm (h.outer q'))

/-- **States without loops**: the number `l` is that of an end. -/
theorem card_loop_eq_zero (hD : D.loops = 0) (hl : l < k) :
    Fintype.card (D.smoothing fun c => crossingSmoothing (ov c) (b c)).Loop =
      Fintype.card (Fin 0) := by
  refine ArcDiagram.card_smoothing_loop _ _ hD (Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim0⟩)
    (Fintype.card_eq_zero_iff.2 ⟨fun γ => ?_⟩)
  obtain ⟨q | ⟨c, p⟩, hx, hγ⟩ := h.exists_mem hT γ
  · exact γ.2 _ hγ rfl
  · have h1 : k + (p + 4 * c) = l := hx
    omega

variable {c : Fin n} {p : Fin 4} (ht : k ≤ t (k + (p + 4 * c)))
include ht

/-- A dart with a label that no end has lies on a loop. -/
theorem exists_loop : ∃ γ : D.SubstLoop fun c => (crossingSmoothing (ov c) (b c)).toArcDiagram,
    Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 :=
  D.exists_substLoop_of_label _ (fun x => t (pointEquiv k n x)) (h.label_arc hT) h.label_turn
    (x₀ := Sum.inr ⟨c, p⟩) fun q hq => by
      have h1 : t q = t (k + (p + 4 * c)) := hq
      have h2 := h.outer q
      have h3 := q.isLt
      omega

/-- A dart with a label that no end has lies on every loop. -/
theorem mk_eq_loop (γ : D.SubstLoop fun c => (crossingSmoothing (ov c) (b c)).toArcDiagram) :
    Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 := by
  obtain ⟨γ', hγ'⟩ := h.exists_loop hT ht
  obtain ⟨x, hx, h1⟩ := h.exists_mem hT γ
  obtain ⟨x', hx', h2⟩ := h.exists_mem hT γ'
  rw [hγ', ← h1, ← h2, (pointEquiv k n).injective (Fin.ext (hx.trans hx'.symm))]

/-- **States with one loop**: some dart has a label that no end has. -/
theorem card_loop_eq_one (hD : D.loops = 0) :
    Fintype.card (D.smoothing fun c => crossingSmoothing (ov c) (b c)).Loop =
      Fintype.card (Fin 1) := by
  refine ArcDiagram.card_smoothing_loop _ _ hD (Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim0⟩) ?_
  obtain ⟨γ, hγ⟩ := h.exists_loop hT ht
  exact Fintype.card_eq_one_iff.2 ⟨γ, fun γ' => Subtype.ext
    ((h.mk_eq_loop hT ht γ').symm.trans hγ)⟩

variable (hD : D.loops = 0) {b' : Fin n → Bool} (hc : b c ≠ b' c) {p' : Fin 4} {q : Fin k}
  (hq : D.pair (Sum.inr ⟨c, p'⟩) = Sum.inl q)
include hD hc hq

/-- A saddle at a crossing of the loop of the first state joins the loop to the end of an arc from
this crossing to the outer circle. -/
theorem map_rel_bot (m : (D.smoothing fun c => crossingSmoothing (ov c) (b c)).Loop) :
    (D.map fun c => crossingCob (ov c) (b c) (b' c)).rel.r (Sum.inr (Sum.inl m)) (Sum.inl q) := by
  rcases m with m | m | γ
  · exact (hD ▸ m : Fin 0).elim0
  · exact m.2.elim0
  · exact D.map_rel_botLoop _ γ (h.mk_eq_loop hT ht γ) (crossingCob_rel _ hc p p') hq

/-- A saddle at a crossing of the loop of the second state joins the loop to the end of an arc from
this crossing to the outer circle. -/
theorem map_rel_top (m : (D.smoothing fun c => crossingSmoothing (ov c) (b c)).Loop) :
    (D.map fun c => crossingCob (ov c) (b' c) (b c)).rel.r (Sum.inr (Sum.inr m)) (Sum.inl q) := by
  rcases m with m | m | γ
  · exact (hD ▸ m : Fin 0).elim0
  · exact m.2.elim0
  · exact D.map_rel_topLoop _ γ (h.mk_eq_loop hT ht γ) (crossingCob_rel _ hc.symm p p') hq

end IsCurveTable

end BarNatan
