/-
Smoothings placed into the holes of an arc diagram; the smoothings of a tangle diagram.
-/
import Canon.BarNatan.Cobordism
import Canon.BarNatan.TangleDiagram

/-!
# Planar composition of smoothings

Smoothings placed into the holes of an arc diagram form a smoothing of the output disk.  In
particular a state of a tangle diagram, which picks a smoothing of every crossing, yields a
smoothing of the disk of the diagram.

## Main definitions

* `BarNatan.ArcDiagram.smoothing`: the smoothing obtained by placing smoothings into the holes of
  an arc diagram.
* `BarNatan.ArcDiagram.OnCurve`: a marked point of the pieces lies on a given curve of that
  smoothing.
* `BarNatan.crossingSmoothing`: the two smoothings of a crossing.
* `BarNatan.TangleDiagram.smoothing`: the smoothing of a tangle diagram prescribed by a state.
-/

namespace BarNatan

variable {k : ℕ}

/-- A smoothing, as an arc diagram without holes. -/
def Smoothing.toArcDiagram (O : Smoothing k) : ArcDiagram (Fin 0) (fun i => i.elim0) k where
  pair := Sum.map O.pair id
  pair_pair := by
    rintro (q | ⟨i, _⟩)
    · exact congrArg Sum.inl (O.pair_pair q)
    · exact i.elim0
  pair_ne := by
    rintro (q | ⟨i, _⟩) h
    · exact O.pair_ne q (Sum.inl_injective h)
    · exact i.elim0
  loops := Fintype.card O.Loop

/-- The pairing of the `k` points that joins the points `0` and `1`, the points `2` and `3`, and
so on; when `k` is odd the last point is left alone. -/
def pairUp (k : ℕ) (q : Fin k) : Fin k :=
  if q.val % 2 = 0 then (if h : q.val + 1 < k then ⟨q.val + 1, h⟩ else q)
  else ⟨q.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.isLt⟩

theorem pairUp_pairUp (h : Even k) (q : Fin k) : pairUp k (pairUp k q) = q := by
  obtain ⟨m, rfl⟩ := h
  apply Fin.ext
  have := q.isLt
  unfold pairUp
  by_cases h0 : q.val % 2 = 0
  · have h1 : q.val + 1 < m + m := by omega
    rw [if_pos h0, dif_pos h1]
    have h2 : ¬ (q.val + 1) % 2 = 0 := by omega
    rw [if_neg h2]
    exact Nat.add_sub_cancel _ _
  · rw [if_neg h0]
    have h2 : (q.val - 1) % 2 = 0 := by omega
    have h3 : q.val - 1 + 1 < m + m := by omega
    rw [if_pos h2, dif_pos h3]
    show q.val - 1 + 1 = q.val
    omega

theorem pairUp_ne (h : Even k) (q : Fin k) : pairUp k q ≠ q := by
  obtain ⟨m, rfl⟩ := h
  intro h'
  have h2 := congrArg Fin.val h'
  have := q.isLt
  unfold pairUp at h2
  by_cases h0 : q.val % 2 = 0
  · have h1 : q.val + 1 < m + m := by omega
    rw [if_pos h0, dif_pos h1] at h2
    exact Nat.succ_ne_self _ h2
  · rw [if_neg h0] at h2
    have h3 : q.val - 1 = q.val := h2
    omega

theorem pairUp_noncrossing (i j : Fin k) (hij : i < j) (hj : j < pairUp k i) :
    pairUp k j < pairUp k i := by
  exfalso
  rw [Fin.lt_def] at hij hj
  unfold pairUp at hj
  by_cases h0 : i.val % 2 = 0
  · rw [if_pos h0] at hj
    by_cases h1 : i.val + 1 < k
    · rw [dif_pos h1] at hj
      have h3 : j.val < i.val + 1 := hj
      omega
    · rw [dif_neg h1] at hj
      omega
  · rw [if_neg h0] at hj
    have h3 : j.val < i.val - 1 := hj
    omega

section Smoothing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The arcs of the curve obtained by placing the smoothings `O i` into the holes of the arc
diagram `D`, as a pairing of the marked points of the outer circle. -/
def ArcDiagram.smoothingPair (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    Fin k :=
  haveI : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  (D.subst fun i => (O i).toArcDiagram).outerPair q

theorem ArcDiagram.smoothingPair_smoothingPair (D : ArcDiagram ι ks k)
    (O : ∀ i, Smoothing (ks i)) (q : Fin k) : D.smoothingPair O (D.smoothingPair O q) = q :=
  haveI : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  (D.subst fun i => (O i).toArcDiagram).outerPair_outerPair q

theorem ArcDiagram.smoothingPair_ne (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (q : Fin k) : D.smoothingPair O q ≠ q :=
  haveI : IsEmpty (Σ _ : ι, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  (D.subst fun i => (O i).toArcDiagram).outerPair_ne q

/-- The closed curves obtained by placing the smoothings `O i` into the holes of the arc diagram
`D`: the closed arcs of `D`, the loops of the `O i`, and the closed curves made of arcs of `D` and
of the `O i` joined along the seams. -/
abbrev ArcDiagram.SmoothingLoop (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) : Type :=
  Fin D.loops ⊕ (Σ i, (O i).Loop) ⊕ D.SubstLoop fun i => (O i).toArcDiagram

/-- The smoothing obtained by placing the smoothing `O i` into the hole `i` of the arc diagram `D`,
for every `i`: its arcs and loops are the curves made of the arcs and closed arcs of `D` and of
the arcs and loops of the `O i`.  For a diagram `D` that is not planar these curves may cross; the
arcs of the value are then replaced by the arcs joining the points `0` and `1`, `2` and `3`, and
so on.

See more: bar-natan-tangles-cobordisms p.23
Convention: outside planar arc diagrams, where the composed arcs may cross, the value keeps the loops and has the arcs joining consecutive boundary points in pairs. -/
def ArcDiagram.smoothing (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) : Smoothing k where
  pair q :=
    if ∀ i j, i < j → j < D.smoothingPair O i → D.smoothingPair O j < D.smoothingPair O i then
      D.smoothingPair O q
    else pairUp k q
  pair_pair q := by
    split_ifs
    · exact D.smoothingPair_smoothingPair O q
    · exact pairUp_pairUp (Fintype.card_fin k ▸ even_card_of_involutive _
        (D.smoothingPair_smoothingPair O) (D.smoothingPair_ne O)) q
  pair_ne q := by
    split_ifs
    · exact D.smoothingPair_ne O q
    · exact pairUp_ne (Fintype.card_fin k ▸ even_card_of_involutive _
        (D.smoothingPair_smoothingPair O) (D.smoothingPair_ne O)) q
  noncrossing i j hij hj := by
    split_ifs at hj ⊢ with h
    · exact h i j hij hj
    · exact pairUp_noncrossing i j hij hj
  Loop := D.SmoothingLoop O

/-- The marked point `z`, of the arc diagram `D` or of the outer circle of one of the smoothings
`O i` placed into its holes, lies on the curve `c` of the smoothing `D.smoothing O`, which is
named by one of its ends on the outer circle or is a loop.  The closed arcs of `D` and the loops
of the `O i` pass through no marked point. -/
def ArcDiagram.OnCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (z : ArcDiagram.SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0))
    (c : Fin k ⊕ D.SmoothingLoop O) : Prop :=
  Sum.elim
    (fun q => (curveSetoid (ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram)
      ArcDiagram.substSeam_involutive).r z (Sum.inl (Sum.inl q)))
    (Sum.elim (fun _ => False) (Sum.elim (fun _ => False) fun γ => Quotient.mk _ z = γ.1)) c

end Smoothing

/-- The two smoothings of a crossing, as smoothings of a disk around the crossing whose four
boundary points are the darts, listed counterclockwise.  The bit `oddOver` tells whether the
strand through the darts `1` and `3` is the overcrossing, and `b` is `false` for the
`0`-smoothing and `true` for the `1`-smoothing.  The `0`-smoothing joins each dart of the
overcrossing strand to the next dart clockwise, the `1`-smoothing joins it to the next dart
counterclockwise.

See more: bar-natan-tangles-cobordisms p.8
Convention: the boundary points `0`, `1`, `2`, `3` are the darts of the crossing, counterclockwise; `oddOver` holds iff the strand through `1` and `3` passes over; `b = false` gives the `0`-smoothing, which turns right on entering along the under strand, and `b = true` the `1`-smoothing. -/
def crossingSmoothing (oddOver b : Bool) : Smoothing 4 where
  pair p := if (decide (p = 1 ∨ p = 3) == oddOver) = b then p + 1 else p - 1
  pair_pair := by
    revert oddOver b
    decide
  pair_ne := by
    revert oddOver b
    decide
  noncrossing := by
    revert oddOver b
    decide
  Loop := Fin 0

/-- The smoothing of a tangle diagram prescribed by a state: every crossing is replaced by its
`0`-smoothing or its `1`-smoothing.  The diagram lies in the disk, so the curves obtained do not
cross.

See more: bar-natan-tangles-cobordisms p.8
Convention: the state takes the value `false` at the crossings that get their `0`-smoothing; the code of a tangle diagram is planar, so the value that `BarNatan.ArcDiagram.smoothing` takes when the composed arcs cross is not reached. -/
def TangleDiagram.smoothing (T : TangleDiagram k) (s : T.State) : Smoothing k :=
  T.arcs.smoothing fun c => crossingSmoothing (T.oddOver c) (s c)

end BarNatan
