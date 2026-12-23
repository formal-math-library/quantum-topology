/-
First facts on the blackboard cables of combinatorial link diagrams.
-/
import Canon.Diagram.Cable
import Canon.Lemmas.StateCircles.Cable

/-!
# Blackboard cables: the arcs in coordinates

The crossings of the cable `D.cable m` of a diagram are numbered through the triples `(c, a, b)`
of `Diagram.PD.cableTriple`, and its arcs are the arcs described on these triples.  This file
reads the arcs of the cable in these coordinates, treats the cables in which every component has
the same multiplicity, and then describes the darts of the cable by coordinates along the sides
of the grids of crossings.

* `Diagram.PD.cable_edge`: the arcs of the cable are the arcs `Diagram.PD.cableArc`.
* `Diagram.PD.IsPlanar.cable`: the cable of a planar code is planar, whatever the numbers of
  copies of the components.
* `Diagram.PD.cableTriple_edge`: the arcs of the cable are those of `Diagram.PD.cableEdge`.
* `Diagram.PD.numCrossings_cable_const`: the cable with `k` copies of every component has
  `k * k` crossings for every crossing of the diagram.
* `Diagram.PD.cable_one_iso`: the cable with one copy of every component is the diagram again,
  up to the numbering of the crossings.

## Coordinates along the sides of the grids

In the cable every crossing `c` kept in the cable is replaced by a grid of crossings.  A dart `x`
of the cable at a crossing of this grid points to one of the four sides of the grid, the side of
a dart `d` of the diagram at `c`.  The triple `(d, r, s)` of `Diagram.PD.cableCoord` describes
`x`: it lies on the copy with the number `r` of the strand of the diagram through `d`, the copies
being counted from the corner of the grid between `d` and the dart joined to `d` by the
`A`-smoothing, and `s` crossings of the grid lie between `x` and the side of `d`.  In these
coordinates the arcs and the two smoothings of the cable are given by formulas that only involve
the arcs and the smoothings of the diagram:

* `Diagram.PD.cableCoord_injective`, `Diagram.PD.mem_range_cableCoord`: the coordinates name the
  darts of the cable, and the triples that occur are those with `r` smaller than the number of
  copies of the strand through `d` and `s` smaller than the number of copies of the other strand;
* `Diagram.PD.cableCoord_edge_of_ne_zero`, `Diagram.PD.cableCoord_edge_of_eq_zero`: the arcs of
  the cable, inside a grid and between two grids;
* `Diagram.PD.cableCoord_smooth_false`, `Diagram.PD.cableCoord_smooth_true`: the `A`-smoothing and
  the `B`-smoothing of all crossings of the cable;
* `Diagram.PD.cable_isOver_eq`: the over and under strands.

For the cable with `k` copies of every component the coordinates are an equivalence
`Diagram.PD.cableEquiv` of the darts of the cable with the triples `(d, r, s)` with `r, s < k`,
under which the arcs and the smoothings of the cable become those of the cable of the dart model
of `Canon.Lemmas.StateCircles.Cable` (`Diagram.PD.cableEquiv_edge`,
`Diagram.PD.cableEquiv_smooth_false`, `Diagram.PD.cableEquiv_smooth_true`).
-/

namespace Diagram

namespace PD

/-- The arcs of the cable are the arcs described on its numbered crossings. -/
theorem cable_edge (D : PD) (m : D.Component → ℕ) : (D.cable m).edge = D.cableArc m :=
  rfl

/-- **The blackboard cables of a planar diagram are planar.**  The cable of a planar code is a
planar code, whatever the numbers of copies of the components; components may be removed. -/
theorem IsPlanar.cable {D : PD} (hD : D.IsPlanar) (m : D.Component → ℕ) :
    (D.cable m).IsPlanar := by
  refine (D.cable m).isPlanar_of_flows_coboundaries fun w hw hc => ?_
  rw [cable_edge] at hw ⊢
  exact hD.exists_potential_cableArc m w hw hc

/-! ### The arcs of the cable on triples -/

/-- The crossing at the other end of an arc of the cable, as a triple. -/
theorem cableTriple_edge (D : PD) (m : D.Component → ℕ) (d : (D.cable m).Dart) :
    D.cableTriple m ((D.cable m).edge d).1 = (D.cableEdge m (D.cableTriple m d.1, d.2)).1 := by
  rw [cable_edge]
  exact D.cableTriple_cableLabel m _ _ (D.cableEdge_valid m _ (D.cableTriple_valid m d.1))

/-- The position, at its crossing, of the dart at the other end of an arc of the cable. -/
theorem cable_edge_snd (D : PD) (m : D.Component → ℕ) (d : (D.cable m).Dart) :
    ((D.cable m).edge d).2 = (D.cableEdge m (D.cableTriple m d.1, d.2)).2 := by
  rw [cable_edge]
  rfl

/-- The dart of a crossing of the cable is over or under as the dart of the diagram beneath. -/
theorem cable_isOver (D : PD) (m : D.Component → ℕ) (d : (D.cable m).Dart) :
    (D.cable m).isOver d = D.isOver ((D.cableTriple m d.1).1, d.2) :=
  rfl

/-- A strand that leaves a crossing towards a crossing kept in the cable arrives there. -/
theorem nextInCable_eq_edge (D : PD) (m : D.Component → ℕ) (d : D.Dart)
    (h : D.InCable m (D.edge d).1) : D.nextInCable m d = D.edge d := by
  unfold nextInCable
  rcases 4 * D.numCrossings with _ | f
  · rfl
  · exact if_pos h

/-- The cable with `k` copies of every component has `k * k` crossings for every crossing of the
diagram. -/
theorem numCrossings_cable_const (D : PD) (k : ℕ) :
    (D.cable fun _ => k).numCrossings = k * k * D.numCrossings := by
  change ∑ _c : D.Crossing, k * k = _
  simp [mul_comm]

/-- The cable with `k` copies of every component has `k` components without crossings for every
such component of the diagram. -/
theorem loops_cable_const (D : PD) (k : ℕ) : (D.cable fun _ => k).loops = k * D.loops := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_mul]
    exact Finset.sum_eq_zero fun i _ => ite_self 0
  let F : D.Component → ℕ := fun i =>
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable (fun _ => k) d.1 then k else 0
  have h1 : ∀ d' : D.Dart, F (D.componentOf d') = 0 :=
    fun d' => if_neg fun h => h d' rfl ⟨hk, hk⟩
  have h2 : ∀ j : Fin D.loops, F (D.loopComponent j) = k :=
    fun j => if_pos fun d h => absurd h Sum.inl_ne_inr
  refine (Fintype.sum_sum_type (α₁ := Quotient D.componentSetoid) (α₂ := Fin D.loops)
    F).trans ?_
  have e1 : ∑ q : Quotient D.componentSetoid, F (Sum.inl q) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨d', rfl⟩ := Quotient.exists_rep q
    exact h1 d'
  have e2 : ∑ j : Fin D.loops, F (Sum.inr j) = k * D.loops :=
    (Finset.sum_congr rfl fun j _ => h2 j).trans (by simp [mul_comm])
  rw [e1, e2, zero_add]

/-- The cable with one copy of every component is the diagram again, up to the numbering of the
crossings. -/
theorem cable_one_iso (D : PD) : (D.cable fun _ => 1).Iso D := by
  have hone : ∀ d : D.Dart, D.strandMult (fun _ => 1) d = 1 := fun _ => rfl
  have hpos : ∀ d : D.Dart, 0 < D.strandMult (fun _ => 1) d := fun d => by
    rw [hone]
    exact Nat.one_pos
  have hall : ∀ c, D.InCable (fun _ => 1) c := fun c => ⟨hpos _, hpos _⟩
  -- the copies at a crossing of the cable have the number `0`
  have hzero : ∀ q, D.cableTriple (fun _ => 1) q = ((D.cableTriple (fun _ => 1) q).1, 0, 0) := by
    intro q
    obtain ⟨h1, h2⟩ := D.cableTriple_valid (fun _ => 1) q
    rw [hone] at h1 h2
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change (D.cableTriple (fun _ => 1) q).2.1 = 0
      omega
    · change (D.cableTriple (fun _ => 1) q).2.2 = 0
      omega
  let e : Fin (∑ c : D.Crossing, D.strandMult (fun _ => 1) (c, 1) *
      D.strandMult (fun _ => 1) (c, 0)) ≃ D.Crossing :=
    { toFun := fun q => ((D.cableCode fun _ => 1) q).1
      invFun := fun c => (D.cableCode fun _ => 1).symm ⟨c, ⟨0, hpos _⟩, ⟨0, hpos _⟩⟩
      left_inv := fun q => by
        beta_reduce
        rw [Equiv.symm_apply_eq]
        refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
        · have h : (((D.cableCode fun _ => 1) q).2.1 : ℕ) < 1 :=
            ((D.cableCode fun _ => 1) q).2.1.isLt
          change 0 = (((D.cableCode fun _ => 1) q).2.1 : ℕ)
          omega
        · have h : (((D.cableCode fun _ => 1) q).2.2 : ℕ) < 1 :=
            ((D.cableCode fun _ => 1) q).2.2.isLt
          change 0 = (((D.cableCode fun _ => 1) q).2.2 : ℕ)
          omega
      right_inv := fun c => by
        beta_reduce
        rw [Equiv.apply_symm_apply] }
  refine ⟨?_, e, fun _ => 0, fun q i => ?_, fun q i => ?_⟩
  · rw [D.loops_cable_const 1, one_mul]
  · -- every arc of the cable lies over an arc of the diagram
    have hexit : ∀ (j : ZMod 4) (p : ℕ),
        ((D.cableExit (fun _ => 1) ((D.cableTriple (fun _ => 1) q).1, j) p).1.1,
          (D.cableExit (fun _ => 1) ((D.cableTriple (fun _ => 1) q).1, j) p).2) =
        D.edge ((D.cableTriple (fun _ => 1) q).1, j) := by
      intro j p
      rw [cableExit, cableEntry_fst, cableEntry_snd, D.nextInCable_eq_edge _ _ (hall _)]
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h21 : (2 : ZMod 4) ≠ 1 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    have h31 : (3 : ZMod 4) ≠ 1 := by decide
    have h32 : (3 : ZMod 4) ≠ 2 := by decide
    have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    have key : (((D.cableEdge (fun _ => 1) (D.cableTriple (fun _ => 1) q, i)).1).1,
        (D.cableEdge (fun _ => 1) (D.cableTriple (fun _ => 1) q, i)).2) =
        D.edge ((D.cableTriple (fun _ => 1) q).1, i) := by
      rw [hzero q]
      rcases hi i with rfl | rfl | rfl | rfl
      · simp only [cableEdge, if_true, lt_irrefl, if_false]
        exact hexit 0 _
      · simp only [cableEdge, h10, if_false, if_true, hone, zero_add, lt_irrefl]
        exact hexit 1 _
      · simp only [cableEdge, h20, h21, if_false, if_true, hone, zero_add, lt_irrefl]
        exact hexit 2 _
      · simp only [cableEdge, h30, h31, h32, if_false, lt_irrefl]
        exact hexit 3 _
    change D.edge ((D.cableTriple (fun _ => 1) q).1, i + 0) =
      ((D.cableTriple (fun _ => 1) ((D.cable fun _ => 1).edge (q, i)).1).1,
        ((D.cable fun _ => 1).edge (q, i)).2 + 0)
    rw [add_zero, add_zero, cableTriple_edge, cable_edge_snd]
    exact key.symm
  · change D.isOver ((D.cableTriple (fun _ => 1) q).1, i + 0) = _
    rw [add_zero]
    rfl

/-! ### Coordinates along the sides of the grids -/

/-- The position of a dart of a grid of the cable among the parallel darts that point to the same
side of the grid, counted counterclockwise along that side.  The dart is given by the triple
`(c, a, b)` of its crossing and its number at this crossing. -/
def cablePos (D : PD) (m : D.Component → ℕ) (y : (D.Crossing × ℕ × ℕ) × ZMod 4) : ℕ :=
  if y.2 = 0 then y.1.2.2
  else if y.2 = 1 then y.1.2.1
  else if y.2 = 2 then D.strandMult m (y.1.1, 0) - 1 - y.1.2.2
  else D.strandMult m (y.1.1, 1) - 1 - y.1.2.1

/-- The number of crossings of its grid that lie between a dart of the cable and the side of the
grid to which the dart points. -/
def cableDepth (D : PD) (m : D.Component → ℕ) (y : (D.Crossing × ℕ × ℕ) × ZMod 4) :
    ℕ :=
  if y.2 = 0 then y.1.2.1
  else if y.2 = 1 then D.strandMult m (y.1.1, 0) - 1 - y.1.2.2
  else if y.2 = 2 then D.strandMult m (y.1.1, 1) - 1 - y.1.2.1
  else y.1.2.2

/-- The coordinates `(d, r, s)` of a dart of a grid of the cable, given by the triple of its
crossing and its number at this crossing: the dart `d` of the diagram to whose side of the grid it
points, its position `r` among the parallel darts, counted from the corner of the grid between `d`
and the dart joined to `d` by the `A`-smoothing, and the number `s` of crossings of the grid
between the dart and the side. -/
def cableCoordRaw (D : PD) (m : D.Component → ℕ) (y : (D.Crossing × ℕ × ℕ) × ZMod 4) :
    D.Dart × ℕ × ℕ :=
  ((y.1.1, y.2),
    if D.isOver (y.1.1, y.2) then D.cablePos m y
    else D.strandMult m (y.1.1, y.2) - 1 - D.cablePos m y,
    D.cableDepth m y)

/-- The coordinates `(d, r, s)` of a dart of the cable: the dart `d` of the diagram to whose side
of the grid it points, the number `r` of the copy of the strand through `d` on which it lies,
counted from the corner of the grid between `d` and the dart joined to `d` by the `A`-smoothing,
and the number `s` of crossings of the grid between the dart and the side. -/
def cableCoord (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) : D.Dart × ℕ × ℕ :=
  D.cableCoordRaw m (D.cableTriple m x.1, x.2)

/-- The two darts joined to a dart by the two smoothings of its crossing lie on the other strand
through the crossing. -/
theorem strandMult_smooth (D : PD) (m : D.Component → ℕ) (s : D.State) (d : D.Dart) :
    D.strandMult m (D.smooth s d) = D.strandMult m (D.rot d) := by
  unfold smooth
  split_ifs
  · rfl
  · have h : ∀ i : ZMod 4, i - 1 = i + 1 + 2 := by decide
    rw [h]
    exact D.strandMult_opp m (D.rot d)

/-- The position of a dart of a grid among the parallel darts of its side is smaller than the number
of copies of the strand through that side. -/
theorem cablePos_lt (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    D.cablePos m y < D.strandMult m (y.1.1, y.2) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [cablePos, h10, h20, h21, h30, h31, h32, if_true, if_false] <;>
    omega

/-- The number of crossings of the grid between a dart and its side is smaller than the number of
copies of the other strand. -/
theorem cableDepth_lt (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    D.cableDepth m y < D.strandMult m (D.rot (y.1.1, y.2)) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [cableDepth, rot, h10, h20, h21, h30, h31, h32, a01, a12, a23, a30, if_true,
      if_false] <;>
    omega

/-- The coordinates `(d, r, s)` of a dart of a grid have `r` smaller than the number of copies of
the strand through `d` and `s` smaller than the number of copies of the other strand. -/
theorem cableCoordRaw_lt (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    (D.cableCoordRaw m y).2.1 < D.strandMult m (y.1.1, y.2) ∧
      (D.cableCoordRaw m y).2.2 < D.strandMult m (D.rot (y.1.1, y.2)) := by
  refine ⟨?_, D.cableDepth_lt m y hy⟩
  have h := D.cablePos_lt m y hy
  unfold cableCoordRaw
  dsimp only
  split_ifs <;> omega

/-- Two darts at triples that name crossings of the cable with the same coordinates are equal. -/
theorem cableCoordRaw_injOn (D : PD) (m : D.Component → ℕ)
    (y y' : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1)
    (hy' : D.CableValid m y'.1)
    (h : D.cableCoordRaw m y = D.cableCoordRaw m y') : y = y' := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨⟨c', a', b'⟩, i'⟩ := y'
  obtain ⟨ha, hb⟩ := hy
  obtain ⟨ha', hb'⟩ := hy'
  dsimp only at ha hb ha' hb'
  obtain ⟨rfl, rfl⟩ : c = c' ∧ i = i' := Prod.mk.inj (congrArg Prod.fst h)
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h := D.isOver_rot c 1
    rwa [o1, Bool.not_not] at h
  have o3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    have h := D.isOver_rot c 2
    rwa [o2] at h
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> cases ho : D.isOver (c, 0) <;>
    simp only [cableCoordRaw, cablePos, cableDepth, ho, o1, o2, o3, e2, e3, h10, h20, h21, h30, h31,
      h32, if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, Prod.mk.injEq,
      true_and] at h <;>
    (refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) rfl <;> dsimp only <;> omega)

/-- Every triple `(d, r, s)` with `r` smaller than the number of copies of the strand through `d`
and `s` smaller than the number of copies of the other strand is the coordinate triple of a dart of
the cable. -/
theorem exists_cableCoordRaw_eq (D : PD) (m : D.Component → ℕ) (d : D.Dart) (r s : ℕ)
    (hr : r < D.strandMult m d) (hs : s < D.strandMult m (D.rot d)) :
    ∃ y : (D.Crossing × ℕ × ℕ) × ZMod 4,
      D.CableValid m y.1 ∧ D.cableCoordRaw m y = (d, r, s) := by
  obtain ⟨c, i⟩ := d
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have s03 : (0 : ZMod 4) - 1 = 3 := rfl
  have s10 : (1 : ZMod 4) - 1 = 0 := rfl
  have s21 : (2 : ZMod 4) - 1 = 1 := rfl
  have s32 : (3 : ZMod 4) - 1 = 2 := rfl
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h := D.isOver_rot c 1
    rwa [o1, Bool.not_not] at h
  have o3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    have h := D.isOver_rot c 2
    rwa [o2] at h
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  refine ⟨(if i = 0 then
      (c, s, if D.isOver (c, i) then r else D.strandMult m (c, i) - 1 - r)
    else if i = 1 then
      (c, if D.isOver (c, i) then r else D.strandMult m (c, i) - 1 - r,
        D.strandMult m (c, 0) - 1 - s)
    else if i = 2 then
      (c, D.strandMult m (c, 1) - 1 - s,
        D.strandMult m (c, 0) - 1 - if D.isOver (c, i) then r else D.strandMult m (c, i) - 1 - r)
    else
      (c, D.strandMult m (c, 1) - 1 - if D.isOver (c, i) then r else D.strandMult m (c, i) - 1 - r,
        s), i), ?_, ?_⟩
  · rcases hi i with rfl | rfl | rfl | rfl <;> cases ho : D.isOver (c, 0) <;>
      simp only [rot, e2, e3, a01, a12, a23, a30] at hr hs <;>
      simp only [CableValid, ho, o1, o2, o3, e2, e3, h10, h20, h21, h30, h31, h32, if_true,
        if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
      omega
  · rcases hi i with rfl | rfl | rfl | rfl <;> cases ho : D.isOver (c, 0) <;>
      simp only [rot, e2, e3, a01, a12, a23, a30] at hr hs <;>
      simp only [cableCoordRaw, cablePos, cableDepth, ho, o1, o2, o3, e2, e3, h10, h20, h21, h30,
        h31, h32, if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        Prod.mk.injEq, true_and, and_true] <;>
      omega

/-- The `A`-smoothing in coordinates: the dart joined to `(d, r, s)` by the `A`-smoothing of its
crossing of the cable has the coordinates `(d', s, r)`, where `d'` is joined to `d` by the
`A`-smoothing of the diagram. -/
theorem cableCoordRaw_smooth_false (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    D.cableCoordRaw m (y.1, (D.smooth (fun _ => false) (y.1.1, y.2)).2) =
      (D.smooth (fun _ => false) (y.1.1, y.2), (D.cableCoordRaw m y).2.2,
        (D.cableCoordRaw m y).2.1) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have s03 : (0 : ZMod 4) - 1 = 3 := rfl
  have s10 : (1 : ZMod 4) - 1 = 0 := rfl
  have s21 : (2 : ZMod 4) - 1 = 1 := rfl
  have s32 : (3 : ZMod 4) - 1 = 2 := rfl
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h := D.isOver_rot c 1
    rwa [o1, Bool.not_not] at h
  have o3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    have h := D.isOver_rot c 2
    rwa [o2] at h
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> cases ho : D.isOver (c, 0) <;>
    simp only [cableCoordRaw, cablePos, cableDepth, smooth, ho, o1, o2, o3, e2, e3, h10, h20, h21,
      h30, h31, h32, a01, a12, a23, a30, s03, s10, s21, s32, if_true, if_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, Prod.mk.injEq, true_and, and_true] <;>
    omega

/-- The `B`-smoothing in coordinates: the dart joined to `(d, r, s)` by the `B`-smoothing of its
crossing of the cable has the coordinates `(d', l - 1 - s, k - 1 - r)`, where `d'` is joined to `d`
by the `B`-smoothing of the diagram and `k`, `l` are the numbers of copies of the strand through `d`
and of the other strand. -/
theorem cableCoordRaw_smooth_true (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1) :
    D.cableCoordRaw m (y.1, (D.smooth (fun _ => true) (y.1.1, y.2)).2) =
      (D.smooth (fun _ => true) (y.1.1, y.2),
        D.strandMult m (D.rot (y.1.1, y.2)) - 1 - (D.cableCoordRaw m y).2.2,
        D.strandMult m (y.1.1, y.2) - 1 - (D.cableCoordRaw m y).2.1) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have s03 : (0 : ZMod 4) - 1 = 3 := rfl
  have s10 : (1 : ZMod 4) - 1 = 0 := rfl
  have s21 : (2 : ZMod 4) - 1 = 1 := rfl
  have s32 : (3 : ZMod 4) - 1 = 2 := rfl
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h := D.isOver_rot c 1
    rwa [o1, Bool.not_not] at h
  have o3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    have h := D.isOver_rot c 2
    rwa [o2] at h
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;> cases ho : D.isOver (c, 0) <;>
    simp only [cableCoordRaw, cablePos, cableDepth, smooth, rot, ho, o1, o2, o3, e2, e3, h10, h20,
      h21, h30, h31, h32, a01, a12, a23, a30, s03, s10, s21, s32, if_true, if_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Prod.mk.injEq, true_and] <;>
    omega

/-- The arcs inside a grid in coordinates: a dart `(d, r, s)` with `s ≠ 0` is joined to the dart
`(opp d, k - 1 - r, l - s)`, where `k`, `l` are the numbers of copies of the strand through `d` and
of the other strand. -/
theorem cableCoordRaw_cableEdge_of_ne_zero (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1)
    (hs : (D.cableCoordRaw m y).2.2 ≠ 0) :
    D.cableCoordRaw m (D.cableEdge m y) =
      (D.opp (y.1.1, y.2), D.strandMult m (y.1.1, y.2) - 1 - (D.cableCoordRaw m y).2.1,
        D.strandMult m (D.rot (y.1.1, y.2)) - (D.cableCoordRaw m y).2.2) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have a01 : (0 : ZMod 4) + 1 = 1 := rfl
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  have s03 : (0 : ZMod 4) - 1 = 3 := rfl
  have s10 : (1 : ZMod 4) - 1 = 0 := rfl
  have s21 : (2 : ZMod 4) - 1 = 1 := rfl
  have s32 : (3 : ZMod 4) - 1 = 2 := rfl
  have t02 : (0 : ZMod 4) + 2 = 2 := rfl
  have t13 : (1 : ZMod 4) + 2 = 3 := rfl
  have t20 : (2 : ZMod 4) + 2 = 0 := rfl
  have t31 : (3 : ZMod 4) + 2 = 1 := rfl
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have o1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have o2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    have h := D.isOver_rot c 1
    rwa [o1, Bool.not_not] at h
  have o3 : D.isOver (c, 3) = !D.isOver (c, 0) := by
    have h := D.isOver_rot c 2
    rwa [o2] at h
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [cableCoordRaw, cableDepth, h10, h20, h21, h30, h31, h32, if_true, if_false] at hs <;>
    (first
      | have hc : 0 < a := by omega
      | have hc : b + 1 < D.strandMult m (c, 0) := by omega
      | have hc : a + 1 < D.strandMult m (c, 1) := by omega
      | have hc : 0 < b := by omega) <;>
    cases ho : D.isOver (c, 0) <;>
    simp only [cableCoordRaw, cablePos, cableDepth, cableEdge, opp, rot, ho, o1, o2, o3, e2, e3,
      h10, h20, h21, h30, h31, h32, a01, a12, a23, a30, t02, t13, t20, t31, hc, if_true, if_false,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Prod.mk.injEq, true_and] <;>
    omega

/-- A dart on a side of its grid is joined to the end of the arc that leaves the grid at its
position. -/
theorem cableEdge_of_cableDepth_eq_zero (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1)
    (hs : D.cableDepth m y = 0) :
    D.cableEdge m y = D.cableExit m (y.1.1, y.2) (D.cablePos m y) := by
  obtain ⟨⟨c, a, b⟩, i⟩ := y
  obtain ⟨ha, hb⟩ := hy
  dsimp only at ha hb
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [cableDepth, h10, h20, h21, h30, h31, h32, if_true, if_false] at hs <;>
    (first
      | have hc : ¬ 0 < a := by omega
      | have hc : ¬ b + 1 < D.strandMult m (c, 0) := by omega
      | have hc : ¬ a + 1 < D.strandMult m (c, 1) := by omega
      | have hc : ¬ 0 < b := by omega) <;>
    simp only [cablePos, cableEdge, h10, h20, h21, h30, h31, h32, hc, if_true, if_false]

/-- The coordinates of the dart at the position `p` of the side of `d`: it lies on the side, and its
copy has the number `p` if `d` is on the over strand and `k - 1 - p` otherwise, `k` being the number
of copies. -/
theorem cableCoordRaw_cableEntry (D : PD) (m : D.Component → ℕ) (d : D.Dart) (p : ℕ)
    (hd : D.InCable m d.1) (hp : p < D.strandMult m d) :
    D.cableCoordRaw m (D.cableEntry m d p) =
      (d, if D.isOver d then p else D.strandMult m d - 1 - p, 0) := by
  obtain ⟨c, i⟩ := d
  obtain ⟨h0, h1⟩ := hd
  dsimp only at h0 h1
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h30 : (3 : ZMod 4) ≠ 0 := by decide
  have h31 : (3 : ZMod 4) ≠ 1 := by decide
  have h32 : (3 : ZMod 4) ≠ 2 := by decide
  have e2 := D.strandMult_two m c
  have e3 := D.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [cableCoordRaw, cablePos, cableDepth, cableEntry, h10, h20, h21, h30, h31, h32,
      if_true, if_false] <;>
    (refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;>
      (first | omega | (split_ifs <;> omega)))

/-- The arcs between two grids in coordinates: a dart `(d, r, 0)` on the side of `d` is joined to
the dart on the side of the dart `d'` at which the strand from `d` next arrives at a crossing kept
in the cable, with the number `k - 1 - r` if `d` and `d'` are both on over strands or both on under
strands, and with the number `r` otherwise. -/
theorem cableCoordRaw_cableEdge_of_eq_zero (D : PD) (m : D.Component → ℕ)
    (y : (D.Crossing × ℕ × ℕ) × ZMod 4) (hy : D.CableValid m y.1)
    (hs : (D.cableCoordRaw m y).2.2 = 0) :
    D.cableCoordRaw m (D.cableEdge m y) =
      (D.nextInCable m (y.1.1, y.2),
        if D.isOver (y.1.1, y.2) = D.isOver (D.nextInCable m (y.1.1, y.2)) then
          D.strandMult m (y.1.1, y.2) - 1 - (D.cableCoordRaw m y).2.1
        else (D.cableCoordRaw m y).2.1, 0) := by
  have hp := D.cablePos_lt m y hy
  rw [D.cableEdge_of_cableDepth_eq_zero m y hy hs, cableExit,
    D.cableCoordRaw_cableEntry m _ _ (D.inCable_nextInCable m _ hy.inCable)
      (by rw [D.strandMult_nextInCable]; omega), D.strandMult_nextInCable]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  unfold cableCoordRaw
  dsimp only
  cases D.isOver (y.1.1, y.2) <;> cases D.isOver (D.nextInCable m (y.1.1, y.2)) <;>
    simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false]
  omega

/-- A dart of the cable lies over or under as the dart of the diagram to whose side of the grid
it points. -/
theorem cable_isOver_eq (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    (D.cable m).isOver x = D.isOver (D.cableCoord m x).1 :=
  rfl

/-- A dart of the cable is determined by its coordinates. -/
theorem cableCoord_injective (D : PD) (m : D.Component → ℕ) :
    Function.Injective (D.cableCoord m) := by
  intro x x' h
  have h' := D.cableCoordRaw_injOn m _ _ (D.cableTriple_valid m x.1) (D.cableTriple_valid m x'.1) h
  exact Prod.ext (D.cableTriple_injective m (Prod.mk.inj h').1) (Prod.mk.inj h').2

/-- The coordinates `(d, r, s)` of the darts of the cable are the triples in which `r` is smaller
than the number of copies of the strand through `d` and `s` is smaller than the number of copies
of the other strand at the crossing of `d`. -/
theorem mem_range_cableCoord (D : PD) (m : D.Component → ℕ) (z : D.Dart × ℕ × ℕ) :
    z ∈ Set.range (D.cableCoord m) ↔
      z.2.1 < D.strandMult m z.1 ∧ z.2.2 < D.strandMult m (D.smooth (fun _ => false) z.1) := by
  rw [strandMult_smooth]
  constructor
  · rintro ⟨x, rfl⟩
    exact D.cableCoordRaw_lt m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1)
  · obtain ⟨d, r, s⟩ := z
    rintro ⟨hr, hs⟩
    obtain ⟨⟨⟨c, a, b⟩, i⟩, ⟨ha, hb⟩, h⟩ := D.exists_cableCoordRaw_eq m d r s hr hs
    refine ⟨((D.cableCode m).symm ⟨c, ⟨a, ha⟩, ⟨b, hb⟩⟩, i), ?_⟩
    rw [← h, cableCoord, cableTriple, Equiv.apply_symm_apply]

/-- The `A`-smoothing of the cable in coordinates: it is the `A`-smoothing of the diagram on the
first coordinate and exchanges the other two. -/
theorem cableCoord_smooth_false (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    D.cableCoord m ((D.cable m).smooth (fun _ => false) x) =
      (D.smooth (fun _ => false) (D.cableCoord m x).1, (D.cableCoord m x).2.2,
        (D.cableCoord m x).2.1) := by
  have h : (D.cable m).smooth (fun _ => false) x =
      (x.1, (D.smooth (fun _ => false) ((D.cableTriple m x.1).1, x.2)).2) := by
    unfold smooth
    rw [cable_isOver]
    split_ifs <;> rfl
  rw [h]
  exact D.cableCoordRaw_smooth_false m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1)

/-- The `B`-smoothing of the cable in coordinates: it is the `B`-smoothing of the diagram on the
first coordinate, and exchanges the other two and counts each of them from the other end. -/
theorem cableCoord_smooth_true (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    D.cableCoord m ((D.cable m).smooth (fun _ => true) x) =
      (D.smooth (fun _ => true) (D.cableCoord m x).1,
        D.strandMult m (D.smooth (fun _ => false) (D.cableCoord m x).1) - 1 -
          (D.cableCoord m x).2.2,
        D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1) := by
  have h : (D.cable m).smooth (fun _ => true) x =
      (x.1, (D.smooth (fun _ => true) ((D.cableTriple m x.1).1, x.2)).2) := by
    unfold smooth
    rw [cable_isOver]
    split_ifs <;> rfl
  rw [h, strandMult_smooth]
  exact D.cableCoordRaw_smooth_true m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1)

/-- The two coordinates of a dart of the cable besides the dart of the code are smaller than the
numbers of copies of the two strands. -/
theorem cableCoord_lt (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    (D.cableCoord m x).2.1 < D.strandMult m (D.cableCoord m x).1 ∧
      (D.cableCoord m x).2.2 < D.strandMult m (D.rot (D.cableCoord m x).1) :=
  D.cableCoordRaw_lt m (D.cableTriple m x.1, x.2) (D.cableTriple_valid m x.1)

/-- The dart across a crossing of the cable, in coordinates. -/
theorem cableCoord_opp (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    D.cableCoord m ((D.cable m).opp x) =
      (D.opp (D.cableCoord m x).1,
        D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1,
        D.strandMult m (D.rot (D.cableCoord m x).1) - 1 - (D.cableCoord m x).2.2) := by
  rw [← (D.cable m).smooth_false_smooth_true, cableCoord_smooth_false, cableCoord_smooth_true,
    D.smooth_false_smooth_true, D.strandMult_smooth m (fun _ => false)]

/-- The dart at the other end of an arc of the cable, as a triple with its number. -/
theorem cableTriple_edge_eq (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart) :
    (D.cableTriple m ((D.cable m).edge x).1, ((D.cable m).edge x).2) =
      D.cableEdge m (D.cableTriple m x.1, x.2) :=
  Prod.ext (D.cableTriple_edge m x) (D.cable_edge_snd m x)

/-- The arcs of the cable inside a grid, in coordinates: the arc at a dart that does not lie on
the side of its grid leads to the next crossing of the grid, where the dart of the arc points to
the opposite side of the grid. -/
theorem cableCoord_edge_of_ne_zero (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart)
    (hs : (D.cableCoord m x).2.2 ≠ 0) :
    D.cableCoord m ((D.cable m).edge x) =
      (D.opp (D.cableCoord m x).1,
        D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1,
        D.strandMult m (D.smooth (fun _ => false) (D.cableCoord m x).1) -
          (D.cableCoord m x).2.2) := by
  rw [cableCoord, cableTriple_edge_eq, strandMult_smooth]
  exact D.cableCoordRaw_cableEdge_of_ne_zero m (D.cableTriple m x.1, x.2)
    (D.cableTriple_valid m x.1) hs

/-- The arcs of the cable between two grids, in coordinates: the arc at a dart on the side `d` of
its grid runs beside the strand of the diagram that leaves at `d` to the next crossing kept in the
cable, and ends on the side of the grid of that crossing at which the strand arrives. -/
theorem cableCoord_edge_of_eq_zero (D : PD) (m : D.Component → ℕ) (x : (D.cable m).Dart)
    (hs : (D.cableCoord m x).2.2 = 0) :
    D.cableCoord m ((D.cable m).edge x) =
      (D.nextInCable m (D.cableCoord m x).1,
        if D.isOver (D.cableCoord m x).1 = D.isOver (D.nextInCable m (D.cableCoord m x).1) then
          D.strandMult m (D.cableCoord m x).1 - 1 - (D.cableCoord m x).2.1
        else (D.cableCoord m x).2.1, 0) := by
  rw [cableCoord, cableTriple_edge_eq]
  exact D.cableCoordRaw_cableEdge_of_eq_zero m (D.cableTriple m x.1, x.2)
    (D.cableTriple_valid m x.1) hs

/-- In the cable with `k` copies of every component the coordinates of a dart along the sides of
its grid are smaller than `k`. -/
theorem cableCoord_const_lt (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    (D.cableCoord (fun _ => k) x).2.1 < k ∧ (D.cableCoord (fun _ => k) x).2.2 < k :=
  (D.mem_range_cableCoord (fun _ => k) _).1 ⟨x, rfl⟩

/-- The darts of the cable with `k` copies of every component are the triples `(d, r, s)` of a
dart `d` of the diagram and two numbers `r`, `s` smaller than `k`: the coordinates of
`Diagram.PD.cableCoord`. -/
noncomputable def cableEquiv (D : PD) (k : ℕ) :
    (D.cable fun _ => k).Dart ≃ D.Dart × Fin k × Fin k :=
  Equiv.ofBijective
    (fun x => ((D.cableCoord (fun _ => k) x).1,
      ⟨(D.cableCoord (fun _ => k) x).2.1, (D.cableCoord_const_lt k x).1⟩,
      ⟨(D.cableCoord (fun _ => k) x).2.2, (D.cableCoord_const_lt k x).2⟩))
    ⟨fun x y h => by
        have h1 := congrArg (fun z => z.1) h
        have h2 := congrArg (fun z => (z.2.1 : ℕ)) h
        have h3 := congrArg (fun z => (z.2.2 : ℕ)) h
        exact D.cableCoord_injective _ (Prod.ext h1 (Prod.ext h2 h3)),
      fun z => by
        obtain ⟨x, hx⟩ := (D.mem_range_cableCoord (fun _ => k) (z.1, z.2.1, z.2.2)).2
          ⟨z.2.1.isLt, z.2.2.isLt⟩
        have h1 := congrArg (fun w => w.1) hx
        have h2 := congrArg (fun w => w.2.1) hx
        have h3 := congrArg (fun w => w.2.2) hx
        exact ⟨x, Prod.ext h1 (Prod.ext (Fin.ext h2) (Fin.ext h3))⟩⟩

/-- A dart of the cable lies over or under as the dart of the diagram in its coordinates. -/
theorem cableEquiv_isOver (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    (D.cable fun _ => k).isOver x = D.isOver (D.cableEquiv k x).1 :=
  rfl

/-- The `A`-smoothing of the cable with `k` copies of every component is the smoothing
`StateCircles.Cable.pairA` of the cable of the dart model. -/
theorem cableEquiv_smooth_false (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k ((D.cable fun _ => k).smooth (fun _ => false) x) =
      StateCircles.Cable.pairA (D.smooth fun _ => false) k (D.cableEquiv k x) := by
  have h := D.cableCoord_smooth_false (fun _ => k) x
  have h1 := congrArg (fun z => z.1) h
  have h2 := congrArg (fun z => z.2.1) h
  have h3 := congrArg (fun z => z.2.2) h
  exact Prod.ext h1 (Prod.ext (Fin.ext h2) (Fin.ext h3))

/-- The `B`-smoothing of the cable with `k` copies of every component is the smoothing
`StateCircles.Cable.pairB` of the cable of the dart model. -/
theorem cableEquiv_smooth_true (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k ((D.cable fun _ => k).smooth (fun _ => true) x) =
      StateCircles.Cable.pairB (D.smooth fun _ => true) k (D.cableEquiv k x) := by
  have h := D.cableCoord_smooth_true (fun _ => k) x
  have h1 := congrArg (fun z => z.1) h
  have h2 : _ = k - 1 - ((D.cableEquiv k x).2.2 : ℕ) := congrArg (fun z => z.2.1) h
  have h3 : _ = k - 1 - ((D.cableEquiv k x).2.1 : ℕ) := congrArg (fun z => z.2.2) h
  refine Prod.ext h1 (Prod.ext (Fin.ext (h2.trans ?_)) (Fin.ext (h3.trans ?_)))
  · change _ = ((D.cableEquiv k x).2.2.rev : ℕ)
    rw [Fin.val_rev]
    omega
  · change _ = ((D.cableEquiv k x).2.1.rev : ℕ)
    rw [Fin.val_rev]
    omega

/-- The arcs of the cable with `k` copies of every component are the arcs
`StateCircles.Cable.edge` of the cable of the dart model. -/
theorem cableEquiv_edge (D : PD) (k : ℕ) (x : (D.cable fun _ => k).Dart) :
    D.cableEquiv k ((D.cable fun _ => k).edge x) =
      StateCircles.Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k x) := by
  have hk : 0 < k := (D.cableEquiv k x).2.1.pos
  by_cases hs : ((D.cableEquiv k x).2.2 : ℕ) = 0
  · have h := D.cableCoord_edge_of_eq_zero (fun _ => k) x hs
    rw [D.nextInCable_eq_edge (fun _ => k) _ ⟨hk, hk⟩] at h
    generalize (D.cable fun _ => k).edge x = y at h ⊢
    have h1 := congrArg (fun z => z.1) h
    have h2 : _ = if D.isOver (D.cableEquiv k x).1 = D.isOver (D.edge (D.cableEquiv k x).1)
        then k - 1 - ((D.cableEquiv k x).2.1 : ℕ) else ((D.cableEquiv k x).2.1 : ℕ) :=
      congrArg (fun z => z.2.1) h
    have h3 := congrArg (fun z => z.2.2) h
    have e : StateCircles.Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k x) =
        (D.edge (D.cableEquiv k x).1,
          StateCircles.Cable.flip D.edge (fun d => !D.isOver d) k (D.cableEquiv k x).1
            (D.cableEquiv k x).2.1, (D.cableEquiv k x).2.2) := dif_pos hs
    rw [e]
    refine Prod.ext h1 (Prod.ext (Fin.ext (h2.trans ?_)) (Fin.ext (h3.trans hs.symm)))
    have hr := (D.cableEquiv k x).2.1.isLt
    unfold StateCircles.Cable.flip
    beta_reduce
    generalize D.isOver (D.cableEquiv k x).1 = o₁
    generalize D.isOver (D.edge (D.cableEquiv k x).1) = o₂
    cases o₁ <;> cases o₂ <;>
      simp only [Bool.not_true, Bool.not_false, if_true, if_false, Bool.false_eq_true,
        Bool.true_eq_false, Fin.val_rev] <;> omega
  · have h := D.cableCoord_edge_of_ne_zero (fun _ => k) x hs
    generalize (D.cable fun _ => k).edge x = y at h ⊢
    have h1 := congrArg (fun z => z.1) h
    have h2 : _ = k - 1 - ((D.cableEquiv k x).2.1 : ℕ) := congrArg (fun z => z.2.1) h
    have h3 := congrArg (fun z => z.2.2) h
    have e : StateCircles.Cable.edge D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
        (fun d => !D.isOver d) k (D.cableEquiv k x) =
        (D.smooth (fun _ => false) (D.smooth (fun _ => true) (D.cableEquiv k x).1),
          (D.cableEquiv k x).2.1.rev,
          ⟨k - (D.cableEquiv k x).2.2,
            Nat.sub_lt (D.cableEquiv k x).2.2.pos (Nat.pos_of_ne_zero hs)⟩) := dif_neg hs
    rw [e, D.smooth_false_smooth_true]
    refine Prod.ext h1 (Prod.ext (Fin.ext (h2.trans ?_)) (Fin.ext h3))
    change _ = ((D.cableEquiv k x).2.1.rev : ℕ)
    rw [Fin.val_rev]
    omega

end PD

end Diagram
