/-
Smoothing one crossing of a combinatorial link diagram.
-/
import Canon.Lemmas.Diagram.DetachSmooth
import Canon.Lemmas.Diagram.ResolvePlanarFlow
import Canon.Lemmas.Diagram.Raw.Flows

/-!
# Smoothing one crossing of a link diagram

The Kauffman bracket, Khovanov's cube and the skein relations of the Conway, Jones and HOMFLY-PT
polynomials all replace a single crossing of a diagram by one of its two smoothings and keep the
rest of the diagram; the bracket is also told how it changes when a disjoint circle is added.

## Main definitions

* `Diagram.PD.resolve D c b`: the diagram `D` with the crossing `c` replaced by its `A`-smoothing
  (`b = false`) or by its `B`-smoothing (`b = true`).
* `Diagram.PD.addLoop D`: the diagram `D` with a disjoint circle added.
* `Diagram.PD.orientedState D o`: the state of an oriented diagram whose smoothing at every
  crossing respects the orientation.
-/

namespace Diagram

namespace PD

/-- The `i`-th crossing other than `c`, the crossings being taken in increasing order. -/
def skip {n : ℕ} (c : Fin n) (i : Fin (n - 1)) : Fin n :=
  if i.1 < c.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩

/-- The position of the crossing `j` among the crossings other than `c`. -/
def unskip {n : ℕ} (c j : Fin n) (h : j ≠ c) : Fin (n - 1) :=
  if h' : j.1 < c.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by
    have := Fin.val_ne_of_ne h
    omega⟩

theorem skip_val {n : ℕ} (c : Fin n) (i : Fin (n - 1)) :
    (skip c i).1 = if i.1 < c.1 then i.1 else i.1 + 1 := by
  unfold skip
  split_ifs <;> rfl

theorem unskip_val {n : ℕ} (c j : Fin n) (h : j ≠ c) :
    (unskip c j h).1 = if j.1 < c.1 then j.1 else j.1 - 1 := by
  unfold unskip
  split_ifs <;> rfl

theorem skip_ne {n : ℕ} (c : Fin n) (i : Fin (n - 1)) : skip c i ≠ c := by
  intro h
  have h' := congrArg Fin.val h
  rw [skip_val] at h'
  split_ifs at h' <;> omega

theorem skip_injective {n : ℕ} (c : Fin n) : Function.Injective (skip c) := by
  intro i i' h
  have h' := congrArg Fin.val h
  rw [skip_val, skip_val] at h'
  apply Fin.ext
  split_ifs at h' <;> omega

theorem skip_unskip {n : ℕ} (c j : Fin n) (h : j ≠ c) : skip c (unskip c j h) = j := by
  have h' := Fin.val_ne_of_ne h
  apply Fin.ext
  rw [skip_val, unskip_val]
  split_ifs <;> omega

theorem unskip_skip {n : ℕ} (c : Fin n) (i : Fin (n - 1)) :
    unskip c (skip c i) (skip_ne c i) = i :=
  skip_injective c (skip_unskip c _ _)

/-- The arcs of `D` after the crossing `c` has been smoothed, as a pairing of all the darts of
`D`.  From a dart away from `c` one follows the arc of `D`; each time this ends at `c` one passes
along the arc of the smoothing of `c`, the `A`-smoothing if `b` is false and the `B`-smoothing if
`b` is true, and follows the next arc of `D`, which happens at most twice.  The darts at `c`,
which are not darts of the new diagram, are joined as the smoothing joins them. -/
def resolveEdge (D : PD) (c : D.Crossing) (b : Bool) (d : D.Dart) : D.Dart :=
  if d.1 = c then D.smooth (fun _ => b) d
  else if (D.edge d).1 ≠ c then D.edge d
  else if (D.edge (D.smooth (fun _ => b) (D.edge d))).1 ≠ c then
    D.edge (D.smooth (fun _ => b) (D.edge d))
  else D.edge (D.smooth (fun _ => b) (D.edge (D.smooth (fun _ => b) (D.edge d))))

/-- The number of circles without crossings that appear when the crossing `c` is smoothed.  Each
of the two arcs of the smoothing, the one at the dart `0` and the one at the dart `2`, closes up
into a circle when its two ends are also joined by an arc of `D`; and the four darts at `c` lie
on a single circle when the arcs of `D` at the dart `0` and at its partner in the smoothing both
end at `c` without joining these two darts. -/
def resolveLoops (D : PD) (c : D.Crossing) (b : Bool) : ℕ :=
  (if D.edge (c, 0) = D.smooth (fun _ => b) (c, 0) then 1 else 0) +
    (if D.edge (c, 2) = D.smooth (fun _ => b) (c, 2) then 1 else 0) +
    (if (D.edge (c, 0)).1 = c ∧ (D.edge (D.smooth (fun _ => b) (c, 0))).1 = c ∧
      D.edge (c, 0) ≠ D.smooth (fun _ => b) (c, 0) then 1 else 0)

/-- The arcs of a smoothing are the arcs of the diagram with the two arcs of the smoothing cut
out. -/
theorem resolveEdge_eq_detach (D : PD) (c : D.Crossing) (b : Bool) :
    D.resolveEdge c b = detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
      (D.smooth (fun _ => b) (c, 2)) :=
  funext fun d => (D.detach_smooth_eq_ite _ c d).symm

/-- The circles closed up by a smoothing, counted one arc of the smoothing after the other: the
first arc closes up when the arc of the diagram at the dart `0` joins its two ends, the second
when its two ends are joined after the first has been cut out. -/
theorem resolveLoops_eq_detach (D : PD) (c : D.Crossing) (b : Bool) :
    D.resolveLoops c b = (if D.edge (c, 0) = D.smooth (fun _ => b) (c, 0) then 1 else 0) +
      (if detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0)) (c, 2) =
        D.smooth (fun _ => b) (c, 2) then 1 else 0) :=
  (D.detach_loops_eq _ c).symm

theorem resolveEdge_involutive (D : PD) (c : D.Crossing) (b : Bool) :
    Function.Involutive (D.resolveEdge c b) := by
  rw [resolveEdge_eq_detach]
  exact detach_involutive (detach_involutive D.edge_edge _ _) _ _

theorem resolveEdge_ne (D : PD) (c : D.Crossing) (b : Bool) (d : D.Dart) :
    D.resolveEdge c b d ≠ d := by
  rw [resolveEdge_eq_detach]
  exact detach_ne (detach_ne D.edge_ne _ _) _ _ _

/-- The arcs of a smoothing at the crossing `c` join the darts at `c` among themselves. -/
theorem resolveEdge_fst_eq (D : PD) (c : D.Crossing) (b : Bool) (i : ZMod 4) :
    (D.resolveEdge c b (c, i)).1 = c := by
  rw [resolveEdge_eq_detach]
  exact D.detach_smooth_fst_eq _ c i

/-- The arcs of a smoothing at the crossing `c` join the darts away from `c` among themselves. -/
theorem resolveEdge_fst_ne (D : PD) (c : D.Crossing) (b : Bool) (d : D.Dart) (hd : d.1 ≠ c) :
    (D.resolveEdge c b d).1 ≠ c := by
  rw [resolveEdge_eq_detach]
  exact D.detach_smooth_fst_ne _ c d hd

/-- The arcs of `D` after the crossing `c` has been smoothed, as a pairing of the darts at the
crossings other than `c`, which are numbered in their order. -/
def resolveArcs (D : PD) (c : D.Crossing) (b : Bool) (x : Fin (D.numCrossings - 1) × ZMod 4) :
    Fin (D.numCrossings - 1) × ZMod 4 :=
  (unskip c (D.resolveEdge c b (skip c x.1, x.2)).1
    (D.resolveEdge_fst_ne c b _ (skip_ne c x.1)), (D.resolveEdge c b (skip c x.1, x.2)).2)

theorem resolveArcs_involutive (D : PD) (c : D.Crossing) (b : Bool)
    (x : Fin (D.numCrossings - 1) × ZMod 4) : D.resolveArcs c b (D.resolveArcs c b x) = x := by
  refine Prod.ext (skip_injective c ?_) ?_
  · simp only [resolveArcs, skip_unskip, Prod.mk.eta, D.resolveEdge_involutive c b _]
  · simp only [resolveArcs, skip_unskip, Prod.mk.eta, D.resolveEdge_involutive c b _]

theorem resolveArcs_ne (D : PD) (c : D.Crossing) (b : Bool)
    (x : Fin (D.numCrossings - 1) × ZMod 4) : D.resolveArcs c b x ≠ x := by
  intro h
  have h1 := congrArg (fun y : Fin (D.numCrossings - 1) × ZMod 4 => skip c y.1) h
  have h2 : (D.resolveEdge c b (skip c x.1, x.2)).2 = x.2 := congrArg Prod.snd h
  simp only [resolveArcs, skip_unskip] at h1
  exact D.resolveEdge_ne c b (skip c x.1, x.2) (Prod.ext h1 h2)

/-- Euler's formula for a diagram with one crossing smoothed: the arcs that are left when the
crossing `c` of the diagram `D` is replaced by either of its smoothings cut the sphere into
`v + 2` faces for each connected piece with `v` crossings. -/
theorem faceCount_resolveArcs (D : PD) (c : D.Crossing) (b : Bool) :
    faceCount (D.resolveArcs c b) (D.resolveArcs_involutive c b) =
      D.numCrossings - 1 + 2 * pieceCount (D.resolveArcs c b) :=
  faceCount_eq_of_flows _ _ (D.resolveArcs_ne c b)
    (D.isPlanar.flows_coboundaries_of_smoothed c (fun _ => b) (D.resolveArcs c b) (skip c)
      (skip_injective c) (skip_ne c) (fun d hd => ⟨unskip c d hd, skip_unskip c d hd⟩)
      fun x => (show (skip c (D.resolveArcs c b x).1, (D.resolveArcs c b x).2) =
          D.resolveEdge c b (skip c x.1, x.2) from
          Prod.ext (skip_unskip c _ (D.resolveEdge_fst_ne c b _ (skip_ne c x.1))) rfl).trans
        (congrFun (D.resolveEdge_eq_detach c b) _))

/-- The diagram obtained from `D` by smoothing the single crossing `c`: the crossing is removed and
the four arcs that ended there are joined in pairs, as the `A`-smoothing of `c` joins them if `b`
is false (the `0`-smoothing) and as the `B`-smoothing joins them if `b` is true (the
`1`-smoothing).  The other crossings keep their order, their darts and their over strands; an
arc that the smoothing closes up into a circle without crossings is counted among the loops.

See more: bar-natan-khovanov-2002 p.3
See more: ohtsuki-problems-invariants p.8
See more: cdm-vassiliev-book p.47
Convention: the pairing of the darts at `c` is the one that `Diagram.PD.smooth` uses for a state with value `b` at `c`. -/
def resolve (D : PD) (c : D.Crossing) (b : Bool) : PD where
  numCrossings := D.numCrossings - 1
  edge x := (unskip c (D.resolveEdge c b (skip c x.1, x.2)).1
    (D.resolveEdge_fst_ne c b _ (skip_ne c x.1)), (D.resolveEdge c b (skip c x.1, x.2)).2)
  edge_edge x := by
    refine Prod.ext (skip_injective c ?_) ?_
    · simp only [skip_unskip, Prod.mk.eta, D.resolveEdge_involutive c b _]
    · simp only [skip_unskip, Prod.mk.eta, D.resolveEdge_involutive c b _]
  edge_ne x h := by
    have h1 := congrArg (fun y : Fin (D.numCrossings - 1) × ZMod 4 => skip c y.1) h
    have h2 : (D.resolveEdge c b (skip c x.1, x.2)).2 = x.2 := congrArg Prod.snd h
    simp only [skip_unskip] at h1
    exact D.resolveEdge_ne c b (skip c x.1, x.2) (Prod.ext h1 h2)
  isOver x := D.isOver (skip c x.1, x.2)
  isOver_rot x i := D.isOver_rot (skip c x) i
  loops := D.loops + D.resolveLoops c b
  planar := ⟨⟨D.resolveArcs_involutive c b, D.faceCount_resolveArcs c b⟩⟩

/-- The dart of `D` from which a dart of the smoothing `D.resolve c b` comes. -/
def resolveDart (D : PD) (c : D.Crossing) (b : Bool) (x : (D.resolve c b).Dart) : D.Dart :=
  (skip c x.1, x.2)

/-- The diagram `D` together with one more circle without crossings, disjoint from the rest of
the diagram: a diagram of the disjoint union of the link with an unknot.

See more: cdm-vassiliev-book p.47
See more: ohtsuki-problems-invariants p.8 -/
def addLoop (D : PD) : PD :=
  { D with loops := D.loops + 1 }

/-- The state of an oriented diagram given by the orientation: at every crossing it chooses the
smoothing whose two arcs respect the directions of the strands, joining each dart at which a
strand arrives to a dart at which a strand leaves.  Exactly one of the two smoothings of a
crossing does so: the state chooses the `B`-smoothing when that smoothing joins the dart `(c, 0)`
to a dart of the opposite direction, and the `A`-smoothing otherwise.  It chooses the
`A`-smoothing at the positive crossings and the `B`-smoothing at the negative ones; its circles
are the Seifert circles of the oriented diagram.

See more: rasmussen-slice-genus p.5
See more: rasmussen-slice-genus p.14
See more: cdm-vassiliev-book p.45 -/
def orientedState (D : PD) (o : D.Orientation) : D.State :=
  fun c => decide (o.out (D.smooth (fun _ => true) (c, 0)) ≠ o.out (c, 0))

/-- The oriented state read off the directions at the darts `0` and `1` of a crossing and the
strand that passes over. -/
theorem orientedState_apply (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.orientedState o c = ((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) := by
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) →
      decide (f (if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == v) = true then 0 + 1
        else 0 - 1) ≠ f 0) = ((f 0 == f 1) == v) := by decide
  have hs : D.smooth (fun _ => true) (c, 0) =
      (c, if (decide ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3) == D.oddOver c) = true then 0 + 1
        else 0 - 1) := by
    unfold smooth
    rw [D.isOver_eq c 0]
    split_ifs <;> rfl
  unfold orientedState
  rw [hs]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j))

end PD

end Diagram
