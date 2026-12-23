/-
First facts on the smoothing of one crossing of a combinatorial link diagram.
-/
import Canon.Lemmas.Diagram.DetachCycles
import Canon.Lemmas.Diagram.ResolveCircles

/-!
# The smoothing of one crossing

Facts on `Diagram.PD.resolve`: its crossings, darts, arcs and labels, the count of the circles
of its states, the smoothings of a changed crossing and the smoothing that respects an
orientation.

## Main results

* `Diagram.PD.numCircles_resolve`: a state `s` of a diagram `D` and its restriction to the diagram
  with the crossing `c` smoothed as `s` prescribes have the same number of circles.
* `Diagram.PD.resolve_crossingChange`: a smoothing of a changed crossing is the other smoothing
  of the crossing.
* `Diagram.PD.crossingChange_crossingChange_eq`: changing a crossing twice gives back the
  diagram.
* `Diagram.PD.out_smooth_orientedState`, `Diagram.PD.out_resolveEdge_orientedState`: the
  smoothing that respects an orientation, and the arcs of the diagram joined through it, lead
  from a dart at which a strand arrives to a dart at which a strand leaves.
-/

namespace Diagram

namespace PD

variable (D : PD) (c : D.Crossing) (b : Bool)

/-- Smoothing a crossing removes it. -/
theorem numCrossings_resolve : (D.resolve c b).numCrossings = D.numCrossings - 1 :=
  rfl

/-- A diagram with a crossing smoothed has one crossing less. -/
theorem numCrossings_resolve_add_one : (D.resolve c b).numCrossings + 1 = D.numCrossings := by
  have h : (D.resolve c b).numCrossings = D.numCrossings - 1 := rfl
  have hc := c.2
  omega

/-- The components without crossings of a diagram with a crossing smoothed. -/
theorem loops_resolve : (D.resolve c b).loops = D.loops + D.resolveLoops c b :=
  rfl

/-- Smoothing a crossing creates at most two circles without crossings. -/
theorem resolveLoops_le : D.resolveLoops c b ≤ 2 := by
  rw [resolveLoops_eq_detach]
  split_ifs <;> omega

/-- The labels of the darts of a diagram with a crossing smoothed. -/
theorem isOver_resolve (x : (D.resolve c b).Dart) :
    (D.resolve c b).isOver x = D.isOver (D.resolveDart c b x) :=
  rfl

/-- An arc of `D` that does not end at the crossing `c` is an arc of the smoothing. -/
theorem resolveEdge_of_ne (d : D.Dart) (hd : d.1 ≠ c) (hd' : (D.edge d).1 ≠ c) :
    D.resolveEdge c b d = D.edge d :=
  (if_neg hd).trans (if_pos hd')

/-- An arc of `D` from a dart `d` away from `c` to a dart at `c` is continued, in the smoothing,
along the arc of the smoothing and along the arc of `D` that follows it, when that arc leads away
from `c`. -/
theorem resolveEdge_of_edge (d : D.Dart) (hd : d.1 ≠ c) (hd' : (D.edge d).1 = c)
    (hd'' : (D.edge (D.smooth (fun _ => b) (D.edge d))).1 ≠ c) :
    D.resolveEdge c b d = D.edge (D.smooth (fun _ => b) (D.edge d)) :=
  (if_neg hd).trans ((if_neg (not_not.mpr hd')).trans (if_pos hd''))

/-- **Circles of a state after smoothing one crossing.**  Let `s` be a state of `D`.  The diagram
in which the crossing `c` is replaced by the smoothing that `s` prescribes there has, in the state
that `s` induces on the remaining crossings, as many circles as `D` has in the state `s`. -/
theorem numCircles_resolve (s : D.State) :
    (D.resolve c (s c)).numCircles (fun x => s (skip c x)) = D.numCircles s :=
  numCircles_eq_of_smoothed D (D.resolve c (s c)) c s (fun x => s (skip c x))
    (D.resolveDart c (s c)) (D.resolveDart_injective c (s c)) (D.resolveDart_fst_ne c (s c))
    (fun _ hd => D.exists_resolveDart_eq c (s c) hd)
    (fun x => (D.resolveDart_edge c (s c) x).trans (congrFun (D.resolveEdge_eq_detach c (s c)) _))
    (D.resolveDart_smooth c (s c) s)
    (congrArg (D.loops + ·) (D.resolveLoops_eq_detach c (s c)))

/-- The circles of a state whose value at the crossing `c` is `b`, counted in the diagram with `c`
smoothed accordingly. -/
theorem numCircles_resolve_of_eq (s : D.State) (h : s c = b) :
    (D.resolve c b).numCircles (fun x => s (skip c x)) = D.numCircles s := by
  subst h
  exact D.numCircles_resolve c s

/-! ### Equality of codes -/

/-- Two codes with the same number of crossings, the same arcs, the same labels and the same
number of components without crossings are equal. -/
theorem mk_eq_mk {n : ℕ} {e e' : Fin n × ZMod 4 → Fin n × ZMod 4} {io io' : Fin n × ZMod 4 → Bool}
    {l l' : ℕ} (he : e = e') (hio : io = io') (hl : l = l') (h1 : ∀ d, e (e d) = d)
    (h2 : ∀ d, e d ≠ d) (h3 : ∀ c i, io (c, i + 1) = !io (c, i)) (h1' : ∀ d, e' (e' d) = d)
    (h2' : ∀ d, e' d ≠ d) (h3' : ∀ c i, io' (c, i + 1) = !io' (c, i))
    {_ : Fact (IsPlanarPairing e)} {_ : Fact (IsPlanarPairing e')} :
    (⟨n, e, h1, h2, io, h3, l⟩ : PD) = ⟨n, e', h1', h2', io', h3', l'⟩ := by
  subst he hio hl
  rfl

/-! ### A changed crossing -/

/-- A state smooths the diagram with the crossing `c` changed as the state with the other value
at `c` smooths the diagram. -/
theorem smooth_crossingChange (s : D.State) (d : D.Dart) :
    (D.crossingChange c).smooth s d = D.smooth (Function.update s c (!s c)) d := by
  have h : ((D.crossingChange c).isOver d = s d.1) ↔
      (D.isOver d = Function.update s c (!s c) d.1) := by
    show ((if d.1 = c then !D.isOver d else D.isOver d) = s d.1) ↔ _
    by_cases hd : d.1 = c
    · rw [if_pos hd, hd, Function.update_self]
      cases D.isOver d <;> cases s c <;> decide
    · rw [if_neg hd, Function.update_of_ne hd]
  by_cases hd : D.isOver d = Function.update s c (!s c) d.1
  · exact (if_pos (h.2 hd)).trans (if_pos hd).symm
  · exact (if_neg fun h' => hd (h.1 h')).trans (if_neg hd).symm

/-- The smoothing of a changed crossing joins the darts at the crossing as the other smoothing
of the original crossing does. -/
theorem smooth_const_crossingChange (i : ZMod 4) :
    (D.crossingChange c).smooth (fun _ => b) (c, i) = D.smooth (fun _ => !b) (c, i) :=
  (D.smooth_crossingChange c _ (c, i)).trans
    (D.smooth_eq_of_apply_eq c (!b) (Function.update_self ..) i).symm

/-- Smoothing a changed crossing gives the other smoothing of the original crossing. -/
theorem resolve_crossingChange :
    (D.crossingChange c).resolve c b = D.resolve c (!b) := by
  have hE : (D.crossingChange c).resolveEdge c b = D.resolveEdge c (!b) := by
    rw [(D.crossingChange c).resolveEdge_eq_detach c b, D.resolveEdge_eq_detach c (!b),
      D.smooth_const_crossingChange c b 0, D.smooth_const_crossingChange c b 2]
    rfl
  have hL : (D.crossingChange c).resolveLoops c b = D.resolveLoops c (!b) := by
    rw [(D.crossingChange c).resolveLoops_eq_detach c b, D.resolveLoops_eq_detach c (!b),
      D.smooth_const_crossingChange c b 0, D.smooth_const_crossingChange c b 2]
    rfl
  refine mk_eq_mk ?_ ?_ ?_ _ _ _ _ _ _
  · funext x
    have hx : (D.crossingChange c).resolveEdge c b (skip c x.1, x.2) =
        D.resolveEdge c (!b) (skip c x.1, x.2) := congrFun hE _
    have h1 : ((D.crossingChange c).resolveEdge c b (skip c x.1, x.2)).1 =
        (D.resolveEdge c (!b) (skip c x.1, x.2)).1 := congrArg Prod.fst hx
    have h2 : ((D.crossingChange c).resolveEdge c b (skip c x.1, x.2)).2 =
        (D.resolveEdge c (!b) (skip c x.1, x.2)).2 := congrArg Prod.snd hx
    have key : ∀ (p q : Fin D.numCrossings) (hp : p ≠ c) (hq : q ≠ c), p = q →
        unskip c p hp = unskip c q hq := by
      intro p q hp hq h
      subst h
      rfl
    exact Prod.ext (key _ _ ((D.crossingChange c).resolveEdge_fst_ne c b _ (skip_ne c x.1))
      (D.resolveEdge_fst_ne c (!b) _ (skip_ne c x.1)) h1) h2
  · funext x
    exact if_neg (skip_ne c x.1)
  · show D.loops + (D.crossingChange c).resolveLoops c b = D.loops + D.resolveLoops c (!b)
    rw [hL]

/-- Changing a crossing twice gives back the diagram. -/
theorem crossingChange_crossingChange_eq : (D.crossingChange c).crossingChange c = D := by
  have h : (fun d : D.Dart => if d.1 = c then !(if d.1 = c then !D.isOver d else D.isOver d)
      else (if d.1 = c then !D.isOver d else D.isOver d)) = D.isOver := by
    funext d
    by_cases hd : d.1 = c
    · rw [if_pos hd, if_pos hd, Bool.not_not]
    · rw [if_neg hd, if_neg hd]
  exact mk_eq_mk rfl h rfl _ _ _ _ _ _

/-! ### The smoothing that respects an orientation -/

/-- The smoothing of a crossing of an oriented diagram that respects the orientation joins every
dart at which a strand arrives to a dart at which a strand leaves. -/
theorem out_smooth_orientedState (o : D.Orientation) (i : ZMod 4) :
    o.out (D.smooth (fun _ => D.orientedState o c) (c, i)) = !o.out (c, i) := by
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) →
      ∀ j, f (if (decide (j = 1 ∨ j = 3) == v) = ((f 0 == f 1) == v) then j + 1 else j - 1) =
        !f j := by decide
  have hs : D.smooth (fun _ => D.orientedState o c) (c, i) =
      (c, if (decide (i = 1 ∨ i = 3) == D.oddOver c) =
        ((o.out (c, 0) == o.out (c, 1)) == D.oddOver c) then i + 1 else i - 1) := by
    unfold smooth
    rw [D.isOver_eq c i, D.orientedState_apply o c]
    split_ifs <;> rfl
  rw [hs]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i

/-- The arcs of a diagram joined through the smoothing of `c` that respects the orientation lead
from a dart at which a strand arrives to a dart at which a strand leaves. -/
theorem out_resolveEdge_orientedState (D : PD) (o : D.Orientation) (c : D.Crossing) (d : D.Dart) :
    o.out (D.resolveEdge c (D.orientedState o c) d) = !o.out d := by
  have hS : ∀ d : D.Dart, d.1 = c →
      o.out (D.smooth (fun _ => D.orientedState o c) d) = !o.out d := by
    intro d hd
    obtain ⟨c', i⟩ := d
    obtain rfl : c' = c := hd
    exact D.out_smooth_orientedState c' o i
  unfold resolveEdge
  split_ifs with h1 h2 h3
  · exact hS d h1
  · exact o.out_edge d
  · rw [o.out_edge, hS _ (not_not.mp h2), o.out_edge, Bool.not_not]
  · rw [o.out_edge, hS _ (not_not.mp h3), o.out_edge, hS _ (not_not.mp h2), o.out_edge,
      Bool.not_not, Bool.not_not]

end PD

end Diagram
