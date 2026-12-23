/-
Tests for skein triples and Kauffman quadruples of link diagrams.
-/
import Canon.Diagram.Skein
import Canon.Diagram.Witnesses.Standard
import Canon.Diagram.Witnesses.SkeinTriples
import Canon.Diagram.Reidemeister
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Diagram.Presents
import Canon.LinkPoly.Jones
import Canon.LinkPoly.KauffmanBracket
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.OrientedMoves
import Canon.Lemmas.LinkPoly.BracketStateSum
import Canon.Lemmas.LinkPoly.JonesInvariance
import Canon.Lemmas.LinkPoly.MarkingIso
import Canon.Lemmas.LinkPoly.SkeinStateSum

namespace Diagram

namespace PD

namespace SkeinSanity

open Diagram.Example

/-! ### Changing a crossing of an oriented diagram -/

/-- Changing a crossing keeps the directions of all strands and of all circles. -/
theorem crossingChange_out (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (o.crossingChange c).out = o.out ∧ (o.crossingChange c).loopDir = o.loopDir :=
  ⟨rfl, rfl⟩

/-- Changing a crossing reverses the sign of this crossing and keeps the signs of the others. -/
theorem sign_crossingChange (D : PD) (o : D.Orientation) (c c' : D.Crossing) :
    (D.crossingChange c).sign (o.crossingChange c) c' =
      if c' = c then -D.sign o c' else D.sign o c' := by
  have key : ∀ p q : Bool, (if (p != !q) = true then (1 : ℤ) else -1) =
      -(if (p != q) = true then (1 : ℤ) else -1) := by decide
  have h : (D.crossingChange c).oddOver c' = if c' = c then !D.oddOver c' else D.oddOver c' := rfl
  by_cases hc : c' = c
  · rw [if_pos hc] at h ⊢
    unfold sign
    rw [h]
    exact key _ _
  · rw [if_neg hc] at h ⊢
    unfold sign
    rw [h]
    rfl

/-- Changing a crossing lowers the writhe by twice the sign of the crossing. -/
theorem writhe_crossingChange (D : PD) (o : D.Orientation) (c : D.Crossing) :
    (D.crossingChange c).writhe (o.crossingChange c) = D.writhe o - 2 * D.sign o c := by
  have h1 : (D.crossingChange c).writhe (o.crossingChange c) =
      ∑ c' : D.Crossing, if c' = c then -D.sign o c' else D.sign o c' :=
    Finset.sum_congr rfl fun c' _ => sign_crossingChange D o c c'
  have h2 : ∀ c' : D.Crossing, (if c' = c then -D.sign o c' else D.sign o c') =
      D.sign o c' - if c' = c then 2 * D.sign o c else 0 := by
    intro c'
    by_cases hc : c' = c
    · rw [if_pos hc, if_pos hc, hc]
      ring
    · rw [if_neg hc, if_neg hc, sub_zero]
  rw [h1, Finset.sum_congr rfl fun c' _ => h2 c', Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ c)]
  rfl

/-- A state of the diagram with one crossing changed has the circles of the state of the diagram
with the other smoothing at that crossing. -/
theorem numCircles_crossingChange (D : PD) (c : D.Crossing) (s : D.State) :
    (D.crossingChange c).numCircles s = D.numCircles (Function.update s c (!s c)) := by
  have h : (D.crossingChange c).smoothPerm s = D.smoothPerm (Function.update s c (!s c)) :=
    Equiv.ext (D.smooth_crossingChange c s)
  unfold numCircles
  rw [h]
  rfl

/-! ### Induced orientations of a smoothing -/

/-- The crossings other than `c`, listed by `skip c`, are all the crossings but `c`. -/
private theorem sum_skip {n : ℕ} (c : Fin n) (f : Fin n → ℤ) :
    ∑ x : Fin (n - 1), f (skip c x) = ∑ j : Fin n, f j - f c := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ c), add_sub_cancel_left]
  refine Finset.sum_bij (fun x _ => skip c x) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_erase.mpr ⟨skip_ne c x, Finset.mem_univ _⟩
  · intro x _ y _ h
    exact skip_injective c h
  · intro j hj
    exact ⟨unskip c j (Finset.ne_of_mem_erase hj), Finset.mem_univ _, skip_unskip c j _⟩
  · intro x _
    rfl

/-- For an induced orientation the crossings that remain keep their signs. -/
theorem isInduced_sign_eq {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o' : (D.resolve c b).Orientation} (h : o.IsInduced c b o') (x : (D.resolve c b).Crossing) :
    (D.resolve c b).sign o' x = D.sign o (skip c x) := by
  unfold sign
  rw [h.1 (x, 0), h.1 (x, 1)]
  rfl

/-- For an induced orientation the writhe of the smoothing is the writhe of the diagram without
the sign of the smoothed crossing. -/
theorem isInduced_writhe_eq {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o' : (D.resolve c b).Orientation} (h : o.IsInduced c b o') :
    (D.resolve c b).writhe o' = D.writhe o - D.sign o c := by
  have h1 : (D.resolve c b).writhe o' = ∑ x : Fin (D.numCrossings - 1), D.sign o (skip c x) :=
    Finset.sum_congr rfl fun x _ => isInduced_sign_eq h x
  rw [h1, sum_skip c (D.sign o)]
  rfl

/-- The smoothing that respects an orientation carries an induced orientation. -/
theorem exists_isInduced (D : PD) (o : D.Orientation) (c : D.Crossing) :
    ∃ o' : (D.resolve c (D.orientedState o c)).Orientation,
      o.IsInduced c (D.orientedState o c) o' :=
  ⟨⟨fun x => o.out (D.resolveDart c (D.orientedState o c) x),
      fun x => by
        rw [D.resolveDart_edge c (D.orientedState o c) x]
        exact D.out_resolveEdge_orientedState o c _,
      fun x => o.out_opp (D.resolveDart c (D.orientedState o c) x),
      fun i => if h : i.1 < D.loops then o.loopDir ⟨i.1, h⟩
        else o.out (D.resolveLoopDart c (D.orientedState o c) (i.1 - D.loops))⟩,
    fun _ => rfl, fun _ h _ => dif_pos h, fun j _ =>
      (dif_neg (Nat.not_lt.2 (Nat.le_add_right _ _))).trans (by rw [Nat.add_sub_cancel_left])⟩

/-- The smoothing of a crossing of the Hopf link diagram that does not respect the orientation
carries no induced orientation. -/
theorem not_isInduced_hopf (o' : (hopf.resolve (0 : Fin 2) true).Orientation) :
    ¬ hopfOrientation.IsInduced (0 : Fin 2) true o' := by
  intro h
  have h1 := o'.out_edge ((0 : Fin 1), (0 : ZMod 4))
  rw [h.1, h.1] at h1
  revert h1
  decide

/-- The induced orientation is unique: the directions of the strands, of the circles of the
diagram and of the circles that the smoothing closes up are all prescribed. -/
theorem isInduced_unique {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o' o'' : (D.resolve c b).Orientation} (h : o.IsInduced c b o') (h' : o.IsInduced c b o'') :
    o' = o'' := by
  obtain ⟨out', oe', oo', ld'⟩ := o'
  obtain ⟨out'', oe'', oo'', ld''⟩ := o''
  have h1 : out' = out'' := funext fun x => (h.1 x).trans (h'.1 x).symm
  have h2 : ld' = ld'' := by
    funext i
    by_cases hi : i.1 < D.loops
    · exact (h.2.1 i.1 hi i.2).trans (h'.2.1 i.1 hi i.2).symm
    · have hj : D.loops + (i.1 - D.loops) < (D.resolve c b).loops := by
        have := i.2
        omega
      have hi' : i = ⟨D.loops + (i.1 - D.loops), hj⟩ := Fin.ext (by
        show i.1 = D.loops + (i.1 - D.loops)
        omega)
      exact (congrArg ld' hi').trans
        (((h.2.2 _ hj).trans (h'.2.2 _ hj).symm).trans (congrArg ld'' hi'.symm))
  subst h1 h2
  rfl

/-- The directions given to the circles that a smoothing closes up do not matter for the
pictures: an orientation of the smoothing with the induced directions on the strands is read off
the same plane diagrams as the induced orientation, whatever its directions on the circles
without crossings. -/
theorem isInduced_presents_iff {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o' o'' : (D.resolve c b).Orientation} (h : o.IsInduced c b o')
    (h'' : ∀ x, o''.out x = o.out (D.resolveDart c b x)) {k : ℕ} (E : PlaneDiagram k) :
    (D.resolve c b).Presents o'' E ↔ (D.resolve c b).Presents o' E := by
  have ho : o''.out = o'.out := funext fun x => (h'' x).trans (h.1 x).symm
  obtain ⟨out', oe', oo', ld'⟩ := o'
  obtain ⟨out'', oe'', oo'', ld''⟩ := o''
  obtain rfl : out'' = out' := ho
  exact Iff.rfl

/-- The smoothing that respects an induced orientation is the one that respects the orientation
of the diagram, at each of the crossings that remain. -/
theorem isInduced_orientedState_eq {D : PD} {o : D.Orientation} {c : D.Crossing} {b : Bool}
    {o' : (D.resolve c b).Orientation} (h : o.IsInduced c b o') (x : (D.resolve c b).Crossing) :
    (D.resolve c b).orientedState o' x = D.orientedState o (skip c x) := by
  rw [orientedState_apply, orientedState_apply, h.1 (x, 0), h.1 (x, 1)]
  rfl

/-- Smoothing a crossing as the orientation prescribes does not change the number of Seifert
circles. -/
theorem isInduced_numCircles_orientedState {D : PD} {o : D.Orientation} {c : D.Crossing}
    {o' : (D.resolve c (D.orientedState o c)).Orientation}
    (h : o.IsInduced c (D.orientedState o c) o') :
    (D.resolve c (D.orientedState o c)).numCircles
        ((D.resolve c (D.orientedState o c)).orientedState o') =
      D.numCircles (D.orientedState o) := by
  rw [funext fun x => isInduced_orientedState_eq h x]
  exact D.numCircles_resolve c (D.orientedState o)

/-! ### Skein triples: general facts -/

/-- The diagrams `L₊` and `L₋` of a skein triple have the same number of crossings, and `L₀` has
one crossing less. -/
theorem isSkeinTriple_numCrossings (P M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) :
    M.1.numCrossings = P.1.numCrossings ∧ Z.1.numCrossings + 1 = P.1.numCrossings := by
  obtain ⟨c, -, rfl, o', -, rfl⟩ := h
  exact ⟨rfl, P.1.numCrossings_resolve_add_one c _⟩

/-- The writhe of `L₋` is the writhe of `L₊` minus `2`. -/
theorem isSkeinTriple_writhe_minus (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    M.1.writhe M.2 = P.1.writhe P.2 - 2 := by
  obtain ⟨c, hc, rfl, -⟩ := h
  rw [writhe_crossingChange, hc]
  rfl

/-- The writhe of `L₀` is the writhe of `L₊` minus `1`. -/
theorem isSkeinTriple_writhe_zero (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    Z.1.writhe Z.2 = P.1.writhe P.2 - 1 := by
  obtain ⟨c, hc, -, o', ho', rfl⟩ := h
  rw [isInduced_writhe_eq ho', hc]

/-- The roles of `L₊` and `L₋` cannot be exchanged. -/
theorem isSkeinTriple_asymm (P M Z Z' : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    ¬ IsSkeinTriple M P Z' := by
  intro h'
  have h1 := isSkeinTriple_writhe_minus P M Z h
  have h2 := isSkeinTriple_writhe_minus M P Z' h'
  omega

/-- The diagrams `L₊` and `L₋` of a skein triple are different. -/
theorem isSkeinTriple_ne (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) : P ≠ M := by
  rintro rfl
  exact isSkeinTriple_asymm P P Z Z h h

/-- The strands and the circles of `L₋` have the directions that they have in `L₊`. -/
theorem isSkeinTriple_out_minus (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    HEq M.2.out P.2.out ∧ HEq M.2.loopDir P.2.loopDir := by
  obtain ⟨c, -, rfl, -⟩ := h
  exact ⟨HEq.rfl, HEq.rfl⟩

/-- The diagrams `L₊` and `L₋` have the same circles without crossings; `L₀` has these and at
most two more. -/
theorem isSkeinTriple_loops (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    M.1.loops = P.1.loops ∧ P.1.loops ≤ Z.1.loops ∧ Z.1.loops ≤ P.1.loops + 2 := by
  obtain ⟨c, -, rfl, o', -, rfl⟩ := h
  have h1 : (P.1.resolve c (P.1.orientedState P.2 c)).loops =
      P.1.loops + P.1.resolveLoops c (P.1.orientedState P.2 c) := rfl
  have h2 := P.1.resolveLoops_le c (P.1.orientedState P.2 c)
  exact ⟨rfl, Nat.le_add_right _ _, Nat.add_le_add_left h2 _⟩

/-- The circles without crossings of `L₊` keep their directions in `L₀`. -/
theorem isSkeinTriple_loopDir_zero (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z)
    (i : ℕ) (hi : i < P.1.loops) :
    ∃ hi' : i < Z.1.loops, Z.2.loopDir ⟨i, hi'⟩ = P.2.loopDir ⟨i, hi⟩ := by
  obtain ⟨c, -, -, o', ho', rfl⟩ := h
  exact ⟨Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _), ho'.2.1 i hi _⟩

/-- The diagrams `L₊` and `L₀` of a skein triple have the same number of Seifert circles. -/
theorem isSkeinTriple_numCircles_zero (P M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) :
    Z.1.numCircles (Z.1.orientedState Z.2) = P.1.numCircles (P.1.orientedState P.2) := by
  obtain ⟨c, -, -, o', ho', rfl⟩ := h
  exact isInduced_numCircles_orientedState ho'

/-- The diagrams `L₊` and `L₋` of a skein triple have the same number of Seifert circles. -/
theorem isSkeinTriple_numCircles_minus (P M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) :
    M.1.numCircles (M.1.orientedState M.2) = P.1.numCircles (P.1.orientedState P.2) := by
  obtain ⟨c, -, rfl, -⟩ := h
  have key : ∀ p q : Bool, (p == !q) = !(p == q) := by decide
  have hs : ∀ c' : P.1.Crossing,
      (P.1.crossingChange c).orientedState (P.2.crossingChange c) c' =
        Function.update (P.1.orientedState P.2) c (!P.1.orientedState P.2 c) c' := by
    intro c'
    have h : (P.1.crossingChange c).oddOver c' =
        if c' = c then !P.1.oddOver c' else P.1.oddOver c' := rfl
    by_cases hc : c' = c
    · subst hc
      rw [if_pos rfl] at h
      rw [Function.update_self]
      refine ((P.1.crossingChange c').orientedState_apply (P.2.crossingChange c') c').trans ?_
      rw [P.1.orientedState_apply P.2 c', h]
      exact key _ _
    · rw [if_neg hc] at h
      rw [Function.update_of_ne hc]
      refine ((P.1.crossingChange c).orientedState_apply (P.2.crossingChange c) c').trans ?_
      rw [P.1.orientedState_apply P.2 c', h]
      rfl
  have hp : (P.1.crossingChange c).smoothPerm
      ((P.1.crossingChange c).orientedState (P.2.crossingChange c)) =
      P.1.smoothPerm (P.1.orientedState P.2) := by
    refine Equiv.ext fun d : P.1.Dart => ?_
    show (P.1.crossingChange c).smooth _ d = P.1.smooth _ d
    rw [funext hs, P.1.smooth_crossingChange c, Function.update_idem, Function.update_self,
      Bool.not_not, Function.update_eq_self]
  show (P.1.crossingChange c).numCircles _ = _
  unfold numCircles
  rw [hp]
  rfl

/-- The diagrams `L₊` and `L₋` of a skein triple determine the diagram `L₀`, with its
directions. -/
theorem isSkeinTriple_zero_unique (P M Z Z' : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) (h' : IsSkeinTriple P M Z') : Z = Z' := by
  obtain ⟨D, o⟩ := P
  obtain ⟨c, -, rfl, o', ho', rfl⟩ := h
  obtain ⟨c', -, hM, o'', ho'', rfl⟩ := h'
  have hc : c = c' := by
    have hD : D.crossingChange c = D.crossingChange c' := congrArg Sigma.fst hM
    obtain ⟨n, e, h1, h2, ov, hov, l⟩ := D
    have h3 : (fun d : Fin n × ZMod 4 => if d.1 = c then !ov d else ov d) =
        fun d => if d.1 = c' then !ov d else ov d := by
      injection hD
    have h4 := congrFun h3 (c, 0)
    rw [if_pos rfl] at h4
    by_contra hne
    rw [if_neg hne] at h4
    cases hv : ov (c, 0) <;> rw [hv] at h4 <;> cases h4
  subst hc
  rw [isInduced_unique ho' ho'']

/-- The orientation of a diagram with all directions reversed. -/
def reverse {D : PD} (o : D.Orientation) : D.Orientation :=
  ⟨fun d => !o.out d, fun d => congrArg (!·) (o.out_edge d), fun d => congrArg (!·) (o.out_opp d),
    fun i => !o.loopDir i⟩

/-- Reversing all directions in the three diagrams of a skein triple gives a skein triple: the
sign of the crossing, the smoothing that respects the directions and the induced directions,
those of the circles that the smoothing closes up included, are compatible with the reversal. -/
theorem isSkeinTriple_reverse (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    IsSkeinTriple ⟨P.1, reverse P.2⟩ ⟨M.1, reverse M.2⟩ ⟨Z.1, reverse Z.2⟩ := by
  obtain ⟨D, o⟩ := P
  obtain ⟨c, hs, rfl, o', ho', rfl⟩ := h
  have key : ∀ p q : Bool, ((!p) == (!q)) = (p == q) := by decide
  have hb : D.orientedState (reverse o) c = D.orientedState o c := by
    rw [orientedState_apply, orientedState_apply]
    exact congrArg (· == D.oddOver c) (key _ _)
  have hsign : D.sign (reverse o) c = 1 := by
    have h1 : D.sign (reverse o) c = D.sign o c :=
      congrArg (fun p : Bool => if (p != D.oddOver c) = true then (1 : ℤ) else -1) (key _ _)
    rw [h1, hs]
  refine ⟨c, hsign, rfl, ?_⟩
  show ∃ o'' : (D.resolve c (D.orientedState (reverse o) c)).Orientation,
    (reverse o).IsInduced c (D.orientedState (reverse o) c) o'' ∧
      (⟨D.resolve c (D.orientedState o c), reverse o'⟩ : Σ D : PD, D.Orientation) = ⟨_, o''⟩
  rw [hb]
  exact ⟨reverse o', ⟨fun x => congrArg (!·) (ho'.1 x),
    fun i hi hi' => congrArg (!·) (ho'.2.1 i hi hi'), fun j hj => congrArg (!·) (ho'.2.2 j hj)⟩,
    rfl⟩

/-- Every positive crossing of an oriented diagram is the crossing of a skein triple in which the
diagram is `L₊`. -/
theorem exists_isSkeinTriple_of_sign_eq_one (D : PD) (o : D.Orientation) (c : D.Crossing)
    (hs : D.sign o c = 1) :
    ∃ Z, IsSkeinTriple ⟨D, o⟩ ⟨D.crossingChange c, o.crossingChange c⟩ Z := by
  obtain ⟨o', ho'⟩ := exists_isInduced D o c
  exact ⟨_, c, hs, rfl, o', ho', rfl⟩

/-- Every negative crossing of an oriented diagram is the crossing of a skein triple in which the
diagram is `L₋`. -/
theorem exists_isSkeinTriple_of_sign_eq_neg_one (D : PD) (o : D.Orientation) (c : D.Crossing)
    (hs : D.sign o c = -1) :
    ∃ Z, IsSkeinTriple ⟨D.crossingChange c, o.crossingChange c⟩ ⟨D, o⟩ Z := by
  have hs' : (D.crossingChange c).sign (o.crossingChange c) c = 1 := by
    rw [sign_crossingChange, if_pos rfl, hs]
    rfl
  obtain ⟨Z, hZ⟩ := exists_isSkeinTriple_of_sign_eq_one (D.crossingChange c) (o.crossingChange c) c hs'
  have key : ∀ (D' : PD) (o' : D'.Orientation), D' = D → HEq o'.out o.out →
      HEq o'.loopDir o.loopDir → (⟨D', o'⟩ : Σ D : PD, D.Orientation) = ⟨D, o⟩ := by
    intro D' o' hD h1 h2
    subst hD
    obtain ⟨out, oe, oo, ld⟩ := o
    obtain ⟨out', oe', oo', ld'⟩ := o'
    obtain rfl : out' = out := eq_of_heq h1
    obtain rfl : ld' = ld := eq_of_heq h2
    rfl
  rw [key _ ((o.crossingChange c).crossingChange c) (D.crossingChange_crossingChange_eq c)
    HEq.rfl HEq.rfl] at hZ
  exact ⟨Z, hZ⟩

/-- A diagram with one crossing changed lies on the sphere exactly when the diagram does: the
two have the same arcs and faces. -/
theorem isPlanar_crossingChange (D : PD) (c : D.Crossing) :
    (D.crossingChange c).IsPlanar ↔ D.IsPlanar :=
  (D.crossingChange c).isPlanar_iff_flows_coboundaries.trans
    D.isPlanar_iff_flows_coboundaries.symm

/-- When the diagram `L₊` of a skein triple lies on the sphere, so do `L₋` and `L₀`: the skein
triples of a link diagram drawn in the plane consist of link diagrams drawn in the plane. -/
theorem isSkeinTriple_isPlanar (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z)
    (hP : P.1.IsPlanar) : M.1.IsPlanar ∧ Z.1.IsPlanar := by
  obtain ⟨c, -, rfl, o', -, rfl⟩ := h
  exact ⟨(isPlanar_crossingChange P.1 c).2 hP, hP.resolve c _⟩

section Jones

open LaurentPolynomial LinkPoly

/-- The skein relation of the Jones polynomial, for the state sum at a unit `x` of any
commutative ring, `x` standing for `t ^ (1 / 2)`: for every skein triple `(L₊, L₋, L₀)`,
`x⁻¹ ^ 2 * V(L₊) - x ^ 2 * V(L₋) = (x - x⁻¹) * V(L₀)`. -/
theorem isSkeinTriple_jonesAt {R : Type*} [CommRing R] (x : Rˣ)
    (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    ((x⁻¹ : Rˣ) : R) ^ 2 * jonesAt x P.1 P.2 - (x : R) ^ 2 * jonesAt x M.1 M.2 =
      ((x : R) - ((x⁻¹ : Rˣ) : R)) * jonesAt x Z.1 Z.2 := by
  obtain ⟨D, o⟩ := P
  obtain ⟨c, hc, rfl, o', ho', rfl⟩ := h
  have key : ∀ p q : Bool, (if (p != q) = true then (1 : ℤ) else -1) = 1 → (p == q) = false := by
    decide
  have hb : D.orientedState o c = false := (D.orientedState_apply o c).trans (key _ _ hc)
  exact StateSum.sum_jones_skein x (skip_injective c) (skip_ne c)
    (fun i hi => ⟨unskip c i hi, skip_unskip c i hi⟩)
    (D.sign o) ((D.crossingChange c).sign (o.crossingChange c))
    ((D.resolve c (D.orientedState o c)).sign o') D.numCircles (D.crossingChange c).numCircles
    (D.resolve c (D.orientedState o c)).numCircles hc
    (by rw [sign_crossingChange, if_pos rfl])
    (fun i hi => by rw [sign_crossingChange, if_neg hi])
    (fun j => isInduced_sign_eq ho' j) (numCircles_crossingChange D c)
    (fun s hs => (D.numCircles_resolve_of_eq c _ s (hs.trans hb.symm)).symm)

/-- The skein relation of the Jones polynomial: for every skein triple `(L₊, L₋, L₀)` of
oriented diagrams, `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)`; the variable of
the Laurent polynomials stands for `t ^ (1 / 2)`. -/
theorem isSkeinTriple_jones (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z) :
    T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 Z.2 := by
  have h' := isSkeinTriple_jonesAt (isUnit_T (R := ℤ) 1).unit P M Z h
  rw [IsUnit.unit_spec, inv_unit_T, T_pow, T_pow] at h'
  exact h'

end Jones

/-! ### Skein triples: examples -/

/-- The diagram of the unknot with one positive crossing is the diagram `L₊` of a skein triple.
In each such triple `L₋` is the diagram of the unknot with one negative crossing, with the same
directions, and `L₀` consists of two circles without crossings. -/
theorem skeinTriple_kink :
    (∃ M Z, IsSkeinTriple ⟨kink, kinkOrientation⟩ M Z) ∧
      ∀ M Z, IsSkeinTriple ⟨kink, kinkOrientation⟩ M Z →
        IsoCarrying M.1 kinkNeg M.2.out kinkNegOrientation.out ∧ Z.1.numCrossings = 0 ∧
          Z.1.loops = 2 := by
  refine ⟨⟨_, exists_isSkeinTriple_of_sign_eq_one kink kinkOrientation (0 : Fin 1) (by decide)⟩,
    ?_⟩
  rintro M Z ⟨c, -, rfl, o', -, rfl⟩
  show IsoCarrying (kink.crossingChange c) kinkNeg
    (kinkOrientation.crossingChange c).out kinkNegOrientation.out ∧
      (kink.resolve c (kink.orientedState kinkOrientation c)).numCrossings = 0 ∧
        (kink.resolve c (kink.orientedState kinkOrientation c)).loops = 2
  clear o'
  revert c
  show ∀ c : kink.Crossing, _
  decide

/-- Smoothing the crossing of the diagram of the unknot with one positive crossing closes up two
circles: the first passes through the dart `0` of the crossing and the second through the
dart `2`. -/
theorem resolveLoopDart_kink :
    (kink.resolveLoopDart (0 : Fin 1) false 0).2 = 0 ∧
      (kink.resolveLoopDart (0 : Fin 1) false 1).2 = 2 := by
  decide

/-- The two circles of the diagram `L₀` of a skein triple of the diagram of the unknot with one
positive crossing run in opposite senses, as the two halves of a figure eight do: the strand
arrives at the crossing at the dart `0` of the first circle and leaves it at the dart `2` of the
second. -/
theorem skeinTriple_kink_loopDir (M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple ⟨kink, kinkOrientation⟩ M Z) (h0 : 0 < Z.1.loops) (h1 : 1 < Z.1.loops) :
    Z.2.loopDir ⟨0, h0⟩ = false ∧ Z.2.loopDir ⟨1, h1⟩ = true := by
  obtain ⟨c, -, -, o', ho', rfl⟩ := h
  have e0 : o'.loopDir ⟨0, h0⟩ = kinkOrientation.out (kink.resolveLoopDart c _ 0) :=
    ho'.2.2 0 h0
  have e1 : o'.loopDir ⟨1, h1⟩ = kinkOrientation.out (kink.resolveLoopDart c _ 1) :=
    ho'.2.2 1 h1
  show o'.loopDir ⟨0, h0⟩ = false ∧ o'.loopDir ⟨1, h1⟩ = true
  rw [e0, e1]
  clear e0 e1 ho' h0 h1 o'
  revert c
  show ∀ c : kink.Crossing, _
  decide

/-- The Hopf link diagram with two positive crossings is the diagram `L₊` of a skein triple.  In
each such triple `L₋` is a diagram of writhe `0` with two components, and `L₀` is the diagram of
the unknot with one positive crossing, with its directions. -/
theorem skeinTriple_hopf :
    (∃ M Z, IsSkeinTriple ⟨hopf, hopfOrientation⟩ M Z) ∧
      ∀ M Z, IsSkeinTriple ⟨hopf, hopfOrientation⟩ M Z →
        M.1.numComponentsB = 2 ∧ M.1.writhe M.2 = 0 ∧
          IsoCarrying Z.1 kink Z.2.out kinkOrientation.out := by
  refine ⟨⟨_, exists_isSkeinTriple_of_sign_eq_one hopf hopfOrientation (0 : Fin 2) (by decide)⟩,
    ?_⟩
  rintro M Z ⟨c, -, rfl, o', ho', rfl⟩
  have ho : o'.out = fun x => hopfOrientation.out (hopf.resolveDart c _ x) := funext ho'.1
  show (hopf.crossingChange c).numComponentsB = 2 ∧
    (hopf.crossingChange c).writhe (hopfOrientation.crossingChange c) = 0 ∧
      IsoCarrying (hopf.resolve c (hopf.orientedState hopfOrientation c)) kink o'.out
        kinkOrientation.out
  rw [ho]
  clear ho ho' o'
  revert c
  show ∀ c : hopf.Crossing, _
  decide

/-- The diagram of the right-handed trefoil is the diagram `L₊` of a skein triple.  In each such
triple `L₋` is a diagram of a knot of writhe `1`, and `L₀` is the Hopf link diagram with two
positive crossings, with its directions. -/
theorem skeinTriple_trefoilRight :
    (∃ M Z, IsSkeinTriple ⟨trefoilRight, trefoilRightOrientation⟩ M Z) ∧
      ∀ M Z, IsSkeinTriple ⟨trefoilRight, trefoilRightOrientation⟩ M Z →
        M.1.numComponentsB = 1 ∧ M.1.writhe M.2 = 1 ∧
          IsoCarrying Z.1 hopf Z.2.out hopfOrientation.out := by
  refine ⟨⟨_, exists_isSkeinTriple_of_sign_eq_one trefoilRight trefoilRightOrientation
    (0 : Fin 3) (by decide)⟩, ?_⟩
  rintro M Z ⟨c, -, rfl, o', ho', rfl⟩
  have ho : o'.out = fun x => trefoilRightOrientation.out (trefoilRight.resolveDart c _ x) :=
    funext ho'.1
  show (trefoilRight.crossingChange c).numComponentsB = 1 ∧
    (trefoilRight.crossingChange c).writhe (trefoilRightOrientation.crossingChange c) = 1 ∧
      IsoCarrying (trefoilRight.resolve c (trefoilRight.orientedState trefoilRightOrientation c))
        hopf o'.out hopfOrientation.out
  rw [ho]
  clear ho ho' o'
  revert c
  show ∀ c : trefoilRight.Crossing, _
  decide

/-- The strands of `L₀` run as those of `L₊`: in the diagram `L₀` of a skein triple of the
right-handed trefoil the strands leave every crossing at the darts `2` and `3`, as they do in
the trefoil. -/
theorem skeinTriple_trefoilRight_out (M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple ⟨trefoilRight, trefoilRightOrientation⟩ M Z) (x : Z.1.Dart) :
    Z.2.out x = decide (x.2 = 2 ∨ x.2 = 3) := by
  have key : ∀ (c : trefoilRight.Crossing) (y : (trefoilRight.resolve c
      (trefoilRight.orientedState trefoilRightOrientation c)).Dart),
      trefoilRightOrientation.out (trefoilRight.resolveDart c _ y) =
        decide (y.2 = 2 ∨ y.2 = 3) := by
    decide
  obtain ⟨c, -, -, o', ho', rfl⟩ := h
  exact (ho'.1 x).trans (key c x)

/-- The diagram of the unknot with one positive crossing beside a circle of direction `dir`. -/
def kinkLoop (dir : Bool) : Σ D : PD, D.Orientation :=
  ⟨kink.addLoop, ⟨kinkOrientation.out, kinkOrientation.out_edge, kinkOrientation.out_opp,
    fun _ => dir⟩⟩

/-- A circle without crossings beside the diagram keeps its direction in `L₋` and in `L₀`: the
diagram of the unknot with one positive crossing together with a circle gives three circles, the
first of which is the old one. -/
theorem skeinTriple_kinkLoop (dir : Bool) (M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple (kinkLoop dir) M Z) :
    Z.1.loops = 3 ∧ (∀ h0 : 0 < Z.1.loops, Z.2.loopDir ⟨0, h0⟩ = dir) ∧
      ∀ h0 : 0 < M.1.loops, M.2.loopDir ⟨0, h0⟩ = dir := by
  have h3 := isSkeinTriple_loopDir_zero _ M Z h 0 Nat.one_pos
  obtain ⟨c, -, rfl, o', ho', rfl⟩ := h
  refine ⟨?_, fun h0 => h3.2, fun h0 => rfl⟩
  show (kink.addLoop.resolve c (kink.addLoop.orientedState (kinkLoop dir).2 c)).loops = 3
  clear h3 ho' o'
  revert c
  show ∀ c : kink.Crossing, _
  cases dir <;> decide

/-! ### Skein triples: diagrams that are not part of one -/

/-- A diagram without crossings is not the diagram `L₊` of a skein triple. -/
theorem not_isSkeinTriple_unlink (k : ℕ) (dir : Fin k → Bool) (M Z : Σ D : PD, D.Orientation) :
    ¬ IsSkeinTriple ⟨unlink k, unlinkOrientation k dir⟩ M Z :=
  fun ⟨c, _⟩ => c.elim0

/-- The diagram of the unknot with one negative crossing is not the diagram `L₊` of a skein
triple. -/
theorem not_isSkeinTriple_kinkNeg (M Z : Σ D : PD, D.Orientation) :
    ¬ IsSkeinTriple ⟨kinkNeg, kinkNegOrientation⟩ M Z := by
  rintro ⟨c, hc, -⟩
  revert c
  show ∀ c : kinkNeg.Crossing, kinkNeg.sign kinkNegOrientation c = 1 → False
  decide

/-- The diagram of the left-handed trefoil, all of whose crossings are negative, is the diagram
`L₋` of a skein triple and never the diagram `L₊`. -/
theorem skeinTriple_trefoilLeft :
    (∃ P Z, IsSkeinTriple P ⟨trefoilLeft, trefoilLeftOrientation⟩ Z) ∧
      ∀ M Z, ¬ IsSkeinTriple ⟨trefoilLeft, trefoilLeftOrientation⟩ M Z := by
  refine ⟨⟨_, exists_isSkeinTriple_of_sign_eq_neg_one trefoilLeft trefoilLeftOrientation
    (0 : Fin 3) (by decide)⟩, ?_⟩
  rintro M Z ⟨c, hc, -⟩
  revert c
  show ∀ c : trefoilLeft.Crossing, trefoilLeft.sign trefoilLeftOrientation c = 1 → False
  decide

/-- The other smoothing of the crossing of the diagram of the unknot with one positive crossing,
a single circle, is not the diagram `L₀` of a skein triple of this diagram. -/
theorem not_isSkeinTriple_kink_unknot (M : Σ D : PD, D.Orientation) (z : (unlink 1).Orientation) :
    ¬ IsSkeinTriple ⟨kink, kinkOrientation⟩ M ⟨unlink 1, z⟩ := fun h =>
  have h2 : (unlink 1).loops = 2 := (skeinTriple_kink.2 M _ h).2.2
  absurd h2 (by decide)

/-- The Hopf link diagram with two positive crossings, taken twice, is not part of a skein
triple: the diagrams `L₊` and `L₋` differ. -/
theorem not_isSkeinTriple_hopf_hopf (Z : Σ D : PD, D.Orientation) :
    ¬ IsSkeinTriple ⟨hopf, hopfOrientation⟩ ⟨hopf, hopfOrientation⟩ Z := fun h =>
  isSkeinTriple_ne _ _ Z h rfl

/-! ### Kauffman quadruples: general facts -/

/-- The diagrams `D₊` and `D₋` of a Kauffman quadruple have the same number of crossings, and
`D₀` and `D∞` have one crossing less. -/
theorem isKauffmanQuadruple_numCrossings (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    Dm.numCrossings = Dp.numCrossings ∧ D0.numCrossings + 1 = Dp.numCrossings ∧
      Dinf.numCrossings + 1 = Dp.numCrossings := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, Dp.numCrossings_resolve_add_one c false, Dp.numCrossings_resolve_add_one c true⟩

/-- Changing the crossing exchanges the two smoothings: with `(D₊, D₋, D₀, D∞)` also
`(D₋, D₊, D∞, D₀)` is a Kauffman quadruple. -/
theorem isKauffmanQuadruple_symm (Dp Dm D0 Dinf : PD) (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    IsKauffmanQuadruple Dm Dp Dinf D0 := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  exact ⟨c, (Dp.crossingChange_crossingChange_eq c).symm, (Dp.resolve_crossingChange c false).symm,
    (Dp.resolve_crossingChange c true).symm⟩

/-- The diagrams `D₊` and `D₋` of a Kauffman quadruple are different. -/
theorem isKauffmanQuadruple_ne (Dp Dm D0 Dinf : PD) (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    Dp ≠ Dm := by
  obtain ⟨c, rfl, -, -⟩ := h
  obtain ⟨n, e, h1, h2, ov, hov, l⟩ := Dp
  intro h
  have h3 : ov = fun d => if d.1 = c then !ov d else ov d := by
    injection h
  have h4 := congrFun h3 (c, 0)
  rw [if_pos rfl] at h4
  cases hv : ov (c, 0) <;> rw [hv] at h4 <;> cases h4

/-- The circles of the state of `D₊` that smooths every crossing by its `A`-smoothing are those
of the same state of `D₀`, and the circles of the state that smooths every crossing by its
`B`-smoothing are those of the same state of `D∞`. -/
theorem isKauffmanQuadruple_numCircles_const (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    D0.numCircles (fun _ => false) = Dp.numCircles (fun _ => false) ∧
      Dinf.numCircles (fun _ => true) = Dp.numCircles (fun _ => true) := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  exact ⟨Dp.numCircles_resolve c fun _ => false, Dp.numCircles_resolve c fun _ => true⟩

/-- For `D₋` the roles of the two smoothings are exchanged: the circles of its state with all
`A`-smoothings are those of the same state of `D∞`. -/
theorem isKauffmanQuadruple_numCircles_minus (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    Dinf.numCircles (fun _ => false) = Dm.numCircles (fun _ => false) ∧
      D0.numCircles (fun _ => true) = Dm.numCircles (fun _ => true) :=
  isKauffmanQuadruple_numCircles_const Dm Dp Dinf D0 (isKauffmanQuadruple_symm Dp Dm D0 Dinf h)

/-- The diagrams `L₊`, `L₋`, `L₀` of a skein triple are the diagrams `D₊`, `D₋`, `D₀` of a
Kauffman quadruple: at a positive crossing the smoothing that respects the orientation is the
`A`-smoothing. -/
theorem isSkeinTriple_exists_isKauffmanQuadruple (P M Z : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) : ∃ Dinf, IsKauffmanQuadruple P.1 M.1 Z.1 Dinf := by
  obtain ⟨c, hc, rfl, o', -, rfl⟩ := h
  have key : ∀ p q : Bool, (if (p != q) = true then (1 : ℤ) else -1) = 1 → (p == q) = false := by
    decide
  have hb : P.1.orientedState P.2 c = false := (P.1.orientedState_apply P.2 c).trans (key _ _ hc)
  exact ⟨P.1.resolve c true, c, rfl, congrArg (P.1.resolve c) hb, rfl⟩

/-- When the diagram `D₊` of a Kauffman quadruple lies on the sphere, so do `D₋`, `D₀` and `D∞`:
the Kauffman quadruples of a link diagram drawn in the plane consist of link diagrams drawn in
the plane. -/
theorem isKauffmanQuadruple_isPlanar (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) (hp : Dp.IsPlanar) :
    Dm.IsPlanar ∧ D0.IsPlanar ∧ Dinf.IsPlanar := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  exact ⟨(isPlanar_crossingChange Dp c).2 hp, hp.resolve c false, hp.resolve c true⟩

section Bracket

open LaurentPolynomial LinkPoly

/-- The Kauffman bracket of the four diagrams of a Kauffman quadruple, for the state sum at a
unit `A` of any commutative ring: `⟨D₊⟩ = A ⟨D₀⟩ + A⁻¹ ⟨D∞⟩` and `⟨D₋⟩ = A⁻¹ ⟨D₀⟩ + A ⟨D∞⟩`. -/
theorem isKauffmanQuadruple_bracketAt {R : Type*} [CommRing R] (A : Rˣ) (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    bracketAt A Dp = (A : R) * bracketAt A D0 + ((A⁻¹ : Rˣ) : R) * bracketAt A Dinf ∧
      bracketAt A Dm = ((A⁻¹ : Rˣ) : R) * bracketAt A D0 + (A : R) * bracketAt A Dinf := by
  obtain ⟨c, rfl, rfl, rfl⟩ := h
  exact ⟨StateSum.sum_bracket_expand (A : R) ((A⁻¹ : Rˣ) : R)
      (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) (skip_injective c) (skip_ne c)
      (fun i hi => ⟨unskip c i hi, skip_unskip c i hi⟩) Dp.numCircles
      (Dp.resolve c false).numCircles (Dp.resolve c true).numCircles
      (fun s hs => (Dp.numCircles_resolve_of_eq c false s hs).symm)
      (fun s hs => (Dp.numCircles_resolve_of_eq c true s hs).symm),
    StateSum.sum_bracket_expand_update (A : R) ((A⁻¹ : Rˣ) : R)
      (fun k => (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ k) (skip_injective c) (skip_ne c)
      (fun i hi => ⟨unskip c i hi, skip_unskip c i hi⟩) Dp.numCircles
      (Dp.crossingChange c).numCircles (Dp.resolve c false).numCircles
      (Dp.resolve c true).numCircles (numCircles_crossingChange Dp c)
      (fun s hs => (Dp.numCircles_resolve_of_eq c false s hs).symm)
      (fun s hs => (Dp.numCircles_resolve_of_eq c true s hs).symm)⟩

/-- The Kauffman bracket satisfies the relations of the Kauffman polynomial on every Kauffman
quadruple: `⟨D₊⟩ + ⟨D₋⟩ = (A + A⁻¹) (⟨D₀⟩ + ⟨D∞⟩)`, and in the Dubrovnik form
`⟨D₊⟩ - ⟨D₋⟩ = (A - A⁻¹) (⟨D₀⟩ - ⟨D∞⟩)`. -/
theorem isKauffmanQuadruple_kauffmanBracket (Dp Dm D0 Dinf : PD)
    (h : IsKauffmanQuadruple Dp Dm D0 Dinf) :
    kauffmanBracket Dp + kauffmanBracket Dm =
        (T 1 + T (-1)) * (kauffmanBracket D0 + kauffmanBracket Dinf) ∧
      kauffmanBracket Dp - kauffmanBracket Dm =
        (T 1 - T (-1)) * (kauffmanBracket D0 - kauffmanBracket Dinf) := by
  obtain ⟨h1, h2⟩ := isKauffmanQuadruple_bracketAt (isUnit_T (R := ℤ) 1).unit Dp Dm D0 Dinf h
  rw [inv_unit_T, IsUnit.unit_spec] at h1 h2
  have e1 : kauffmanBracket Dp = T 1 * kauffmanBracket D0 + T (-1) * kauffmanBracket Dinf := h1
  have e2 : kauffmanBracket Dm = T (-1) * kauffmanBracket D0 + T 1 * kauffmanBracket Dinf := h2
  rw [e1, e2]
  exact ⟨by ring, by ring⟩

end Bracket

/-! ### Kauffman quadruples: examples -/

/-- The diagram of the unknot with one positive crossing is the diagram `D₊` of a Kauffman
quadruple.  In each such quadruple `D₋` is the diagram of the unknot with one negative crossing,
`D₀` consists of two circles and `D∞` of one circle. -/
theorem kauffmanQuadruple_kink :
    (∃ Dm D0 Dinf, IsKauffmanQuadruple kink Dm D0 Dinf) ∧
      ∀ Dm D0 Dinf, IsKauffmanQuadruple kink Dm D0 Dinf →
        Dm.Iso kinkNeg ∧ D0.numCrossings = 0 ∧ D0.loops = 2 ∧ Dinf.numCrossings = 0 ∧
          Dinf.loops = 1 := by
  refine ⟨⟨_, _, _, (0 : Fin 1), rfl, rfl, rfl⟩, ?_⟩
  rintro Dm D0 Dinf ⟨c, rfl, rfl, rfl⟩
  revert c
  show ∀ c : kink.Crossing, _
  decide

/-- The diagram of the unknot with one negative crossing: `D₀` consists of one circle and `D∞`
of two circles. -/
theorem kauffmanQuadruple_kinkNeg :
    ∀ Dm D0 Dinf, IsKauffmanQuadruple kinkNeg Dm D0 Dinf →
      Dm.Iso kink ∧ D0.numCrossings = 0 ∧ D0.loops = 1 ∧ Dinf.numCrossings = 0 ∧
        Dinf.loops = 2 := by
  rintro Dm D0 Dinf ⟨c, rfl, rfl, rfl⟩
  revert c
  show ∀ c : kinkNeg.Crossing, _
  decide

/-- The Hopf link diagram: `D₋` is a diagram with two components, `D₀` is the diagram of the
unknot with one positive crossing and `D∞` the diagram of the unknot with one negative
crossing. -/
theorem kauffmanQuadruple_hopf :
    ∀ Dm D0 Dinf, IsKauffmanQuadruple hopf Dm D0 Dinf →
      Dm.numComponentsB = 2 ∧ D0.Iso kink ∧ Dinf.Iso kinkNeg := by
  rintro Dm D0 Dinf ⟨c, rfl, rfl, rfl⟩
  revert c
  show ∀ c : hopf.Crossing, _
  decide

/-- The diagram of the left-handed trefoil: `D₋` and `D₀` are diagrams of knots, and `D∞` is the
Hopf link diagram. -/
theorem kauffmanQuadruple_trefoilLeft :
    ∀ Dm D0 Dinf, IsKauffmanQuadruple trefoilLeft Dm D0 Dinf →
      Dm.numComponentsB = 1 ∧ D0.numComponentsB = 1 ∧ Dinf.Iso hopf := by
  rintro Dm D0 Dinf ⟨c, rfl, rfl, rfl⟩
  revert c
  show ∀ c : trefoilLeft.Crossing, _
  decide

/-! ### Kauffman quadruples: diagrams that do not form one -/

/-- A diagram without crossings is not the diagram `D₊` of a Kauffman quadruple. -/
theorem not_isKauffmanQuadruple_unlink (k : ℕ) (Dm D0 Dinf : PD) :
    ¬ IsKauffmanQuadruple (unlink k) Dm D0 Dinf :=
  fun ⟨c, _⟩ => c.elim0

/-- The two smoothings cannot be exchanged: for the diagram of the unknot with one positive
crossing, two circles are `D₀` and one circle is `D∞`, not the other way round. -/
theorem not_isKauffmanQuadruple_kink_swap (Dm : PD) :
    ¬ IsKauffmanQuadruple kink Dm (unlink 1) (unlink 2) := fun h =>
  absurd (kauffmanQuadruple_kink.2 Dm _ _ h).2.2.1 (by decide)

/-- A diagram taken twice is not part of a Kauffman quadruple. -/
theorem not_isKauffmanQuadruple_hopf_hopf (D0 Dinf : PD) :
    ¬ IsKauffmanQuadruple hopf hopf D0 Dinf := fun h =>
  isKauffmanQuadruple_ne _ _ D0 Dinf h rfl

/-! ### Skein triples: the labels are immaterial

A skein triple fixes the order of the crossings of `L₋` and `L₀` and a label on each circle
without crossings that the smoothing creates.  Neither matters: the circle labels change neither
the plane diagrams and links presented nor the Jones polynomial, and relabelled diagrams form
skein triples again, present the same links and satisfy the same skein relation. -/

section Relabel

open scoped Manifold

open LinkPoly LinkPoly.Descent LaurentPolynomial

/-- An orientation enters the plane diagrams and the links of which a code is a diagram, its
writhe and its Jones polynomial only through the directions of the strands at the crossings. -/
private theorem congr_of_out_eq (D : PD) (o o' : D.Orientation) (ho : o.out = o'.out) :
    (∀ (k : ℕ) (E : PlaneDiagram k), D.Presents o E ↔ D.Presents o' E) ∧
      (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        D.IsDiagramOf o L ↔ D.IsDiagramOf o' L) ∧
      D.writhe o = D.writhe o' ∧ jones D o = jones D o' := by
  obtain ⟨out, h1, h2, ld⟩ := o
  obtain ⟨out', h1', h2', ld'⟩ := o'
  obtain rfl : out = out' := ho
  exact ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, rfl, rfl⟩

/-- The labels that a skein triple gives to the circles without crossings of `L₀` are immaterial:
an orientation `o''` of the diagram `L₀` with the same directions on the strands, whatever its
labels on the circles without crossings, is read off the same plane diagrams, is a diagram of the
same links, has the same writhe, and satisfies the skein relation of the Jones polynomial in the
place of the orientation of `L₀`. -/
theorem isSkeinTriple_circle_labels (P M Z : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z)
    (o'' : Z.1.Orientation) (ho : o''.out = Z.2.out) :
    (∀ (k : ℕ) (E : PlaneDiagram k), Z.1.Presents o'' E ↔ Z.1.Presents Z.2 E) ∧
      (∀ (k : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        Z.1.IsDiagramOf o'' L ↔ Z.1.IsDiagramOf Z.2 L) ∧
      Z.1.writhe o'' = Z.1.writhe Z.2 ∧
      T (-2) * jones P.1 P.2 - T 2 * jones M.1 M.2 = (T 1 - T (-1)) * jones Z.1 o'' := by
  obtain ⟨h1, h2, h3, h4⟩ := congr_of_out_eq Z.1 o'' Z.2 ho
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4]
  exact isSkeinTriple_jones P M Z h

/-- The oriented diagram `Y` is a relabelling of the oriented diagram `X`: a bijection `e` of the
crossings and a rotation `r c` of the labels of the four darts at each crossing carry arcs to
arcs, over strands to over strands and the directions of the strands to the directions of the
strands, and the two diagrams have the same number of components without crossings. -/
def IsRelabelling (X Y : Σ D : PD, D.Orientation) : Prop :=
  X.1.loops = Y.1.loops ∧ ∃ (e : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4),
    (∀ c i, Y.1.edge (e c, i + r c) =
      (e (X.1.edge (c, i)).1, (X.1.edge (c, i)).2 + r (X.1.edge (c, i)).1)) ∧
    (∀ c i, Y.1.isOver (e c, i + r c) = X.1.isOver (c, i)) ∧
    ∀ c i, Y.2.out (e c, i + r c) = X.2.out (c, i)

/-- A skein triple does not depend on the labelling of its diagrams, up to relabelling: when `P'`
is a relabelling of the diagram `L₊` of a skein triple `(P, M, Z)`, there is a skein triple
`(P', M', Z')` in which `M'` and `Z'` are relabellings of `M` and `Z`.  So the order in which
the crossings of `L₋` and `L₀` are listed, which the definition fixes, is immaterial. -/
theorem isSkeinTriple_relabel (P M Z P' : Σ D : PD, D.Orientation) (h : IsSkeinTriple P M Z)
    (hP : IsRelabelling P P') :
    ∃ M' Z' : Σ D : PD, D.Orientation, IsSkeinTriple P' M' Z' ∧ IsRelabelling M M' ∧
      IsRelabelling Z Z' := by
  obtain ⟨c, hc, rfl, o', ho', rfl⟩ := h
  obtain ⟨hl, e, r, he, hov, hdir⟩ := hP
  have hvia : P.1.IsIsoVia P'.1 e r := ⟨hl, he, hov⟩
  have hout : ∀ d, P'.2.out (hvia.dartEquiv d) = P.2.out d := fun d => hdir d.1 d.2
  have hsign : P'.1.sign P'.2 (e c) = 1 := by
    rw [← hc, ← hvia.sign_mapOrientation P.2 c]
    have h' : ∀ d', P'.2.out d' = (hvia.mapOrientation P.2).out d' := fun d' => by
      have h1 := hout (hvia.dartEquiv.symm d')
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    unfold sign
    rw [h' (e c, 0), h' (e c, 1)]
  refine ⟨⟨_, P'.2.crossingChange (e c)⟩, smoothed P' (e c),
    ⟨e c, hsign, rfl, (smoothed P' (e c)).2, isInduced_smoothed P' (e c), rfl⟩,
    ⟨hl, e, r, he, (hvia.crossingChange c).2.2, hdir⟩, ?_⟩
  have key := isoCarrying_smoothed_of_isIsoVia hvia hout c
  have ho : o'.out = (smoothed P c).2.out :=
    funext fun x => (ho'.1 x).trans ((isInduced_smoothed P c).1 x).symm
  change IsoCarrying (P.1.resolve c (P.1.orientedState P.2 c)) (smoothed P' (e c)).1 o'.out
    (smoothed P' (e c)).2.out
  rw [ho]
  exact key

/-- A relabelling of an oriented diagram of a link is a diagram of the same link. -/
theorem isDiagramOf_of_isRelabelling {k : ℕ} (X Y : Σ D : PD, D.Orientation)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (h : IsRelabelling X Y)
    (hX : X.1.IsDiagramOf X.2 L) : Y.1.IsDiagramOf Y.2 L := by
  obtain ⟨hl, e, r, he, hov, hdir⟩ := h
  have hvia : X.1.IsIsoVia Y.1 e r := ⟨hl, he, hov⟩
  obtain ⟨D, hp, hD⟩ := hX
  obtain ⟨comp, par, hm⟩ := hvia.presents hp
  have hout : (hvia.mapOrientation X.2).out = Y.2.out := funext fun d' => by
    have h1 := hdir (hvia.dartEquiv.symm d').1 (hvia.dartEquiv.symm d').2
    have h2 : hvia.dartEquiv (hvia.dartEquiv.symm d') = d' := Equiv.apply_symm_apply _ _
    rw [IsIsoVia.dartEquiv_apply] at h2
    rw [h2] at h1
    exact h1.symm
  refine ⟨D, ⟨comp, par, ?_⟩, hD⟩
  unfold IsMarking at hm ⊢
  rw [← hout]
  exact hm

/-- The links of a skein triple do not depend on the labelling of the diagram `L₊`: when
`(P, M, Z)` is a skein triple in which `M` and `Z` are diagrams of links `L₋` and `L₀`, every
relabelling `P'` of `P` is the first diagram of a skein triple whose second and third diagrams
are diagrams of the same links `L₋` and `L₀`. -/
theorem isSkeinTriple_relabel_isDiagramOf {k k' : ℕ} (P M Z P' : Σ D : PD, D.Orientation)
    (Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (Lz : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k') (h : IsSkeinTriple P M Z)
    (hP : IsRelabelling P P') (hM : M.1.IsDiagramOf M.2 Lm) (hZ : Z.1.IsDiagramOf Z.2 Lz) :
    ∃ M' Z' : Σ D : PD, D.Orientation, IsSkeinTriple P' M' Z' ∧ M'.1.IsDiagramOf M'.2 Lm ∧
      Z'.1.IsDiagramOf Z'.2 Lz := by
  obtain ⟨M', Z', h', hM', hZ'⟩ := isSkeinTriple_relabel P M Z P' h hP
  exact ⟨M', Z', h', isDiagramOf_of_isRelabelling M M' Lm hM' hM,
    isDiagramOf_of_isRelabelling Z Z' Lz hZ' hZ⟩

/-- The skein relation of the Jones polynomial holds for every triple of oriented diagrams that
are relabellings, one by one, of the diagrams of a skein triple: nothing is lost by asking the
diagrams `L₋` and `L₀` of a skein triple to be the diagrams built from `L₊`, and not merely
relabellings of these. -/
theorem jones_of_isRelabelling_isSkeinTriple (P M Z P' M' Z' : Σ D : PD, D.Orientation)
    (h : IsSkeinTriple P M Z) (hP : IsRelabelling P P') (hM : IsRelabelling M M')
    (hZ : IsRelabelling Z Z') :
    T (-2) * jones P'.1 P'.2 - T 2 * jones M'.1 M'.2 = (T 1 - T (-1)) * jones Z'.1 Z'.2 := by
  have h1 : jones P.1 P.2 = jones P'.1 P'.2 := jonesAt_eq_of_isoCarrying _ hP
  have h2 : jones M.1 M.2 = jones M'.1 M'.2 := jonesAt_eq_of_isoCarrying _ hM
  have h3 : jones Z.1 Z.2 = jones Z'.1 Z'.2 := jonesAt_eq_of_isoCarrying _ hZ
  rw [← h1, ← h2, ← h3]
  exact isSkeinTriple_jones P M Z h

end Relabel

/-! ### Skein triples: the values that the skein relations compute

The sources find the Conway and Jones polynomials of two circles, of the two Hopf links and of
the trefoils from a skein relation and the value on the unknot, one skein triple at a time.  The
tests below repeat these computations for any function on oriented diagrams that is unchanged by
relabellings and oriented Reidemeister moves. -/

section Values

open LaurentPolynomial LinkPoly

/-- The values that the skein relation computes.  Let `V` assign a Laurent polynomial to every
oriented diagram, the same one to diagrams that differ by relabellings and oriented Reidemeister
moves.  If `t⁻¹ V(L₊) - t V(L₋) = (t ^ (1 / 2) - t ^ (-1 / 2)) V(L₀)` for every skein triple and
`V` is `1` on the round circle, then `V` is `-t ^ (1 / 2) - t ^ (-1 / 2)` on two circles,
`-t ^ (1 / 2) - t ^ (5 / 2)` on the Hopf link with positive crossings,
`-t ^ (-5 / 2) - t ^ (-1 / 2)` on the Hopf link with negative crossings, `t + t ^ 3 - t ^ 4` on
the right-handed trefoil and `-t ^ (-4) + t ^ (-3) + t ^ (-1)` on the left-handed trefoil; the
variable of the Laurent polynomials stands for `t ^ (1 / 2)`.  Each value comes from one skein
triple and the values found before. -/
theorem skein_values (V : (Σ D : PD, D.Orientation) → ℤ[T;T⁻¹])
    (hinv : ∀ X Y, OrientedReidemeisterEquivalent Set.univ X Y → V X = V Y)
    (hskein : ∀ P M Z, IsSkeinTriple P M Z →
      T (-2) * V P - T 2 * V M = (T 1 - T (-1)) * V Z)
    (hO : V ⟨unknot, unlinkOrientation 1 fun _ => true⟩ = 1) :
    (∀ dir, V ⟨unlink 2, unlinkOrientation 2 dir⟩ = -T 1 - T (-1)) ∧
      V ⟨hopf, hopfOrientation⟩ = -T 1 - T 5 ∧
      V ⟨hopf, hopfOrientationNeg⟩ = -T (-5) - T (-1) ∧
      V ⟨trefoilRight, trefoilRightOrientation⟩ = T 2 + T 6 - T 8 ∧
      V ⟨trefoilLeft, trefoilLeftOrientation⟩ = -T (-8) + T (-6) + T (-2) := by
  have hmove : ∀ {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
      {X Y : Σ D : PD, D.Orientation}, IsOrientedMove τ X Y → V X = V Y := fun {τ X Y} h =>
    hinv X Y (OrientedReidemeisterEquivalent.of_move (Set.mem_univ τ) (Or.inl h))
  have hiso : ∀ {X Y : Σ D : PD, D.Orientation}, IsoCarrying X.1 Y.1 X.2.out Y.2.out →
      V X = V Y := fun {X Y} h => hinv X Y (Relation.ReflTransGen.single (Or.inl h))
  -- the two ways of solving the relation
  have solveP : ∀ a b c : ℤ[T;T⁻¹], T (-2) * a - T 2 * b = (T 1 - T (-1)) * c →
      a = T 2 * (T 2 * b + (T 1 - T (-1)) * c) := by
    intro a b c h
    rw [← h, sub_eq_add_neg, add_comm (T (-2) * a), ← add_assoc, add_neg_cancel, zero_add,
      ← mul_assoc, ← T_add]
    simp
  have solveM : ∀ a b c : ℤ[T;T⁻¹], T (-2) * a - T 2 * b = (T 1 - T (-1)) * c →
      b = T (-2) * (T (-2) * a - (T 1 - T (-1)) * c) := by
    intro a b c h
    rw [← h, sub_sub_cancel, ← mul_assoc, ← T_add]
    simp
  have hne : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := by
    intro h0
    have h1 : (T 1 : ℤ[T;T⁻¹]) = T (-1) := sub_eq_zero.1 h0
    have h2 := congrArg LaurentPolynomial.degree h1
    rw [degree_T, degree_T] at h2
    exact absurd (WithBot.coe_injective h2) (by decide)
  -- the diagrams of the unknot with one crossing
  have hO' : ∀ dir, V ⟨unlink 1, unlinkOrientation 1 dir⟩ = 1 := fun dir =>
    (hiso (X := ⟨unlink 1, unlinkOrientation 1 dir⟩)
      (Y := ⟨unknot, unlinkOrientation 1 fun _ => true⟩)
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c => c.elim0, fun c => c.elim0,
        fun c => c.elim0⟩).trans hO
  have hk : V ⟨kink, kinkOrientation⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kink fun _ => true)).symm.trans (hO' _)
  have hkn : V ⟨kinkNeg, kinkNegOrientation⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kinkNeg fun _ => true)).symm.trans (hO' _)
  have hkc : V ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kinkChanged fun _ => true)).symm.trans (hO' _)
  -- two circles, from the triple of the kink
  have h2 : V ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ = -T 1 - T (-1) := by
    have h := hskein _ _ _ isSkeinTriple_kink
    rw [hk, hkc] at h
    apply mul_left_cancel₀ hne
    rw [← h]
    norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add,
      mul_one, neg_neg, T_zero]
    abel
  have hU : ∀ dir, V ⟨unlink 2, unlinkOrientation 2 dir⟩ = -T 1 - T (-1) := fun dir =>
    (hiso (X := ⟨unlink 2, unlinkOrientation 2 dir⟩)
      (Y := ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩)
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c => c.elim0, fun c => c.elim0,
        fun c => c.elim0⟩).trans h2
  -- the Hopf link with positive crossings
  have hH : V ⟨hopf, hopfOrientation⟩ = -T 1 - T 5 := by
    have h := solveP _ _ _ (hskein _ _ _ isSkeinTriple_hopf)
    rw [← hmove (isOrientedMove_unlink_hopfChanged fun _ => true), hU,
      ← hmove (isOrientedMove_unknot_hopfSmoothed fun _ => true), hO'] at h
    rw [h]
    norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add,
      mul_one, neg_neg, T_zero]
    abel
  -- the Hopf link with negative crossings
  have hHn : V ⟨hopf, hopfOrientationNeg⟩ = -T (-5) - T (-1) := by
    have h := solveM _ _ _ (hskein _ _ _ isSkeinTriple_hopfNeg)
    rw [← hmove (isOrientedMove_unlink_hopfNegChanged fun _ => true), hU,
      ← hmove (isOrientedMove_unknot_hopfNegSmoothed fun _ => true), hO'] at h
    rw [h]
    norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add,
      mul_one, neg_neg, T_zero]
    abel
  refine ⟨hU, hH, hHn, ?_, ?_⟩
  · -- the right-handed trefoil
    have h := solveP _ _ _ (hskein _ _ _ isSkeinTriple_trefoilRight)
    rw [← hmove isOrientedMove_kink_trefoilRightChanged, hk,
      hiso (X := ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩)
        (Y := ⟨hopf, hopfOrientation⟩) isoCarrying_trefoilRightSmoothed, hH] at h
    rw [h]
    norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add,
      mul_one, neg_neg, T_zero]
    abel
  · -- the left-handed trefoil
    have h := solveM _ _ _ (hskein _ _ _ isSkeinTriple_trefoilLeft)
    rw [← hmove isOrientedMove_kinkNeg_trefoilLeftChanged, hkn,
      hiso (X := ⟨(trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false,
        trefoilLeftSmoothed⟩) (Y := ⟨hopf, hopfOrientationNeg⟩)
        isoCarrying_trefoilLeftSmoothed, hHn] at h
    rw [h]
    norm_num only [one_mul, mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_neg, ← T_add,
      mul_one, neg_neg, T_zero]
    abel

/-- The Jones polynomial is such a `V`, so the skein relation gives its values: on the
left-handed trefoil, `-t ^ (-4) + t ^ (-3) + t ^ (-1)`. -/
theorem jones_trefoilLeft_of_skein :
    jones trefoilLeft trefoilLeftOrientation = -T (-8) + T (-6) + T (-2) :=
  (skein_values (fun X => jones X.1 X.2)
    (fun _ _ h => jones_eq_of_orientedReidemeisterEquivalent h)
    isSkeinTriple_jones
    (jones_of_crossingless_of_loops_eq_one _ _ rfl rfl)).2.2.2.2

/-- The values that the skein relation of the Conway polynomial computes.  Let `C` assign a
polynomial to every oriented diagram, the same one to diagrams that differ by relabellings and
oriented Reidemeister moves.  If `C(L₊) - C(L₋) = t C(L₀)` for every skein triple and `C` is `1`
on the round circle, then `C` is `0` on two circles, `t` on the Hopf link with positive
crossings, `-t` on the Hopf link with negative crossings and `1 + t ^ 2` on both trefoils. -/
theorem skein_values_conway (C : (Σ D : PD, D.Orientation) → Polynomial ℤ)
    (hinv : ∀ X Y, OrientedReidemeisterEquivalent Set.univ X Y → C X = C Y)
    (hskein : ∀ P M Z, IsSkeinTriple P M Z → C P - C M = Polynomial.X * C Z)
    (hO : C ⟨unknot, unlinkOrientation 1 fun _ => true⟩ = 1) :
    (∀ dir, C ⟨unlink 2, unlinkOrientation 2 dir⟩ = 0) ∧
      C ⟨hopf, hopfOrientation⟩ = Polynomial.X ∧
      C ⟨hopf, hopfOrientationNeg⟩ = -Polynomial.X ∧
      C ⟨trefoilRight, trefoilRightOrientation⟩ = 1 + Polynomial.X ^ 2 ∧
      C ⟨trefoilLeft, trefoilLeftOrientation⟩ = 1 + Polynomial.X ^ 2 := by
  have hmove : ∀ {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
      {X Y : Σ D : PD, D.Orientation}, IsOrientedMove τ X Y → C X = C Y := fun {τ X Y} h =>
    hinv X Y (OrientedReidemeisterEquivalent.of_move (Set.mem_univ τ) (Or.inl h))
  have hiso : ∀ {X Y : Σ D : PD, D.Orientation}, IsoCarrying X.1 Y.1 X.2.out Y.2.out →
      C X = C Y := fun {X Y} h => hinv X Y (Relation.ReflTransGen.single (Or.inl h))
  have hO' : ∀ dir, C ⟨unlink 1, unlinkOrientation 1 dir⟩ = 1 := fun dir =>
    (hiso (X := ⟨unlink 1, unlinkOrientation 1 dir⟩)
      (Y := ⟨unknot, unlinkOrientation 1 fun _ => true⟩)
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c => c.elim0, fun c => c.elim0,
        fun c => c.elim0⟩).trans hO
  have hk : C ⟨kink, kinkOrientation⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kink fun _ => true)).symm.trans (hO' _)
  have hkn : C ⟨kinkNeg, kinkNegOrientation⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kinkNeg fun _ => true)).symm.trans (hO' _)
  have hkc : C ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩ = 1 :=
    (hmove (isOrientedMove_unknot_kinkChanged fun _ => true)).symm.trans (hO' _)
  have h2 : C ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ = 0 := by
    have h := hskein _ _ _ isSkeinTriple_kink
    rw [hk, hkc, sub_self] at h
    exact (mul_eq_zero.1 h.symm).resolve_left Polynomial.X_ne_zero
  have hU : ∀ dir, C ⟨unlink 2, unlinkOrientation 2 dir⟩ = 0 := fun dir =>
    (hiso (X := ⟨unlink 2, unlinkOrientation 2 dir⟩)
      (Y := ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩)
      ⟨rfl, Equiv.refl _, fun _ => 0, fun c => c.elim0, fun c => c.elim0,
        fun c => c.elim0⟩).trans h2
  have hH : C ⟨hopf, hopfOrientation⟩ = Polynomial.X := by
    have h := hskein _ _ _ isSkeinTriple_hopf
    rw [← hmove (isOrientedMove_unlink_hopfChanged fun _ => true), hU,
      ← hmove (isOrientedMove_unknot_hopfSmoothed fun _ => true), hO', sub_zero, mul_one] at h
    exact h
  have hHn : C ⟨hopf, hopfOrientationNeg⟩ = -Polynomial.X := by
    have h := hskein _ _ _ isSkeinTriple_hopfNeg
    rw [← hmove (isOrientedMove_unlink_hopfNegChanged fun _ => true), hU,
      ← hmove (isOrientedMove_unknot_hopfNegSmoothed fun _ => true), hO', zero_sub, mul_one] at h
    exact neg_eq_iff_eq_neg.1 h
  refine ⟨hU, hH, hHn, ?_, ?_⟩
  · have h := hskein _ _ _ isSkeinTriple_trefoilRight
    rw [← hmove isOrientedMove_kink_trefoilRightChanged, hk,
      hiso (X := ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩)
        (Y := ⟨hopf, hopfOrientation⟩) isoCarrying_trefoilRightSmoothed, hH] at h
    linear_combination h
  · have h := hskein _ _ _ isSkeinTriple_trefoilLeft
    rw [← hmove isOrientedMove_kinkNeg_trefoilLeftChanged, hkn,
      hiso (X := ⟨(trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false,
        trefoilLeftSmoothed⟩) (Y := ⟨hopf, hopfOrientationNeg⟩)
        isoCarrying_trefoilLeftSmoothed, hHn] at h
    linear_combination -h

end Values

end SkeinSanity

end PD

end Diagram
