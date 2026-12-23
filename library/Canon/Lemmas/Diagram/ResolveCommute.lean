/-
Surgery on combinatorial link diagrams: smoothing and changing different crossings commute.
-/
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.ResolveOriented
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.MoveCircles

/-!
# Smoothings and crossing changes at different crossings commute

The skein relations of the link polynomials are applied to the crossings of a diagram one after
the other.  This file shows that the order does not matter: smoothing or changing one crossing
and smoothing or changing another give the same code in either order.

## Main results

* `Diagram.detach_detach_comm`: two disjoint pairs can be cut out of a pairing in either order.
* `Diagram.PD.resolve_crossingChange_of_ne`: changing the crossing `c'` and then smoothing the
  crossing `c` gives the smoothing of the diagram at `c` with the crossing coming from `c'`
  changed.
* `Diagram.PD.resolve_resolve_comm`: smoothing the crossing `c` and then the crossing coming from
  `c'` gives the same code as smoothing `c'` and then the crossing coming from `c`.
* `Diagram.PD.IsIsoVia.of_numCircles_eq`: a relabelling of arcs and labels under which one state
  keeps its number of circles is a relabelling of codes.
* `Diagram.PD.crossingChange_comm`, `Diagram.PD.crossingChange_crossingChange_self`: crossing
  changes commute, and a crossing changed twice is the crossing.
* `Diagram.PD.resolve_addLoop`, `Diagram.PD.crossingChange_addLoop`: adding a circle without
  crossings commutes with smoothing and with changing a crossing.
* `Diagram.PD.IsIsoVia.resolve`, `Diagram.PD.Iso.resolve`: a relabelling of two diagrams induces a
  relabelling of their smoothings at corresponding crossings.
-/

namespace Diagram

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- The values of a pairing with the pair `a`, `b` cut out: `a` and `b` are partners, a point
whose partner was `a` or `b` is joined to the former partner of the other one, and every other
point keeps its partner. -/
theorem detach_apply_eq_ite (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {a b : α}
    (hab : a ≠ b) (x : α) :
    detach e a b x = if x = a then b else if x = b then a else if e x = a then e b
      else if e x = b then e a else e x := by
  by_cases h1 : x = a
  · rw [if_pos h1, h1]
    exact detach_left he hne hab
  · rw [if_neg h1]
    by_cases h2 : x = b
    · rw [if_pos h2, h2]
      exact detach_right hne hab
    · rw [if_neg h2]
      by_cases h3 : e x = a
      · rw [if_pos h3]
        have hx : x = e a := by rw [← h3, he]
        rw [hx]
        exact detach_partner he hne hab
      · rw [if_neg h3]
        by_cases h4 : e x = b
        · rw [if_pos h4]
          have hx : x = e b := by rw [← h4, he]
          rw [hx, ← detach_partner he hne hab, detach_detach he]
        · rw [if_neg h4]
          exact detach_of_apply_ne he h1 h2 h3 h4

/-- Two disjoint pairs can be cut out of a pairing in either order. -/
theorem detach_detach_comm (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {a b a' b' : α}
    (hab : a ≠ b) (ha'b' : a' ≠ b') (haa' : a ≠ a') (hab' : a ≠ b') (hba' : b ≠ a')
    (hbb' : b ≠ b') :
    detach (detach e a b) a' b' = detach (detach e a' b') a b := by
  have he1 := detach_involutive he a b
  have hne1 := detach_ne hne a b
  have he2 := detach_involutive he a' b'
  have hne2 := detach_ne hne a' b'
  funext x
  rw [detach_apply_eq_ite he1 hne1 ha'b', detach_apply_eq_ite he2 hne2 hab]
  simp only [detach_apply_eq_ite he hne hab, detach_apply_eq_ite he hne ha'b']
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  grind

end Detach

namespace PD

/-- A crossing other than `c` is the `x`-th of them exactly when `x` is its position. -/
theorem skip_eq_iff_eq_unskip {n : ℕ} (c j : Fin n) (h : j ≠ c) (x : Fin (n - 1)) :
    skip c x = j ↔ x = unskip c j h := by
  constructor
  · intro hx
    subst hx
    exact (unskip_skip c x).symm
  · intro hx
    rw [hx, skip_unskip]

/-- The position of a crossing among the crossings other than `c` only depends on the crossing. -/
theorem unskip_congr {n : ℕ} (c : Fin n) {p q : Fin n} (hp : p ≠ c) (hq : q ≠ c) (h : p = q) :
    unskip c p hp = unskip c q hq := by
  subst h
  rfl

/-- The crossings other than two crossings `c` and `c'`, in increasing order, are listed in the
same way by removing `c` first and by removing `c'` first. -/
theorem skip_skip_comm {n : ℕ} (c c' : Fin n) (h : c ≠ c') (x : Fin (n - 1 - 1)) :
    skip c (skip (unskip c c' h.symm) x) = skip c' (skip (unskip c' c h) x) := by
  have h' := Fin.val_ne_of_ne h
  apply Fin.ext
  simp only [skip_val, unskip_val]
  split_ifs <;> omega

variable (D : PD)

/-- Changing a crossing does not change the smoothings of the other crossings. -/
theorem smooth_const_crossingChange_of_ne {c c' : D.Crossing} (h : c' ≠ c) (b : Bool)
    (i : ZMod 4) :
    (D.crossingChange c').smooth (fun _ => b) (c, i) = D.smooth (fun _ => b) (c, i) := by
  show (if (if c = c' then !D.isOver (c, i) else D.isOver (c, i)) = b then _ else _) = _
  rw [if_neg (Ne.symm h)]
  rfl

/-- Changing a crossing does not change the arcs of the smoothings of another crossing. -/
theorem resolveEdge_crossingChange_of_ne {c c' : D.Crossing} (h : c' ≠ c) (b : Bool) :
    (D.crossingChange c').resolveEdge c b = D.resolveEdge c b := by
  rw [(D.crossingChange c').resolveEdge_eq_detach c b, D.resolveEdge_eq_detach c b,
    D.smooth_const_crossingChange_of_ne h b 0, D.smooth_const_crossingChange_of_ne h b 2]
  rfl

/-- Changing a crossing does not change the number of circles closed up by a smoothing of another
crossing. -/
theorem resolveLoops_crossingChange_of_ne {c c' : D.Crossing} (h : c' ≠ c) (b : Bool) :
    (D.crossingChange c').resolveLoops c b = D.resolveLoops c b := by
  rw [(D.crossingChange c').resolveLoops_eq_detach c b, D.resolveLoops_eq_detach c b,
    D.smooth_const_crossingChange_of_ne h b 0, D.smooth_const_crossingChange_of_ne h b 2]
  rfl

/-- **Changing one crossing and smoothing another commute.**  Smoothing the crossing `c` of the
diagram with the crossing `c'` changed gives the smoothing of `D` at `c` with the crossing coming
from `c'` changed. -/
theorem resolve_crossingChange_of_ne {c c' : D.Crossing} (h : c' ≠ c) (b : Bool) :
    (D.crossingChange c').resolve c b = (D.resolve c b).crossingChange (unskip c c' h) := by
  refine mk_eq_mk ?_ ?_ ?_ _ _ _ _ _ _
  · funext (x : Fin (D.numCrossings - 1) × ZMod 4)
    have hx : (D.crossingChange c').resolveEdge c b (skip c x.1, x.2) =
        D.resolveEdge c b (skip c x.1, x.2) :=
      congrFun (D.resolveEdge_crossingChange_of_ne h b) _
    have h1 : ((D.crossingChange c').resolveEdge c b (skip c x.1, x.2)).1 =
        (D.resolveEdge c b (skip c x.1, x.2)).1 := congrArg Prod.fst hx
    have h2 : ((D.crossingChange c').resolveEdge c b (skip c x.1, x.2)).2 =
        (D.resolveEdge c b (skip c x.1, x.2)).2 := congrArg Prod.snd hx
    exact Prod.ext (unskip_congr c ((D.crossingChange c').resolveEdge_fst_ne c b _ (skip_ne c x.1))
      (D.resolveEdge_fst_ne c b _ (skip_ne c x.1)) h1) h2
  · funext (x : Fin (D.numCrossings - 1) × ZMod 4)
    show (if skip c x.1 = c' then !D.isOver (skip c x.1, x.2) else D.isOver (skip c x.1, x.2)) =
      if x.1 = unskip c c' h then !D.isOver (skip c x.1, x.2) else D.isOver (skip c x.1, x.2)
    by_cases hx : x.1 = unskip c c' h
    · rw [if_pos hx, if_pos ((skip_eq_iff_eq_unskip c c' h x.1).2 hx)]
    · rw [if_neg hx, if_neg fun h' => hx ((skip_eq_iff_eq_unskip c c' h x.1).1 h')]
  · show D.loops + (D.crossingChange c').resolveLoops c b = D.loops + D.resolveLoops c b
    rw [D.resolveLoops_crossingChange_of_ne h b]

/-- A relabelling of the arcs and of the labels of two codes under which some state and its
pull-back have the same number of circles is a relabelling of the codes: the numbers of
components without crossings then agree. -/
theorem IsIsoVia.of_numCircles_eq {D D' : PD} {e : D.Crossing ≃ D'.Crossing}
    {r : D.Crossing → ZMod 4}
    (hedge : ∀ c i, D'.edge (e c, i + r c) =
      (e (D.edge (c, i)).1, (D.edge (c, i)).2 + r (D.edge (c, i)).1))
    (hover : ∀ c i, D'.isOver (e c, i + r c) = D.isOver (c, i)) (s : D'.State)
    (hs : D.numCircles (fun c => s (e c)) = D'.numCircles s) : D.IsIsoVia D' e r := by
  refine ⟨?_, hedge, hover⟩
  have h₀ : IsIsoVia { D with loops := 0 } { D' with loops := 0 } e r := ⟨rfl, hedge, hover⟩
  have h1 := h₀.numCircles_eq s
  have e1 : D.numCircles (fun c => s (e c)) =
      PD.numCircles { D with loops := 0 } (fun c => s (e c)) + D.loops := rfl
  have e2 : D'.numCircles s = PD.numCircles { D' with loops := 0 } s + D'.loops := rfl
  omega

/-- The arcs of a diagram after the arcs of smoothings of two different crossings are cut out do
not depend on the order of the two crossings. -/
theorem detach_smooth_comm {E : D.Dart → D.Dart} (hE : Function.Involutive E)
    (hne : ∀ d, E d ≠ d) {c c' : D.Crossing} (h : c ≠ c') (s s' : D.State) :
    detach (detach (detach (detach E (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)))
        (c', 0) (D.smooth s' (c', 0))) (c', 2) (D.smooth s' (c', 2)) =
      detach (detach (detach (detach E (c', 0) (D.smooth s' (c', 0))) (c', 2)
        (D.smooth s' (c', 2))) (c, 0) (D.smooth s (c, 0))) (c, 2) (D.smooth s (c, 2)) := by
  have hx : ∀ x y : D.Dart, x.1 = c → y.1 = c' → x ≠ y := fun x y hx hy hxy =>
    h (hx.symm.trans ((congrArg Prod.fst hxy).trans hy))
  obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne s c
  obtain ⟨n1', -, -, -, -, n6'⟩ := D.smooth_zero_two_ne s' c'
  have f0 := D.smooth_fst s (c, 0)
  have f2 := D.smooth_fst s (c, 2)
  have f0' := D.smooth_fst s' (c', 0)
  have f2' := D.smooth_fst s' (c', 2)
  have i1 := detach_involutive hE (c, 0) (D.smooth s (c, 0))
  have m1 := detach_ne hne (c, 0) (D.smooth s (c, 0))
  have i1' := detach_involutive hE (c', 0) (D.smooth s' (c', 0))
  have m1' := detach_ne hne (c', 0) (D.smooth s' (c', 0))
  have i2 := detach_involutive i1' (c, 0) (D.smooth s (c, 0))
  have m2 := detach_ne m1' (c, 0) (D.smooth s (c, 0))
  rw [detach_detach_comm i1 m1 n6 n1' (hx _ _ rfl rfl) (hx _ _ rfl f0') (hx _ _ f2 rfl)
      (hx _ _ f2 f0'),
    detach_detach_comm hE hne n1 n1' (hx _ _ rfl rfl) (hx _ _ rfl f0') (hx _ _ f0 rfl)
      (hx _ _ f0 f0'),
    detach_detach_comm i2 m2 n6 n6' (hx _ _ rfl rfl) (hx _ _ rfl f2') (hx _ _ f2 rfl)
      (hx _ _ f2 f2'),
    detach_detach_comm i1' m1' n1 n6' (hx _ _ rfl rfl) (hx _ _ rfl f2') (hx _ _ f0 rfl)
      (hx _ _ f0 f2')]

variable (c : D.Crossing) (b : Bool)

/-- The arcs of the smoothing `D.resolve c b` with two pairs of darts cut out are, in terms of the
darts of `D`, the arcs of `D` joined through the smoothing of `c` with the corresponding pairs
cut out. -/
theorem resolveDart_detach_detach (p q p' q' y : (D.resolve c b).Dart) :
    D.resolveDart c b (detach (detach (D.resolve c b).edge p q) p' q' y) =
      detach (detach (D.resolveEdge c b) (D.resolveDart c b p) (D.resolveDart c b q))
        (D.resolveDart c b p') (D.resolveDart c b q') (D.resolveDart c b y) :=
  (detach_map (D.resolveDart_injective c b)
    (fun x => detach_map (D.resolveDart_injective c b)
      (fun x => (D.resolveDart_edge c b x).symm) p q x) p' q' y).symm

/-- The arcs of a diagram with two different crossings smoothed one after the other, in terms of
the darts of the diagram: the arcs of the diagram with the two arcs of each smoothing cut out. -/
theorem resolveDart_resolveDart_edge {c' : D.Crossing} (h : c' ≠ c) (b' : Bool)
    (x : ((D.resolve c b).resolve (unskip c c' h) b').Dart) :
    D.resolveDart c b ((D.resolve c b).resolveDart (unskip c c' h) b'
        (((D.resolve c b).resolve (unskip c c' h) b').edge x)) =
      detach (detach (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2))) (c', 0) (D.smooth (fun _ => b') (c', 0))) (c', 2)
        (D.smooth (fun _ => b') (c', 2))
        (D.resolveDart c b ((D.resolve c b).resolveDart (unskip c c' h) b' x)) := by
  have hk : ∀ i : ZMod 4, D.resolveDart c b ((unskip c c' h, i) : (D.resolve c b).Dart) =
      (c', i) := fun i => Prod.ext (skip_unskip c c' h) rfl
  have hs : ∀ i : ZMod 4, D.resolveDart c b ((D.resolve c b).smooth (fun _ => b')
      (unskip c c' h, i)) = D.smooth (fun _ => b') (c', i) := fun i =>
    (D.resolveDart_smooth c b (fun _ => b') (unskip c c' h, i)).trans
      (congrArg (D.smooth fun _ => b') (hk i))
  rw [(D.resolve c b).resolveDart_edge (unskip c c' h) b',
    (D.resolve c b).resolveEdge_eq_detach (unskip c c' h) b', D.resolveDart_detach_detach c b,
    hk 0, hk 2, hs 0, hs 2, D.resolveEdge_eq_detach c b]

/-- **Smoothings of different crossings commute.**  Smoothing the crossing `c` and then the
crossing coming from `c'` gives the same code as smoothing `c'` and then the crossing coming
from `c`. -/
theorem resolve_resolve_comm {c c' : D.Crossing} (h : c ≠ c') (b b' : Bool) :
    (D.resolve c b).resolve (unskip c c' h.symm) b' =
      (D.resolve c' b').resolve (unskip c' c h) b := by
  have hG : ∀ x : Fin (D.numCrossings - 1 - 1) × ZMod 4,
      D.resolveDart c b ((D.resolve c b).resolveDart (unskip c c' h.symm) b' x) =
        D.resolveDart c' b' ((D.resolve c' b').resolveDart (unskip c' c h) b x) := fun x =>
    Prod.ext (skip_skip_comm c c' h x.1) rfl
  have hE : ((D.resolve c b).resolve (unskip c c' h.symm) b').edge =
      ((D.resolve c' b').resolve (unskip c' c h) b).edge := by
    funext x
    apply (D.resolve c b).resolveDart_injective (unskip c c' h.symm) b'
    apply D.resolveDart_injective c b
    exact (D.resolveDart_resolveDart_edge c b h.symm b' x).trans
      ((congrFun (D.detach_smooth_comm D.edge_edge D.edge_ne h (fun _ => b) (fun _ => b')) _).trans
        ((congrArg _ (hG x)).trans
          ((D.resolveDart_resolveDart_edge c' b' h b x).symm.trans (hG _).symm)))
  have hO : ((D.resolve c b).resolve (unskip c c' h.symm) b').isOver =
      ((D.resolve c' b').resolve (unskip c' c h) b).isOver :=
    funext fun x => congrArg D.isOver (hG x)
  have hL : ((D.resolve c b).resolve (unskip c c' h.symm) b').loops =
      ((D.resolve c' b').resolve (unskip c' c h) b).loops := by
    obtain ⟨s, hc, hc'⟩ : ∃ s : D.State, s c = b ∧ s c' = b' :=
      ⟨fun x => if x = c then b else b', if_pos rfl, if_neg h.symm⟩
    have h1 : ((D.resolve c b).resolve (unskip c c' h.symm) b').numCircles
        (fun x => s (skip c (skip (unskip c c' h.symm) x))) = D.numCircles s :=
      ((D.resolve c b).numCircles_resolve_of_eq (unskip c c' h.symm) b' (fun x => s (skip c x))
        ((congrArg s (skip_unskip c c' h.symm)).trans hc')).trans
        (D.numCircles_resolve_of_eq c b s hc)
    have h2 : ((D.resolve c' b').resolve (unskip c' c h) b).numCircles
        (fun x => s (skip c' (skip (unskip c' c h) x))) = D.numCircles s :=
      ((D.resolve c' b').numCircles_resolve_of_eq (unskip c' c h) b (fun x => s (skip c' x))
        ((congrArg s (skip_unskip c' c h)).trans hc)).trans
        (D.numCircles_resolve_of_eq c' b' s hc')
    have hst : (fun x => s (skip c (skip (unskip c c' h.symm) x))) =
        fun x => s (skip c' (skip (unskip c' c h) x)) :=
      funext fun x => congrArg s (skip_skip_comm c c' h x)
    have h1' : ((D.resolve c b).resolve (unskip c c' h.symm) b').numCircles
        (fun x => s (skip c' (skip (unskip c' c h) x))) = D.numCircles s :=
      (congrArg ((D.resolve c b).resolve (unskip c c' h.symm) b').numCircles hst).symm.trans h1
    have hiso : ((D.resolve c b).resolve (unskip c c' h.symm) b').IsIsoVia
        ((D.resolve c' b').resolve (unskip c' c h) b) (Equiv.refl _) fun _ => 0 := by
      refine IsIsoVia.of_numCircles_eq (fun x i => ?_) (fun x i => ?_)
        (fun x => s (skip c' (skip (unskip c' c h) x))) (h1'.trans h2.symm)
      · rw [add_zero, add_zero]
        exact (congrFun hE (x, i)).symm
      · rw [add_zero]
        exact (congrFun hO (x, i)).symm
    exact hiso.loops_eq
  exact mk_eq_mk hE hO hL _ _ _ _ _ _

/-- Changing a crossing twice gives back the diagram. -/
theorem crossingChange_crossingChange_self (c : D.Crossing) :
    (D.crossingChange c).crossingChange c = D := by
  refine mk_eq_mk rfl ?_ rfl _ _ _ _ _ _
  funext (d : D.Dart)
  show (if d.1 = c then !(if d.1 = c then !D.isOver d else D.isOver d)
    else if d.1 = c then !D.isOver d else D.isOver d) = D.isOver d
  by_cases hd : d.1 = c
  · rw [if_pos hd, if_pos hd, Bool.not_not]
  · rw [if_neg hd, if_neg hd]

/-- Two crossings can be changed in either order. -/
theorem crossingChange_comm (c c' : D.Crossing) :
    (D.crossingChange c).crossingChange c' = (D.crossingChange c').crossingChange c := by
  refine mk_eq_mk rfl ?_ rfl _ _ _ _ _ _
  funext (d : D.Dart)
  show (if d.1 = c' then !(if d.1 = c then !D.isOver d else D.isOver d)
    else if d.1 = c then !D.isOver d else D.isOver d) =
    if d.1 = c then !(if d.1 = c' then !D.isOver d else D.isOver d)
    else if d.1 = c' then !D.isOver d else D.isOver d
  split_ifs <;> rfl

/-- Changing a crossing and adding a circle without crossings commute. -/
theorem crossingChange_addLoop (c : D.Crossing) :
    D.addLoop.crossingChange c = (D.crossingChange c).addLoop :=
  rfl

/-- Smoothing a crossing and adding a circle without crossings commute. -/
theorem resolve_addLoop (c : D.Crossing) (b : Bool) :
    D.addLoop.resolve c b = (D.resolve c b).addLoop :=
  mk_eq_mk rfl rfl (Nat.add_right_comm D.loops 1 (D.resolveLoops c b)) _ _ _ _ _ _

/-- A relabelling of two diagrams is a relabelling of the diagrams with a circle without crossings
added to each. -/
theorem IsIsoVia.addLoop {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) : D.addLoop.IsIsoVia D'.addLoop e r :=
  ⟨congrArg (· + 1) h.1, h.2.1, h.2.2⟩

/-- The bijection between the crossings other than `c` and the crossings other than `e c` given
by a bijection `e` of the crossings, each family being listed in increasing order. -/
def skipEquiv {n m : ℕ} (e : Fin n ≃ Fin m) (c : Fin n) : Fin (n - 1) ≃ Fin (m - 1) where
  toFun x := unskip (e c) (e (skip c x)) fun hx => skip_ne c x (e.injective hx)
  invFun y := unskip c (e.symm (skip (e c) y)) fun hy =>
    skip_ne (e c) y ((e.apply_symm_apply _).symm.trans (congrArg e hy))
  left_inv x := by
    apply skip_injective c
    rw [skip_unskip, skip_unskip, e.symm_apply_apply]
  right_inv y := by
    apply skip_injective (e c)
    rw [skip_unskip, skip_unskip, e.apply_symm_apply]

/-- The crossing listed at the place `skipEquiv e c x` among those other than `e c` is the image
under `e` of the crossing listed at the place `x` among those other than `c`. -/
theorem skip_skipEquiv {n m : ℕ} (e : Fin n ≃ Fin m) (c : Fin n) (x : Fin (n - 1)) :
    skip (e c) (skipEquiv e c x) = e (skip c x) :=
  skip_unskip (e c) (e (skip c x)) fun hx => skip_ne c x (e.injective hx)

namespace IsIsoVia

variable {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}

/-- A relabelling carries the arcs of a smoothing of a crossing to the arcs of the same smoothing
of the corresponding crossing. -/
theorem resolveEdge_dartEquiv (h : D.IsIsoVia D' e r) (c : D.Crossing) (b : Bool) (d : D.Dart) :
    D'.resolveEdge (e c) b (h.dartEquiv d) = h.dartEquiv (D.resolveEdge c b d) := by
  have hs : ∀ d, D'.smooth (fun _ => b) (h.dartEquiv d) = h.dartEquiv (D.smooth (fun _ => b) d) :=
    fun d => h.smooth_dartEquiv (fun _ => b) d
  have hfst : ∀ d : D.Dart, (h.dartEquiv d).1 = e c ↔ d.1 = c := fun d => e.apply_eq_iff_eq
  unfold resolveEdge
  simp only [ne_eq, h.edge_dartEquiv, hs, hfst]
  split_ifs <;> rfl

/-- **Relabelling and smoothing.**  A relabelling of two diagrams induces a relabelling of their
smoothings at corresponding crossings. -/
theorem resolve (h : D.IsIsoVia D' e r) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).IsIsoVia (D'.resolve (e c) b) (skipEquiv e c) fun x => r (skip c x) := by
  refine of_numCircles_eq (fun x i => ?_) (fun x i => ?_) (fun _ => b) ?_
  · apply D'.resolveDart_injective (e c) b
    have e1 : D'.resolveDart (e c) b (skipEquiv e c x, i + r (skip c x)) =
        h.dartEquiv (D.resolveDart c b (x, i)) := Prod.ext (skip_skipEquiv e c x) rfl
    have e2 : ∀ y : (D.resolve c b).Dart,
        D'.resolveDart (e c) b (skipEquiv e c y.1, y.2 + r (skip c y.1)) =
          h.dartEquiv (D.resolveDart c b y) := fun y => Prod.ext (skip_skipEquiv e c y.1) rfl
    exact (D'.resolveDart_edge (e c) b _).trans ((congrArg _ e1).trans
      ((h.resolveEdge_dartEquiv c b _).trans ((congrArg h.dartEquiv
        (D.resolveDart_edge c b (x, i)).symm).trans (e2 _).symm)))
  · exact (congrArg (fun j => D'.isOver (j, i + r (skip c x))) (skip_skipEquiv e c x)).trans
      (h.2.2 (skip c x) i)
  · exact ((D.numCircles_resolve_of_eq c b (fun _ => b) rfl).trans
      (h.numCircles_eq fun _ => b)).trans
      (D'.numCircles_resolve_of_eq (e c) b (fun _ => b) rfl).symm

end IsIsoVia

/-- The smoothings of a diagram and of a relabelling of it, at corresponding crossings, are
relabellings of each other. -/
theorem Iso.resolve {D D' : PD} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) (c : D.Crossing) (b : Bool) :
    (D.resolve c b).Iso (D'.resolve (e c) b) :=
  (iso_iff _ _).2 ⟨_, _, h.resolve c b⟩

end PD

end Diagram
