import Canon.Diagram.Resolve
import Canon.Lemmas.Perm.InvolutionPair
import Canon.Lemmas.Diagram.CircleCount

/-!
# Circles of a state before and after one crossing is smoothed

Let `D` be a diagram code, `c` a crossing and `s` a state of `D`.  The diagram
`D.resolve c (s c)`, in which `c` is replaced by the smoothing that `s` prescribes, has a state
`t`, the restriction of `s` to the other crossings.  This file compares the circles of `(D, s)`
with those of `(D.resolve c (s c), t)`, in terms of the relation "two darts lie on one circle".

## Main results

* `Diagram.linked_detach_iff`: cutting a pair `x`, `a x` out of a pairing `e` does not change
  which points outside the pair are joined by `e` and `a`; the pair itself becomes a whole class
  (`Diagram.linked_detach_left_iff`).
* `Diagram.PD.circleRel_resolve_iff`: two darts of the smoothed diagram lie on one circle of the
  restricted state if and only if the darts of `D` they come from lie on one circle of `s`.
* `Diagram.PD.linked_zero_iff_of_edge`, `Diagram.PD.not_linked_two_of_detach`,
  `Diagram.PD.exists_linked_two`, `Diagram.PD.exists_linked_zero`: the circles of `s` through
  the darts at `c` that meet no other crossing are exactly those counted by
  `Diagram.PD.resolveLoops`.
-/

namespace Diagram

variable {X : Type*}

/-- Two points are joined by the maps `e` and `a`: one is reached from the other by applying `e`
and `a` and going backwards along them.  For two involutions these are the points on one closed
curve traced by walking alternately along `e` and `a`. -/
def Linked (e a : X → X) : X → X → Prop :=
  Relation.EqvGen fun x y => y = e x ∨ y = a x

theorem Linked.refl (e a : X → X) (x : X) : Linked e a x x :=
  Relation.EqvGen.refl x

theorem Linked.symm {e a : X → X} {x y : X} (h : Linked e a x y) : Linked e a y x :=
  Relation.EqvGen.symm _ _ h

theorem Linked.trans {e a : X → X} {x y z : X} (h : Linked e a x y) (h' : Linked e a y z) :
    Linked e a x z :=
  Relation.EqvGen.trans _ _ _ h h'

theorem linked_left (e a : X → X) (x : X) : Linked e a x (e x) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem linked_right (e a : X → X) (x : X) : Linked e a x (a x) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- A relation that is an equivalence and contains `x ~ e x` and `x ~ a x` contains `Linked`. -/
theorem Linked.rec_on {e a : X → X} {r : X → X → Prop} (hr : Equivalence r)
    (he : ∀ x, r x (e x)) (ha : ∀ x, r x (a x)) {x y : X} (h : Linked e a x y) : r x y := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact he x
    · exact ha x
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih ih' => exact hr.trans ih ih'

/-- A map that carries `e` to `e'` and `a` to `a'` carries joined points to joined points. -/
theorem Linked.map {Y : Type*} {e a : X → X} {e' a' : Y → Y} (f : X → Y)
    (he : ∀ x, f (e x) = e' (f x)) (ha : ∀ x, f (a x) = a' (f x)) {x y : X}
    (h : Linked e a x y) : Linked e' a' (f x) (f y) := by
  refine Linked.rec_on (r := fun x y => Linked e' a' (f x) (f y))
    ⟨fun x => Linked.refl _ _ _, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ h
  · intro x
    rw [he]
    exact linked_left _ _ _
  · intro x
    rw [ha]
    exact linked_right _ _ _

/-- For two involutive permutations, `Linked` is the relation of lying on one circle. -/
theorem circleRel_iff_linked {e a : Equiv.Perm X} (he : ∀ d, e (e d) = d)
    (ha : ∀ d, a (a d) = d) (x y : X) :
    InvolutionPair.CircleRel e a x y ↔ Linked (⇑e) (⇑a) x y :=
  InvolutionPair.circleRel_iff_eqvGen he ha x y

section Detach

variable [DecidableEq X] {e a : X → X}

/-- The pairing `detach e x y` is `e` when `e` already pairs `x` with `y`. -/
theorem detach_eq_self_of_apply_eq {x y : X} (h : e y = x) : detach e x y = e := by
  funext d
  simp only [detach, h, Equiv.swap_self, Equiv.refl_apply]

/-- The former partners of `x` and `y` are paired by `detach e x y`. -/
theorem detach_apply_apply_left (he : Function.Involutive e) (hne : ∀ d, e d ≠ d) {x y : X}
    (hxy : x ≠ y) : detach e x y (e x) = e y := by
  have h1 : e x ≠ x := hne x
  have h2 : e x ≠ e y := fun h' => hxy (he.injective h')
  simp only [detach]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, he, Equiv.swap_apply_left]

/-- Cutting the pair `x`, `a x` out of the pairing `e` joins no points that `e` and `a` did not
join. -/
theorem Linked.of_detach (x : X) {u v : X} (h : Linked (detach e x (a x)) a u v) :
    Linked e a u v := by
  have hsw : ∀ w, Linked e a w (Equiv.swap x (e (a x)) w) := by
    intro w
    by_cases h1 : w = x
    · rw [h1, Equiv.swap_apply_left]
      exact (linked_right e a x).trans (linked_left e a (a x))
    · by_cases h2 : w = e (a x)
      · rw [h2, Equiv.swap_apply_right]
        exact ((linked_left e a (a x)).symm).trans (linked_right e a x).symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact Linked.refl _ _ _
  refine Linked.rec_on (r := Linked e a) ⟨fun x => Linked.refl _ _ _, fun h => h.symm,
    fun h h' => h.trans h'⟩ ?_ (linked_right e a) h
  intro w
  exact ((hsw w).trans (linked_left e a _)).trans (hsw _)

/-- After the pair `x`, `a x` has been cut out of the pairing `e`, the two points of the pair are
joined to each other only. -/
theorem linked_detach_left_iff (he : Function.Involutive e) (hne : ∀ d, e d ≠ d)
    (ha : Function.Involutive a) {x : X} (hx : x ≠ a x) (u : X) :
    Linked (detach e x (a x)) a x u ↔ u = x ∨ u = a x := by
  have e1 : detach e x (a x) x = a x := detach_left he hne hx
  have e2 : detach e x (a x) (a x) = x := detach_right hne hx
  have hinv := detach_involutive he x (a x)
  constructor
  · intro h
    have key : ∀ {p q : X}, Linked (detach e x (a x)) a p q →
        ((p = x ∨ p = a x) ↔ (q = x ∨ q = a x)) := by
      intro p q hpq
      refine Linked.rec_on (r := fun p q => (p = x ∨ p = a x) ↔ (q = x ∨ q = a x))
        ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ hpq
      · intro p
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr e1
          · exact Or.inl e2
        · rintro (h | h)
          · refine Or.inr ?_
            rw [← hinv p, h, e1]
          · refine Or.inl ?_
            rw [← hinv p, h, e2]
      · intro p
        constructor
        · rintro (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (ha _)
        · rintro (h | h)
          · refine Or.inr ?_
            rw [← ha p, h]
          · exact Or.inl (ha.injective h)
    exact (key h).1 (Or.inl rfl)
  · rintro (rfl | rfl)
    · exact Linked.refl _ _ _
    · exact linked_right _ _ _

/-- Cutting the pair `x`, `a x` out of the pairing `e` does not change which points outside the
pair are joined. -/
theorem linked_detach_iff (he : Function.Involutive e) (hne : ∀ d, e d ≠ d)
    (ha : Function.Involutive a) {x : X} (hx : x ≠ a x) {u v : X} (hu : u ≠ x) (hu' : u ≠ a x)
    (hv : v ≠ x) (hv' : v ≠ a x) :
    Linked (detach e x (a x)) a u v ↔ Linked e a u v := by
  refine ⟨Linked.of_detach x, fun h => ?_⟩
  have e1 : detach e x (a x) x = a x := detach_left he hne hx
  have e2 : detach e x (a x) (a x) = x := detach_right hne hx
  -- the retraction onto the complement of the pair
  let f : X → X := fun w => if w = x then e x else if w = a x then e (a x) else w
  have fx : f x = e x := if_pos rfl
  have fy : f (a x) = e (a x) := by
    change (if a x = x then e x else if a x = a x then e (a x) else a x) = _
    rw [if_neg (Ne.symm hx), if_pos rfl]
  have fo : ∀ w, w ≠ x → w ≠ a x → f w = w := fun w h1 h2 => by
    change (if w = x then e x else if w = a x then e (a x) else w) = _
    rw [if_neg h1, if_neg h2]
  have key : Linked (detach e x (a x)) a (f u) (f v) := by
    refine Linked.rec_on (r := fun p q => Linked (detach e x (a x)) a (f p) (f q))
      ⟨fun _ => Linked.refl _ _ _, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ ?_ h
    · intro p
      by_cases hxy : e x = a x
      · -- `e` already pairs `x` with `a x`
        have hyx : e (a x) = x := by rw [← hxy, he]
        have hdet : detach e x (a x) = e := detach_eq_self_of_apply_eq hyx
        by_cases h1 : p = x
        · rw [h1, fx, hxy, fy, hyx]
          exact (linked_right _ _ x).symm
        · by_cases h2 : p = a x
          · rw [h2, fy, hyx, fx, hxy]
            exact linked_right _ _ x
          · have h3 : e p ≠ x := fun h' => h2 (by rw [← he p, h', hxy])
            have h4 : e p ≠ a x := fun h' => h1 (by rw [← he p, h', hyx])
            rw [fo p h1 h2, fo (e p) h3 h4, ← congrFun hdet p]
            exact linked_left _ _ p
      · have hyx : e (a x) ≠ x := fun h' => hxy ((congrArg e h').symm.trans (he (a x)))
        by_cases h1 : p = x
        · rw [h1, fx, fo (e x) (hne x) hxy]
          exact Linked.refl _ _ _
        · by_cases h2 : p = a x
          · rw [h2, fy, fo (e (a x)) hyx (hne _)]
            exact Linked.refl _ _ _
          · rw [fo p h1 h2]
            by_cases h3 : e p = x
            · have h5 : e x = p := by rw [← h3, he]
              rw [h3, fx, h5]
              exact Linked.refl _ _ _
            · by_cases h4 : e p = a x
              · have h5 : e (a x) = p := by rw [← h4, he]
                rw [h4, fy, h5]
                exact Linked.refl _ _ _
              · rw [fo (e p) h3 h4]
                have h5 : p ≠ e x := fun h' => h3 (by rw [h', he])
                have h6 : p ≠ e (a x) := fun h' => h4 (by rw [h', he])
                rw [← detach_of_ne he h1 h2 h5 h6]
                exact linked_left _ _ p
    · intro p
      by_cases h1 : p = x
      · rw [h1, fx, fy, ← detach_apply_apply_left he hne hx]
        exact linked_left _ _ _
      · by_cases h2 : p = a x
        · rw [h2, ha, fx, fy, ← detach_apply_apply_left he hne hx]
          exact (linked_left _ _ _).symm
        · have h3 : a p ≠ x := fun h' => h2 (by rw [← h', ha])
          have h4 : a p ≠ a x := fun h' => h1 (ha.injective h')
          rw [fo p h1 h2, fo (a p) h3 h4]
          exact linked_right _ _ p
  rwa [fo u hu hu', fo v hv hv'] at key

end Detach

namespace PD

variable (D : PD) (c : D.Crossing) (b : Bool)

/-- The smoothing of the darts at `c` only depends on the value of the state at `c`. -/
theorem smooth_eq_of_apply_eq {s : D.State} (hs : s c = b) (i : ZMod 4) :
    D.smooth (fun _ => b) (c, i) = D.smooth s (c, i) := by
  unfold smooth
  rw [hs]

theorem resolveDart_injective : Function.Injective (D.resolveDart c b) := by
  intro x y h
  have h' : ((skip c x.1, x.2) : D.Dart) = (skip c y.1, y.2) := h
  exact Prod.ext (skip_injective c (Prod.mk.inj h').1) (Prod.mk.inj h').2

theorem resolveDart_fst_ne (x : (D.resolve c b).Dart) : (D.resolveDart c b x).1 ≠ c :=
  skip_ne c x.1

/-- Every dart of `D` away from `c` comes from a dart of the smoothed diagram. -/
theorem exists_resolveDart_eq {u : D.Dart} (hu : u.1 ≠ c) : ∃ x, D.resolveDart c b x = u :=
  ⟨(unskip c u.1 hu, u.2), Prod.ext (skip_unskip c u.1 hu) rfl⟩

/-- The arcs of the smoothed diagram are the arcs of `D` joined through the smoothing of `c`. -/
theorem resolveDart_edge (x : (D.resolve c b).Dart) :
    D.resolveDart c b ((D.resolve c b).edge x) = D.resolveEdge c b (D.resolveDart c b x) :=
  Prod.ext (skip_unskip c _ (D.resolveEdge_fst_ne c b _ (skip_ne c x.1))) rfl

/-- The smoothings of the other crossings are not affected by smoothing `c`. -/
theorem resolveDart_smooth (s : D.State) (x : (D.resolve c b).Dart) :
    D.resolveDart c b ((D.resolve c b).smooth (fun i => s (skip c i)) x) =
      D.smooth s (D.resolveDart c b x) := by
  change D.resolveDart c b (if D.isOver (skip c x.1, x.2) = s (skip c x.1) then (x.1, x.2 + 1)
    else (x.1, x.2 - 1)) = if D.isOver (skip c x.1, x.2) = s (skip c x.1) then
      (skip c x.1, x.2 + 1) else (skip c x.1, x.2 - 1)
  split <;> rfl

/-- A dart at `c` is one of the darts `0` and `2` or one of their partners in a smoothing. -/
theorem eq_of_fst_eq (s : D.State) {u : D.Dart} (hu : u.1 = c) :
    u = (c, 0) ∨ u = D.smooth s (c, 0) ∨ u = (c, 2) ∨ u = D.smooth s (c, 2) := by
  obtain ⟨c', i⟩ := u
  obtain rfl : c' = c := hu
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases D.smooth_zero_two s c' with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rw [h0, h2]
    rcases hi i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)

/-- The darts `0` and `2` at a crossing and their partners in a smoothing are four different
darts. -/
theorem zero_ne_two_smooth (s : D.State) :
    ((c, 0) : D.Dart) ≠ (c, 2) ∧ ((c, 0) : D.Dart) ≠ D.smooth s (c, 2) ∧
      D.smooth s (c, 0) ≠ (c, 2) ∧ D.smooth s (c, 0) ≠ D.smooth s (c, 2) := by
  have hc : ∀ i j : ZMod 4, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun i j h h' =>
    h (congrArg Prod.snd h')
  rcases D.smooth_zero_two s c with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · rw [h0, h2]
    exact ⟨hc 0 2 (by decide), hc 0 3 (by decide), hc 1 2 (by decide), hc 1 3 (by decide)⟩
  · rw [h0, h2]
    exact ⟨hc 0 2 (by decide), hc 0 1 (by decide), hc 3 2 (by decide), hc 3 1 (by decide)⟩

/-- Two darts of the smoothed diagram are joined by its arcs and the smoothings of a state of the
other crossings exactly when the darts of `D` they come from are joined by the arcs of `D` cut at
`c` and the smoothings. -/
theorem linked_resolve_iff_resolveEdge (s : D.State) (x y : (D.resolve c b).Dart) :
    Linked (D.resolve c b).edge ((D.resolve c b).smooth fun i => s (skip c i)) x y ↔
      Linked (D.resolveEdge c b) (D.smooth s) (D.resolveDart c b x) (D.resolveDart c b y) := by
  constructor
  · exact Linked.map (D.resolveDart c b) (D.resolveDart_edge c b) (D.resolveDart_smooth c b s)
  · intro h
    have key : ∀ {u v : D.Dart}, Linked (D.resolveEdge c b) (D.smooth s) u v →
        (u.1 = c ↔ v.1 = c) ∧ ∀ x y, D.resolveDart c b x = u → D.resolveDart c b y = v →
          Linked (D.resolve c b).edge ((D.resolve c b).smooth fun i => s (skip c i)) x y := by
      intro u v huv
      refine Linked.rec_on (r := fun u v => (u.1 = c ↔ v.1 = c) ∧
        ∀ x y, D.resolveDart c b x = u → D.resolveDart c b y = v →
          Linked (D.resolve c b).edge ((D.resolve c b).smooth fun i => s (skip c i)) x y)
        ⟨?_, ?_, ?_⟩ ?_ ?_ huv
      · intro u
        refine ⟨Iff.rfl, fun x y hx hy => ?_⟩
        rw [D.resolveDart_injective c b (hx.trans hy.symm)]
        exact Linked.refl _ _ _
      · rintro u v ⟨h1, h2⟩
        exact ⟨h1.symm, fun x y hx hy => (h2 y x hy hx).symm⟩
      · rintro u v w ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨h1.trans h3, fun x z hx hz => ?_⟩
        have hv : v.1 ≠ c := fun hv => D.resolveDart_fst_ne c b x (hx ▸ h1.2 hv)
        obtain ⟨y, hy⟩ := D.exists_resolveDart_eq c b hv
        exact (h2 x y hx hy).trans (h4 y z hy hz)
      · intro u
        constructor
        · constructor
          · intro hu
            have h1 : u = (c, u.2) := Prod.ext hu rfl
            rw [h1]
            exact D.resolveEdge_fst_eq c b u.2
          · intro hu
            by_contra hne
            exact D.resolveEdge_fst_ne c b u hne hu
        · intro x y hx hy
          have h1 : y = (D.resolve c b).edge x := by
            apply D.resolveDart_injective c b
            rw [hy, D.resolveDart_edge, hx]
          rw [h1]
          exact linked_left _ _ _
      · intro u
        refine ⟨by rw [D.smooth_fst], fun x y hx hy => ?_⟩
        have h1 : y = (D.resolve c b).smooth (fun i => s (skip c i)) x := by
          apply D.resolveDart_injective c b
          rw [hy, D.resolveDart_smooth, hx]
        rw [h1]
        exact linked_right _ _ _
    exact (key h).2 x y rfl rfl

/-- Away from the crossing `c`, cutting the arcs of `D` at `c` as the state `s` prescribes does
not change which darts are joined by the arcs and the smoothings of `s`. -/
theorem linked_resolveEdge_iff {s : D.State} (hs : s c = b) {u v : D.Dart} (hu : u.1 ≠ c)
    (hv : v.1 ≠ c) :
    Linked (D.resolveEdge c b) (D.smooth s) u v ↔ Linked D.edge (D.smooth s) u v := by
  have hne : ∀ (w : D.Dart) (i : ZMod 4), w.1 ≠ c → w ≠ (c, i) := fun w i hw h =>
    hw (congrArg Prod.fst h)
  have hne' : ∀ (w : D.Dart) (i : ZMod 4), w.1 ≠ c → w ≠ D.smooth s (c, i) := fun w i hw h =>
    hw ((congrArg Prod.fst h).trans (D.smooth_fst s (c, i)))
  rw [D.resolveEdge_eq_detach c b, D.smooth_eq_of_apply_eq c b hs 0,
    D.smooth_eq_of_apply_eq c b hs 2,
    linked_detach_iff (detach_involutive D.edge_edge _ _) (detach_ne D.edge_ne _ _)
      (D.smooth_involutive s) (D.smooth_ne s _).symm (hne u 2 hu) (hne' u 2 hu) (hne v 2 hv)
      (hne' v 2 hv),
    linked_detach_iff D.edge_edge D.edge_ne (D.smooth_involutive s) (D.smooth_ne s _).symm
      (hne u 0 hu) (hne' u 0 hu) (hne v 0 hv) (hne' v 0 hv)]

/-- Two darts of the diagram smoothed at `c` are joined by its arcs and the smoothings of the
restriction of a state `s` exactly when the darts of `D` they come from are joined by the arcs of
`D` and the smoothings of `s`. -/
theorem linked_resolve_iff {s : D.State} (hs : s c = b) (x y : (D.resolve c b).Dart) :
    Linked (D.resolve c b).edge ((D.resolve c b).smooth fun i => s (skip c i)) x y ↔
      Linked D.edge (D.smooth s) (D.resolveDart c b x) (D.resolveDart c b y) := by
  rw [D.linked_resolve_iff_resolveEdge c b s,
    D.linked_resolveEdge_iff c b hs (D.resolveDart_fst_ne c b x) (D.resolveDart_fst_ne c b y)]

/-- Two darts of the diagram smoothed at `c` lie on one circle of the restriction of a state `s`
exactly when the darts of `D` they come from lie on one circle of `s`. -/
theorem circleRel_resolve_iff {s : D.State} (hs : s c = b) (x y : (D.resolve c b).Dart) :
    InvolutionPair.CircleRel (D.resolve c b).edgePerm
        ((D.resolve c b).smoothPerm fun i => s (skip c i)) x y ↔
      InvolutionPair.CircleRel D.edgePerm (D.smoothPerm s) (D.resolveDart c b x)
        (D.resolveDart c b y) := by
  rw [circleRel_iff_linked (e := (D.resolve c b).edgePerm)
      (a := (D.resolve c b).smoothPerm fun i => s (skip c i)) (D.resolve c b).edge_edge
      (fun d => (D.resolve c b).smooth_involutive _ d),
    circleRel_iff_linked (e := D.edgePerm) (a := D.smoothPerm s) D.edge_edge
      (fun d => D.smooth_involutive s d)]
  exact D.linked_resolve_iff c b hs x y

/-- If the arc at the dart `0` of `c` ends at the partner of that dart in the smoothing, the two
darts form a circle by themselves. -/
theorem linked_zero_iff_of_edge (s : D.State) (h : D.edge (c, 0) = D.smooth s (c, 0))
    (u : D.Dart) :
    Linked D.edge (D.smooth s) (c, 0) u ↔ u = (c, 0) ∨ u = D.smooth s (c, 0) := by
  have h1 : D.edge (D.smooth s (c, 0)) = (c, 0) := by rw [← h, D.edge_edge]
  have h2 := linked_detach_left_iff D.edge_edge D.edge_ne (D.smooth_involutive s)
    (D.smooth_ne s (c, 0)).symm u
  rwa [detach_eq_self_of_apply_eq h1] at h2

/-- If the arc at the dart `0` of `c` ends at the partner of that dart in the smoothing, the
circle through these two darts does not pass through the dart `2`. -/
theorem not_linked_zero_two_of_edge (s : D.State) (h : D.edge (c, 0) = D.smooth s (c, 0)) :
    ¬ Linked D.edge (D.smooth s) (c, 0) (c, 2) := by
  intro h'
  obtain ⟨h1, -, h3, -⟩ := D.zero_ne_two_smooth c s
  rcases (D.linked_zero_iff_of_edge c s h (c, 2)).1 h' with h2 | h2
  · exact h1 h2.symm
  · exact h3 h2.symm

/-- If, after the arcs at the dart `0` of `c` and at its partner have been joined, the arc at
the dart `2` ends at the partner of that dart, the circle through the dart `2` meets no other
crossing. -/
theorem not_linked_two_of_detach (s : D.State)
    (h : detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2) = D.smooth s (c, 2)) {u : D.Dart}
    (hu : u.1 ≠ c) : ¬ Linked D.edge (D.smooth s) (c, 2) u := by
  intro h'
  obtain ⟨h02, h02', h20, h22⟩ := D.zero_ne_two_smooth c s
  have hu0 : u ≠ (c, 0) := fun h => hu (congrArg Prod.fst h)
  have hu0' : u ≠ D.smooth s (c, 0) := fun h =>
    hu ((congrArg Prod.fst h).trans (D.smooth_fst s (c, 0)))
  have hu2 : u ≠ (c, 2) := fun h => hu (congrArg Prod.fst h)
  have hu2' : u ≠ D.smooth s (c, 2) := fun h =>
    hu ((congrArg Prod.fst h).trans (D.smooth_fst s (c, 2)))
  have hinv := detach_involutive D.edge_edge (c, 0) (D.smooth s (c, 0))
  have hne := detach_ne D.edge_ne (c, 0) (D.smooth s (c, 0))
  have h1 := (linked_detach_iff D.edge_edge D.edge_ne (D.smooth_involutive s)
    (D.smooth_ne s (c, 0)).symm h02.symm h20.symm hu0 hu0').2 h'
  have h3 : detach D.edge (c, 0) (D.smooth s (c, 0)) (D.smooth s (c, 2)) = (c, 2) := by
    rw [← h, hinv]
  have h4 := linked_detach_left_iff hinv hne (D.smooth_involutive s)
    (D.smooth_ne s (c, 2)).symm u
  rw [detach_eq_self_of_apply_eq h3] at h4
  rcases h4.1 h1 with h5 | h5
  · exact hu2 h5
  · exact hu2' h5

/-- Unless the circle through the dart `2` of `c` closes up at `c`, it passes through a dart of
another crossing. -/
theorem exists_linked_two (s : D.State)
    (h : detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2) ≠ D.smooth s (c, 2)) :
    ∃ u : D.Dart, u.1 ≠ c ∧ Linked D.edge (D.smooth s) (c, 2) u := by
  obtain ⟨h02, h02', h20, h22⟩ := D.zero_ne_two_smooth c s
  have hinv := detach_involutive D.edge_edge (c, 0) (D.smooth s (c, 0))
  have hne := detach_ne D.edge_ne (c, 0) (D.smooth s (c, 0))
  have e1 : detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 0) = D.smooth s (c, 0) :=
    detach_left D.edge_edge D.edge_ne (D.smooth_ne s (c, 0)).symm
  have e2 : detach D.edge (c, 0) (D.smooth s (c, 0)) (D.smooth s (c, 0)) = (c, 0) :=
    detach_right D.edge_ne (D.smooth_ne s (c, 0)).symm
  refine ⟨detach D.edge (c, 0) (D.smooth s (c, 0)) (c, 2), fun hc => ?_,
    Linked.of_detach (c, 0) (linked_left _ _ _)⟩
  rcases D.eq_of_fst_eq c s hc with h1 | h1 | h1 | h1
  · exact h20 (e1.symm.trans ((congrArg _ h1.symm).trans (hinv _)))
  · exact h02 (e2.symm.trans ((congrArg _ h1.symm).trans (hinv _)))
  · exact hne _ h1
  · exact h h1

/-- Unless the arc at the dart `0` of `c` ends at the partner of that dart in the smoothing, the
circle through the dart `0` passes through a dart of another crossing or through the dart `2`. -/
theorem exists_linked_zero (s : D.State) (h : D.edge (c, 0) ≠ D.smooth s (c, 0)) :
    (∃ u : D.Dart, u.1 ≠ c ∧ Linked D.edge (D.smooth s) (c, 0) u) ∨
      Linked D.edge (D.smooth s) (c, 0) (c, 2) := by
  by_cases hc : (D.edge (c, 0)).1 = c
  · right
    rcases D.eq_of_fst_eq c s hc with h1 | h1 | h1 | h1
    · exact absurd h1 (D.edge_ne _)
    · exact absurd h1 h
    · rw [← h1]
      exact linked_left _ _ _
    · have h2 : Linked D.edge (D.smooth s) (c, 0) (D.smooth s (c, 2)) := by
        rw [← h1]
        exact linked_left _ _ _
      exact h2.trans (linked_right _ _ _).symm
  · exact Or.inl ⟨_, hc, linked_left _ _ _⟩

end PD

end Diagram
