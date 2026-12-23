/-
The cobordism along an edge of the cube of a tangle diagram.
-/
import Canon.Lemmas.BarNatan.GradedCube

/-!
# The cobordism along an edge of the cube

Halfway along an edge of the cube of a tangle diagram lies a singular curve: the diagram with its
other crossings smoothed, and with the crossing that changes left as a point where four ends meet.
The cobordism `BarNatan.TangleDiagram.cubeCob` is a neighbourhood of this curve: its components
are those of the curve, they have genus zero, and there is no closed one.

## Main definitions

* `Checks.Crossing.level`: the components of the singular curve.
* `Checks.Crossing.Passes`: the ends of arcs of the diagram on the curve of a port.

## Main results

* `Checks.Crossing.rel_cubeCob_iff`: the components of the cobordism between any two states.
* `Checks.Crossing.eq_cubeCob_iff`: the cobordism along an edge is determined by its components
  and by being a neighbourhood of a curve.
-/

open BarNatan BarNatan.ArcDiagram

namespace Checks.Crossing

variable {k : ℕ} (T : TangleDiagram k) (s s' : T.State)

/-- The ends of the arcs of a tangle diagram: its boundary points and the ends at its crossings. -/
abbrev End : Type := ArcEnd T.Crossing (fun _ => 4) k

/-- The components of the singular curve between two states: two ends are joined by an arc of the
diagram, and by a crossing.  A crossing at which the states agree is smoothed, and joins only the
ends that its smoothing joins. -/
def level : Setoid (End T) :=
  Relation.EqvGen.setoid fun x y => y = T.arcs.pair x ∨
    ∃ c p q, x = .inr ⟨c, p⟩ ∧ y = .inr ⟨c, q⟩ ∧
      (s c = s' c → q = (crossingSmoothing (T.oddOver c) (s c)).pair p)

variable {s s'}

/-- The end `z` lies on the curve of a port: on the vertical line over a boundary point, or on a
loop of one of the two smoothings. -/
def Passes : Port (T.smoothing s) (T.smoothing s') → End T → Prop
  | .inl q, z => z = .inl q
  | .inr (.inl l), z =>
      T.arcs.OnCurve (fun c => crossingSmoothing (T.oddOver c) (s c)) (.inl z) (.inr l)
  | .inr (.inr l), z =>
      T.arcs.OnCurve (fun c => crossingSmoothing (T.oddOver c) (s' c)) (.inl z) (.inr l)

/-- An end of an arc of the diagram or of a smoothed crossing, as an end of an arc of the
diagram. -/
def fold : SubstEnd T.Crossing (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0) → End T
  | .inl z => z
  | .inr ⟨c, .inl p⟩ => .inr ⟨c, p⟩
  | .inr ⟨_, .inr y⟩ => y.1.elim0

variable (s s') in
theorem level_pair (z : End T) : (level T s s').r z (T.arcs.pair z) := .rel _ _ (.inl rfl)

variable (s s') in
theorem level_crossing (c : T.Crossing) (p : Fin 4) :
    (level T s s').r (.inr ⟨c, p⟩)
        (.inr ⟨c, (crossingSmoothing (T.oddOver c) (s c)).pair p⟩) ∧
      (level T s s').r (.inr ⟨c, p⟩)
        (.inr ⟨c, (crossingSmoothing (T.oddOver c) (s' c)).pair p⟩) :=
  ⟨.rel _ _ (.inr ⟨c, p, _, rfl, rfl, fun _ => rfl⟩),
    .rel _ _ (.inr ⟨c, p, _, rfl, rfl, fun h => by rw [h]⟩)⟩

/-- A curve that follows the arcs of the diagram and, at every crossing, stays in one component of
the singular curve lies in one component. -/
theorem level_of_curve {t : T.State}
    (ht : ∀ c p, (level T s s').r (.inr ⟨c, p⟩)
      (.inr ⟨c, (crossingSmoothing (T.oddOver c) (t c)).pair p⟩))
    {z w : SubstEnd T.Crossing (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (curveSetoid (substArc_involutive T.arcs fun c =>
      (crossingSmoothing (T.oddOver c) (t c)).toArcDiagram) substSeam_involutive).r z w) :
    (level T s s').r (fold T z) (fold T w) := by
  rw [curveSetoid_iff_eqvGen] at h
  induction h with
  | rel x y hxy =>
    rcases x with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
    · rcases hxy with rfl | rfl
      exacts [level_pair T s s' _, Setoid.refl' _ _]
    · rcases hxy with rfl | rfl
      exacts [level_pair T s s' _, Setoid.refl' _ _]
    · rcases hxy with rfl | rfl
      exacts [ht c p, Setoid.refl' _ _]
    · exact y.1.elim0
  | refl x => exact Setoid.refl' _ _
  | symm x y _ ih => exact Setoid.symm' _ ih
  | trans x y w _ _ ih ih' => exact Setoid.trans' _ ih ih'

/-- The component of the singular curve at a place of the surface between two states, or the closed
arc of the diagram at that place. -/
def sheet : T.arcs.MapVertex (fun c => crossingSmoothing (T.oddOver c) (s c))
    (fun c => crossingSmoothing (T.oddOver c) (s' c)) → Quotient (level T s s') ⊕ Fin T.arcs.loops
  | .inl (.inl q) => .inl ⟦.inl q⟧
  | .inl (.inr (.inl (.inl j))) => .inr j
  | .inl (.inr (.inr (.inl j))) => .inr j
  | .inl (.inr (.inl (.inr (.inl l)))) => Fin.elim0 l.2
  | .inl (.inr (.inr (.inr (.inl l)))) => Fin.elim0 l.2
  | .inl (.inr (.inl (.inr (.inr γ)))) => .inl (Quotient.map' (fold T)
      (fun _ _ => level_of_curve T fun c p => (level_crossing T s s' c p).1) γ.1)
  | .inl (.inr (.inr (.inr (.inr γ)))) => .inl (Quotient.map' (fold T)
      (fun _ _ => level_of_curve T fun c p => (level_crossing T s s' c p).2) γ.1)
  | .inr ⟨c, .inl p⟩ => .inl ⟦.inr ⟨c, p⟩⟧
  | .inr ⟨_, .inr (.inl l)⟩ => Fin.elim0 l
  | .inr ⟨_, .inr (.inr l)⟩ => Fin.elim0 l

theorem sheet_endVertex (z : End T) : sheet T (T.arcs.endVertex _ _ z) =
    (.inl ⟦z⟧ : Quotient (level T s s') ⊕ Fin T.arcs.loops) := by
  rcases z with q | ⟨c, p⟩ <;> rfl

theorem sheet_seamVertex
    (z : SubstEnd T.Crossing (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    sheet T (T.arcs.seamVertex _ _ z) =
      (.inl ⟦fold T z⟧ : Quotient (level T s s') ⊕ Fin T.arcs.loops) := by
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | y)⟩
  · rfl
  · rfl
  · rfl
  · exact y.1.elim0

theorem crossingLabel_eq : ∀ (o b b' : Bool) (p q : Fin 4),
    crossingLabel o b b' (.inl p) = crossingLabel o b b' (.inl q) ↔
      (b = b' → q = p ∨ q = (crossingSmoothing o b).pair p) := by decide

/-- Adjacent places of the surface between two states lie on one component of the singular
curve. -/
theorem sheet_eq_of_mapAdj {u v : T.arcs.MapVertex (fun c => crossingSmoothing (T.oddOver c) (s c))
      (fun c => crossingSmoothing (T.oddOver c) (s' c))}
    (h : T.arcs.mapAdj (fun c => crossingCob (T.oddOver c) (s c) (s' c)) u v) :
    sheet T u = sheet T v := by
  have hout : ∀ {t : T.State}, (∀ c p, (level T s s').r (.inr ⟨c, p⟩)
      (.inr ⟨c, (crossingSmoothing (T.oddOver c) (t c)).pair p⟩)) → ∀ q : Fin k,
      (level T s s').r (.inl q) (.inl ((T.smoothing t).pair q)) := fun {t} ht q => by
    rw [T.hasComposedArcs t q]
    exact level_of_curve T ht (curveSetoid_smoothingPair (D := T.arcs) _ q)
  rcases h with ⟨c, p | l | l, q | m | m, rfl, rfl, h⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ |
    ⟨_, l, -⟩ | ⟨_, l, -⟩ | ⟨⟨_, _⟩, z, rfl, rfl, rfl⟩ | ⟨⟨_, _⟩, z, rfl, rfl, rfl⟩ |
    ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  all_goals try exact Fin.elim0 l
  all_goals try exact Fin.elim0 m
  · have h' := (crossingLabel_eq _ _ _ p q).1 h
    refine congrArg Sum.inl (Quotient.sound ?_)
    by_cases hs : s c = s' c
    · rcases h' hs with rfl | rfl
      exacts [Setoid.refl' _ _, (level_crossing T s s' c p).1]
    · exact .rel _ _ (.inr ⟨c, p, q, rfl, rfl, fun h => absurd h hs⟩)
  · rw [sheet_endVertex, sheet_endVertex]
    exact congrArg Sum.inl (Quotient.sound (level_pair T s s' x))
  · rfl
  · exact (sheet_seamVertex T z).symm
  · exact (sheet_seamVertex T z).symm
  · exact congrArg Sum.inl (Quotient.sound (hout (fun c p => (level_crossing T s s' c p).1) q))
  · exact congrArg Sum.inl (Quotient.sound (hout (fun c p => (level_crossing T s s' c p).2) q))

/-- The vertical lines over two ends on one component of the singular curve lie on one component of
the surface. -/
theorem mapGlue_of_level {z w : End T} (h : (level T s s').r z w) :
    (T.arcs.mapGlue fun c => crossingCob (T.oddOver c) (s c) (s' c)).r (T.arcs.endVertex _ _ z)
      (T.arcs.endVertex _ _ w) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨c, p, q, rfl, rfl, h⟩
    · exact .rel _ _ (.inr (.inl ⟨x, rfl, rfl⟩))
    · exact .rel _ _ (.inl ⟨c, .inl p, .inl q, rfl, rfl,
        (crossingLabel_eq _ _ _ p q).2 fun hs => .inr (h hs)⟩)
  | refl x => exact (T.arcs.mapGlue _).refl _
  | symm x y _ ih => exact (T.arcs.mapGlue _).symm ih
  | trans x y w _ _ ih ih' => exact (T.arcs.mapGlue _).trans ih ih'

variable {T}

theorem sheet_of_passes {x : Port (T.smoothing s) (T.smoothing s')} {z : End T}
    (h : Passes T x z) : sheet T (T.arcs.outPort _ _ x) =
      (.inl ⟦z⟧ : Quotient (level T s s') ⊕ Fin T.arcs.loops) ∧
    (T.arcs.mapGlue fun c => crossingCob (T.oddOver c) (s c) (s' c)).r (T.arcs.outPort _ _ x)
      (T.arcs.endVertex _ _ z) := by
  rcases x with q | (j | l | ⟨_, hγ⟩) | (j | l | ⟨_, hγ⟩)
  · obtain rfl := h
    exact ⟨rfl, (T.arcs.mapGlue _).refl _⟩
  · exact h.elim
  · exact h.elim
  · obtain rfl := h
    exact ⟨rfl, .rel _ _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨⟨_, hγ⟩, _, rfl, rfl, rfl⟩)⟩
  · exact h.elim
  · exact h.elim
  · obtain rfl := h
    exact ⟨rfl, .rel _ _
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨⟨_, hγ⟩, _, rfl, rfl, rfl⟩)⟩

theorem sheet_eq_of_rel {x y : Port (T.smoothing s) (T.smoothing s')}
    (h : (T.cubeCob s s').rel.r x y) :
    sheet T (T.arcs.outPort _ _ x) = sheet T (T.arcs.outPort _ _ y) := by
  have : ∀ u v, (T.arcs.mapGlue fun c => crossingCob (T.oddOver c) (s c) (s' c)).r u v →
      sheet T u = sheet T v := fun u v h => by
    induction h with
    | rel u v h => exact sheet_eq_of_mapAdj T h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact this _ _ h

/-- **The components of the cobordism between two states** are those of the singular curve. -/
theorem rel_cubeCob_iff {x y : Port (T.smoothing s) (T.smoothing s')} {z w : End T}
    (hx : Passes T x z) (hy : Passes T y w) :
    (T.cubeCob s s').rel.r x y ↔ (level T s s').r z w := by
  obtain ⟨hx, hx'⟩ := sheet_of_passes hx
  obtain ⟨hy, hy'⟩ := sheet_of_passes hy
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := sheet_eq_of_rel h
    rw [hx, hy] at h1
    exact Quotient.exact (Sum.inl_injective h1)
  · exact (T.arcs.mapGlue _).trans hx' ((T.arcs.mapGlue _).trans (mapGlue_of_level T h)
      ((T.arcs.mapGlue _).symm hy'))

/-- A curve of a smoothing ends at a boundary point or is a loop. -/
theorem exists_end_or_loop (t : T.State) (z : End T) :
    (∃ q, (curveSetoid (substArc_involutive T.arcs fun c =>
        (crossingSmoothing (T.oddOver c) (t c)).toArcDiagram) substSeam_involutive).r (.inl z)
          (.inl (.inl q))) ∨
      ∃ l, T.arcs.OnCurve (fun c => crossingSmoothing (T.oddOver c) (t c)) (.inl z) (.inr l) := by
  by_cases hc : ∀ y, Quotient.mk (curveSetoid (substArc_involutive T.arcs fun c =>
      (crossingSmoothing (T.oddOver c) (t c)).toArcDiagram) substSeam_involutive) y =
        Quotient.mk _ (.inl z) → substSeam y ≠ y
  · exact .inr ⟨.inr (.inr ⟨_, hc⟩), rfl⟩
  · push Not at hc
    obtain ⟨y, hy, hfix⟩ := hc
    obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
    exact .inl ⟨q, Quotient.exact hy.symm⟩

/-- A port is a closed arc of the diagram, or its curve passes through an end. -/
theorem eq_or_exists_passes (x : Port (T.smoothing s) (T.smoothing s')) :
    (∃ j, x = .inr (.inl (.inl j)) ∨ x = .inr (.inr (.inl j))) ∨ ∃ z, Passes T x z := by
  have hin : ∀ (t : T.State) (c : Quotient (curveSetoid (substArc_involutive T.arcs fun c =>
      (crossingSmoothing (T.oddOver c) (t c)).toArcDiagram) substSeam_involutive)),
      ∃ z, Quotient.mk _ (.inl z) = c := fun t c => by
    obtain ⟨z | ⟨c, (p | y)⟩, rfl⟩ := Quotient.exists_rep c
    · exact ⟨z, rfl⟩
    · exact ⟨.inr ⟨c, p⟩, Quotient.sound (.inr (.refl _ _))⟩
    · exact y.1.elim0
  rcases x with q | (j | l | ⟨c, hc⟩) | (j | l | ⟨c, hc⟩)
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨j, .inl rfl⟩
  · exact Fin.elim0 l.2
  · exact .inr (hin s c)
  · exact .inl ⟨j, .inr rfl⟩
  · exact Fin.elim0 l.2
  · exact .inr (hin s' c)

/-- Over a closed arc of the diagram lies a component of its own, the cylinder. -/
theorem rel_closedArc_iff (j : Fin T.arcs.loops) (y : Port (T.smoothing s) (T.smoothing s')) :
    (T.cubeCob s s').rel.r (.inr (.inl (.inl j))) y ↔
      y = .inr (.inl (.inl j)) ∨ y = .inr (.inr (.inl j)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 : .inr j = sheet T (T.arcs.outPort _ _ y) := sheet_eq_of_rel h
    rcases eq_or_exists_passes y with ⟨i, rfl | rfl⟩ | ⟨z, hz⟩
    · exact .inl (by rw [Sum.inr_injective h1])
    · exact .inr (by rw [Sum.inr_injective h1])
    · exact absurd (h1.trans (sheet_of_passes hz).1) Sum.inr_ne_inl
  · rintro (rfl | rfl)
    exacts [Setoid.refl' _ _, .rel _ _ (.inr <| .inr <| .inl ⟨j, rfl, rfl⟩)]

/-- A component between two states meets the vertical lines, or has a loop at the bottom and one at
the top. -/
theorem exists_rel (x : Port (T.smoothing s) (T.smoothing s')) :
    (∃ q, (T.cubeCob s s').rel.r x (.inl q)) ∨
      ∃ l l', (T.cubeCob s s').rel.r x (.inr (.inl l)) ∧
        (T.cubeCob s s').rel.r x (.inr (.inr l')) := by
  rcases eq_or_exists_passes x with ⟨j, hj⟩ | ⟨z, hz⟩
  · have h1 := (rel_closedArc_iff (s := s) (s' := s') j _).2 (.inr rfl)
    refine .inr ⟨.inl j, .inl j, ?_⟩
    rcases hj with rfl | rfl
    exacts [⟨Setoid.refl' _ _, h1⟩, ⟨Setoid.symm' _ h1, Setoid.refl' _ _⟩]
  · have hq : ∀ {t : T.State}, (∀ c p, (level T s s').r (.inr ⟨c, p⟩)
        (.inr ⟨c, (crossingSmoothing (T.oddOver c) (t c)).pair p⟩)) → ∀ q : Fin k,
        (curveSetoid (substArc_involutive T.arcs fun c =>
          (crossingSmoothing (T.oddOver c) (t c)).toArcDiagram) substSeam_involutive).r (.inl z)
            (.inl (.inl q)) → (T.cubeCob s s').rel.r x (.inl q) := fun ht q h =>
      (rel_cubeCob_iff hz (y := .inl q) (w := .inl q) rfl).2 (level_of_curve T ht h)
    rcases exists_end_or_loop s z with ⟨q, h⟩ | ⟨l, h⟩
    · exact .inl ⟨q, hq (fun c p => (level_crossing T s s' c p).1) q h⟩
    rcases exists_end_or_loop s' z with ⟨q, h'⟩ | ⟨l', h'⟩
    · exact .inl ⟨q, hq (fun c p => (level_crossing T s s' c p).2) q h'⟩
    · exact .inr ⟨l, l', (rel_cubeCob_iff hz (y := .inr (.inl l)) h).2 (Setoid.refl' _ _),
        (rel_cubeCob_iff hz (y := .inr (.inr l')) h').2 (Setoid.refl' _ _)⟩

theorem closed_cubeCob (s s' : T.State) : (T.cubeCob s s').closed = 0 :=
  show (∑ c, (crossingCob (T.oddOver c) (s c) (s' c)).closed) = 0 from
    Finset.sum_eq_zero fun _ _ => rfl

theorem partWeight_cls_le (x : Port (T.smoothing s) (T.smoothing s')) :
    partWeight (T.smoothing s) (T.smoothing s') ((T.cubeCob s s').genus x)
      ((T.cubeCob s s').cls x) ≤ -2 * (T.cubeCob s s').genus x := by
  rcases exists_rel x with ⟨q, h⟩ | ⟨l, l', h, h'⟩
  · have h1 := (T.cubeCob s s').one_le_circleCount_cls q
    have h2 := (T.cubeCob s s').one_le_pointCount_cls_div_two q
    rw [← Cobordism.cls_eq_of_rel _ h] at h1 h2
    unfold partWeight
    omega
  · have h2 : 1 < (Finset.univ.filter fun m : (T.smoothing s).Loop ⊕ (T.smoothing s').Loop =>
        Sum.inr m ∈ (T.cubeCob s s').cls x).card :=
      Finset.one_lt_card.2 ⟨.inl l, by simpa [Cobordism.mem_cls] using h, .inr l',
        by simpa [Cobordism.mem_cls] using h', Sum.inl_ne_inr⟩
    unfold partWeight circleCount
    omega

/-- The surface over an edge has genus zero. -/
theorem genus_cubeCob (h : IsCubeEdge s s') (x : Port (T.smoothing s) (T.smoothing s')) :
    (T.cubeCob s s').genus x = 0 := by
  have hdeg : (T.cubeCob s s').degree = -1 := by
    rw [TangleDiagram.degree_cubeCob, sum_ite_eq_neg_one_of_isCubeEdge h]
  rw [Cobordism.degree, closed_cubeCob, Multiset.map_zero, Multiset.sum_zero, add_zero,
    ← Finset.add_sum_erase _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)),
    Cobordism.sup_genus_cls] at hdeg
  have h1 := partWeight_cls_le x
  have h2 := Finset.sum_nonpos (s := (Finset.univ.image (T.cubeCob s s').cls).erase
      ((T.cubeCob s s').cls x)) (f := fun r => partWeight (T.smoothing s) (T.smoothing s')
        (r.sup (T.cubeCob s s').genus) r) fun r hr => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hr)
    rw [Cobordism.sup_genus_cls]
    exact (partWeight_cls_le y).trans (by omega)
  omega

/-- **The cobordism along an edge of the cube** is the surface without closed components and of
genus zero whose components are those of the singular curve, and the cylinders over the closed arcs
of the diagram. -/
theorem eq_cubeCob_iff (h : IsCubeEdge s s') (C : Cobordism (T.smoothing s) (T.smoothing s')) :
    C = T.cubeCob s s' ↔ C.closed = 0 ∧ (∀ x, C.genus x = 0) ∧
      (∀ x y z w, Passes T x z → Passes T y w → (C.rel.r x y ↔ (level T s s').r z w)) ∧
      ∀ j y, C.rel.r (.inr (.inl (.inl j))) y ↔
        y = .inr (.inl (.inl j)) ∨ y = .inr (.inr (.inl j)) := by
  constructor
  · rintro rfl
    exact ⟨closed_cubeCob s s', genus_cubeCob h, fun x y z w => rel_cubeCob_iff,
      rel_closedArc_iff⟩
  · rintro ⟨hc, hg, hr, hj⟩
    have hj' : ∀ j x y, (x = .inr (.inl (.inl j)) ∨ x = .inr (.inr (.inl j))) →
        (C.rel.r x y ↔ (T.cubeCob s s').rel.r x y) := fun j x y hx => by
      have h1 := (hj j x).2 hx
      have h2 := (rel_closedArc_iff (s := s) (s' := s') j x).2 hx
      exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ h2) ((rel_closedArc_iff j y).2
          ((hj j y).1 (Setoid.trans' _ h1 h))),
        fun h => Setoid.trans' _ (Setoid.symm' _ h1) ((hj j y).2
          ((rel_closedArc_iff j y).1 (Setoid.trans' _ h2 h)))⟩
    refine Cobordism.ext' (fun x y => ?_) (fun x => (hg x).trans (genus_cubeCob h x).symm)
      (hc.trans (closed_cubeCob s s').symm)
    rcases eq_or_exists_passes x with ⟨j, hx⟩ | ⟨z, hz⟩
    · exact hj' j x y hx
    rcases eq_or_exists_passes y with ⟨j, hy⟩ | ⟨w, hw⟩
    · exact ⟨fun h => Setoid.symm' _ ((hj' j y x hy).1 (Setoid.symm' _ h)),
        fun h => Setoid.symm' _ ((hj' j y x hy).2 (Setoid.symm' _ h))⟩
    · exact (hr x y z w hz hw).trans (rel_cubeCob_iff hz hw).symm

end Checks.Crossing
