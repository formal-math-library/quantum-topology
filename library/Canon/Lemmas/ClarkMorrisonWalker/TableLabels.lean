/-
Labels of surfaces between states given by tables.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.GlueSeamLabels
import Canon.BarNatan.Movie

/-!
# Labels of surfaces between states given by tables

For diagrams of three crossings without closed curves, the classes of points of a surface between
states whose joins are a table of darts, the classes of two such surfaces glued and their seams are
given by tables, checked by finitely many steps.

## Main definitions and results

* `ClarkMorrisonWalker.TableLabels.regionTable`, `curveTable`, `glueTable`, `seamTable`:
  the labellings of tables.
* `ClarkMorrisonWalker.TableLabels.ofSurface_comp_eq`: composites with equal tables are equal.
-/

noncomputable section

namespace ClarkMorrisonWalker.TableLabels

open CategoryTheory Sum Function Relation Diagram Diagram.PD

section Joins

variable {D D' : Diagram.PD}

/-- Darts joined by a table lie on one region. -/
def dartJoin (J : D.Dart → D'.Dart → Bool)
    (p q : (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops)) : Prop :=
  ∃ u v, p = inl (inl u) ∧ q = inr (inl v) ∧ J u v = true

/-- Joins of darts with themselves are those of a table. -/
theorem dartJoin_self {D : Diagram.PD} (hl : D.loops = 0) :
    (fun p q => ∃ x, p = inl x ∧ q = inr x) = dartJoin (D := D) (D' := D) fun u v => u == v := by
  funext p q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨x | l, rfl, rfl⟩
    · exact ⟨x, x, rfl, rfl, beq_self_eq_true x⟩
    · exact (Fin.cast hl l).elim0
  · rintro ⟨u, v, rfl, rfl, h⟩
    exact ⟨inl u, rfl, by rw [beq_iff_eq.1 h]⟩

end Joins

/-- The number of a dart of a closed diagram. -/
def dartNo {D : Diagram.PD} (d : D.Dart) : Fin 12 :=
  Fin.ofNat 12 (d.1.val * 4 + (d.2 : Fin 4).val)

/-- Every dart is joined with itself. -/
def sameDart {D : Diagram.PD} (u v : D.Dart) : Bool := u == v

/-- Whether a seam starts at a mark named by its kind. -/
def startsAt {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State} : D.StateMark o s ⊕ D'.StateMark o' s' → Bool :=
  Sum.elim (fun m => m.2) fun m => !m.2

/-- An involution of the marks that exchanges starts and ends gives a pairing by seams. -/
theorem isSeamPairing_of_startsAt {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : ∀ m, mate (mate m) = m ∧ startsAt (mate m) = !startsAt m) :
    IsSeamPairing (Diagram.PD.stateMate mate) := by
  have e : ∀ n, EndMark.isEntry (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') n) = startsAt n
      := by
    rintro (⟨c, t⟩ | ⟨c, t⟩) <;> cases t <;> rfl
  refine ⟨fun m => ?_, fun m => ?_⟩
  · simp [Diagram.PD.stateMate, Sum.map_map, (h _).1]
  · obtain ⟨n, rfl⟩ : ∃ n, Sum.map (D.markEquiv o s) (D'.markEquiv o' s') n = m :=
      ⟨Sum.map (D.markEquiv o s).symm (D'.markEquiv o' s').symm m, by simp [Sum.map_map]⟩
    have hm : Diagram.PD.stateMate mate (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') n) =
        Sum.map (D.markEquiv o s) (D'.markEquiv o' s') (mate n) := by
      simp [Diagram.PD.stateMate, Sum.map_map]
    rw [hm, e, e, (h n).2]

/-- Equal seams give equal surfaces. -/
theorem stateSurface_congr {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State} {mate mate' : D.StateMark o s ⊕ D'.StateMark o' s' →
      D.StateMark o s ⊕ D'.StateMark o' s'} (e : mate = mate') (h : IsSeamPairing (stateMate mate))
    (h' : IsSeamPairing (stateMate mate')) (j : TwoPoint D D' → TwoPoint D D' → Prop) :
    stateSurface h j = stateSurface h' j := by
  subst e; rfl

/-- A seam pairing of marks is an involution that exchanges starts and ends. -/
theorem startsAt_of_isSeamPairing {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State} {mate : D.StateMark o s ⊕ D'.StateMark o' s' →
      D.StateMark o s ⊕ D'.StateMark o' s'} (h : IsSeamPairing (stateMate mate)) :
    Involutive mate ∧ ∀ m, startsAt (mate m) = !startsAt m := by
  have e : ∀ n, EndMark.isEntry (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') n) = startsAt n :=
    by rintro (⟨c, t⟩ | ⟨c, t⟩) <;> cases t <;> rfl
  refine ⟨fun m => ?_, fun m => ?_⟩
  · have hh := congrArg (Sum.map (D.markEquiv o s).symm (D'.markEquiv o' s').symm)
      (h.1 (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m))
    simpa [stateMate, Sum.map_map] using hh
  · have hh := h.2 (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m)
    rw [← e, ← e, ← hh]
    simp [stateMate, Sum.map_map]

variable {D D' D'' E : PD}

/-- The seams given by pairs of marks; other marks are fixed. -/
def pairing {α : Type} [DecidableEq α] (ps : List (α × α)) (m : α) : α :=
  ((ps ++ ps.map Prod.swap).find? fun p => decide (p.1 = m)).elim m Prod.snd

/-- The darts of a diagram, crossing by crossing. -/
def darts (D : PD) : List D.Dart :=
  (List.finRange D.numCrossings).flatMap fun c => ([0, 1, 2, 3] : List (ZMod 4)).map fun i => (c, i)

/-- The darts of two diagrams as points. -/
def points (D D' : PD) : List (TwoPoint D D') :=
  ((darts D).map fun d => inl (inl d)) ++ (darts D').map fun d => inr (inl d)

/-- The number of a point of two diagrams. -/
def pointNo : TwoPoint D D' → Fin 24
  | inl (inl d) => (dartNo d).castLE (by decide)
  | inr (inl d) => (dartNo d).natAdd 12
  | _ => 0

/-- The first point with a label. -/
def pointRep {n : ℕ} (t : Fin 24 → Fin n)
    (h : ∀ r, ((points D D').find? fun p => t (pointNo p) == r).isSome) (r : Fin n) :
    TwoPoint D D' :=
  ((points D D').find? fun p => t (pointNo p) == r).get (h r)

/-- The first point with a label has it. -/
theorem pointRep_label {n : ℕ} (t : Fin 24 → Fin n)
    (h : ∀ r, ((points D D').find? fun p => t (pointNo p) == r).isSome) (r : Fin n) :
    t (pointNo (pointRep t h r)) = r := by
  have := List.find?_some (p := fun p : TwoPoint D D' => t (pointNo p) == r)
    (Option.some_get (h r)).symm
  exact beq_iff_eq.1 this

/-- From a dart to the first dart joined with it. -/
def jumpOf (J : D.Dart → D'.Dart → Bool) : TwoPoint D D' → TwoPoint D D'
  | inl (inl u) => ((darts D').find? (J u)).elim (inl (inl u)) fun v => inr (inl v)
  | inr (inl v) => ((darts D).find? fun u => J u v).elim (inr (inl v)) fun u => inl (inl u)
  | p => p

/-- A jump stays or follows a join. -/
theorem jumpOf_spec (J : D.Dart → D'.Dart → Bool) (p : TwoPoint D D') :
    jumpOf J p = p ∨ dartJoin J p (jumpOf J p) ∨ dartJoin J (jumpOf J p) p := by
  rcases p with (u | l) | (v | l)
  · rcases h : (darts D').find? (J u) with _ | v
    · exact .inl (by simp [jumpOf, h])
    · exact .inr (.inl ⟨u, v, rfl, by simp [jumpOf, h], List.find?_some h⟩)
  · exact .inl rfl
  · rcases h : (darts D).find? (fun u => J u v) with _ | u
    · exact .inl (by simp [jumpOf, h])
    · exact .inr (.inr ⟨u, v, by simp [jumpOf, h], rfl, List.find?_some (p := fun u => J u v) h⟩)
  · exact .inl rfl

variable {o : D.Orientation} {o' : D'.Orientation} {o'' : D''.Orientation} {oE : E.Orientation}
  {s : D.State} {s' : D'.State} {s'' : D''.State} {sE : E.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
    D'.StateMark o' s' ⊕ D''.StateMark o'' s''}

/-- Elements between which a step stays or moves along a relation are related to its iterates. -/
theorem eqvGen_iterate {α : Type*} {r : α → α → Prop} (f : α → α)
    (hf : ∀ a, f a = a ∨ EqvGen r a (f a)) (n : ℕ) (a : α) : EqvGen r a (f^[n] a) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases hf (f^[n] a) with h | h
    · rwa [h]
    · exact ih.trans _ _ _ h

/-- The step that a route prescribes at a point: along an edge, an oriented arc,
    a seam or a jump. -/
def routeStep (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (J : D.Dart → D'.Dart → Bool) (route : Fin 24 → Fin 5) (p : TwoPoint D D') : TwoPoint D D' :=
  ![p, D.pointEdge D' p, D.pointStop D' o o' s s' p, pointSeam mate p, jumpOf J p]
    (route (pointNo p))

/-- A routed step is a step between points. -/
theorem routeStep_spec {J : D.Dart → D'.Dart → Bool} (route : Fin 24 → Fin 5) (p : TwoPoint D D') :
    routeStep mate J route p = p ∨
      EqvGen (PointStep mate (dartJoin J)) p (routeStep mate J route p) := by
  unfold routeStep
  generalize route (pointNo p) = i
  fin_cases i
  · exact .inl rfl
  · exact .inr (.rel _ _ (.inl rfl))
  · exact .inr (.rel _ _ (.inr (.inl rfl)))
  · exact .inr (.rel _ _ (.inr (.inr (.inl rfl))))
  · rcases jumpOf_spec J p with h | h | h
    exacts [.inl h, .inr (.rel _ _ (.inr (.inr (.inr h)))),
      .inr (.symm _ _ (.rel _ _ (.inr (.inr (.inr h)))))]

/-- The regions of a surface from a table, with a route from every point to the first of its
label. -/
def regionTable {J : D.Dart → D'.Dart → Bool} {n : ℕ} (t : Fin 24 → Fin n) (route : Fin 24 → Fin 5)
    (hrep : ∀ r, ((points D D').find? fun p => t (pointNo p) == r).isSome)
    (hstep : ∀ p, t (pointNo (D.pointEdge D' p)) = t (pointNo p) ∧
      t (pointNo (D.pointStop D' o o' s s' p)) = t (pointNo p) ∧
      t (pointNo (pointSeam mate p)) = t (pointNo p))
    (hjoin : ∀ u v, J u v = true → t ((dartNo u).castLE (by decide)) = t ((dartNo v).natAdd 12))
    (hroute : ∀ p, (routeStep mate J route)^[12] p = pointRep t hrep (t (pointNo p))) :
    PointLabelling mate (dartJoin J) (Fin n) where
  label p := t (pointNo p)
  step p q hpq := by
    rcases hpq with rfl | rfl | rfl | ⟨u, v, rfl, rfl, h⟩
    exacts [(hstep p).1.symm, (hstep p).2.1.symm, (hstep p).2.2.symm, hjoin u v h]
  surjective r := ⟨pointRep t hrep r, pointRep_label t hrep r⟩
  connected p q e := by
    have key := fun x => hroute x ▸ eqvGen_iterate _ (routeStep_spec (mate := mate) (J
        := J) route) 12 x
    exact (key p).trans _ _ _ ((congrArg (pointRep t hrep) e) ▸ (key q).symm _ _)

/-- The boundary curves of a surface from a table. -/
def curveTable {n : ℕ} (t : Fin 24 → Fin n) (route : Fin 24 → Fin 5)
    (hrep : ∀ r, ((points D D').find? fun p => t (pointNo p) == r).isSome)
    (hstep : ∀ p, t (pointNo (D.pointEdge D' p)) = t (pointNo p) ∧
      t (pointNo (D.pointStop D' o o' s s' p)) = t (pointNo p) ∧
      t (pointNo (pointSeam mate p)) = t (pointNo p))
    (hroute : ∀ p, (routeStep mate (fun _ _ => false) route)^[12] p =
      pointRep t hrep (t (pointNo p))) :
    PointLabelling mate (fun _ _ => False) (Fin n) where
  label p := t (pointNo p)
  step p q hpq := by
    rcases hpq with rfl | rfl | rfl | h
    exacts [(hstep p).1.symm, (hstep p).2.1.symm, (hstep p).2.2.symm, h.elim]
  surjective r := ⟨pointRep t hrep r, pointRep_label t hrep r⟩
  connected p q e := by
    have key := fun x => hroute x ▸ eqvGen_iterate _
      (routeStep_spec (mate := mate) (J := fun _ _ => false) route) 12 x
    refine ((key p).trans _ _ _ ((congrArg (pointRep t hrep) e) ▸ (key q).symm _ _)).mono ?_
    rintro a b (h | h | h | ⟨u, v, -, -, h⟩)
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), absurd h Bool.false_ne_true]

/-- A number of a label of one of two surfaces. -/
def labelNo {n n' : ℕ} : Fin n ⊕ Fin n' → Fin (n + n') :=
  Sum.elim (Fin.castAdd n') (Fin.natAdd n)

/-- The labels of two surfaces. -/
def labels (n n' : ℕ) : List (Fin n ⊕ Fin n') :=
  (List.finRange n).map inl ++ (List.finRange n').map inr

/-- The first label over a glued label. -/
def glueRep {n n' G : ℕ} (g : Fin (n + n') → Fin G)
    (h : ∀ r, ((labels n n').find? fun a => g (labelNo a) == r).isSome) (r : Fin G) :
    Fin n ⊕ Fin n' :=
  ((labels n n').find? fun a => g (labelNo a) == r).get (h r)

/-- The first label over a glued label lies over it. -/
theorem glueRep_label {n n' G : ℕ} (g : Fin (n + n') → Fin G)
    (h : ∀ r, ((labels n n').find? fun a => g (labelNo a) == r).isSome) (r : Fin G) :
    g (labelNo (glueRep g h r)) = r := by
  have := List.find?_some (p := fun a : Fin n ⊕ Fin n' => g (labelNo a) == r)
    (Option.some_get (h r)).symm
  exact beq_iff_eq.1 this

variable {join : TwoPoint D D' → TwoPoint D D' → Prop}
  {join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop}

/-- The exchange of the two labels at a middle dart. -/
def middleJump {n n' : ℕ} (L : PointLabelling mate join (Fin n))
    (L' : PointLabelling mate' join' (Fin n')) (d : D'.Dart) (a : Fin n ⊕ Fin n') :
    Fin n ⊕ Fin n' :=
  if a = inl (L.label (inr (inl d))) then inr (L'.label (inl (inl d)))
  else if a = inr (L'.label (inl (inl d))) then inl (L.label (inr (inl d))) else a

/-- The regions of two glued surfaces from a table, with a route from every label to the first
over its glued label: at a label the middle dart at which to change sides. -/
def glueTable {n n' G : ℕ}
    (L : PointLabelling mate join (Fin n)) (L' : PointLabelling mate' join' (Fin n'))
    (g : Fin (n + n') → Fin G) (route : Fin (n + n') → ℕ)
    (hrep : ∀ r, ((labels n n').find? fun a => g (labelNo a) == r).isSome)
    (middle : ∀ p, g (labelNo (inl (L.label (inr p)))) = g (labelNo (inr (L'.label (inl p)))))
    (hroute : ∀ a, (fun a => ((darts D')[route
        (labelNo a)]?).elim a fun d => middleJump L L' d a)^[8]
      a = glueRep g hrep (g (labelNo a))) :
    GlueLabelling L L' (Fin G) where
  glue a := g (labelNo a)
  middle := middle
  surjective r := ⟨glueRep g hrep r, glueRep_label g hrep r⟩
  connected a b e := by
    have key := fun x => hroute x ▸ eqvGen_iterate (r := MidStep L L')
      (fun a => ((darts D')[route (labelNo a)]?).elim a fun d => middleJump L L' d a) (fun a => by
      rcases (darts D')[route (labelNo a)]? with _ | d
      · exact .inl rfl
      · show middleJump L L' d a = a ∨ EqvGen (MidStep L L') a (middleJump L L' d a)
        unfold middleJump
        split
        · rename_i h; exact .inr (.rel _ _ ⟨inl d, h, rfl⟩)
        · split
          · rename_i h; exact .inr (.symm _ _ (.rel _ _ ⟨inl d, rfl, h⟩))
          · exact .inl rfl) 8 x
    exact (key a).trans _ _ _ ((congrArg (glueRep g hrep) e) ▸ (key b).symm _ _)

/-- The marks of a state. -/
def stateMarks (D : PD) (o : D.Orientation) (s : D.State) : List (D.StateMark o s) :=
  (List.finRange D.numCrossings).flatMap fun c =>
    if h : D.IsDisorientedAt o s c then [(⟨c, h⟩, false), (⟨c, h⟩, true)] else []

/-- The number of a mark among three crossings. -/
def markNo (m : D.StateMark o s) : Fin 6 :=
  Fin.ofNat 6 (m.1.1.val * 2 + m.2.toNat)

/-- The number of an end, the two at one middle mark being one. -/
def endNo : GlueEnd D D' D'' o o' o'' s s' s'' → Fin 18
  | inl (inl m) => (markNo m).castLE (by decide)
  | inl (inr m) => ((markNo m).natAdd 6).castLE (by decide)
  | inr (inl m) => ((markNo m).natAdd 6).castLE (by decide)
  | inr (inr m) => (markNo m).natAdd 12

/-- The ends of seams of two glued surfaces. -/
def glueEnds : List (GlueEnd D D' D'' o o' o'' s s' s'') :=
  ((stateMarks D o s).map fun m => inl (inl m)) ++
    ((stateMarks D' o' s').map fun m => inl (inr m)) ++
      (stateMarks D'' o'' s'').map fun m => inr (inr m)

/-- The first end with a label. -/
def endRep {z : ℕ} (t : Fin 18 → Fin z)
    (h : ∀ r, ((glueEnds (D := D) (D' := D') (D'' := D'') (o := o) (o' := o') (o'' := o'') (s := s)
      (s' := s') (s'' := s'')).find? fun m => t (endNo m) == r).isSome) (r : Fin z) :
    GlueEnd D D' D'' o o' o'' s s' s'' :=
  (glueEnds.find? fun m => t (endNo m) == r).get (h r)

/-- The first end with a label has it. -/
theorem endRep_label {z : ℕ} (t : Fin 18 → Fin z)
    (h : ∀ r, ((glueEnds (D := D) (D' := D') (D'' := D'') (o := o) (o' := o') (o'' := o'') (s := s)
      (s' := s') (s'' := s'')).find? fun m => t (endNo m) == r).isSome) (r : Fin z) :
    t (endNo (endRep t h r)) = r := by
  have := List.find?_some (p := fun m : GlueEnd D D' D'' o o' o'' s s' s'' => t (endNo m) == r)
    (Option.some_get (h r)).symm
  exact beq_iff_eq.1 this

/-- The step that a route prescribes at an end, by the surface and the number of the end: to the
other end of the seam or across the middle mark. -/
def endStep
    (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
      D'.StateMark o' s' ⊕ D''.StateMark o'' s'')
    (route : Fin 2 → Fin 18 → Fin 3) (m : GlueEnd D D' D'' o o' o'' s s' s'') :
    GlueEnd D D' D'' o o' o'' s s' s'' :=
  ![m, Sum.map mate mate' m,
    Sum.elim (Sum.elim (fun a => inl (inl a)) fun a => inr (inl a))
      (Sum.elim (fun a => inl (inr a)) fun a => inr (inr a)) m]
    (route (if m.isLeft then 0 else 1) (endNo m))

/-- A routed step between ends is one of the seams' classes. -/
theorem endStep_spec (route : Fin 2 → Fin 18 → Fin 3) (m : GlueEnd D D' D'' o o' o'' s s' s'') :
    endStep mate mate' route m = m ∨
      EqvGen (fun a b => ∃ f ∈ seamTwin mate mate', f a = b) m (endStep mate mate' route m) := by
  unfold endStep
  generalize route (if m.isLeft then 0 else 1) (endNo m) = i
  fin_cases i
  · exact .inl rfl
  · exact .inr (.rel _ _ ⟨_, List.mem_cons_self, rfl⟩)
  · exact .inr (.rel _ _ ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), rfl⟩)

/-- The seams of two glued surfaces from a table, with a route from every end to the first of its
label: at an end whether to follow a seam or to pass a middle mark. -/
def seamTable {z : ℕ} (t : Fin 18 → Fin z) (route : Fin 2 → Fin 18 → Fin 3)
    (hrep : ∀ r, ((glueEnds (D := D) (D' := D') (D'' := D'') (o := o) (o' := o') (o'' := o'')
      (s := s) (s' := s') (s'' := s'')).find? fun m => t (endNo m) == r).isSome)
    (hmate : ∀ m, t (endNo (Sum.map mate mate' m)) = t (endNo m))
    (hroute : ∀ m, (endStep mate mate' route)^[10] m = endRep t hrep (t (endNo m))) :
    SeamLabelling mate mate' (Fin z) where
  label m := t (endNo m)
  step f hf m := by
    simp only [seamTwin, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hmate m
    · rcases m with (a | a) | (a | a) <;> rfl
  rep := endRep t hrep
  label_rep := endRep_label t hrep
  connected m := hroute m ▸ eqvGen_iterate _ (endStep_spec route) 10 m

variable {mate₂ : D.StateMark o s ⊕ E.StateMark oE sE → D.StateMark o s ⊕ E.StateMark oE sE}
  {mate₂' : E.StateMark oE sE ⊕ D''.StateMark o'' s'' →
    E.StateMark oE sE ⊕ D''.StateMark o'' s''}
  {join₂ : TwoPoint D E → TwoPoint D E → Prop} {join₂' : TwoPoint E D'' → TwoPoint E D'' → Prop}
  {h : IsSeamPairing (stateMate mate)} {h' : IsSeamPairing (stateMate mate')}
  {h₂ : IsSeamPairing (stateMate mate₂)} {h₂' : IsSeamPairing (stateMate mate₂')}
  {n n' n₂ n₂' k k' k₂ k₂' G z : ℕ}
  {L : PointLabelling mate join (Fin n)} {L' : PointLabelling mate' join' (Fin n')}
  {L₂ : PointLabelling mate₂ join₂ (Fin n₂)} {L₂' : PointLabelling mate₂' join₂' (Fin n₂')}

/-- **Composites with equal tables are equal morphisms.** -/
theorem ofSurface_comp_eq {R : Type} [CommRing R] {ω : Rˣ}
    (Γ : GlueLabelling L L' (Fin G)) (Γ₂ : GlueLabelling L₂ L₂' (Fin G))
    (Λ : SeamLabelling mate mate' (Fin z)) (Λ₂ : SeamLabelling mate₂ mate₂' (Fin z))
    (M : PointLabelling mate (fun _ _ => False) (Fin k))
    (M' : PointLabelling mate' (fun _ _ => False) (Fin k'))
    (M₂ : PointLabelling mate₂ (fun _ _ => False) (Fin k₂))
    (M₂' : PointLabelling mate₂' (fun _ _ => False) (Fin k₂'))
    (ρ : Fin k → Fin n) (ρ' : Fin k' → Fin n') (ρ₂ : Fin k₂ → Fin n₂) (ρ₂' : Fin k₂' → Fin n₂')
    (hρ : ∀ p, ρ (M.label p) = L.label p) (hρ' : ∀ p, ρ' (M'.label p) = L'.label p)
    (hρ₂ : ∀ p, ρ₂ (M₂.label p) = L₂.label p) (hρ₂' : ∀ p, ρ₂' (M₂'.label p) = L₂'.label p)
    (hbot : ∀ p, Γ.glue (inl (L.label (inl p))) = Γ₂.glue (inl (L₂.label (inl p))))
    (htop : ∀ p, Γ.glue (inr (L'.label (inr p))) = Γ₂.glue (inr (L₂'.label (inr p))))
    (hbotSeam : ∀ m, Λ.label (inl (inl m)) = Λ₂.label (inl (inl m)))
    (htopSeam : ∀ m, Λ.label (inr (inr m)) = Λ₂.label (inr (inr m)))
    (hside : ∀ r i, Γ.side (Λ.rep r) i = Γ₂.side (Λ₂.rep r) i)
    (heuler : ∀ g, Γ₂.eulerValue ρ₂ ρ₂' g = Γ.eulerValue ρ ρ' g) :
    (DisCob.ofSurface (stateSurface h join) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (stateSurface h' join') =
      DisCob.ofSurface (stateSurface h₂ join₂) ≫ DisCob.ofSurface (stateSurface h₂' join₂') := by
  refine (DisCob.ofCobordism_comp _ _).trans (Eq.trans ?_ (DisCob.ofCobordism_comp _ _).symm)
  refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
  refine glue_isHomeomorphic_seams Γ Γ₂ Λ Λ₂ hbot htop hbotSeam htopSeam hside fun C => ?_
  rw [Γ₂.euler_comp M₂ M₂' hρ₂ hρ₂', Γ.euler_comp M M' hρ hρ', Equiv.apply_symm_apply]
  exact heuler _

end ClarkMorrisonWalker.TableLabels

end
