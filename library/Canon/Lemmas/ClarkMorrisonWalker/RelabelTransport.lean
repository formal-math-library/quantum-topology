/-
The surfaces of a diagram read on a relabelled record of it.
-/
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.Lemmas.ClarkMorrisonWalker.SaddleComposite
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# Saddles and products on a relabelled record

Renaming the crossings, turning the darts at each of them and renaming the closed curves without
crossings, so that edges, over strands and directions correspond, gives an isomorphism of the
disoriented smoothings at corresponding states.  It carries saddles to saddles, and the surface of
a relabelling is the product carried along it at one end.

## Main definitions and results

* `ClarkMorrisonWalker.DartRenaming`, `DartRenaming.smoothingIso`;
* `ClarkMorrisonWalker.DartRenaming.saddle_carry`: saddles go to saddles;
* `ClarkMorrisonWalker.relabelSurface_comp_saddle`: the surfaces of a relabelling commute with
  saddles.
-/

namespace ClarkMorrisonWalker

open Diagram Diagram.PD Relation Sum Function BarNatan

/-- A renaming of crossings, darts and closed curves without crossings under which two oriented
diagrams correspond. -/
structure DartRenaming (D : PD) (o : D.Orientation) (D' : PD) (o' : D'.Orientation) where
  /-- The renaming of crossings. -/
  crossing : D.Crossing ≃ D'.Crossing
  /-- The turn of the darts at each crossing. -/
  turn : D.Crossing → ZMod 4
  /-- The renaming of closed curves without crossings. -/
  loop : Fin D.loops ≃ Fin D'.loops
  edge_eq : ∀ d : D.Dart, D'.edge (crossing d.1, d.2 + turn d.1) =
    (crossing (D.edge d).1, (D.edge d).2 + turn (D.edge d).1)
  isOver_eq : ∀ d : D.Dart, D'.isOver (crossing d.1, d.2 + turn d.1) = D.isOver d
  out_eq : ∀ d : D.Dart, o'.out (crossing d.1, d.2 + turn d.1) = o.out d

/-- A map of marks read on the smoothings. -/
theorem stateMate_markEquiv {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State}
    (mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s')
    (y : D.StateMark o s ⊕ D'.StateMark o' s') :
    stateMate mate (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') y) =
      Sum.map (D.markEquiv o s) (D'.markEquiv o' s') (mate y) := by
  simp [stateMate, Sum.map_map]

namespace DartRenaming

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} (F : DartRenaming D o D' o')

/-- The renaming of darts. -/
def dart : D.Dart ≃ D'.Dart where
  toFun d := (F.crossing d.1, d.2 + F.turn d.1)
  invFun d := (F.crossing.symm d.1, d.2 - F.turn (F.crossing.symm d.1))
  left_inv d := by simp
  right_inv d := by simp

/-- The renaming of points. -/
def point : D.Dart ⊕ Fin D.loops ≃ D'.Dart ⊕ Fin D'.loops := F.dart.sumCongr F.loop

/-- The state of the new record that resolves each crossing as the old one does. -/
def state (s : D.State) : D'.State := s ∘ F.crossing.symm

theorem dart_fst (d : D.Dart) : (F.dart d).1 = F.crossing d.1 := rfl

theorem edge_dart (d : D.Dart) : D'.edge (F.dart d) = F.dart (D.edge d) := F.edge_eq d

theorem out_dart (d : D.Dart) : o'.out (F.dart d) = o.out d := F.out_eq d

theorem rot_dart (d : D.Dart) : D'.rot (F.dart d) = F.dart (D.rot d) :=
  Prod.ext rfl (add_right_comm _ _ _)

theorem state_crossing (s : D.State) (c : D.Crossing) : F.state s (F.crossing c) = s c :=
  congrArg s (F.crossing.symm_apply_apply c)

theorem smooth_dart (s : D.State) (d : D.Dart) :
    D'.smooth (F.state s) (F.dart d) = F.dart (D.smooth s d) := by
  unfold PD.smooth
  rw [show D'.isOver (F.dart d) = D.isOver d from F.isOver_eq d,
    show F.state s (F.dart d).1 = s d.1 from F.state_crossing s d.1]
  split_ifs
  · exact Prod.ext rfl (add_right_comm _ _ _)
  · exact Prod.ext rfl (sub_add_eq_add_sub _ _ _).symm

/-- The oriented states correspond. -/
theorem orientedState_crossing (c : D.Crossing) :
    D'.orientedState o' (F.crossing c) = D.orientedState o c := by
  have key : ∀ (f g : ZMod 4 → Bool) (u w q : _) , (∀ j, g (j + q) = f j) →
      (∀ j, f (j + 2) = !f j) →
      (∀ j : ZMod 4, (decide (j + q = 1 ∨ j + q = 3) == w) = (decide (j = 1 ∨ j = 3) == u)) →
      ((g 0 == g 1) == w) = ((f 0 == f 1) == u) := by
    decide
  rw [D'.orientedState_apply, D.orientedState_apply]
  refine key (fun j => o.out (c, j)) (fun j => o'.out (F.crossing c, j)) _ _ (F.turn c)
    (fun j => F.out_eq (c, j)) (fun j => o.out_opp (c, j)) fun j => ?_
  rw [← D'.isOver_eq, ← D.isOver_eq]
  exact F.isOver_eq (c, j)

/-- Corresponding states resolve corresponding crossings alike. -/
theorem isDisorientedAt_crossing (s : D.State) (c : D.Crossing) :
    D'.IsDisorientedAt o' (F.state s) (F.crossing c) ↔ D.IsDisorientedAt o s c :=
  iff_of_eq (congrArg₂ (· ≠ ·) (F.state_crossing s c) (F.orientedState_crossing c))

/-- The darts at the sides of the marks correspond. -/
theorem dart_sideDart (c : D.Crossing) (k b : Bool) :
    F.dart (D.sideDart o c k b) = D'.sideDart o' (F.crossing c) k b := by
  obtain ⟨hk, hb⟩ := D.out_sideDart o c k b
  exact D'.eq_sideDart o' ((F.out_dart _).trans hk)
    (by rw [F.rot_dart]; exact (F.out_dart _).trans hb)

theorem markStop_dart (s : D.State) (d : D.Dart) :
    D'.markStop o' (F.state s) (F.dart d) = F.dart (D.markStop o s d) := by
  unfold markStop
  by_cases h : D.IsDisorientedAt o s d.1
  · rw [if_pos h, if_pos (show D'.IsDisorientedAt o' (F.state s) (F.dart d).1 from
      (F.isDisorientedAt_crossing s d.1).2 h)]
  · rw [if_neg h, if_neg (show ¬D'.IsDisorientedAt o' (F.state s) (F.dart d).1 from
      fun h' => h ((F.isDisorientedAt_crossing s d.1).1 h')), F.smooth_dart]

/-- What is generated by corresponding steps corresponds. -/
theorem eqvGen_iff {r : D.Dart → D.Dart → Prop} {r' : D'.Dart → D'.Dart → Prop}
    (h : ∀ u v, r' (F.dart u) (F.dart v) ↔ r u v) (u v : D.Dart) :
    EqvGen r' (F.dart u) (F.dart v) ↔ EqvGen r u v := by
  constructor
  · intro huv
    have key : ∀ {x y}, EqvGen r' x y → EqvGen r (F.dart.symm x) (F.dart.symm y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        refine .rel _ _ ((h _ _).1 ?_)
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      | refl x => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    simpa using key huv
  · intro huv
    induction huv with
    | rel u v huv => exact .rel _ _ ((h u v).2 huv)
    | refl x => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem strandStep_dart (s : D.State) (u v : D.Dart) :
    D'.StrandStep o' (F.state s) (F.dart u) (F.dart v) ↔ D.StrandStep o s u v := by
  unfold StrandStep
  rw [F.edge_dart, F.markStop_dart]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- Darts on one circle go to darts on one circle. -/
theorem dartCircle_dart_eq_iff (s : D.State) (u v : D.Dart) :
    D'.dartCircle (F.state s) (F.dart u) = D'.dartCircle (F.state s) (F.dart v) ↔
      D.dartCircle s u = D.dartCircle s v := by
  rw [D'.dartCircle_eq_iff_circleSetoid, D.dartCircle_eq_iff_circleSetoid]
  refine F.eqvGen_iff (fun u v => ?_) u v
  rw [F.edge_dart, F.smooth_dart]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The circle under the new names. -/
def circleMap (s : D.State) : D.Circle s → D'.Circle (F.state s) :=
  Sum.elim (fun x => D'.dartCircle (F.state s) (F.dart x.1))
    fun l => D'.loopCircle (F.state s) (F.loop l)

theorem circleMap_dartCircle (s : D.State) (d : D.Dart) :
    F.circleMap s (D.dartCircle s d) = D'.dartCircle (F.state s) (F.dart d) :=
  (F.dartCircle_dart_eq_iff s _ _).2
    (congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s _).2
      (D.isFirstOnCircle_circleRoot s d))))

theorem circleMap_bijective (s : D.State) : Bijective (F.circleMap s) := by
  constructor
  · intro C C' h
    rcases D.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases D.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · rw [F.circleMap_dartCircle, F.circleMap_dartCircle] at h
      exact (F.dartCircle_dart_eq_iff s d d').1 h
    · exact absurd ((F.circleMap_dartCircle s d).symm.trans h) (D'.dartCircle_ne_loopCircle _ _ _)
    · exact absurd ((F.circleMap_dartCircle s d').symm.trans h.symm)
        (D'.dartCircle_ne_loopCircle _ _ _)
    · exact congrArg Sum.inr (F.loop.injective (Sum.inr.inj h))
  · intro C
    rcases D'.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨D.dartCircle s (F.dart.symm d),
        (F.circleMap_dartCircle s _).trans (by rw [Equiv.apply_symm_apply])⟩
    · exact ⟨D.loopCircle s (F.loop.symm l), congrArg Sum.inr (F.loop.apply_symm_apply l)⟩

/-- Circles without marks go to circles without marks. -/
noncomputable def circle (s : D.State) : D.UnmarkedCircle o s ≃ D'.UnmarkedCircle o' (F.state s) :=
  (Equiv.ofBijective _ (F.circleMap_bijective s)).subtypeEquiv fun C => by
    refine F.dart.forall_congr fun {d} => ?_
    show _ ↔ (D'.IsDisorientedAt o' (F.state s) (F.crossing d.1) →
      D'.dartCircle (F.state s) (F.dart d) ≠ F.circleMap s C)
    rw [F.isDisorientedAt_crossing, ← F.circleMap_dartCircle,
      Ne, Ne, (F.circleMap_bijective s).injective.eq_iff]

/-- Disoriented crossings go to disoriented crossings. -/
def cut (s : D.State) :
    {c : D.Crossing // D.IsDisorientedAt o s c} ≃
      {c : D'.Crossing // D'.IsDisorientedAt o' (F.state s) c} :=
  F.crossing.subtypeEquiv fun c => (F.isDisorientedAt_crossing s c).symm

/-- A piece under the new names. -/
noncomputable def pieceMap (s : D.State) :
    Piece (D.disorientedSmoothing o s) → Piece (D'.disorientedSmoothing o' (F.state s)) :=
  Sum.map (F.circle s) (Prod.map (F.cut s) id)

/-- A point on a piece is, under the new names, on the new piece. -/
theorem liesOn_point_iff (s : D.State) (p : D.Dart ⊕ Fin D.loops)
    (a : Piece (D.disorientedSmoothing o s)) :
    D'.LiesOnPiece o' (F.state s) (F.point p) (F.pieceMap s a) ↔ D.LiesOnPiece o s p a := by
  rcases a with C | x
  · have e : Sum.elim (D'.dartCircle (F.state s)) (D'.loopCircle (F.state s)) (F.point p) =
        F.circleMap s (Sum.elim (D.dartCircle s) (D.loopCircle s) p) := by
      rcases p with d | l
      · exact (F.circleMap_dartCircle s d).symm
      · rfl
    show Sum.elim _ _ _ = F.circleMap s C.1 ↔ _
    rw [e]
    exact (F.circleMap_bijective s).injective.eq_iff
  · rcases p with d | l
    · show EqvGen _ _ (F.dart d) ↔ EqvGen _ _ d
      rw [markDart_eq_sideDart, markDart_eq_sideDart]
      show EqvGen _ (D'.sideDart o' (F.crossing x.1.1) false x.2) _ ↔ _
      rw [← F.dart_sideDart]
      exact F.eqvGen_iff (F.strandStep_dart s) _ _
    · exact Iff.rfl

/-- **The smoothings at corresponding states are isomorphic.** -/
noncomputable def smoothingIso (s : D.State) :
    SmoothingIso (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' (F.state s)) where
  circle := F.circle s
  source := F.cut s
  sink := F.cut s
  interval_source c b := by
    let y := (D.disorientedSmoothing o s).interval (c, b)
    let z := (D'.disorientedSmoothing o' (F.state s)).interval.symm (F.cut s y.1, y.2)
    have h₁ := liesOn_sideDart_sink (D := D') (o := o') (s := F.state s) z
    rw [Equiv.apply_symm_apply] at h₁
    have h₂ := (F.liesOn_point_iff s _ _).2 (liesOn_sideDart_sink (D := D) (o := o) (s := s) (c, b))
    have e : F.point (.inl (D.sideDart o y.1.1 true y.2)) =
        .inl (D'.sideDart o' (F.cut s y.1).1 true y.2) := congrArg Sum.inl (F.dart_sideDart _ _ _)
    rw [e] at h₂
    have hz : z = (F.cut s c, b) := Sum.inr.inj (liesOn_unique h₁ h₂)
    exact (congrArg (D'.disorientedSmoothing o' (F.state s)).interval hz.symm).trans
      (Equiv.apply_symm_apply _ _)

theorem pieceMap_eq (s : D.State) : F.pieceMap s = (F.smoothingIso s).piece := by
  funext a
  rcases a with C | x <;> rfl

/-- A mark under the new names keeps its kind. -/
theorem mark_markEquiv (s : D.State) (y : D.StateMark o s) :
    (F.smoothingIso s).mark (D.markEquiv o s y) =
      D'.markEquiv o' (F.state s) (F.cut s y.1, y.2) := by
  obtain ⟨c, _ | _⟩ := y <;> rfl

variable (s t : D.State)

/-- **Saddles go to saddles.** -/
theorem saddle_carry :
    (D'.saddleSurface o' (F.state s) (F.state t)).IsHomeomorphic
      ((D.saddleSurface o s t).carry (F.smoothingIso s) (F.smoothingIso t)) := by
  refine DisorientedSurface.ofJoins_isHomeomorphic_carry _ _ _ _ (fun m => ?_) fun a b => ?_
  · obtain ⟨y, rfl⟩ :=
      ((D.markEquiv o s).sumCongr (D.markEquiv o t)).surjective m
    rcases y with ⟨⟨c, hc⟩, k⟩ | ⟨⟨c, hc⟩, k⟩
    · by_cases h : D.IsDisorientedAt o t c
      · simp [stateMate, saddleMate, SmoothingIso.endMark, Equiv.sumCongr_apply, mark_markEquiv,
          cut, h, F.isDisorientedAt_crossing]
      · simp [stateMate, saddleMate, SmoothingIso.endMark, Equiv.sumCongr_apply, mark_markEquiv,
          cut, h, F.isDisorientedAt_crossing]
    · by_cases h : D.IsDisorientedAt o s c
      · simp [stateMate, saddleMate, SmoothingIso.endMark, Equiv.sumCongr_apply, mark_markEquiv,
          cut, h, F.isDisorientedAt_crossing]
      · simp [stateMate, saddleMate, SmoothingIso.endMark, Equiv.sumCongr_apply, mark_markEquiv,
          cut, h, F.isDisorientedAt_crossing]
  · rw [← F.pieceMap_eq, ← F.pieceMap_eq]
    constructor
    · rintro ⟨p, q, ⟨x, rfl, rfl⟩, hp, hq⟩
      obtain ⟨x, rfl⟩ := F.point.surjective x
      refine ⟨_, _, ⟨x, rfl, rfl⟩, ?_, ?_⟩
      · rcases a with a | a <;> cases hp
        exact .inl ((F.liesOn_point_iff s x a).1 ‹_›)
      · rcases b with b | b <;> cases hq
        exact .inr ((F.liesOn_point_iff t x b).1 ‹_›)
    · rintro ⟨p, q, ⟨x, rfl, rfl⟩, hp, hq⟩
      refine ⟨_, _, ⟨F.point x, rfl, rfl⟩, ?_, ?_⟩
      · rcases a with a | a <;> cases hp
        exact .inl ((F.liesOn_point_iff s x a).2 ‹_›)
      · rcases b with b | b <;> cases hq
        exact .inr ((F.liesOn_point_iff t x b).2 ‹_›)

end DartRenaming

section record

variable {X Y : OrientedTangleDiagram []} {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
  {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}

/-- The renaming of a relabelling. -/
def relabelRenaming (h : X.IsRelabelling Y e r π) :
    DartRenaming X.toCode.1 X.toCode.2 Y.toCode.1 Y.toCode.2 where
  crossing := e
  turn c := id (r c)
  loop := π
  edge_eq d := by
    have := h.1 (inr ⟨d.1, d.2⟩)
    refine (congrArg OrientedTangleDiagram.dartOf this).trans ?_
    generalize hx : X.arcs.pair (inr ⟨d.1, d.2⟩) = x
    have hd : X.toCode.1.edge d = OrientedTangleDiagram.dartOf x :=
      congrArg OrientedTangleDiagram.dartOf hx
    rw [hd]
    rcases x with q | ⟨c, p⟩
    · exact q.elim0
    · rfl
  isOver_eq d := by
    have key : ∀ (i : ZMod 4) (q : Fin 4) (u : Bool),
        (decide (i + (id q : ZMod 4) = 1 ∨ i + (id q : ZMod 4) = 3) ==
          (u != decide (q = 1 ∨ q = 3))) = (decide (i = 1 ∨ i = 3) == u) := by
      decide
    show PD.overOfOdd Y.oddOver (e d.1, d.2 + _) = PD.overOfOdd X.oddOver d
    exact (congrArg (fun u => decide _ == u) (h.2.1 d.1)).trans (key _ _ _)
  out_eq d := h.2.2.1 (inr ⟨d.1, d.2⟩)

variable (h : X.IsRelabelling Y e r π) (a b : Fin X.numCrossings → Bool)

/-- The seams of a relabelling are those of the product, carried along the renaming. -/
theorem relabelMate_carry (m) :
    stateMate (relabelMate e (a := a) (a' := (relabelRenaming h).state a))
        ((SmoothingIso.refl _).endMark ((relabelRenaming h).smoothingIso a) m) =
      (SmoothingIso.refl _).endMark ((relabelRenaming h).smoothingIso a)
        (stateMate (X.toCode.1.saddleMate X.toCode.2 a a) m) := by
  let F := relabelRenaming h
  have hd : ∀ c, IsDisoriented Y (F.state a) (e c) ↔ IsDisoriented X a c :=
    F.isDisorientedAt_crossing a
  obtain ⟨y, rfl⟩ := ((X.toCode.1.markEquiv X.toCode.2 a).sumCongr
    (X.toCode.1.markEquiv X.toCode.2 a)).surjective m
  have hend : ∀ y, (SmoothingIso.refl _).endMark (F.smoothingIso a)
      (Sum.map (X.toCode.1.markEquiv X.toCode.2 a) (X.toCode.1.markEquiv X.toCode.2 a) y) =
      Sum.map (X.toCode.1.markEquiv X.toCode.2 a) (Y.toCode.1.markEquiv Y.toCode.2 (F.state a))
        (Sum.map id (fun x => (F.cut a x.1, x.2)) y) := by
    rintro (⟨c, _ | _⟩ | ⟨c, _ | _⟩) <;> rfl
  have hx : ∀ x, relabelMate e (a := a) (a' := F.state a)
      (Sum.map id (fun x => (F.cut a x.1, x.2)) x) =
      Sum.map id (fun x => (F.cut a x.1, x.2))
        (X.toCode.1.saddleMate X.toCode.2 a a x) := by
    rintro (⟨⟨c, hc⟩, k⟩ | ⟨⟨c, hc⟩, k⟩)
    · refine ((congrArg (fun o => (Option.map inr o).getD _) (dif_pos ((hd c).2 hc))).trans ?_)
      refine Eq.trans ?_ (congrArg (Sum.map _ _) (show X.toCode.1.saddleMate X.toCode.2 a a
        (inl (⟨c, hc⟩, k)) = inr (⟨c, hc⟩, k) from dif_pos hc)).symm
      rfl
    · refine Eq.trans ?_ (congrArg (Sum.map _ _) (show X.toCode.1.saddleMate X.toCode.2 a a
        (inr (⟨c, hc⟩, k)) = inl (⟨c, hc⟩, k) from dif_pos hc)).symm
      refine (congrArg (fun o => (Option.map inl o).getD _)
        (dif_pos (show IsDisoriented X a (e.symm (e c)) from
          (e.symm_apply_apply c).symm ▸ hc))).trans ?_
      exact congrArg (fun z => inl (z, k)) (Subtype.ext (e.symm_apply_apply c))
  refine (congrArg (stateMate _) (hend y)).trans ((stateMate_markEquiv _ _).trans ?_)
  exact (congrArg (Sum.map _ _) (hx y)).trans
    ((hend _).symm.trans (congrArg _ (stateMate_markEquiv _ y).symm))

/-- The seams of a relabelling pair the marks. -/
theorem isSeamPairing_relabelMate :
    IsSeamPairing (stateMate (relabelMate e (a := a) (a' := (relabelRenaming h).state a))) :=
  (X.toCode.1.isSeamPairing_saddleMate X.toCode.2 a a).transport _ _ (relabelMate_carry h a)

/-- The surface of a relabelling at a state is the product carried along the renaming at the upper
end. -/
theorem relabelSurface_carry
    (hp : IsSeamPairing (stateMate (relabelMate e (a := a) (a' := (relabelRenaming h).state a)))) :
    (stateSurface hp (RelabelJoin e r π)).IsHomeomorphic
      ((X.toCode.1.saddleSurface X.toCode.2 a a).carry (SmoothingIso.refl _)
        ((relabelRenaming h).smoothingIso a)) := by
  let F := relabelRenaming h
  refine DisorientedSurface.ofJoins_isHomeomorphic_carry _ _ _ _ (relabelMate_carry h a)
    fun p q => ?_
  · have hpoint : ∀ u, Sum.map (fun y : X.toCode.1.Dart => OrientedTangleDiagram.dartOf
        (TangleDiagram.relabel e r (inr ⟨y.1, y.2⟩))) π u = F.point u := by
      rintro (d | l) <;> rfl
    have hrefl : ∀ x, (SmoothingIso.refl (X.toCode.1.disorientedSmoothing X.toCode.2 a)).piece x =
        x := by rintro (c | x) <;> rfl
    constructor
    · rintro ⟨u, v, ⟨x, rfl, hv⟩, hu, hv'⟩
      obtain rfl := hv.trans (congrArg Sum.inr (hpoint x))
      refine ⟨_, _, ⟨x, rfl, rfl⟩, ?_, ?_⟩
      · rcases p with p | p <;> cases hu
        refine .inl ?_
        have h' := ‹X.toCode.1.LiesOnPiece _ _ x _›
        rwa [hrefl] at h'
      · rcases q with q | q <;> cases hv'
        refine .inr ((F.liesOn_point_iff a x q).1 ?_)
        rcases q with C | z <;> assumption
    · rintro ⟨u, v, ⟨x, rfl, rfl⟩, hu, hv⟩
      refine ⟨_, _, ⟨x, rfl, rfl⟩, ?_, ?_⟩
      · rcases p with p | p <;> cases hu
        refine .inl ?_
        rw [hrefl]
        assumption
      · rcases q with q | q <;> cases hv
        have h' := (F.liesOn_point_iff a x q).2 ‹_›
        refine LiftRel.inr ?_
        rw [← hpoint x] at h'
        rcases q with C | z <;> exact h'

/-- **A relabelling commutes with saddles**: the surface of a relabelling followed by a saddle
there is the saddle here followed by the surface of the relabelling. -/
theorem relabelSurface_comp_saddle
    (hp : IsSeamPairing (stateMate (relabelMate e (a := a) (a' := (relabelRenaming h).state a))))
    (hq : IsSeamPairing (stateMate (relabelMate e (a := b) (a' := (relabelRenaming h).state b))))
    (hab : X.toCode.1.ChangesOnce X.toCode.2 a a b) (hab' : X.toCode.1.ChangesOnce X.toCode.2 a b b) :
    ((stateSurface hp (RelabelJoin e r π)).comp (Y.toCode.1.saddleSurface Y.toCode.2
        ((relabelRenaming h).state a) ((relabelRenaming h).state b))).IsHomeomorphic
      ((X.toCode.1.saddleSurface X.toCode.2 a b).comp (stateSurface hq (RelabelJoin e r π))) := by
  let F := relabelRenaming h
  have l : ((stateSurface hp (RelabelJoin e r π)).comp (Y.toCode.1.saddleSurface Y.toCode.2
      (F.state a) (F.state b))).IsHomeomorphic
      ((X.toCode.1.saddleSurface X.toCode.2 a b).carry (SmoothingIso.refl _)
        (F.smoothingIso b)) :=
    ((relabelSurface_carry h a hp).comp (F.saddle_carry a b)).trans
      ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
        ((saddleSurface_comp_isHomeomorphic hab).carry _ _))
  have r' : ((X.toCode.1.saddleSurface X.toCode.2 a b).comp
      (stateSurface hq (RelabelJoin e r π))).IsHomeomorphic
      ((X.toCode.1.saddleSurface X.toCode.2 a b).carry (SmoothingIso.refl _)
        (F.smoothingIso b)) :=
    (((DisorientedSurface.carry_refl _).symm).comp (relabelSurface_carry h b hq)).trans
      ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
        ((saddleSurface_comp_isHomeomorphic hab').carry _ _))
  exact l.trans r'.symm

end record

end ClarkMorrisonWalker
