/-
The two records of a saddle in a window and the step between them.
-/
import Canon.Lemmas.BarNatan.SaddleCutCode

/-!
# The records of a saddle cut

Two arcs in the window and a crossing in each other hole give a record; with the parallel arcs
and with those that turn back they are the two sides of a saddle.  A record that fits a cut is
such a composite up to a relabelling, and the step of the saddle keeps the crossings and the
closed arcs outside and ties the closed curves through the window to the strands they join.

## Main definitions and results

* `BarNatan.SaddleCut.record`, `BarNatan.SaddleCut.step`: the records and the saddle.
* `BarNatan.SaddleCut.Fits.isRelabelling`: what the records relabel to.
* `BarNatan.SaddleCut.step_dart`, `BarNatan.SaddleCut.step_loop`,
  `BarNatan.SaddleCut.step_loopDart`, `BarNatan.SaddleCut.step_dartLoop`: what the saddle keeps.
-/

noncomputable section

open CombinatorialMapB

namespace BarNatan.SaddleCut

open ArcDiagram TangleDiagram

variable {X : OrientedTangleDiagram []} (C : SaddleCut X)
  (L : OrientedTangleDiagram (windowString C.enters)) {τ : Fin 4 → Fin 4} {ρ : Fin 4 → Fin 3}
  (h : IsWindowTangle L τ ρ)

/-- The glued regions of the composite, numbered. -/
abbrev fillRegion :=
  PlanarArcCode.glue C.code.toPlanarArcCode fun i => (C.fill L i).outside.toPlanarArcCode

theorem isRegionGluing_fillRegion : C.code.IsRegionGluing (C.fill L) (C.fillRegion L) :=
  ⟨PlanarArcCode.glue_surjective _ _, PlanarArcCode.glue_seam _ _,
    PlanarArcCode.glue_base _ _, fun f hseam hbase _ _ hab =>
      PlanarArcCode.apply_eq_of_glue_eq C.code.toPlanarArcCode
        (fun i => (C.fill L i).outside.toPlanarArcCode) f hseam hbase hab⟩

/-- An order of the closed curves through the seams. -/
def fillOrder : Fin (Fintype.card (C.code.SeamLoop (C.fill L))) ≃ C.code.SeamLoop (C.fill L) :=
  (Fintype.equivFin _).symm

/-- The record with `L` in the window. -/
abbrev record : OrientedTangleDiagram [] :=
  C.code.composite (C.fill L) (C.fillRegion L) (C.fillOrder L) (C.isRegionGluing_fillRegion L)

/-- The crossing of the record that a crossing becomes. -/
def recordCrossing : Fin X.numCrossings ≃ Fin (C.record L).numCrossings :=
  (C.sigmaCrossing L h).trans finSigmaFinEquiv

theorem symm_recordCrossing (j : Fin X.numCrossings) :
    finSigmaFinEquiv.symm
        (C.recordCrossing L h j : Fin (∑ i, (C.fill L i).numCrossings)) =
      ⟨j.succ, (0 : Fin 1)⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

include h in
theorem isEmpty_pieceLoops : IsEmpty (Σ i, Fin (C.fill L i).arcs.loops) := by
  refine ⟨fun ⟨i, l⟩ => ?_⟩
  cases i using Fin.cases with
  | zero => exact h.isEmpty_loops.elim l
  | succ j => exact Fin.elim0 l

/-- The closed curves of the record: the closed arcs outside and the closed curves through the
window. -/
def recordLoop : Fin C.loops ⊕ C.Through h.involutive ≃ Fin (C.record L).arcs.loops :=
  haveI := C.isEmpty_pieceLoops L h
  (Equiv.sumCongr (Equiv.sumEmpty (Fin C.loops) (Σ i, Fin (C.fill L i).arcs.loops)).symm
    (C.throughEquiv L h)).trans (C.code.loopKind (C.fill L) (C.fillOrder L)).symm

theorem loopKind_recordLoop (z : Fin C.loops ⊕ C.Through h.involutive) :
    C.code.loopKind (C.fill L) (C.fillOrder L) (C.recordLoop L h z) =
      Sum.elim (fun l => Sum.inl (Sum.inl l)) (fun c => Sum.inr (C.throughEquiv L h c)) z := by
  refine (Equiv.apply_symm_apply _ _).trans ?_
  rcases z with l | c <;> rfl

/-- The arcs of the record. -/
theorem record_pair {d d' : Fin X.numCrossings × ZMod 4}
    (hd : through C.next (windowSeam τ) (Sum.inr d) = Sum.inr d') :
    (C.record L).arcs.pair (Sum.inr ⟨C.recordCrossing L h d.1, d.2⟩) =
      Sum.inr ⟨C.recordCrossing L h d'.1, d'.2⟩ := by
  let incl : Fin X.numCrossings × ZMod 4 →
      ArcEnd (Σ i, Fin (C.fill L i).numCrossings) (fun _ => 4) ([] : List Bool).length :=
    fun d => Sum.inr ⟨⟨d.1.succ, (0 : Fin 1)⟩, d.2⟩
  have h3 : (C.code.toPlanarArcCode.toArcDiagram.subst fun i => (C.fill L i).arcs).pair (incl d) =
      incl d' :=
    substIncl_injective ((substIncl_subst_pair _ _ _).trans (C.through_dartPlace L h hd))
  show reindexEnd finSigmaFinEquiv
    ((C.code.toPlanarArcCode.toArcDiagram.subst fun i => (C.fill L i).arcs).pair
      (reindexEndSymm finSigmaFinEquiv (reindexEnd finSigmaFinEquiv (incl d)))) =
    reindexEnd finSigmaFinEquiv (incl d')
  rw [reindexEndSymm_reindexEnd, h3]

theorem arcSides_slot {m : ℕ}
    (J' : C.code.PieceRegion (C.fill L) → Fin m) {x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)}
    (hx : C.start x = true) :
    C.code.arcSides (C.fill L) J' (Sum.inl (C.slot x)) =
      (J' (Sum.inl (C.region x)), J' (Sum.inl (C.region (C.next x)))) := by
  have hs : isStart C.strings [] (C.slot x) = true := (C.isStart_slot x).trans hx
  show (if isStart C.strings [] (C.slot x) then _ else _) = _
  rw [if_pos hs]
  refine Prod.ext (congrArg (fun a => J' (Sum.inl (C.region a))) (C.slot.symm_apply_apply x)) ?_
  show J' (Sum.inl (C.codeRegion (C.codeArcs.pair (C.slot x)))) = _
  rw [pair_slot]
  exact congrArg (fun a => J' (Sum.inl (C.region a))) (C.slot.symm_apply_apply _)

/-- A closed curve through the window has a point where an arc starts. -/
theorem exists_start_through {hτ : Function.Involutive τ} (c : C.Through hτ) :
    ∃ x, Quotient.mk _ x = c.1 ∧ C.start x = true := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep c.1
  cases hs : C.start x
  · refine ⟨C.next x, ?_, by rw [C.start_next, hs]; rfl⟩
    rw [← hx]
    exact Quotient.sound ((curveSetoid C.next_involutive (windowSeam_involutive hτ)).symm
      (curveSetoid_apply_arc _ _ x))
  · exact ⟨x, hx, hs⟩

/-- The sides of a closed curve through the window. -/
theorem seamCrossing_through {c : C.Through h.involutive}
    {x : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4)} (hx : Quotient.mk _ x = c.1)
    (hs : C.start x = true) :
    OrientedPlanarArcCode.seamCrossing (C.isRegionGluing_fillRegion L) (C.throughEquiv L h c) =
      (C.fillRegion L (Sum.inl (C.region x)), C.fillRegion L (Sum.inl (C.region (C.next x)))) := by
  refine Eq.trans ?_ (C.arcSides_slot L _ hs)
  unfold OrientedPlanarArcCode.seamCrossing
  exact congrArg
    (Quotient.lift _ fun _ _ h' =>
      OrientedPlanarArcCode.arcSides_eq_of_curveSetoid (C.isRegionGluing_fillRegion L) h')
    (C.throughEquiv_val L h hx).symm

include h in
/-- **A record that fits a cut is the composite, relabelled.** -/
theorem Fits.isRelabelling {U : OrientedTangleDiagram []} (F : C.Fits h.involutive ρ U) :
    (C.record L).IsRelabelling U ((C.recordCrossing L h).symm.trans F.crossing)
      (fun c => F.turn ((C.recordCrossing L h).symm c))
      ((C.recordLoop L h).symm.trans F.loop) := by
  let f : C.code.PieceRegion (C.fill L) → Fin U.regions := Sum.elim F.val fun y =>
    Fin.cases (motive := fun i => Fin (C.fill L i).regions → Fin U.regions)
      (fun r => F.val (C.region (Sum.inl ((h.exists_end r).choose + 1))))
      (fun j (q : Fin 4) => F.val (C.region (Sum.inr (j, (q + 1 : Fin 4))))) y.1 y.2
  have hend : ∀ q p : Fin 4, q + 1 = p →
      f (Sum.inr ⟨0, L.region (Sum.inl q)⟩) = F.val (C.region (Sum.inl p)) := fun q p hp => by
    refine F.val_port _ p ?_
    rw [add_sub_cancel_right, ← hp, add_sub_cancel_right]
    exact h.number_eq _ _ (h.exists_end (L.region (Sum.inl q))).choose_spec
  obtain ⟨g, hg⟩ := PlanarArcCode.exists_apply_glue_eq C.code.toPlanarArcCode
    (fun i => (C.fill L i).outside.toPlanarArcCode) f
    (fun i p => by
      cases i using Fin.cases with
      | zero =>
        let q : Fin 4 := p
        show F.val (C.region (Sum.inl q)) =
          f (Sum.inr ⟨0, L.region (Sum.inl ((finRotate 4).symm q))⟩)
        refine (hend _ _ ?_).symm
        rw [← finRotate_apply, Equiv.apply_symm_apply]
      | succ j =>
        let q : Fin 4 := (X.holePieces j).region (Sum.inl ((finRotate 4).symm p))
        show F.val (C.region (Sum.inr (j, p))) = F.val (C.region (Sum.inr (j, (q + 1 : Fin 4))))
        have hq : q + 1 = (p : Fin 4) := by
          dsimp only [q]
          rw [(X.holePieces_region j _).1, ← finRotate_apply]
          exact (finRotate 4).apply_symm_apply _
        rw [hq])
    fun i => by
      cases i using Fin.cases with
      | zero =>
        show F.val (C.region (Sum.inl 0)) = f (Sum.inr ⟨0, L.base none⟩)
        rw [← L.isRegions.2.2.1.1 (3 : Fin 4) rfl]
        exact (hend 3 0 rfl).symm
      | succ j =>
        show F.val (C.region (Sum.inr (j, (0 : Fin 4)))) =
          F.val (C.region (Sum.inr (j, ((3 : Fin 4) + 1 : Fin 4))))
        rfl
  have hJ : ∀ a, g (C.fillRegion L a) = f a := hg
  have hsurj : ∀ y : ArcEnd (Fin (C.record L).numCrossings) (fun _ => 4) 0,
      ∃ d : Fin X.numCrossings × ZMod 4, y = Sum.inr ⟨C.recordCrossing L h d.1, d.2⟩ := by
    rintro (q | ⟨c, p⟩)
    · exact q.elim0
    · obtain ⟨j, rfl⟩ := (C.recordCrossing L h).surjective c
      exact ⟨(j, p), rfl⟩
  have hrl : ∀ d : Fin X.numCrossings × ZMod 4,
      relabel ((C.recordCrossing L h).symm.trans F.crossing)
        (fun c => F.turn ((C.recordCrossing L h).symm c))
        (Sum.inr ⟨C.recordCrossing L h d.1, d.2⟩ :
          ArcEnd (Fin (C.record L).numCrossings) (fun _ => 4) 0) =
      relabel F.crossing F.turn (Sum.inr ⟨d.1, d.2⟩) := fun d => by
    simp [relabel]
  refine OrientedTangleDiagram.isRelabelling_of_map (fun y => ?_) (fun c => ?_) (fun y => ?_) g
    (fun y => ?_) (F.val_outer.symm.trans (hJ (Sum.inl C.outer)).symm) (fun l => ?_) fun l => ?_
  · obtain ⟨d, rfl⟩ := hsurj y
    rcases hd : through C.next (windowSeam τ) (Sum.inr d) with q | d'
    · have hfix := b_through C.next_involutive (windowSeam_involutive h.involutive)
        (z := (Sum.inr d : Fin 4 ⊕ (Fin X.numCrossings × ZMod 4))) rfl
      rw [hd] at hfix
      exact absurd (Sum.inl_injective hfix) (h.apply_ne q)
    · rw [C.record_pair L h hd, hrl, hrl]
      exact F.pair d d' hd
  · obtain ⟨j, rfl⟩ := (C.recordCrossing L h).surjective c
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, F.over]
    refine congrArg (· != _) ?_
    show _ = (C.fill L (finSigmaFinEquiv.symm (C.recordCrossing L h j)).1).oddOver _
    rw [symm_recordCrossing]
    rfl
  · obtain ⟨d, rfl⟩ := hsurj y
    rw [hrl, F.start, C.start_inr]
    show _ = (C.fill L (finSigmaFinEquiv.symm _).1).start _
    rw [symm_recordCrossing]
    rfl
  · obtain ⟨⟨j, p⟩, rfl⟩ := hsurj y
    rw [hrl]
    show _ = g (C.fillRegion L (Sum.inr ⟨_, _⟩))
    rw [hJ, symm_recordCrossing]
    let q : Fin 4 := (X.holePieces j).region (Sum.inr ⟨(0 : Fin 1), p⟩)
    refine (F.val_region (j, p)).symm.trans ?_
    show F.val (C.region (Sum.inr (j, p))) = F.val (C.region (Sum.inr (j, (q + 1 : Fin 4))))
    dsimp only [q]
    rw [(X.holePieces_region j p).2]
    exact congrArg (fun a : Fin 4 => F.val (C.region (Sum.inr (j, a))))
      (sub_add_cancel (p : Fin 4) 1).symm
  · obtain ⟨z, rfl⟩ := (C.recordLoop L h).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = Sym2.map g (OrientedPlanarArcCode.compositeSides _ _ _)
    unfold OrientedPlanarArcCode.compositeSides
    rw [loopKind_recordLoop]
    rcases z with l | c
    · show _ = Sym2.map g ((C.sides l).map fun a => C.fillRegion L (Sum.inl a))
      rw [F.sides_arc]
      generalize C.sides l = e
      induction e using Sym2.ind with
      | h a b => exact congrArg₂ (fun a b => s(a, b)) (hJ (Sum.inl a)).symm (hJ (Sum.inl b)).symm
    · obtain ⟨x, hx, hs⟩ := C.exists_start_through c
      rw [F.sides_through x c hx]
      let w := OrientedPlanarArcCode.seamCrossing (C.isRegionGluing_fillRegion L)
        (C.throughEquiv L h c)
      show _ = Sym2.map g s(w.1, w.2)
      dsimp only [w]
      rw [C.seamCrossing_through L h hx hs]
      exact congrArg₂ (fun a b => s(a, b)) (hJ (Sum.inl (C.region x))).symm
        (hJ (Sum.inl (C.region (C.next x)))).symm
  · obtain ⟨z, rfl⟩ := (C.recordLoop L h).surjective l
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    show _ = g (OrientedPlanarArcCode.compositeLeft _ _ _)
    unfold OrientedPlanarArcCode.compositeLeft
    rw [loopKind_recordLoop]
    rcases z with l | c
    · exact (F.left_arc l).trans (hJ (Sum.inl (C.left l))).symm
    · obtain ⟨x, hx, hs⟩ := C.exists_start_through c
      rw [F.left_through x c hx hs]
      show _ = g (OrientedPlanarArcCode.seamCrossing (C.isRegionGluing_fillRegion L)
        (C.throughEquiv L h c)).2
      rw [C.seamCrossing_through L h hx hs]
      exact (hJ (Sum.inl (C.region (C.next x)))).symm

/-! ### The step -/

variable (L' : OrientedTangleDiagram (windowString C.enters)) {τ' : Fin 4 → Fin 4}
  {ρ' : Fin 4 → Fin 3} (h' : IsWindowTangle L' τ' ρ')

/-- The darts persist. -/
theorem actDart_record (x y : Fin X.numCrossings × ZMod 4) :
    actDart L L' X.holePieces (C.recordCrossing L h x.1, x.2) (C.recordCrossing L' h' y.1, y.2) ↔
      y = x := by
  constructor
  · rintro (⟨j, c, h1, h2, h3⟩ | ⟨c, -⟩)
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      have e1 : x.1 = j := (C.recordCrossing L h).injective (Fin.ext h1)
      have e2 : y.1 = j := (C.recordCrossing L' h').injective (Fin.ext h2)
      exact Prod.ext (e2.trans e1.symm) h3
    · exact h.isEmpty_crossings.elim c
  · rintro rfl
    exact Or.inl ⟨y.1, (0 : Fin 1), rfl, rfl, rfl⟩

include h in
/-- A closed curve through the seams passes through an end of the window. -/
theorem exists_end_of_mem {q : Fin (Fintype.card (C.code.SeamLoop (C.fill L)))} {z : C.CodeEnd}
    (hz : Quotient.mk _ (Sum.inl z) = (C.fillOrder L q).1) : ∃ p, z = C.slot (Sum.inl p) := by
  obtain ⟨x, rfl⟩ := C.slot.surjective z
  have hx : Quotient.mk _ x = ((C.throughEquiv L h).symm (C.fillOrder L q)).1 := by
    refine (C.curveEquiv L h).injective (hz.trans ?_)
    exact congrArg Subtype.val ((C.throughEquiv L h).apply_symm_apply _).symm
  obtain ⟨p, rfl⟩ :=
    (C.windowSeam_ne_iff L h x).1 (((C.throughEquiv L h).symm (C.fillOrder L q)).2 x hx)
  exact ⟨p, rfl⟩

/-- The closed arcs outside persist, the closed curves through the window do not. -/
theorem actLoop_record (z : Fin C.loops ⊕ C.Through h.involutive)
    (z' : Fin C.loops ⊕ C.Through h'.involutive) :
    actLoop C.code.toPlanarArcCode.toArcDiagram L L' X.holePieces (C.fillOrder L) (C.fillOrder L')
        (C.recordLoop L h z) (C.recordLoop L' h' z') ↔
      ∃ l, z = Sum.inl l ∧ z' = Sum.inl l := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨j, l, -⟩ | ⟨q, q', w, -, -, hw, -, hmiss⟩)
    · have hge : ∀ {σ : Fin 4 → Fin 4} {π : Fin 4 → Fin 3}
          (K : OrientedTangleDiagram (windowString C.enters)) (k : IsWindowTangle K σ π)
          (c : C.Through k.involutive), C.loops ≤ (C.recordLoop K k (Sum.inr c) : ℕ) :=
        fun K k c => Nat.le_add_right_of_le (Nat.le_add_right _ _)
      rcases z with l | c
      · rcases z' with l' | c'
        · exact ⟨l, rfl, congrArg Sum.inl (Fin.ext h2)⟩
        · exact absurd h1 (not_lt.2 (h2 ▸ hge L' h' c'))
      · exact absurd h1 (not_lt.2 (hge L h c))
    · exact Fin.elim0 l
    · obtain ⟨p, rfl⟩ := C.exists_end_of_mem L h hw
      exact absurd hw (hmiss p)
  · rintro ⟨l, rfl, rfl⟩
    exact Or.inl ⟨l.isLt, rfl⟩

include h in
/-- A closed curve through the window is tied to the darts on the curve that it lies on with `L'`
in the window. -/
theorem loopOnStrand_record (z : Fin C.loops ⊕ C.Through h.involutive)
    (d : Fin X.numCrossings × ZMod 4) :
    C.code.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L X.holePieces)
        (pieces L' X.holePieces) (C.fillOrder L) false (C.recordLoop L h z)
        (C.recordCrossing L' h' d.1, d.2) ↔
      ∃ k q, z = Sum.inr k ∧ Quotient.mk _ (Sum.inl q) = k.1 ∧
        (C.endCurve L' h').r (Sum.inl q) (Sum.inr d) := by
  have hseam : strandSeam (pieces L' X.holePieces) false =
      (substSeam : C.Point L' → C.Point L') := by
    funext w
    rcases w with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl
  have hr : ∀ (b : C.Point L' → C.Point L') (hb : Function.Involutive b), b = substSeam →
      ∀ u v, (curveSetoid (C.fillArc_involutive L') hb).r u v ↔ (C.fillCurve L').r u v := by
    rintro _ _ rfl u v
    rfl
  have hdart : dartPoint (pieces L' X.holePieces) (C.recordCrossing L' h' d.1, d.2) =
      C.dartPlace L' d :=
    congrArg (fun w : (Σ i, Fin (C.fill L' i).numCrossings) =>
      (Sum.inr ⟨w.1, Sum.inr ⟨w.2, d.2⟩⟩ : C.Point L')) (C.symm_recordCrossing L' h' d.1)
  have hon : ∀ x, C.code.toPlanarArcCode.toArcDiagram.OnStrand (pieces L' X.holePieces) false
      (Sum.inl (C.slot x)) (dartPoint (pieces L' X.holePieces)
        (C.recordCrossing L' h' d.1, d.2)) ↔ (C.endCurve L' h').r x (Sum.inr d) := fun x => by
    refine (hr _ (strandSeam_involutive _ false) hseam _ _).trans ?_
    rw [hdart, C.fillCurve_iff L' h', pointBase_slot, pointBase_dartPlace]
  constructor
  · rintro ⟨q, w, hn, hw, hs⟩
    obtain ⟨p, rfl⟩ := C.exists_end_of_mem L h hw
    rcases z with l | k
    · exact absurd hn
        (l.isLt.trans_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))).ne
    · have hq : (C.fillOrder L).symm (C.throughEquiv L h k) = q :=
        Fin.ext (Nat.add_left_cancel hn)
      refine ⟨k, p, rfl, (C.curveEquiv L h).injective ?_, (hon _).1 hs⟩
      refine hw.trans ?_
      rw [← hq, Equiv.apply_symm_apply]
      rfl
  · rintro ⟨k, p, rfl, hk, hs⟩
    refine ⟨(C.fillOrder L).symm (C.throughEquiv L h k), C.slot (Sum.inl p), rfl, ?_,
      (hon _).2 hs⟩
    rw [Equiv.apply_symm_apply]
    exact C.throughEquiv_val L h hk

/-- The record with parallel arcs in the window. -/
abbrev flatRecord : OrientedTangleDiagram [] := C.record (.flat C.enters)

/-- The record with arcs that turn back in the window. -/
abbrev turnRecord : OrientedTangleDiagram [] := C.record (.turnback C.enters)

/-- **The saddle in the window.** -/
def step : MovieStep C.flatRecord C.turnRecord :=
  .act C.code (.saddle C.enters) X.holePieces _ _ _ _ _ _

/-- The crossings with parallel arcs in the window. -/
abbrev flatCrossing : Fin X.numCrossings ≃ Fin C.flatRecord.numCrossings :=
  C.recordCrossing _ (isWindowTangle_flat C.enters)

/-- The crossings with arcs that turn back in the window. -/
abbrev turnCrossing : Fin X.numCrossings ≃ Fin C.turnRecord.numCrossings :=
  C.recordCrossing _ (isWindowTangle_turnback C.enters)

/-- The closed curves with parallel arcs in the window. -/
abbrev flatLoop : Fin C.loops ⊕ C.Through (isWindowTangle_flat C.enters).involutive ≃
    Fin C.flatRecord.arcs.loops :=
  C.recordLoop _ (isWindowTangle_flat C.enters)

/-- The closed curves with arcs that turn back in the window. -/
abbrev turnLoop : Fin C.loops ⊕ C.Through (isWindowTangle_turnback C.enters).involutive ≃
    Fin C.turnRecord.arcs.loops :=
  C.recordLoop _ (isWindowTangle_turnback C.enters)

theorem step_dart (x y : Fin X.numCrossings × ZMod 4) :
    C.step.toKnot.dart (C.flatCrossing x.1, x.2) (C.turnCrossing y.1, y.2) ↔ y = x :=
  C.actDart_record _ _ _ _ x y

theorem step_loop (z : Fin C.loops ⊕ C.Through (isWindowTangle_flat C.enters).involutive)
    (z' : Fin C.loops ⊕ C.Through (isWindowTangle_turnback C.enters).involutive) :
    C.step.toKnot.loop (C.flatLoop z) (C.turnLoop z') ↔ ∃ l, z = Sum.inl l ∧ z' = Sum.inl l :=
  C.actLoop_record _ _ _ _ z z'

theorem step_loopDart (z : Fin C.loops ⊕ C.Through (isWindowTangle_flat C.enters).involutive)
    (d : Fin X.numCrossings × ZMod 4) :
    C.step.toKnot.loopDart (C.flatLoop z) (C.turnCrossing d.1, d.2) ↔
      ∃ k q, z = Sum.inr k ∧ Quotient.mk _ (Sum.inl q) = k.1 ∧
        (curveSetoid C.next_involutive
          (windowSeam_involutive (isWindowTangle_turnback C.enters).involutive)).r
          (Sum.inl q) (Sum.inr d) :=
  C.loopOnStrand_record _ _ _ (isWindowTangle_turnback C.enters) z d

theorem step_dartLoop (d : Fin X.numCrossings × ZMod 4)
    (z : Fin C.loops ⊕ C.Through (isWindowTangle_turnback C.enters).involutive) :
    C.step.toKnot.dartLoop (C.flatCrossing d.1, d.2) (C.turnLoop z) ↔
      ∃ k q, z = Sum.inr k ∧ Quotient.mk _ (Sum.inl q) = k.1 ∧
        (curveSetoid C.next_involutive
          (windowSeam_involutive (isWindowTangle_flat C.enters).involutive)).r
          (Sum.inl q) (Sum.inr d) :=
  C.loopOnStrand_record _ _ _ (isWindowTangle_flat C.enters) z d

end BarNatan.SaddleCut

end
