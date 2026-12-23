/-
The names that a Reidemeister move keeps, under relabellings and beside a record.
-/
import Canon.Lemmas.BarNatan.Assembly.StepNames
import Canon.Lemmas.BarNatan.RelabelledFrame
import Canon.Lemmas.BarNatan.Union.OfCurves
import Canon.Lemmas.Knot.Beside.Tracks

/-!
# Names told by curves, under relabellings and beside a record

The step between codes that a relation of curves tells has other names after a relabelling.  If the
two records have a record beside them, whose curves stay, then it is the step beside the code of
this record.

## Main results

* `BarNatan.OrientedTangleDiagram.sameComponent_map_iff`: components under maps of curves.
* `BarNatan.stepOfCurves_relabel`: the step after relabellings.
* `BarNatan.stepOfCurves_beside`: the step beside a record.
-/

namespace BarNatan

open OrientedTangleDiagram

namespace OrientedTangleDiagram

/-- **Components under maps of curves.**  If a map of curves keeps the crossings, and the crossings
elsewhere are apart from its image, then it keeps the components. -/
theorem sameComponent_map_iff {s t : List Bool} {X : OrientedTangleDiagram s}
    {W : OrientedTangleDiagram t} {i : X.Strand → W.Strand} (hi : Function.Injective i)
    (h : ∀ q (p : Fin 4), ∃ q' p',
      i (Curves.thru (Sum.inr ⟨q, p⟩)) = Curves.thru (Sum.inr ⟨q', p'⟩) ∧
      i (Curves.thru (Sum.inr ⟨q, p + 2⟩)) = Curves.thru (Sum.inr ⟨q', p' + 2⟩))
    (h' : ∀ q' (p' : Fin 4), (∃ q p, i (Curves.thru (Sum.inr ⟨q, p⟩)) =
        Curves.thru (Sum.inr ⟨q', p'⟩) ∧
      i (Curves.thru (Sum.inr ⟨q, p + 2⟩)) = Curves.thru (Sum.inr ⟨q', p' + 2⟩)) ∨
      (∀ c, i c ≠ Curves.thru (Sum.inr ⟨q', p'⟩)) ∧ ∀ c, i c ≠ Curves.thru (Sum.inr ⟨q', p' + 2⟩))
    (c : X.Strand) (w : W.Strand) :
    W.SameComponent (i c) w ↔ ∃ c', i c' = w ∧ X.SameComponent c c' := by
  constructor
  · intro hw
    refine (hw (fun w => ∃ c', i c' = w ∧ X.SameComponent c c') fun q' p' => ?_).1
      ⟨c, rfl, fun _ _ => Iff.rfl⟩
    rcases h' q' p' with ⟨q, p, h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]
      have key : ∀ b, (∃ c', i c' = i b ∧ X.SameComponent c c') ↔ X.SameComponent c b := fun b =>
        ⟨fun ⟨c', e, hc⟩ => hi e ▸ hc, fun hc => ⟨b, rfl, hc⟩⟩
      rw [key, key]
      exact forall_congr' fun f => forall_congr' fun hf => iff_congr Iff.rfl (hf q p)
    · exact iff_of_false (fun ⟨c, e, _⟩ => h2 c e) fun ⟨c, e, _⟩ => h1 c e
  · rintro ⟨c', rfl, hc⟩ f hf
    refine hc (f ∘ i) fun q p => ?_
    obtain ⟨q', p', h1, h2⟩ := h q p
    rw [Function.comp_apply, Function.comp_apply, h1, h2]
    exact hf q' p'

/-- Relabellings keep the components. -/
theorem Renaming.sameComponent_iff {s : List Bool} {X X' : OrientedTangleDiagram s}
    (R : X.Renaming X') (c c' : X.Strand) :
    X'.SameComponent (R.strand c) (R.strand c') ↔ X.SameComponent c c' := by
  have h : ∀ q (p : Fin 4), R.strand (Curves.thru (Sum.inr ⟨q, p⟩)) =
      Curves.thru (Sum.inr ⟨R.cross q, p + R.turn q⟩) ∧
      R.strand (Curves.thru (Sum.inr ⟨q, p + 2⟩)) =
        Curves.thru (Sum.inr ⟨R.cross q, p + R.turn q + 2⟩) := fun q p =>
    ⟨R.strand_thru _, (R.strand_thru _).trans (congrArg (fun p : Fin 4 =>
      (Curves.thru (Sum.inr ⟨R.cross q, p⟩) : X'.Strand)) (add_right_comm p 2 (R.turn q)))⟩
  refine (sameComponent_map_iff R.bijective.1 (fun q p => ⟨_, _, h q p⟩)
    (fun q' p' => .inl ?_) c _).trans
      ⟨fun ⟨b, e, hb⟩ => R.bijective.1 e ▸ hb, fun hc => ⟨c', rfl, hc⟩⟩
  obtain ⟨q, rfl⟩ := R.cross.surjective q'
  have := h q (p' - R.turn q)
  rw [sub_add_cancel] at this
  exact ⟨q, _, this⟩

end OrientedTangleDiagram

section Relabel

variable {X X' Y Y' : OrientedTangleDiagram []} {R : X.Renaming X'} {S : Y.Renaming Y'}
  {πX : Fin X.arcs.loops ≃ Fin X'.arcs.loops} {πY : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops}
  (hX : X.IsRelabelling X' R.cross R.turn πX) (hY : Y.IsRelabelling Y' S.cross S.turn πY)
  (hπX : ∀ l, R.strand (Curves.closed l) = Curves.closed (πX l))
  (hπY : ∀ l, S.strand (Curves.closed l) = Curves.closed (πY l))
  {K' : X'.Strand → Y'.Strand → Prop} {K : X.Strand → Y.Strand → Prop}

include hπX hπY in
/-- **The step that a relation of curves tells, with other names.** -/
theorem stepOfCurves_relabel (hK : ∀ x y, K' (R.strand x) (S.strand y) ↔ K x y) :
    (∀ d d', (stepOfCurves K').dart (hX.mapDart d) (hY.mapDart d') ↔ (stepOfCurves K).dart d d') ∧
      (∀ j j', (stepOfCurves K').loop (πX j) (πY j') ↔ (stepOfCurves K).loop j j') ∧
      (∀ j d', (stepOfCurves K').loopDart (πX j) (hY.mapDart d') ↔
        (stepOfCurves K).loopDart j d') ∧
      ∀ d j', (stepOfCurves K').dartLoop (hX.mapDart d) (πY j') ↔
        (stepOfCurves K).dartLoop d j' := by
  have hx : ∀ d : X.toCode.1.Dart, R.strand (Curves.thru (Sum.inr ⟨d.1, d.2⟩)) =
      Curves.thru (Sum.inr ⟨(hX.mapDart d).1, (hX.mapDart d).2⟩) := fun d => R.strand_thru _
  have hy : ∀ d : Y.toCode.1.Dart, S.strand (Curves.thru (Sum.inr ⟨d.1, d.2⟩)) =
      Curves.thru (Sum.inr ⟨(hY.mapDart d).1, (hY.mapDart d).2⟩) := fun d => S.strand_thru _
  refine ⟨fun d d' => ?_, fun j j' => ?_, fun j d' => ?_, fun d j' => ?_⟩
  · refine and_congr ?_ ?_
    · rw [← hx, ← hy]
      exact hK _ _
    · rw [hX.out_mapDart, hY.out_mapDart]
  · exact (Iff.of_eq (congrArg₂ K' (hπX j) (hπY j'))).symm.trans (hK _ _)
  · refine ⟨?_, ?_⟩
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, rfl⟩ := S.bijective.2 c
      rw [← hπX, hK] at h1
      rw [← hy, S.sameComponent_iff] at h2
      exact ⟨c, h1, h2⟩
    · rintro ⟨c, h1, h2⟩
      rw [← hK, hπX] at h1
      rw [← S.sameComponent_iff, hy] at h2
      exact ⟨_, h1, h2⟩
  · refine ⟨?_, ?_⟩
    · rintro ⟨c, h1, h2⟩
      obtain ⟨c, rfl⟩ := R.bijective.2 c
      rw [← hπY, hK] at h1
      rw [← hx, R.sameComponent_iff] at h2
      exact ⟨c, h1, h2⟩
    · rintro ⟨c, h1, h2⟩
      rw [← hK, hπY] at h1
      rw [← R.sameComponent_iff, hx] at h2
      exact ⟨_, h1, h2⟩

end Relabel

section Beside

variable {X Y P W V : OrientedTangleDiagram []}

namespace OrientedTangleDiagram.Union

variable (u : Union X P W)

theorem strand_injective : Function.Injective u.strand :=
  u.bijective_strand.1.comp Sum.inl_injective

theorem strand_ne_swap (c : X.Strand) (p : P.Strand) : u.strand c ≠ u.swap.strand p := fun h =>
  Sum.inl_ne_inr (u.bijective_strand.1 (a₁ := .inl c) (a₂ := .inr p) h)

/-- The components of a record in a union. -/
theorem sameComponent_iff (c : X.Strand) (w : W.Strand) :
    W.SameComponent (u.strand c) w ↔ ∃ c', u.strand c' = w ∧ X.SameComponent c c' :=
  sameComponent_map_iff u.strand_injective (fun q p => ⟨u.crossing (.inl q), p, rfl, rfl⟩)
    (fun q' p' => by
      obtain ⟨q | q, rfl⟩ := u.crossing.surjective q'
      · exact .inl ⟨q, p', rfl, rfl⟩
      · exact .inr ⟨fun c => u.strand_ne_swap c (Curves.thru (Sum.inr ⟨q, p'⟩)),
          fun c => u.strand_ne_swap c (Curves.thru (Sum.inr ⟨q, p' + 2⟩))⟩) c w

end OrientedTangleDiagram.Union

variable (u : Union X P W) (v : Union Y P V) {K : X.Strand → Y.Strand → Prop}
  {κ : W.Strand → V.Strand → Prop}

/-- Beside a record whose curves stay, a closed curve is related to the same darts as without. -/
private theorem exists_sameComponent_beside_iff (h1 : ∀ a b, κ (u.strand a) (v.strand b) ↔ K a b)
    (h2 : ∀ p q, κ (u.swap.strand p) (v.swap.strand q) ↔ p = q)
    (h3 : ∀ a q, ¬ κ (u.strand a) (v.swap.strand q))
    (h4 : ∀ p b, ¬ κ (u.swap.strand p) (v.strand b)) (x : Fin X.arcs.loops ⊕ Fin P.arcs.loops)
    (y : Y.toCode.1.Dart ⊕ P.toCode.1.Dart) :
    (∃ c, κ (Curves.closed (u.loop x)) c ∧ V.SameComponent c
        (Curves.thru (Sum.inr ⟨(v.toCodeUnion.dart y).1, (v.toCodeUnion.dart y).2⟩))) ↔
      ∃ a b, x = .inl a ∧ y = .inl b ∧ ∃ c, K (Curves.closed a) c ∧
        Y.SameComponent c (Curves.thru (Sum.inr ⟨b.1, b.2⟩)) := by
  constructor
  · rintro ⟨c, hc, hy⟩
    obtain ⟨b | q, rfl⟩ := v.bijective_strand.2 c
    · rcases x with a | p
      · obtain ⟨c', e, hb⟩ := (v.sameComponent_iff b _).1 hy
        rcases y with y | q
        · obtain rfl := v.strand_injective (a₂ := Curves.thru (Sum.inr ⟨y.1, y.2⟩)) e
          exact ⟨a, y, rfl, rfl, b, (h1 (Curves.closed a) b).1 hc, hb⟩
        · exact (v.strand_ne_swap _ (Curves.thru (Sum.inr ⟨q.1, q.2⟩)) e).elim
      · exact (h4 (Curves.closed p) b hc).elim
    · rcases x with a | p
      · exact (h3 (Curves.closed a) q hc).elim
      · obtain rfl := (h2 (Curves.closed p) q).1 hc
        exact (V.not_sameComponent_closed _ _ hy).elim
  · rintro ⟨a, b, rfl, rfl, c, hc, hb⟩
    exact ⟨v.strand c, (h1 (Curves.closed a) c).2 hc, (v.sameComponent_iff c _).2 ⟨_, rfl, hb⟩⟩

/-- **The step that a relation of curves tells, beside a record** whose curves stay. -/
theorem stepOfCurves_beside (h1 : ∀ a b, κ (u.strand a) (v.strand b) ↔ K a b)
    (h2 : ∀ p q, κ (u.swap.strand p) (v.swap.strand q) ↔ p = q)
    (h3 : ∀ a q, ¬ κ (u.strand a) (v.swap.strand q))
    (h4 : ∀ p b, ¬ κ (u.swap.strand p) (v.strand b)) :
    stepOfCurves κ = Knot.MovieStep.beside u.toCodeUnion v.toCodeUnion (stepOfCurves K) := by
  have ou : ∀ a, W.toCode.2.out (u.toCodeUnion.dart (.inl a)) = X.toCode.2.out a :=
    u.toCodeUnion.out_dart_inl
  have ou' : ∀ a, W.toCode.2.out (u.toCodeUnion.dart (.inr a)) = P.toCode.2.out a :=
    u.toCodeUnion.out_dart_inr
  have ov : ∀ a, V.toCode.2.out (v.toCodeUnion.dart (.inl a)) = Y.toCode.2.out a :=
    v.toCodeUnion.out_dart_inl
  have ov' : ∀ a, V.toCode.2.out (v.toCodeUnion.dart (.inr a)) = P.toCode.2.out a :=
    v.toCodeUnion.out_dart_inr
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    refine funext fun x => funext fun y => propext ?_
  · obtain ⟨x, rfl⟩ := u.toCodeUnion.dart.surjective x
    obtain ⟨y, rfl⟩ := v.toCodeUnion.dart.surjective y
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (Sum.LiftRel (stepOfCurves K).dart Eq)
      (Equiv.symm_apply_apply _ x).symm (Equiv.symm_apply_apply _ y).symm))
    rcases x with a | p <;> rcases y with b | q
    · exact Iff.trans (b := (stepOfCurves K).dart a b)
        (and_congr (h1 (Curves.thru (Sum.inr ⟨a.1, a.2⟩)) (Curves.thru (Sum.inr ⟨b.1, b.2⟩)))
          (Iff.of_eq (congrArg₂ Eq (ov b) (ou a)))) Sum.liftRel_inl_inl.symm
    · exact iff_of_false (fun h => h3 (Curves.thru (Sum.inr ⟨a.1, a.2⟩))
        (Curves.thru (Sum.inr ⟨q.1, q.2⟩)) h.1) fun h => nomatch h
    · exact iff_of_false (fun h => h4 (Curves.thru (Sum.inr ⟨p.1, p.2⟩))
        (Curves.thru (Sum.inr ⟨b.1, b.2⟩)) h.1) fun h => nomatch h
    · refine Iff.trans ⟨?_, ?_⟩ Sum.liftRel_inr_inr.symm
      · rintro ⟨h, ho⟩
        replace h := (h2 (Curves.thru (Sum.inr ⟨p.1, p.2⟩)) (Curves.thru (Sum.inr ⟨q.1, q.2⟩))).1 h
        replace ho : P.start (Sum.inr ⟨q.1, q.2⟩) = P.start (Sum.inr ⟨p.1, p.2⟩) :=
          (ov' q).symm.trans (ho.trans (ou' p))
        rcases Curves.eq_or_eq_of_thru P.arcs.pair_pair h with e | e
        · obtain ⟨h5, h6⟩ := Sigma.mk.inj (Sum.inr_injective e)
          exact Prod.ext h5.symm (eq_of_heq h6).symm
        · rw [e, P.start_pair] at ho
          exact ((Bool.eq_not_self _).1 ho.symm).elim
      · rintro rfl
        exact ⟨(h2 (Curves.thru (Sum.inr ⟨p.1, p.2⟩)) _).2 rfl, (ov' p).trans (ou' p).symm⟩
  · obtain ⟨x, rfl⟩ := u.loop.surjective x
    obtain ⟨y, rfl⟩ := v.loop.surjective y
    refine Iff.trans ?_ (Iff.of_eq (congrArg₂ (Sum.LiftRel (stepOfCurves K).loop Eq)
      (Equiv.symm_apply_apply u.loop x).symm (Equiv.symm_apply_apply v.loop y).symm))
    rcases x with a | p <;> rcases y with b | q
    · exact Iff.trans (b := (stepOfCurves K).loop a b) (h1 (Curves.closed a) (Curves.closed b))
        Sum.liftRel_inl_inl.symm
    · exact iff_of_false (h3 (Curves.closed a) (Curves.closed q)) fun h => nomatch h
    · exact iff_of_false (h4 (Curves.closed p) (Curves.closed b)) fun h => nomatch h
    · exact ((h2 (Curves.closed p) (Curves.closed q)).trans
        ⟨fun h => Curves.closed_injective h, congrArg _⟩).trans Sum.liftRel_inr_inr.symm
  · obtain ⟨x, rfl⟩ := u.loop.surjective x
    obtain ⟨y, rfl⟩ := v.toCodeUnion.dart.surjective y
    refine (exists_sameComponent_beside_iff u v h1 h2 h3 h4 x y).trans ?_
    exact exists_congr fun a => exists_congr fun b => and_congr
      (Iff.of_eq (congrArg (· = _) (Equiv.symm_apply_apply u.loop x).symm))
      (and_congr_left' (Iff.of_eq (congrArg (· = _) (Equiv.symm_apply_apply _ y).symm)))
  · obtain ⟨x, rfl⟩ := u.toCodeUnion.dart.surjective x
    obtain ⟨y, rfl⟩ := v.loop.surjective y
    refine (exists_sameComponent_beside_iff v u (K := flip K) (κ := flip κ) (fun a b => h1 b a)
      (fun p q => (h2 q p).trans eq_comm) (fun a q => h4 q a) (fun p b => h3 b p) y x).trans ?_
    refine exists_comm.trans (exists_congr fun a => exists_congr fun b => and_left_comm.trans ?_)
    exact and_congr (Iff.of_eq (congrArg (· = _) (Equiv.symm_apply_apply _ x).symm))
      (and_congr_left' (Iff.of_eq (congrArg (· = _) (Equiv.symm_apply_apply v.loop y).symm)))

end Beside

end BarNatan
