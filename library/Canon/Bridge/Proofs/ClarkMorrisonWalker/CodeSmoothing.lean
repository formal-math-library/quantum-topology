/-
The disoriented smoothings of an oriented code and of its code with fixed slots.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Smoothing
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Relabelling
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSmoothing

/-!
# Disoriented smoothings of the two kinds of codes

The marks, strands and circles of the disoriented smoothing of an oriented code at a state are
those of the code with its slots counted from the lower incoming end.

## Main definitions and results

* `Diagram.PD.codeMark`, `Diagram.PD.codeCircle`: the marks and the circles without marks.
* `Diagram.PD.codeRelabelling`: the relabelling of the one smoothing as the other.
* `Diagram.PD.cellLiesOn_iff`: the points that lie on circles and intervals correspond.
-/

set_option backward.isDefEq.respectTransparency false

namespace Diagram.PD

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

open ClarkMorrisonWalker Function Sum
open Canon (closureUnder)
open Canon.ClarkMorrisonWalker (markSlot unmarkedCircles)

variable (P : PD) (o : P.Orientation) {s : P.State} {B : Finset P.Crossing}

/-- A state resolves a crossing in the disoriented way in one code when it does in the other. -/
theorem isDisorientedAt_toLinkDiagram (hB : ∀ c, c ∈ B ↔ s c = true) (c : P.Crossing) :
    Canon.ClarkMorrisonWalker.IsDisorientedAt (P.toLinkDiagram o) B c ↔
      P.IsDisorientedAt o s c := by
  have key : ∀ u a₀ a₁ v : Bool, u = ((a₀ == a₁) != v) ↔ u ≠ ((a₀ == a₁) == v) :=
      by decide
  rw [IsDisorientedAt, orientedState_apply]
  have h : decide (c ∈ B) = s c := by
    cases hs : s c <;> simp [hB, hs]
  show decide (c ∈ B) = P.isPositiveAt o c ↔ _
  rw [h]
  exact key (s c) _ _ _

/-- The marks of a state in the code with fixed slots. -/
def codeMark (hB : ∀ c, c ∈ B ↔ s c = true) :
    P.StateMark o s ≃ Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B :=
  (Equiv.subtypeEquivRight fun c => (P.isDisorientedAt_toLinkDiagram o hB c).symm).prodCongr
    (Equiv.refl _)

/-- The dart at the side of a mark is the one at its slot. -/
theorem slotDart_markSlot (hB : ∀ c, c ∈ B ↔ s c = true) (m : P.StateMark o s) (b : Bool) :
    P.slotDart o (markSlot (P.toLinkDiagram o) B (P.codeMark o hB m) b) =
      (P.markDart o s (m, b)).1 := by
  have hd : P.IsDisorientedAt o s
      (P.slotDart o (markSlot (P.toLinkDiagram o) B (P.codeMark o hB m) b)).1 := m.1.2
  suffices h : P.markSide o s ⟨_, hd⟩ = (m, b) by
    rw [← h, markDart_markSide]
  obtain ⟨⟨c, hc⟩, t⟩ := m
  set x := markSlot (P.toLinkDiagram o) B (P.codeMark o hB (⟨c, hc⟩, t)) b with hx
  have h2 : x.2 = if P.isPositiveAt o c then cond t (cond b 0 3) (cond b 1 2)
      else cond t (cond b 1 0) (cond b 2 3) := rfl
  have h1 : x.1 = c := rfl
  refine Prod.ext (Prod.ext (Subtype.ext h1) ?_) ?_
  · show (!o.out (P.slotDart o x)) = t
    rw [out_slotDart, h1, h2]
    cases P.isPositiveAt o c <;> cases t <;> cases b <;> rfl
  · show o.out (P.rot (P.slotDart o x)) = b
    rw [← slotDart_turn, out_slotDart]
    show ![false, P.isPositiveAt o x.1, true, !P.isPositiveAt o x.1] (x.2 + 1) = b
    rw [h1, h2]
    cases P.isPositiveAt o c <;> cases t <;> cases b <;> rfl

/-- The arcs of the oriented resolutions are the same. -/
theorem slotDart_markStop (hB : ∀ c, c ∈ B ↔ s c = true) (x : Fin P.numCrossings × Fin 4) :
    P.slotDart o (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B x) =
      P.markStop o s (P.slotDart o x) := by
  unfold Canon.ClarkMorrisonWalker.markStop markStop
  by_cases h : P.IsDisorientedAt o s x.1
  · rw [if_pos ((P.isDisorientedAt_toLinkDiagram o hB _).2 h), if_pos (show
      P.IsDisorientedAt o s (P.slotDart o x).1 from h)]
  · rw [if_neg (fun h' => h ((P.isDisorientedAt_toLinkDiagram o hB _).1 h')), if_neg (show
      ¬P.IsDisorientedAt o s (P.slotDart o x).1 from h)]
    refine (P.slotDart_smoothPartner o B x).trans ?_
    congr 1
    funext c
    cases hs : s c <;> simp [hB, hs]

/-- Points are joined along the strands of one code when they are along those of the other. -/
theorem eqvGen_strandStep_iff (hB : ∀ c, c ∈ B ↔ s c = true)
    (x y : Fin P.numCrossings × Fin 4) :
    Relation.EqvGen (Canon.ClarkMorrisonWalker.StrandStep (P.toLinkDiagram o) B) x y ↔
      Relation.EqvGen (P.StrandStep o s) (P.slotDart o x) (P.slotDart o y) := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_)
      · rw [← h, slotDart_toLinkDiagram_edge]
      · rw [← h, P.slotDart_markStop o hB]
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    suffices H : ∀ a b, Relation.EqvGen (P.StrandStep o s) a b →
        Relation.EqvGen (Canon.ClarkMorrisonWalker.StrandStep (P.toLinkDiagram o) B)
          ((P.slotDart o).symm a) ((P.slotDart o).symm b) by
      simpa using H _ _ h
    intro a b hab
    induction hab with
    | rel a b h =>
      refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_) <;> apply (P.slotDart o).injective
      · erw [slotDart_toLinkDiagram_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h
      · erw [P.slotDart_markStop o hB, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- An interval is a strand between its ends. -/
theorem eqvGen_intervalEnd (d : {d : P.Dart // P.IsDisorientedAt o s d.1}) :
    Relation.EqvGen (P.StrandStep o s) d.1 (P.intervalEnd o s d).1 := by
  have walk : ∀ k, Relation.EqvGen (P.StrandStep o s) d.1
      ((PathEnd.walk P.edge (P.markStop o s))^[k] d.1) := by
    intro k
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact .trans _ _ _ ih (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))
  exact .trans _ _ _ (walk _) (.rel _ _ (.inl rfl))

/-- The strand at a side of a mark ends at the side at the other end of its interval. -/
theorem stateInterval_codeMark (hB : ∀ c, c ∈ B ↔ s c = true) (m : P.StateMark o s × Bool) :
    Canon.ClarkMorrisonWalker.stateInterval (D := P.toLinkDiagram o) (B := B)
        (P.codeMark o hB m.1, m.2) =
      Prod.map (P.codeMark o hB) id (P.farSide o s m) := by
  refine (Canon.ClarkMorrisonWalker.existsUnique_stateInterval _).unique
    (Canon.ClarkMorrisonWalker.stateInterval_spec _) ⟨fun h => ?_, ?_⟩
  · have h' : (P.markDart o s (P.farSide o s m)).1 = (P.markDart o s m).1 :=
      ((P.slotDart_markSlot o hB _ _).symm.trans (congrArg (P.slotDart o) h)).trans
        (P.slotDart_markSlot o hB _ _)
    have h'' := congrArg (fun d => (P.markSide o s d).1.2) (Subtype.ext h')
    simp only [markSide_markDart, isSink_farSide] at h''
    exact Bool.not_ne_self _ h''
  · rw [P.eqvGen_strandStep_iff o hB]
    erw [P.slotDart_markSlot o hB, P.slotDart_markSlot o hB]
    show Relation.EqvGen (P.StrandStep o s) (P.markDart o s m).1
      (P.markDart o s (P.farSide o s m)).1
    rw [farSide, markDart_markSide]
    exact P.eqvGen_intervalEnd o _

/-- A circle without marks is one strand. -/
theorem eqvGen_of_dartCircle_eq {d d' : P.Dart}
    (hd : ∀ e : P.Dart, P.IsDisorientedAt o s e.1 → P.dartCircle s e ≠ P.dartCircle s d)
    (h : P.dartCircle s d = P.dartCircle s d') : Relation.EqvGen (P.StrandStep o s) d d' := by
  have key : ∀ u v, StateCircles.circleSetoid P.edge (P.smooth s) u v →
      P.dartCircle s u = P.dartCircle s d → Relation.EqvGen (P.StrandStep o s) u v := by
    intro u v huv
    induction huv with
    | rel u v h =>
      intro hu
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl rfl)
      · exact .rel _ _ (.inr (if_neg fun h => hd u h hu))
    | refl u => exact fun _ => .refl _
    | symm u v huv ih =>
      exact fun hv => .symm _ _ (ih (((P.dartCircle_eq_iff_circleSetoid s u v).2 huv).trans hv))
    | trans u v w huv _ ih ih' =>
      exact fun hu => .trans _ _ _ (ih hu)
        (ih' (((P.dartCircle_eq_iff_circleSetoid s u v).2 huv).symm.trans hu))
  exact key d d' ((P.dartCircle_eq_iff_circleSetoid s d d').1 h) rfl

/-- The slots of a strand. -/
theorem mem_closureUnder_markStop_iff (hB : ∀ c, c ∈ B ↔ s c = true)
    (x y : Fin P.numCrossings × Fin 4) :
    y ∈ closureUnder (P.toLinkDiagram o).edge
        (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B) x ↔
      Relation.EqvGen (P.StrandStep o s) (P.slotDart o x) (P.slotDart o y) := by
  rw [Canon.mem_closureUnder_iff (P.toLinkDiagram o).edge_injective
    Canon.ClarkMorrisonWalker.markStop_involutive.injective, ← P.eqvGen_strandStep_iff o hB]
  exact Iff.rfl

/-- A strand on a circle without marks is such a circle of the code with fixed slots. -/
theorem closureUnder_mem_unmarkedCircles (hB : ∀ c, c ∈ B ↔ s c = true) (d : P.Dart)
    (h : ∀ e : P.Dart, P.IsDisorientedAt o s e.1 → P.dartCircle s e ≠ P.dartCircle s d) :
    closureUnder (P.toLinkDiagram o).edge
      (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B) ((P.slotDart o).symm d) ∈
      unmarkedCircles (P.toLinkDiagram o) B := by
  refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun x hx hd => ?_⟩
  rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply] at hx
  exact h (P.slotDart o x) ((P.isDisorientedAt_toLinkDiagram o hB _).1 hd)
    (dartCircle_eq_of_eqvGen hx).symm

/-- A circle of a state without marks, as a circle of the code with fixed slots. -/
def circleCell (hB : ∀ c, c ∈ B ↔ s c = true) : P.UnmarkedCircle o s →
    {S // S ∈ unmarkedCircles (P.toLinkDiagram o) B} ⊕ Fin P.loops
  | ⟨.inl d, h⟩ => inl ⟨closureUnder (P.toLinkDiagram o).edge
      (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B) ((P.slotDart o).symm d.1),
      P.closureUnder_mem_unmarkedCircles o hB d.1 fun e he heq => h e he
        (heq.trans (congrArg Sum.inl (Subtype.ext ((P.circleRoot_eq_self_iff s d.1).2 d.2))))⟩
  | ⟨.inr l, _⟩ => inr l

theorem circleCell_dartCircle (hB : ∀ c, c ∈ B ↔ s c = true) (d : P.Dart)
    (h : ∀ e : P.Dart, P.IsDisorientedAt o s e.1 → P.dartCircle s e ≠ P.dartCircle s d) :
    P.circleCell o hB ⟨P.dartCircle s d, h⟩ = inl ⟨closureUnder (P.toLinkDiagram o).edge
      (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B) ((P.slotDart o).symm d),
      P.closureUnder_mem_unmarkedCircles o hB d h⟩ := by
  have e : closureUnder (P.toLinkDiagram o).edge
        (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B)
        ((P.slotDart o).symm (P.circleRoot s d)) =
      closureUnder (P.toLinkDiagram o).edge
        (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B) ((P.slotDart o).symm d) := by
    have hr : Relation.EqvGen (P.StrandStep o s) d (P.circleRoot s d) := by
      refine P.eqvGen_of_dartCircle_eq o h (congrArg Sum.inl (Subtype.ext ?_))
      exact ((P.circleRoot_eq_self_iff s _).2 (P.isFirstOnCircle_circleRoot s d)).symm
    ext y
    simp only [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply]
    exact ⟨fun hy => .trans _ _ _ hr hy, fun hy => .trans _ _ _ (.symm _ _ hr) hy⟩
  exact congrArg Sum.inl (Subtype.ext e)

theorem bijective_circleCell (hB : ∀ c, c ∈ B ↔ s c = true) :
    Function.Bijective (P.circleCell o hB) := by
  constructor
  · rintro ⟨C, hC⟩ ⟨C', hC'⟩ h
    rcases P.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩ <;>
      rcases P.exists_eq_dartCircle_or_eq_loopCircle s C' with ⟨d', rfl⟩ | ⟨l', rfl⟩
    · have e := P.circleCell_dartCircle o hB d hC
      have e' := P.circleCell_dartCircle o hB d' hC'
      rw [e, e'] at h
      have h' := congrArg Subtype.val (Sum.inl_injective h)
      have : (P.slotDart o).symm d ∈ closureUnder (P.toLinkDiagram o).edge
          (Canon.ClarkMorrisonWalker.markStop (P.toLinkDiagram o) B)
          ((P.slotDart o).symm d') :=
        (Finset.ext_iff.1 h' _).1 ((P.mem_closureUnder_markStop_iff o hB _ _).2 (.refl _))
      rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply] at this
      exact Subtype.ext (dartCircle_eq_of_eqvGen this).symm
    · have e := P.circleCell_dartCircle o hB d hC
      rw [e] at h
      exact absurd h Sum.inl_ne_inr
    · have e' := P.circleCell_dartCircle o hB d' hC'
      rw [e'] at h
      exact absurd h Sum.inr_ne_inl
    · exact Subtype.ext (congrArg (P.loopCircle s) (Sum.inr_injective h))
  · rintro (⟨S, hS⟩ | l)
    · obtain ⟨hS₁, hS₂⟩ := Finset.mem_filter.1 hS
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS₁
      have hC : ∀ e : P.Dart, P.IsDisorientedAt o s e.1 →
          P.dartCircle s e ≠ P.dartCircle s (P.slotDart o x) := by
        intro e he heq
        -- the circle of the state through `e` is the strand through `x`
        have key : ∀ u v, StateCircles.circleSetoid P.edge (P.smooth s) u v →
            (Relation.EqvGen (P.StrandStep o s) (P.slotDart o x) u ↔
              Relation.EqvGen (P.StrandStep o s) (P.slotDart o x) v) := by
          intro u v huv
          induction huv with
          | rel u v h =>
            have hstep : ∀ w, Relation.EqvGen (P.StrandStep o s) (P.slotDart o x) w →
                ¬P.IsDisorientedAt o s w.1 := by
              intro w hw hd
              refine hS₂ ((P.slotDart o).symm w) ?_
                  ((P.isDisorientedAt_toLinkDiagram o hB _).2 hd)
              rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply]
              exact hw
            rcases h with rfl | rfl
            · exact ⟨fun h => .trans _ _ _ h (.rel _ _ (.inl rfl)),
                fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inl rfl)))⟩
            · exact ⟨fun h => .trans _ _ _ h (.rel _ _ (.inr (if_neg (hstep u h)))),
                fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inr (if_neg
                  (P.smooth_fst s u ▸ hstep _ h)))))⟩
          | refl u => exact Iff.rfl
          | symm u v _ ih => exact ih.symm
          | trans u v w _ _ ih ih' => exact ih.trans ih'
        have := (key _ _ ((P.dartCircle_eq_iff_circleSetoid s _ _).1 heq)).2 (.refl _)
        refine hS₂ ((P.slotDart o).symm e) ?_ ((P.isDisorientedAt_toLinkDiagram o hB _).2 he)
        rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply]
        exact this
      have e := P.circleCell_dartCircle o hB _ hC
      exact ⟨_, e.trans (congrArg Sum.inl (Subtype.ext
        (congrArg (closureUnder _ _) ((P.slotDart o).symm_apply_apply x))))⟩
    · exact ⟨⟨P.loopCircle s l, fun e _ => P.dartCircle_ne_loopCircle s e l⟩, rfl⟩

/-- The circles without marks in the code with fixed slots. -/
noncomputable def codeCircle (hB : ∀ c, c ∈ B ↔ s c = true) :
    (P.disorientedSmoothing o s).Circle ≃
      (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B).Circle :=
  Equiv.ofBijective _ (P.bijective_circleCell o hB)

/-- The disoriented smoothing of an oriented code is that of its code with fixed slots. -/
noncomputable def codeRelabelling (hB : ∀ c, c ∈ B ↔ s c = true) :
    Canon.ClarkMorrisonWalker.Relabelling (P.disorientedSmoothing o s).toOther
      (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B) where
  circle := P.codeCircle o hB
  mark := (P.markEquiv o s).symm.trans (P.codeMark o hB)
  isSink_mark := by rintro (c | c) <;> rfl
  interval_mark := by
    rintro ⟨c | c, b⟩
    · refine (P.stateInterval_codeMark o hB ((c, false), b)).trans ?_
      have h := P.isSink_farSide o s ((c, false), b)
      refine Prod.ext (congrArg (P.codeMark o hB) (Prod.ext rfl h)) rfl
    · refine (P.stateInterval_codeMark o hB ((c, true), b)).trans ?_
      have h := P.isSink_farSide o s ((c, true), b)
      refine Prod.ext (congrArg (P.codeMark o hB) (Prod.ext rfl h)) rfl

/-- A point of an oriented code as a point of the code with fixed slots. -/
def codeDartPoint :
    Canon.LinkHomology.MarkedPoint (P.toLinkDiagram o).toUnorientedDiagram ≃
      P.Dart ⊕ Fin P.loops :=
  Equiv.sumCongr (P.slotDart o) (Equiv.refl _)

/-- A circle without marks or an interval, as a cell of the code with fixed slots. -/
noncomputable def codeCell (hB : ∀ c, c ∈ B ↔ s c = true) :
    Piece (P.disorientedSmoothing o s) →
      (Canon.ClarkMorrisonWalker.disorientedSmoothing (P.toLinkDiagram o) B).Circle ⊕
        Canon.ClarkMorrisonWalker.StateMark (P.toLinkDiagram o) B × Bool :=
  Sum.map (P.codeCircle o hB) fun x => (P.codeMark o hB (x.1, false), x.2)

/-- A point lies on a circle or interval when it does in the code with fixed slots. -/
theorem cellLiesOn_iff (hB : ∀ c, c ∈ B ↔ s c = true)
    (p : Canon.LinkHomology.MarkedPoint (P.toLinkDiagram o).toUnorientedDiagram)
    (a : Piece (P.disorientedSmoothing o s)) :
    Canon.ClarkMorrisonWalker.LiesOn (P.toLinkDiagram o) B p (P.codeCell o hB a) ↔
      P.LiesOnPiece o s (P.codeDartPoint o p) a := by
  rcases a with ⟨C, hC⟩ | ⟨c, b⟩
  · rcases P.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · have e := P.circleCell_dartCircle o hB d hC
      have e' : P.codeCell o hB (inl ⟨P.dartCircle s d, hC⟩) = inl (inl _) :=
        congrArg Sum.inl e
      rw [e']
      rcases p with x | n
      · show (∃ y ∈ _, (inl x : _ ⊕ Fin P.loops) = inl y) ↔
          P.dartCircle s (P.slotDart o x) = P.dartCircle s d
        constructor
        · rintro ⟨y, hy, hxy⟩
          obtain rfl := Sum.inl_injective hxy
          rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply] at hy
          exact (dartCircle_eq_of_eqvGen hy).symm
        · intro h
          refine ⟨x, ?_, rfl⟩
          rw [P.mem_closureUnder_markStop_iff o hB, Equiv.apply_symm_apply]
          exact P.eqvGen_of_dartCircle_eq o hC h.symm
      · show (∃ y ∈ _, (inr n : _ ⊕ Fin P.loops) = inl y) ↔
          P.loopCircle s n = P.dartCircle s d
        exact ⟨fun ⟨_, _, h⟩ => absurd h Sum.inr_ne_inl,
          fun h => absurd h.symm (P.dartCircle_ne_loopCircle s d n)⟩
    · rcases p with x | n
      · exact ⟨fun h => absurd h Sum.inl_ne_inr,
          fun h => absurd h (P.dartCircle_ne_loopCircle s _ l)⟩
      · exact ⟨fun h => congrArg (P.loopCircle s) (Sum.inr_injective h),
          fun h => congrArg Sum.inr (P.loopCircle_injective s h)⟩
  · show (∃ y ∈ closureUnder _ _ (markSlot _ B (P.codeMark o hB (c, false)) b),
      p = inl y) ↔ _
    rcases p with x | n
    · constructor
      · rintro ⟨y, hy, hxy⟩
        obtain rfl := Sum.inl_injective hxy
        rw [P.mem_closureUnder_markStop_iff o hB, P.slotDart_markSlot o hB] at hy
        exact hy
      · intro h
        refine ⟨x, ?_, rfl⟩
        rw [P.mem_closureUnder_markStop_iff o hB, P.slotDart_markSlot o hB]
        exact h
    · exact ⟨fun ⟨_, _, h⟩ => absurd h Sum.inr_ne_inl, False.elim⟩

end Diagram.PD
