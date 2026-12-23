/-
Colours of the components of the two diagrams of a step outside its disk.
-/
import Canon.Lemmas.BarNatan.Flip.Colour

/-!
# Colours outside the disk of an elementary string interaction

The two diagrams of a step have the same curves outside the hole `0` of its arc diagram.  If
colourings of the components of both respect the relations of the step, then they agree on the
arc diagram as soon as they agree at the ends of the hole `0`.

## Main definitions and results

* `BarNatan.ColoursRespect`: the colours are respected by the relations of a step.
* `BarNatan.outerValue`: a function on the marked points of one diagram, read outside the hole `0`
  on those of the other.
* `BarNatan.ColoursRespect.agree`: the colours agree on the arc diagram.
* `BarNatan.free_eq_or_eq_through`: the free ends of a curve.
-/

namespace BarNatan

open ArcDiagram

/-- The free ends on a curve are the two ends of the curve. -/
theorem free_eq_or_eq_through {Z : Type*} [Fintype Z] [DecidableEq Z] {a b : Z → Z}
    (ha : Function.Involutive a) (hb : Function.Involutive b) {z e : Z} (hz : b z = z)
    (he : b e = e) (h : (curveSetoid ha hb).r e z) : e = z ∨ e = through a b z := by
  obtain ⟨f, hfa, hfb, hfe, -⟩ := exists_curve_extension ha hb
    (fun x => decide (x = z ∨ x = through a b z))
    (fun x hx => by
      refine decide_eq_decide.2 ⟨?_, ?_⟩
      · rintro (h1 | h1)
        · exact Or.inr (by rw [← h1, through_through ha hb hx])
        · left
          rw [← through_through ha hb hx, h1, through_through ha hb hz]
      · rintro (h1 | h1)
        · exact Or.inr (by rw [h1])
        · exact Or.inl (by rw [h1, through_through ha hb hz]))
    (fun _ => false)
  have h1 := apply_eq_of_curveSetoid ha hb f hfa hfb h
  rw [hfe e he, hfe z hz] at h1
  simpa using h1

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The marked points of the composite of `D` with `L` and the `T j`. -/
abbrev ActEnd : Type :=
  SubstEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0
    (fun i => Fin (pieces L T i).numCrossings) (fun _ _ => 4)

/-- An end of the hole `0`, on the side of `D`. -/
abbrev holeEnd (p : Fin s₀.length) : ActEnd L T :=
  Sum.inl (Sum.inr ⟨(0 : Fin (d + 1)), p⟩)

variable {L L' T}

/-- Whether a marked point is one of the piece in the hole `0`. -/
def inActive : ActEnd L T → Bool
  | Sum.inl _ => false
  | Sum.inr ⟨i, _⟩ => i == 0

variable (L) in
/-- A function on the marked points of the composite with `L'`, read on those of the composite
with `L` outside the hole `0`. -/
def outerValue {β : Type*} (u : ActEnd L' T → β) (b : β) : ActEnd L T → β
  | Sum.inl x => u (Sum.inl x)
  | Sum.inr ⟨i, x⟩ => Fin.cases (motive := fun i =>
      ArcEnd (Fin (pieces L T i).numCrossings) (fun _ => 4) (withActiveString s₀ ss i).length → β)
      (fun _ => b) (fun j x => u (Sum.inr ⟨j.succ, x⟩)) i x

theorem atActive_iff (z : ActEnd L T) (h : inActive z = false) :
    atActive z = true ↔ ∃ p : Fin s₀.length, z = holeEnd L T p := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact q.elim0
  · refine Fin.cases (motive := fun i => ∀ p : Fin (withActiveString s₀ ss i).length,
      atActive (Sum.inl (Sum.inr ⟨i, p⟩) : ActEnd L T) = true ↔
        ∃ q : Fin s₀.length, (Sum.inl (Sum.inr ⟨i, p⟩) : ActEnd L T) = holeEnd L T q) ?_ ?_ i p
    · exact fun p => ⟨fun _ => ⟨p, rfl⟩, fun _ => rfl⟩
    · intro j p
      constructor
      · intro h
        simp [atActive, Fin.succ_ne_zero] at h
      · rintro ⟨q, hq⟩
        have h1 := (Sigma.mk.inj (Sum.inr_injective (Sum.inl_injective hq))).1
        exact absurd h1 (Fin.succ_ne_zero j)
  · simp only [inActive] at h
    simp [atActive, h, holeEnd]
  · simp [atActive, holeEnd]

theorem inActive_arc (z : ActEnd L T) :
    inActive (substArc D (fun i => (pieces L T i).arcs) z) = inActive z := by
  rcases z with x | ⟨i, x⟩ <;> rfl

theorem inActive_outSeam (z : ActEnd L T) : inActive (outSeam z) = inActive z := by
  unfold outSeam
  by_cases h : atActive z = true
  · rw [if_pos h]
  · rw [if_neg h]
    rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact q.elim0
    all_goals simp_all [atActive, inActive, substSeam]

theorem outerValue_arc {β : Type*} {u : ActEnd L' T → β} (b : β)
    (hu : ∀ z, u (substArc D (fun i => (pieces L' T i).arcs) z) = u z) (z : ActEnd L T) :
    outerValue L u b (substArc D (fun i => (pieces L T i).arcs) z) = outerValue L u b z := by
  rcases z with x | ⟨i, x⟩
  · exact hu (Sum.inl x)
  · refine Fin.cases (motive := fun i =>
      ∀ x, outerValue L u b (substArc D (fun i => (pieces L T i).arcs) (Sum.inr ⟨i, x⟩)) =
        outerValue L u b (Sum.inr ⟨i, x⟩)) (fun _ => rfl) (fun j x => ?_) i x
    exact hu (Sum.inr ⟨j.succ, x⟩)

theorem outerValue_outSeam {β : Type*} {u : ActEnd L' T → β} (b : β)
    (hu : ∀ z, u (outSeam z) = u z) (z : ActEnd L T) :
    outerValue L u b (outSeam z) = outerValue L u b z := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, x⟩
  · exact q.elim0
  · refine Fin.cases (motive := fun i => ∀ p,
      outerValue L u b (outSeam (Sum.inl (Sum.inr ⟨i, p⟩))) =
        outerValue L u b (Sum.inl (Sum.inr ⟨i, p⟩))) (fun _ => rfl) (fun j p => ?_) i p
    exact hu (Sum.inl (Sum.inr ⟨j.succ, p⟩))
  · refine Fin.cases (motive := fun i => ∀ x, outerValue L u b (outSeam (Sum.inr ⟨i, x⟩)) =
      outerValue L u b (Sum.inr ⟨i, x⟩)) (fun x => ?_) (fun j x => ?_) i x
    · rcases x with p | y <;> rfl
    · rcases x with p | y
      · exact hu (Sum.inr ⟨j.succ, Sum.inl p⟩)
      · exact hu (Sum.inr ⟨j.succ, Sum.inr y⟩)

/-- Two marked points on one curve outside the hole `0`. -/
abbrev OnOuter (z w : ActEnd L T) : Prop :=
  (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs) outSeam_involutive).r z w

/-- A curve outside the hole `0` is part of a curve of the composite. -/
theorem OnOuter.onStrand {z w : ActEnd L T} (h : OnOuter D z w) :
    D.OnStrand (pieces L T) false z w := by
  refine Quotient.exact (apply_eq_of_curveSetoid _ _
    (Quotient.mk (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs)
      (strandSeam_involutive (pieces L T) false))) (fun x => ?_) (fun x => ?_) h)
  · exact Quotient.sound (curveSetoid_arc _ _ x)
  · rcases outSeam_eq_or x with e | e
    · rw [e]
    · rw [e, show substSeam x = strandSeam (pieces L T) false x by
        rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl]
      exact Quotient.sound (curveSetoid_seam _ _ x)

/-- A function that is constant along the curves of the composite with `L'` is constant along the
curves outside the hole `0` of the composite with `L`. -/
theorem OnOuter.outerValue_eq {z w : ActEnd L T} (h : OnOuter D z w) {β : Type*}
    {u : ActEnd L' T → β} (b : β)
    (hua : ∀ z, u (substArc D (fun i => (pieces L' T i).arcs) z) = u z)
    (hub : ∀ z, u (outSeam z) = u z) : outerValue L u b z = outerValue L u b w :=
  apply_eq_of_curveSetoid _ _ _ (outerValue_arc D b hua) (outerValue_outSeam b hub) h

/-- The curves outside the hole `0` do not depend on the piece in that hole. -/
theorem OnOuter.change {x y : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0}
    (h : OnOuter D (Sum.inl x : ActEnd L T) (Sum.inl y)) :
    OnOuter D (Sum.inl x : ActEnd L' T) (Sum.inl y) :=
  Quotient.exact (h.outerValue_eq D (u := Quotient.mk _) (Quotient.mk _ (Sum.inl x))
    (fun z => Quotient.sound (curveSetoid_arc _ _ z))
    (fun z => Quotient.sound (curveSetoid_seam _ _ z)))

section Respect

variable {point : ArcEnd (Fin (∑ i, (pieces L T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop : Fin (D.subst fun i => (pieces L T i).arcs).loops → Bool}
  {point' : ArcEnd (Fin (∑ i, (pieces L' T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop' : Fin (D.subst fun i => (pieces L' T i).arcs).loops → Bool}
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (pieces L T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L T i).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun i => (pieces L' T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L' T i).arcs)

variable (L L' T) in
/-- Darts and closed curves that a step relates have one colour; `strands` tells how far its
strands go. -/
structure ColoursRespect (strands : Bool)
    (point : ArcEnd (Fin (∑ i, (pieces L T i).numCrossings)) (fun _ => 4) 0 → Bool)
    (loop : Fin (D.subst fun i => (pieces L T i).arcs).loops → Bool)
    (point' : ArcEnd (Fin (∑ i, (pieces L' T i).numCrossings)) (fun _ => 4) 0 → Bool)
    (loop' : Fin (D.subst fun i => (pieces L' T i).arcs).loops → Bool) : Prop where
  /-- Related darts. -/
  dart : ∀ x y, actDart L L' T x y →
    point (Sum.inr ⟨x.1, x.2⟩) = point' (Sum.inr ⟨y.1, y.2⟩)
  /-- Related closed curves. -/
  loop_eq : ∀ n n', actLoop D L L' T ν ν' n n' → loop n = loop' n'
  /-- A closed curve before and a dart after. -/
  loopDart : ∀ n y, D.LoopOnStrand (pieces L T) (pieces L' T) ν strands n y →
    loop n = point' (Sum.inr ⟨y.1, y.2⟩)
  /-- A dart before and a closed curve after. -/
  dartLoop : ∀ x n', D.LoopOnStrand (pieces L' T) (pieces L T) ν' strands n' x →
    point (Sum.inr ⟨x.1, x.2⟩) = loop' n'

/-- A closed curve that persists does so backwards. -/
theorem actLoop_swap {n' : Fin (D.subst fun i => (pieces L' T i).arcs).loops}
    {n : Fin (D.subst fun i => (pieces L T i).arcs).loops}
    (hn : actLoop D L' L T ν' ν n' n) : actLoop D L L' T ν ν' n n' := by
  rcases hn with ⟨h1, h2⟩ | ⟨j, m, h1, h2⟩ | ⟨q, q', z, h1, h2, e1, e2, e3⟩
  · exact Or.inl ⟨h2 ▸ h1, h2.symm⟩
  · exact Or.inr (Or.inl ⟨j, m, h2, h1⟩)
  · refine Or.inr (Or.inr ⟨q', q, z, h2, h1, e2, e1, fun p hp => ?_⟩)
    classical
    let W : ActEnd L' T → Bool := fun w => decide ((curveSetoid
      (substArc_involutive D fun i => (pieces L' T i).arcs) substSeam_involutive).r w (Sum.inl z))
    have hWa : ∀ w, W (substArc D (fun i => (pieces L' T i).arcs) w) = W w := fun w =>
      decide_eq_decide.2
        ⟨fun e => (curveSetoid _ _).trans ((curveSetoid _ _).symm (curveSetoid_arc _ _ w)) e,
          fun e => (curveSetoid _ _).trans (curveSetoid_arc _ _ w) e⟩
    have hWs : ∀ w, W (substSeam w) = W w := fun w =>
      decide_eq_decide.2
        ⟨fun e => (curveSetoid _ _).trans ((curveSetoid _ _).symm (curveSetoid_seam _ _ w)) e,
          fun e => (curveSetoid _ _).trans (curveSetoid_seam _ _ w) e⟩
    have hW₀ : ∀ r, W (holeEnd L' T r) = false := fun r =>
      decide_eq_false fun e => e3 r ((Quotient.sound e).trans e1)
    have hWs' : ∀ w, outerValue L W false (substSeam w) = outerValue L W false w := by
      intro w
      rcases w with (o | ⟨i, r⟩) | ⟨i, y⟩
      · exact o.elim0
      · refine Fin.cases (motive := fun i => ∀ r,
          outerValue L W false (substSeam (Sum.inl (Sum.inr ⟨i, r⟩))) =
            outerValue L W false (Sum.inl (Sum.inr ⟨i, r⟩)))
          (fun r => (hW₀ r).symm) (fun j r => ?_) i r
        exact hWs (Sum.inl (Sum.inr ⟨j.succ, r⟩))
      · refine Fin.cases (motive := fun i => ∀ y,
          outerValue L W false (substSeam (Sum.inr ⟨i, y⟩)) =
            outerValue L W false (Sum.inr ⟨i, y⟩)) (fun y => ?_) (fun j y => ?_) i y
        · rcases y with r | y
          · exact hW₀ r
          · rfl
        · rcases y with r | y
          · exact hWs (Sum.inr ⟨j.succ, Sum.inl r⟩)
          · exact hWs (Sum.inr ⟨j.succ, Sum.inr y⟩)
    have h3 := apply_eq_of_curveSetoid _ _ _ (outerValue_arc D false hWa) hWs'
      (Quotient.exact (hp.trans e2.symm))
    exact Bool.false_ne_true ((hW₀ p).symm.trans (h3.trans
      (decide_eq_true ((curveSetoid _ _).refl (Sum.inl z)))))

/-- The relations of the step backwards. -/
theorem ColoursRespect.symm {t : Bool}
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop') :
    ColoursRespect D L' L T ν' ν t point' loop' point loop := by
  refine ⟨fun y x hyx => (h.dart x y ?_).symm, fun n' n hn => (h.loop_eq n n' ?_).symm,
    fun n' x hx => (h.dartLoop x n' hx).symm, fun y n hn => (h.loopDart n y hn).symm⟩
  · rcases hyx with ⟨j, c, h1, h2, h3⟩ | ⟨c, c', h1, h2, q, q', e1, e2, e3, e4⟩
    · exact Or.inl ⟨j, c, h2, h1, h3.symm⟩
    · exact Or.inr ⟨c', c, h2, h1, q, q', e2, e1, e4, e3⟩
  · exact actLoop_swap D ν ν' hn

variable {u : ActEnd L T → Bool} {u' : ActEnd L' T → Bool}

/-- A dart outside the hole `0` keeps its colour. -/
theorem ColoursRespect.dart_outer {t : Bool}
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4) :
    u (Sum.inr ⟨j.succ, Sum.inr ⟨c, p⟩⟩) = u' (Sum.inr ⟨j.succ, Sum.inr ⟨c, p⟩⟩) := by
  have e : ∀ (R : OrientedTangleDiagram s₀), dartPoint (pieces R T)
      (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces R T i).numCrossings), p) =
        Sum.inr ⟨j.succ, Sum.inr ⟨c, p⟩⟩ := fun R =>
    congrArg (fun s : Σ i, Fin (pieces R T i).numCrossings =>
      (Sum.inr ⟨s.1, Sum.inr ⟨s.2, p⟩⟩ : ActEnd R T)) (Equiv.symm_apply_apply _ _)
  rw [← e L, ← e L', hu.dart, hu'.dart]
  exact h.dart _ _ (Or.inl ⟨j, c, rfl, rfl, rfl⟩)

/-- A free end of a curve outside the hole `0` is an end of the hole or a dart that keeps its
colour. -/
theorem ColoursRespect.free_outer {t : Bool}
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    {w : ActEnd L T} (hw : outSeam w = w) (hin : inActive w = false) :
    (∃ p, w = holeEnd L T p) ∨
      ∃ (j : Fin d) (c : Fin (T j).numCrossings) (p : Fin 4),
        w = Sum.inr ⟨j.succ, Sum.inr ⟨c, p⟩⟩ ∧ u w = outerValue L u' false w := by
  by_cases ha : atActive w = true
  · exact Or.inl ((atActive_iff w hin).1 ha)
  rw [outSeam, if_neg ha] at hw
  rcases w with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
  · exact q.elim0
  · exact absurd hw (by simp [substSeam])
  · exact absurd hw (by simp [substSeam])
  · right
    revert hin hw ha c
    refine Fin.cases ?_ ?_ i
    · intro c
      intros
      simp_all [inActive]
    · intro j c
      intros
      exact ⟨j, c, _, rfl, h.dart_outer D ν ν' hu hu' j c _⟩

/-- The colours agree on the arc diagram as soon as they agree at the ends of the hole `0`. -/
theorem ColoursRespect.agree {t : Bool}
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (hend : ∀ p, u (holeEnd L T p) = u' (holeEnd L' T p))
    (x : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0) :
    u (Sum.inl x) = u' (Sum.inl x) := by
  classical
  have hseam : ∀ z, u' (outSeam z) = u' z := fun z => by
    rcases outSeam_eq_or z with e | e <;> rw [e]
    exact hu'.seam z
  have hseam₀ : ∀ z, u (outSeam z) = u z := fun z => by
    rcases outSeam_eq_or z with e | e <;> rw [e]
    exact hu.seam z
  by_cases hfree : ∃ w, OnOuter D w (Sum.inl x : ActEnd L T) ∧ outSeam w = w
  · obtain ⟨w, hwx, hw⟩ := hfree
    have hin : inActive w = false :=
      apply_eq_of_curveSetoid _ _ _ (inActive_arc D) inActive_outSeam hwx
    have h1 : u w = u (Sum.inl x) := apply_eq_of_curveSetoid _ _ _ hu.arc hseam₀ hwx
    have h2 : outerValue L u' false w = u' (Sum.inl x) :=
      hwx.outerValue_eq D false hu'.arc hseam
    rcases h.free_outer D ν ν' hu hu' hw hin with ⟨p, rfl⟩ | ⟨j, c, p, -, he⟩
    · rw [← h1, ← h2]
      exact hend p
    · rw [← h1, ← h2, he]
  · simp only [not_exists, not_and] at hfree
    let W : ActEnd L T → Bool := fun z => decide (OnOuter D z (Sum.inl x : ActEnd L T))
    have hWa : ∀ z, W (substArc D (fun i => (pieces L T i).arcs) z) = W z := fun z =>
      decide_eq_decide.2
        ⟨fun e => (curveSetoid _ _).trans ((curveSetoid _ _).symm (curveSetoid_arc _ _ z)) e,
          fun e => (curveSetoid _ _).trans (curveSetoid_arc _ _ z) e⟩
    have hWo : ∀ z, W (outSeam z) = W z := fun z =>
      decide_eq_decide.2
        ⟨fun e => (curveSetoid _ _).trans ((curveSetoid _ _).symm (curveSetoid_seam _ _ z)) e,
          fun e => (curveSetoid _ _).trans (curveSetoid_seam _ _ z) e⟩
    have hout : ∀ z, W z = true → outSeam z = substSeam z := fun z hz => by
      rcases outSeam_eq_or z with e | e
      · exact absurd e (hfree z (of_decide_eq_true hz))
      · exact e
    have hWs : ∀ z, W (substSeam z) = W z := fun z => by
      by_cases h1 : W z = true
      · rw [← hout z h1, hWo]
      · by_cases h2 : W (substSeam z) = true
        · have h3 := (hWo (substSeam z)).trans h2
          rw [hout _ h2, substSeam_involutive] at h3
          exact absurd h3 h1
        · simp only [Bool.not_eq_true] at h1 h2
          rw [h1, h2]
    have hW₀ : ∀ p, W (holeEnd L T p) = false := fun p =>
      decide_eq_false fun e => hfree _ e (if_pos rfl)
    let W' : ActEnd L' T → Bool := outerValue L' W false
    have hW's : ∀ z, W' (substSeam z) = W' z := by
      intro z
      rcases z with (q | ⟨i, p⟩) | ⟨i, y⟩
      · exact q.elim0
      · refine Fin.cases (motive := fun i => ∀ p, W' (substSeam (Sum.inl (Sum.inr ⟨i, p⟩))) =
          W' (Sum.inl (Sum.inr ⟨i, p⟩))) (fun p => (hW₀ p).symm) (fun j p => ?_) i p
        exact hWs (Sum.inl (Sum.inr ⟨j.succ, p⟩))
      · refine Fin.cases (motive := fun i => ∀ y, W' (substSeam (Sum.inr ⟨i, y⟩)) =
          W' (Sum.inr ⟨i, y⟩)) (fun y => ?_) (fun j y => ?_) i y
        · rcases y with p | y
          · exact hW₀ p
          · rfl
        · rcases y with p | y
          · exact hWs (Sum.inr ⟨j.succ, Sum.inl p⟩)
          · exact hWs (Sum.inr ⟨j.succ, Sum.inr y⟩)
    have hx : W (Sum.inl x) = true := decide_eq_true ((curveSetoid _ _).refl _)
    have hc : ∀ z, Quotient.mk (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs)
        substSeam_involutive) z = Quotient.mk _ (Sum.inl x) → W z = true := fun z hz =>
      (apply_eq_of_curveSetoid _ _ W hWa hWs (Quotient.exact hz)).trans hx
    have hc' : ∀ z, Quotient.mk (curveSetoid (substArc_involutive D fun i => (pieces L' T i).arcs)
        substSeam_involutive) z = Quotient.mk _ (Sum.inl x) → W' z = true := fun z hz =>
      (apply_eq_of_curveSetoid _ _ W' (outerValue_arc D false hWa) hW's
        (Quotient.exact hz)).trans hx
    obtain ⟨q, hq⟩ := ν.surjective ⟨_, fun z hz e => hfree z (of_decide_eq_true (hc z hz))
      ((hout z (hc z hz)).trans e)⟩
    have hclosed' : ∀ z, Quotient.mk (curveSetoid
        (substArc_involutive D fun i => (pieces L' T i).arcs) substSeam_involutive) z =
          Quotient.mk _ (Sum.inl x) → substSeam z ≠ z := by
      intro z hz e
      have h1 := hc' z hz
      rcases z with (r | ⟨i, p⟩) | ⟨i, y⟩
      · exact r.elim0
      · exact absurd e (by simp [substSeam])
      · revert h1 e y
        refine Fin.cases (fun y _ e h1 => Bool.false_ne_true h1) (fun j y _ e h1 => ?_) i
        have e' : substSeam (Sum.inr ⟨j.succ, y⟩ : ActEnd L T) = Sum.inr ⟨j.succ, y⟩ := by
          rcases y with p | y
          · exact absurd e (by simp [substSeam])
          · rfl
        exact hfree _ (of_decide_eq_true h1) ((hout _ h1).trans e')
    obtain ⟨q', hq'⟩ := ν'.surjective ⟨_, hclosed'⟩
    have hq1 := (congrArg Subtype.val hq).symm
    have hq1' := (congrArg Subtype.val hq').symm
    rw [hu.closed q _ hq1, hu'.closed q' _ hq1']
    refine h.loop_eq _ _ (Or.inr (Or.inr ⟨q, q', x, rfl, rfl, hq1, hq1', fun p hp => ?_⟩))
    exact Bool.false_ne_true ((hW₀ p).symm.trans (hc _ (hp.trans hq1.symm)))

end Respect

end BarNatan
