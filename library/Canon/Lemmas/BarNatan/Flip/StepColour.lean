/-
Colours of components at the disk of an elementary string interaction.
-/
import Canon.Lemmas.BarNatan.Flip.Outside

/-!
# Colours at the disk of an elementary string interaction

Colours of the components before and after a step that respect its relations agree at the ends of
the disk of the step.  For the moves that make or remove crossings every end leads to a crossing
on one side; in the third move every end leads to a crossing that persists; at a saddle the ends
are joined outside by pairs, and a closed curve that the step relates to nothing has one given
colour.

## Main results

* `BarNatan.ColoursRespect.hole_eq_of_crossingless`, `hole_eq_of_sameEnd`, `hole_eq_of_saddle`:
  the colours agree at the ends of the disk.
-/

namespace BarNatan

open ArcDiagram

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}

/-- The piece in the hole `0` at a marked point of it. -/
abbrev innerEnd (L : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
    (x : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length) : ActEnd L T :=
  Sum.inr ⟨(0 : Fin (d + 1)), x⟩

/-- Lying on one strand between crossings is lying on one curve through the seams. -/
theorem curve_of_onStrand {z w : ActEnd L T} (h : D.OnStrand (pieces L T) false z w) :
    (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs) substSeam_involutive).r
      z w := by
  refine Quotient.exact (apply_eq_of_curveSetoid _ _
    (Quotient.mk (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs)
      substSeam_involutive))
    (fun x => Quotient.sound (curveSetoid_arc _ _ x)) (fun x => ?_) h)
  rw [show strandSeam (pieces L T) false x = substSeam x by
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl]
  exact Quotient.sound (curveSetoid_seam _ _ x)

/-- No dart lies on the curve outside the hole `0` at its end `p`. -/
def NoDart (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length) (L : OrientedTangleDiagram s₀)
    (T : ∀ j, OrientedTangleDiagram (ss j)) (p : Fin s₀.length) : Prop :=
  ∀ w, OnOuter D w (holeEnd L T p) → outSeam w = w → ∃ r, w = holeEnd L T r

theorem OnOuter.inActive_eq {z w : ActEnd L T} (h : OnOuter D z w) : inActive z = inActive w :=
  apply_eq_of_curveSetoid _ _ _ (inActive_arc D) inActive_outSeam h

theorem outSeam_holeEnd (p : Fin s₀.length) : outSeam (holeEnd L T p) = holeEnd L T p :=
  if_pos rfl

theorem holeEnd_injective : Function.Injective (holeEnd L T) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj (Sum.inr_injective (Sum.inl_injective e))).2

theorem OnOuter.free_hole {p r : Fin s₀.length}
    (h : OnOuter D (holeEnd L T r) (holeEnd L T p)) :
    r = p ∨ holeEnd L T r =
      through (substArc D fun i => (pieces L T i).arcs) outSeam (holeEnd L T p) :=
  (free_eq_or_eq_through (substArc_involutive D fun i => (pieces L T i).arcs) outSeam_involutive
    (outSeam_holeEnd p) (outSeam_holeEnd r) h).imp (fun e => holeEnd_injective e) id

/-- An end of the hole `0` joined to `p` outside it is `p` or the end to which `p` is joined. -/
theorem OnOuter.hole_eq_or {p q r : Fin s₀.length} (hq : q ≠ p)
    (hpq : OnOuter D (holeEnd L T q) (holeEnd L T p))
    (h : OnOuter D (holeEnd L T r) (holeEnd L T p)) : r = p ∨ r = q :=
  h.free_hole.imp id fun e => holeEnd_injective (e.trans (hpq.free_hole.resolve_left hq).symm)

/-- The curve at an end of the hole `0` without a dart outside it comes back at an end with the
other direction. -/
theorem exists_partner (hD : D.IsOrientedBy (withActiveString s₀ ss) ([] : List Bool))
    {p : Fin s₀.length} (hp : NoDart D L T p) :
    ∃ q, OnOuter D (holeEnd L T q) (holeEnd L T p) ∧ s₀.get q ≠ s₀.get p := by
  have hfix : outSeam (holeEnd L T p) = holeEnd L T p := if_pos rfl
  have hrel : OnOuter D
      (through (substArc D fun i => (pieces L T i).arcs) outSeam (holeEnd L T p))
      (holeEnd L T p) :=
    (curveSetoid _ _).trans (curveSetoid_iterate_throughStep
      (substArc_involutive D fun i => (pieces L T i).arcs) outSeam_involutive _ _)
      (curveSetoid_arc _ _ _)
  obtain ⟨q, hq⟩ := hp _ hrel (b_through (substArc_involutive D fun i => (pieces L T i).arcs)
    outSeam_involutive hfix)
  refine ⟨q, hq ▸ hrel, fun e => ?_⟩
  let dir : ActEnd L T → Bool := Sum.elim
    (ArcDiagram.isStart (withActiveString s₀ ss) ([] : List Bool))
    fun y => (withActive L T y.1).start y.2
  have h1 := through_flip (a := substArc D fun i => (pieces L T i).arcs) (b := outSeam)
    (f := dir) (fun z => ?_) (fun z hz => ?_) (holeEnd L T p)
  · rw [hq] at h1
    change (!s₀.get q) = !(!s₀.get p) at h1
    rw [e] at h1
    revert h1
    cases s₀.get p <;> decide
  · rcases z with x | ⟨i, x⟩
    · exact hD x
    · exact (withActive L T i).start_pair x
  · have e' := (outSeam_eq_or z).resolve_left hz
    rw [e']
    rcases z with (o | ⟨i, r⟩) | ⟨i, (r | y)⟩
    · exact o.elim0
    · change (withActive L T i).start (Sum.inl r) = !(!(withActiveString s₀ ss i).get r)
      rw [(withActive L T i).start_outer, Bool.not_not]
    · change (!(withActiveString s₀ ss i).get r) = !(withActive L T i).start (Sum.inl r)
      rw [(withActive L T i).start_outer]
    · exact absurd e' hz

variable {ν : Fin (Fintype.card (D.SubstLoop fun i => (pieces L T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L T i).arcs}
  {ν' : Fin (Fintype.card (D.SubstLoop fun i => (pieces L' T i).arcs)) ≃
    D.SubstLoop fun i => (pieces L' T i).arcs}
  {t : Bool}
  {point : ArcEnd (Fin (∑ i, (pieces L T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop : Fin (D.subst fun i => (pieces L T i).arcs).loops → Bool}
  {point' : ArcEnd (Fin (∑ i, (pieces L' T i).numCrossings)) (fun _ => 4) 0 → Bool}
  {loop' : Fin (D.subst fun i => (pieces L' T i).arcs).loops → Bool}
  {u : ActEnd L T → Bool} {u' : ActEnd L' T → Bool}

theorem dartPoint_active (c : Fin L.numCrossings) (i : Fin 4) :
    dartPoint (pieces L T)
      (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (pieces L T i).numCrossings), i) =
        innerEnd L T (Sum.inr ⟨c, i⟩) :=
  congrArg (fun s : Σ i, Fin (pieces L T i).numCrossings =>
    (Sum.inr ⟨s.1, Sum.inr ⟨s.2, i⟩⟩ : ActEnd L T)) (Equiv.symm_apply_apply _ _)

theorem ArcDiagram.IsColour.eq_of_leadsTo (hu : D.IsColour (pieces L T) ν point loop u)
    {x : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length} {q : Fin s₀.length}
    (h : L.toTangleDiagram.LeadsTo x q) : u (holeEnd L T q) = u (innerEnd L T x) :=
  (hu.seam (innerEnd L T (Sum.inl q))).trans
    (h.apply_eq (h := fun x => u (innerEnd L T x)) (fun x => hu.arc (innerEnd L T x))
      fun c p => hu.opp 0 c p)

/-- The colours agree at the ends when the piece before has no crossing and every end leads
after it to a crossing, with the same strands. -/
theorem ColoursRespect.hole_eq_of_crossingless
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u') (hL : L.numCrossings = 0)
    (hdart : ∀ p, ∃ c i, L'.arcs.pair (Sum.inl p) = Sum.inr ⟨c, i⟩)
    (hlead : ∀ p q, L.arcs.pair (Sum.inl p) = Sum.inl q →
      L'.toTangleDiagram.LeadsTo (Sum.inl p) q) (p : Fin s₀.length) :
    u (holeEnd L T p) = u' (holeEnd L' T p) := by
  classical
  let v : ActEnd L T → Bool
    | Sum.inl x => u' (Sum.inl x)
    | Sum.inr ⟨i, x⟩ => Fin.cases (motive := fun i =>
        ArcEnd (Fin (pieces L T i).numCrossings) (fun _ => 4) (withActiveString s₀ ss i).length →
          Bool)
        (Sum.elim (fun r => u' (holeEnd L' T r)) fun _ => false)
        (fun j x => u' (Sum.inr ⟨j.succ, x⟩)) i x
  have hva : ∀ z, v (substArc D (fun i => (pieces L T i).arcs) z) = v z := by
    rintro (x | ⟨i, x⟩)
    · exact hu'.arc (Sum.inl x)
    · refine Fin.cases (motive := fun i => ∀ x,
        v (substArc D (fun i => (pieces L T i).arcs) (Sum.inr ⟨i, x⟩)) = v (Sum.inr ⟨i, x⟩))
        (fun x => ?_) (fun j x => hu'.arc (Sum.inr ⟨j.succ, x⟩)) i x
      rcases x with r | y
      · rcases hr : L.arcs.pair (Sum.inl r) with r' | y
        · show v (Sum.inr ⟨(0 : Fin (d + 1)), L.arcs.pair (Sum.inl r)⟩) = _
          rw [hr]
          exact (hu'.eq_of_leadsTo (hlead r r' hr)).trans
            ((hu'.seam (holeEnd L' T r)))
        · exact (Fin.cast hL y.1).elim0
      · exact (Fin.cast hL y.1).elim0
  have hvb : ∀ z, v (substSeam z) = v z := by
    rintro ((o | ⟨i, r⟩) | ⟨i, (r | y)⟩)
    · exact o.elim0
    · exact Fin.cases (motive := fun i => ∀ r, v (substSeam (Sum.inl (Sum.inr ⟨i, r⟩))) =
        v (Sum.inl (Sum.inr ⟨i, r⟩))) (fun _ => rfl)
        (fun j r => hu'.seam (Sum.inl (Sum.inr ⟨j.succ, r⟩))) i r
    · exact Fin.cases (motive := fun i => ∀ r, v (substSeam (Sum.inr ⟨i, Sum.inl r⟩)) =
        v (Sum.inr ⟨i, Sum.inl r⟩)) (fun _ => rfl)
        (fun j r => hu'.seam (Sum.inr ⟨j.succ, Sum.inl r⟩)) i r
    · rfl
  let S := curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs) substSeam_involutive
  by_cases hex : ∃ w, S.r w (holeEnd L T p) ∧ substSeam w = w
  · obtain ⟨w, hwp, hw⟩ := hex
    have e1 : u w = u (holeEnd L T p) := apply_eq_of_curveSetoid _ _ u hu.arc hu.seam hwp
    have e2 : v w = u' (holeEnd L' T p) := apply_eq_of_curveSetoid _ _ v hva hvb hwp
    rw [← e1, ← e2]
    rcases w with (o | ⟨i, r⟩) | ⟨i, (r | ⟨c, r⟩)⟩
    · exact o.elim0
    · exact absurd hw (by simp [substSeam])
    · exact absurd hw (by simp [substSeam])
    · revert c
      refine Fin.cases ?_ ?_ i
      · intro c
        exact (Fin.cast hL c).elim0
      · intro j c
        intros
        exact h.dart_outer D ν ν' hu hu' j c _
  · simp only [not_exists, not_and] at hex
    obtain ⟨c, i, hci⟩ := hdart p
    obtain ⟨q, hq⟩ := ν.surjective ⟨_, fun z hz => hex z (Quotient.exact hz)⟩
    have hq1 := (congrArg Subtype.val hq).symm
    have hy : D.OnStrand (pieces L' T) t (holeEnd L' T p)
        (dartPoint (pieces L' T)
          (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (pieces L' T i).numCrossings), i)) := by
      rw [dartPoint_active]
      refine (curveSetoid _ _).trans ((curveSetoid _ _).symm
        (curveSetoid_seam _ _ (holeEnd L' T p))) ?_
      rw [show innerEnd L' T (Sum.inr ⟨c, i⟩) = innerEnd L' T (L'.arcs.pair (Sum.inl p)) by
        rw [hci]]
      exact (curveSetoid _ _).symm (curveSetoid_arc _ _ (innerEnd L' T (Sum.inl p)))
    rw [hu.closed q _ hq1, h.loopDart (Fin.natAdd _ q) _ ⟨q, _, rfl, hq1, hy⟩, ← hu'.dart,
      dartPoint_active, ← hci]
    exact (hu'.arc (innerEnd L' T (Sum.inl p))).trans (hu'.seam (holeEnd L' T p))

/-- The colours agree at the ends when every end leads on both sides to a dart that persists. -/
theorem ColoursRespect.hole_eq_of_sameEnd
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (hend : ∀ p, ∃ c i c' i', L.toTangleDiagram.SameEnd L'.toTangleDiagram c i c' i' ∧
      L.toTangleDiagram.LeadsTo (Sum.inr ⟨c, i⟩) p ∧
        L'.toTangleDiagram.LeadsTo (Sum.inr ⟨c', i'⟩) p) (p : Fin s₀.length) :
    u (holeEnd L T p) = u' (holeEnd L' T p) := by
  obtain ⟨c, i, c', i', hs, hi, hi'⟩ := hend p
  rw [hu.eq_of_leadsTo hi, hu'.eq_of_leadsTo hi', ← dartPoint_active, ← dartPoint_active,
    hu.dart, hu'.dart]
  exact h.dart _ _ (Or.inr ⟨c, c', rfl, rfl, hs⟩)

/-- The ends of the hole `0` joined to the end `p` outside it: `p` and its partner on an arc of
`L`, with no dart between. -/
def Pairs (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length) (L : OrientedTangleDiagram s₀)
    (T : ∀ j, OrientedTangleDiagram (ss j)) (l : Fin s₀.length → Fin s₀.length)
    (p : Fin s₀.length) : Prop :=
  NoDart D L T p ∧ OnOuter D (holeEnd L T (l p)) (holeEnd L T p)

theorem pair_involutive {l : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p)) (p : Fin s₀.length) :
    l (l p) = p ∧ l p ≠ p := by
  refine ⟨?_, fun e => L.arcs.pair_ne (Sum.inl p) ((hl p).trans (by rw [e]))⟩
  have h := L.arcs.pair_pair (Sum.inl p)
  rw [hl, hl] at h
  exact Sum.inl_injective h

theorem Pairs.partner {l : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p)) {p : Fin s₀.length}
    (h : Pairs D L T l p) : Pairs D L T l (l p) := by
  refine ⟨fun w hw => h.1 w ((curveSetoid _ _).trans hw h.2), ?_⟩
  rw [(pair_involutive hl p).1]
  exact (curveSetoid _ _).symm h.2

/-- A curve made of arcs of a crossingless piece and of curves outside the hole without darts is
closed, and meets `D` only on the latter. -/
theorem curve_closed {l : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p)) (Q : Fin s₀.length → Prop)
    (hQl : ∀ p, Q p → Q (l p)) (hnod : ∀ p, Q p → NoDart D L T p)
    (hQs : ∀ p r, Q p → OnOuter D (holeEnd L T r) (holeEnd L T p) → Q r)
    {p : Fin s₀.length} (hp : Q p) {z : ActEnd L T}
    (hz : (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs)
      substSeam_involutive).r z (holeEnd L T p)) :
    substSeam z ≠ z ∧
      ∀ x, z = Sum.inl x → ∃ r, Q r ∧ OnOuter D z (holeEnd L T r) := by
  let W : ActEnd L T → Prop := fun z =>
    (∃ r, Q r ∧ z = innerEnd L T (Sum.inl r)) ∨ ∃ r, Q r ∧ OnOuter D z (holeEnd L T r)
  have ha1 : ∀ z, W z → W (substArc D (fun i => (pieces L T i).arcs) z) := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, hz⟩)
    · exact Or.inl ⟨l r, hQl r hr,
        congrArg (fun x => innerEnd L T x) (hl r)⟩
    · exact Or.inr ⟨r, hr, (curveSetoid _ _).trans (curveSetoid_arc _ _ z) hz⟩
  have hb1 : ∀ z, W z → W (substSeam z) := by
    rintro z (⟨r, hr, rfl⟩ | ⟨r, hr, hz⟩)
    · exact Or.inr ⟨r, hr, (curveSetoid _ _).refl _⟩
    · by_cases hfix : outSeam z = z
      · obtain ⟨r', rfl⟩ := hnod r hr z hz hfix
        exact Or.inl ⟨r', hQs r r' hr hz, rfl⟩
      · rw [← (outSeam_eq_or z).resolve_left hfix]
        exact Or.inr ⟨r, hr, (curveSetoid _ _).trans (curveSetoid_seam _ _ z) hz⟩
  have hW : W z = W (holeEnd L T p) := apply_eq_of_curveSetoid _ _ W
    (fun z => propext ⟨fun h => substArc_involutive D (fun i => (pieces L T i).arcs) z ▸ ha1 _ h,
      ha1 z⟩)
    (fun z => propext ⟨fun h => substSeam_involutive z ▸ hb1 _ h, hb1 z⟩) hz
  have hWz : W z := cast hW.symm (Or.inr ⟨p, hp, (curveSetoid _ _).refl _⟩)
  rcases hWz with ⟨r, hr, rfl⟩ | ⟨r, hr, hz'⟩
  · exact ⟨(fun e => nomatch e), fun x e => nomatch e⟩
  · refine ⟨fun e => ?_, fun _ _ => ⟨r, hr, hz'⟩⟩
    have hfix : outSeam z = z := (outSeam_eq_or z).elim id fun h' => h'.trans e
    obtain ⟨r', rfl⟩ := hnod r hr z hz' hfix
    exact nomatch e

/-- The curve of `L` through an end joined outside to its partner on an arc of `L`. -/
theorem Pairs.curve_closed {l : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p)) {p : Fin s₀.length}
    (h : Pairs D L T l p) {z : ActEnd L T}
    (hz : (curveSetoid (substArc_involutive D fun i => (pieces L T i).arcs)
      substSeam_involutive).r z (holeEnd L T p)) :
    substSeam z ≠ z ∧ ∀ x, z = Sum.inl x → OnOuter D z (holeEnd L T p) := by
  obtain ⟨hl2, hlne⟩ := pair_involutive hl p
  have hc := BarNatan.curve_closed hl (fun r => r = p ∨ r = l p)
    (by rintro r (rfl | rfl) <;> simp [hl2])
    (by rintro r (rfl | rfl)
        · exact h.1
        · exact (h.partner hl).1)
    (by rintro a r ha hr
        refine OnOuter.hole_eq_or hlne h.2 ?_
        rcases ha with rfl | rfl
        · exact hr
        · exact (curveSetoid _ _).trans hr h.2)
    (Or.inl rfl) hz
  refine ⟨hc.1, fun x hx => ?_⟩
  obtain ⟨r, rfl | rfl, hr⟩ := hc.2 x hx
  · exact hr
  · exact (curveSetoid _ _).trans hr h.2

/-- A curve outside the hole without darts has none after the step. -/
theorem ColoursRespect.noDart_change
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u') {p : Fin s₀.length}
    (hp : NoDart D L T p) : NoDart D L' T p := by
  intro w hw hfix
  rcases h.symm.free_outer D ν' ν hu' hu hfix hw.inActive_eq with hr | ⟨j, c, i, rfl, -⟩
  · exact hr
  · have hb : OnOuter D (Sum.inr ⟨j.succ, Sum.inr ⟨c, i⟩⟩ : ActEnd L T) (holeEnd L T p) :=
      Quotient.exact (hw.outerValue_eq D (u := Quotient.mk (curveSetoid
          (substArc_involutive D fun i => (pieces L T i).arcs) outSeam_involutive))
        (Quotient.mk _ (holeEnd L T p))
        (fun z => Quotient.sound (curveSetoid_arc _ _ z))
        (fun z => Quotient.sound (curveSetoid_seam _ _ z)))
    obtain ⟨r, hr⟩ := hp _ hb rfl
    exact nomatch hr

/-- A closed curve through the hole `0` is not one that persists. -/
theorem not_actLoop_of_hole {q : Fin (Fintype.card (D.SubstLoop fun i => (pieces L T i).arcs))}
    {p : Fin s₀.length} (hq : Quotient.mk _ (holeEnd L T p) = (ν q).1)
    (n' : Fin (D.subst fun i => (pieces L' T i).arcs).loops) :
    ¬actLoop D L L' T ν ν' (Fin.natAdd (D.loops + ∑ i, (pieces L T i).arcs.loops) q) n' := by
  have hn : ((Fin.natAdd (D.loops + ∑ i, (pieces L T i).arcs.loops) q : Fin _) : ℕ) =
      D.loops + ∑ i, (pieces L T i).arcs.loops + q := rfl
  rintro (⟨h1, -⟩ | ⟨j, m, h1, -⟩ | ⟨q', _, z, h1, -, -, -, h2⟩)
  · omega
  · have := (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (pieces L T i).arcs.loops)).isLt
    omega
  · obtain rfl : q = q' := Fin.ext (by omega)
    exact h2 p hq

/-- An end at a dart outside has one colour before and after. -/
theorem ColoursRespect.hole_eq_of_not_noDart
    (h : ColoursRespect D L L' T ν ν' t point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u') {p : Fin s₀.length}
    (hp : ¬NoDart D L T p) : u (holeEnd L T p) = u' (holeEnd L' T p) := by
  simp only [NoDart, not_forall, exists_prop] at hp
  obtain ⟨w, hw, hfix, hne⟩ := hp
  have hu₀ : ∀ z, u (outSeam z) = u z := fun z => by
    rcases outSeam_eq_or z with e | e <;> rw [e]
    exact hu.seam z
  have hu₁ : ∀ z, u' (outSeam z) = u' z := fun z => by
    rcases outSeam_eq_or z with e | e <;> rw [e]
    exact hu'.seam z
  rcases h.free_outer D ν ν' hu hu' hfix hw.inActive_eq with hr | ⟨j, c, i, -, he⟩
  · exact absurd hr (by simpa using hne)
  · rw [← apply_eq_of_curveSetoid _ _ u hu.arc hu₀ hw, he]
    exact hw.outerValue_eq D false hu'.arc hu₁

/-- At a saddle, an end that is joined outside to its partner on an arc before the saddle. -/
theorem ColoursRespect.hole_eq_of_pairs
    (h : ColoursRespect D L L' T ν ν' false point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (hD : D.IsOrientedBy (withActiveString s₀ ss) ([] : List Bool))
    {l l' : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p))
    (hl' : ∀ p, L'.arcs.pair (Sum.inl p) = Sum.inl (l' p))
    (hadj : ∀ p r, s₀.get r ≠ s₀.get p → r = l p ∨ r = l' p) (hne : ∀ p, l p ≠ l' p)
    (hcomm : ∀ p, l' (l p) = l (l' p)) {κ : Bool}
    (hκ : ∀ n, (∀ n', ¬actLoop D L L' T ν ν' n n') →
      (∀ y, ¬D.LoopOnStrand (pieces L T) (pieces L' T) ν false n y) → loop n = κ)
    (hκ' : ∀ n', (∀ n, ¬actLoop D L' L T ν' ν n' n) →
      (∀ x, ¬D.LoopOnStrand (pieces L' T) (pieces L T) ν' false n' x) → loop' n' = κ)
    {p : Fin s₀.length} (hp : Pairs D L T l p) : u (holeEnd L T p) = u' (holeEnd L' T p) := by
  classical
  have hu₁ : ∀ z, u' (outSeam z) = u' z := fun z => by
    rcases outSeam_eq_or z with e | e <;> rw [e]
    exact hu'.seam z
  obtain ⟨q, hq⟩ := ν.surjective ⟨Quotient.mk _ (holeEnd L T p),
    fun z hz => (hp.curve_closed hl (Quotient.exact hz)).1⟩
  have hq1 := (congrArg Subtype.val hq).symm
  rw [hu.closed q _ hq1]
  by_cases hrel : ∃ y, D.LoopOnStrand (pieces L T) (pieces L' T) ν false
      (Fin.natAdd (D.loops + ∑ i, (pieces L T i).arcs.loops) q) y
  · obtain ⟨y, q', z, hn, hz, hy⟩ := hrel
    obtain rfl : q = q' := Fin.ext (Nat.add_left_cancel hn)
    have hzp := (hp.curve_closed hl (Quotient.exact (hz.trans hq1.symm))).2 z rfl
    rw [h.loopDart _ y ⟨q, z, hn, hz, hy⟩, ← hu'.dart,
      ← apply_eq_of_curveSetoid _ _ u' hu'.arc hu'.seam (curve_of_onStrand hy)]
    exact hzp.outerValue_eq D false hu'.arc hu₁
  simp only [not_exists] at hrel
  rw [hκ _ (not_actLoop_of_hole hq1) hrel]
  -- the other curve outside the hole
  obtain ⟨hl2', hlne'⟩ := pair_involutive hl' p
  have hr : NoDart D L T (l' p) := by
    by_contra hr
    simp only [NoDart, not_forall, exists_prop] at hr
    obtain ⟨w, hw, hfix, hwne⟩ := hr
    rcases h.free_outer D ν ν' hu hu' hfix hw.inActive_eq with hr' | ⟨j, c, i, rfl, -⟩
    · exact absurd hr' (by simpa using hwne)
    · have hw' : OnOuter D (Sum.inr ⟨j.succ, Sum.inr ⟨c, i⟩⟩ : ActEnd L' T)
          (holeEnd L' T (l' p)) :=
        Quotient.exact (hw.outerValue_eq D (u := Quotient.mk (curveSetoid
            (substArc_involutive D fun i => (pieces L' T i).arcs) outSeam_involutive))
          (Quotient.mk _ (holeEnd L' T p))
          (fun z => Quotient.sound (curveSetoid_arc _ _ z))
          (fun z => Quotient.sound (curveSetoid_seam _ _ z)))
      refine hrel (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L' T i).numCrossings), i)
        ⟨q, Sum.inr ⟨(0 : Fin (d + 1)), p⟩, rfl, hq1, ?_⟩
      rw [show dartPoint (pieces L' T)
          (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L' T i).numCrossings), i) =
            Sum.inr ⟨j.succ, Sum.inr ⟨c, i⟩⟩ from
        congrArg (fun s : Σ i, Fin (pieces L' T i).numCrossings =>
          (Sum.inr ⟨s.1, Sum.inr ⟨s.2, i⟩⟩ : ActEnd L' T)) (Equiv.symm_apply_apply _ _)]
      refine (curveSetoid _ _).trans ?_ ((curveSetoid _ _).symm hw'.onStrand)
      refine (curveSetoid _ _).trans ((curveSetoid _ _).symm
        (curveSetoid_seam _ _ (holeEnd L' T p))) ?_
      refine (curveSetoid _ _).trans ((curveSetoid _ _).symm
        (curveSetoid_arc _ _ (innerEnd L' T (Sum.inl p)))) ?_
      change D.OnStrand _ _ (innerEnd L' T (L'.arcs.pair (Sum.inl p))) _
      rw [hl' p]
      exact curveSetoid_seam _ _ (holeEnd L' T (l' p))
  obtain ⟨r₂, hr₂, hget⟩ := exists_partner hD hr
  have hr₂' : r₂ = l (l' p) := by
    refine (hadj _ _ hget).resolve_right fun e => ?_
    rw [hl2'] at e
    subst e
    rcases OnOuter.hole_eq_or (pair_involutive hl r₂).2 hp.2 ((curveSetoid _ _).symm hr₂) with
      e | e
    · exact hlne' e
    · exact hne r₂ e.symm
  have hpr : Pairs D L T l (l' p) := ⟨hr, hr₂' ▸ hr₂⟩
  let Q : Fin s₀.length → Prop := fun s => s = p ∨ s = l p ∨ s = l' p ∨ s = l (l' p)
  have hQ : ∀ s, Q s → Pairs D L T l s := by
    rintro s (rfl | rfl | rfl | rfl)
    exacts [hp, hp.partner hl, hpr, hpr.partner hl]
  have hQs : ∀ a s, Q a → OnOuter D (holeEnd L' T s) (holeEnd L' T a) → Q s := by
    intro a s ha hs
    have h' := OnOuter.change D (L := L') (L' := L) hs
    rcases OnOuter.hole_eq_or (pair_involutive hl a).2 (hQ a ha).2 h' with rfl | rfl
    · exact ha
    · rcases ha with rfl | rfl | rfl | rfl <;> simp [Q, (pair_involutive hl _).1]
  have hc := fun {z} => curve_closed (z := z) hl' Q
    (by rintro s (rfl | rfl | rfl | rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (hcomm p)))
        · exact Or.inl hl2'
        · exact Or.inr (Or.inl (by rw [← hcomm, (pair_involutive hl' _).1])))
    (fun s hs => h.noDart_change hu hu' (hQ s hs).1) hQs (Or.inl (rfl : p = p))
  obtain ⟨q', hq'⟩ := ν'.surjective ⟨Quotient.mk _ (holeEnd L' T p),
    fun z hz => (hc (Quotient.exact hz)).1⟩
  have hq1' := (congrArg Subtype.val hq').symm
  rw [hu'.closed q' _ hq1', hκ' _ (not_actLoop_of_hole hq1')]
  rintro x ⟨q'', z, hn, hz, hx⟩
  obtain rfl : q' = q'' := Fin.ext (Nat.add_left_cancel hn)
  obtain ⟨s, hs, hzs⟩ := (hc (Quotient.exact (hz.trans hq1'.symm))).2 z rfl
  refine ((hQ s hs).curve_closed hl (z := dartPoint (pieces L T) x) ?_).1 rfl
  exact (curveSetoid _ _).trans ((curveSetoid _ _).symm (curve_of_onStrand hx))
    (curve_of_onStrand (OnOuter.change D (L := L') (L' := L) hzs).onStrand)

/-- The colours agree at the four ends of a saddle. -/
theorem ColoursRespect.hole_eq_of_saddle
    (h : ColoursRespect D L L' T ν ν' false point loop point' loop')
    (hu : D.IsColour (pieces L T) ν point loop u)
    (hu' : D.IsColour (pieces L' T) ν' point' loop' u')
    (hD : D.IsOrientedBy (withActiveString s₀ ss) ([] : List Bool))
    {l l' : Fin s₀.length → Fin s₀.length}
    (hl : ∀ p, L.arcs.pair (Sum.inl p) = Sum.inl (l p))
    (hl' : ∀ p, L'.arcs.pair (Sum.inl p) = Sum.inl (l' p))
    (hadj : ∀ p r, s₀.get r ≠ s₀.get p → r = l p ∨ r = l' p) (hne : ∀ p, l p ≠ l' p)
    (hcomm : ∀ p, l' (l p) = l (l' p)) {κ : Bool}
    (hκ : ∀ n, (∀ n', ¬actLoop D L L' T ν ν' n n') →
      (∀ y, ¬D.LoopOnStrand (pieces L T) (pieces L' T) ν false n y) → loop n = κ)
    (hκ' : ∀ n', (∀ n, ¬actLoop D L' L T ν' ν n' n) →
      (∀ x, ¬D.LoopOnStrand (pieces L' T) (pieces L T) ν' false n' x) → loop' n' = κ)
    (p : Fin s₀.length) : u (holeEnd L T p) = u' (holeEnd L' T p) := by
  by_cases hp : NoDart D L T p
  · obtain ⟨q, hq, hget⟩ := exists_partner hD hp
    rcases hadj _ _ hget with rfl | rfl
    · exact h.hole_eq_of_pairs hu hu' hD hl hl' hadj hne hcomm hκ hκ' ⟨hp, hq⟩
    · exact (h.symm.hole_eq_of_pairs hu' hu hD hl' hl
        (fun p r e => (hadj p r e).symm) (fun p e => hne p e.symm) (fun p => (hcomm p).symm)
        hκ' hκ ⟨h.noDart_change hu hu' hp, OnOuter.change D hq⟩).symm
  · exact h.hole_eq_of_not_noDart hu hu' hp

end BarNatan
