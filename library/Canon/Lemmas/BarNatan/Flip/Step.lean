/-
The step of a movie between records with components run through backwards.
-/
import Canon.Lemmas.BarNatan.Flip.LocalFlip
import Canon.Lemmas.BarNatan.Flip.Rebuild
import Canon.Lemmas.BarNatan.Flip.Record
import Canon.Lemmas.BarNatan.MovieRelabelDegree

/-!
# Steps with flipped components

Let the components of the two records of a step be chosen so that related darts and closed
curves are chosen alike and, at a saddle, the closed curves that the step relates to nothing are
chosen alike.  Then the records with the chosen components run backwards are joined by a step
with the same relations and the same entries, and the numbers of negative crossings change
alike on both sides.

## Main results

* `BarNatan.MovieStep.exists_flip`: the flipped step.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

/-- The other member of a pair of which one is known. -/
theorem other'_ite {α : Type*} [DecidableEq α] {e : Sym2 α} {a v w : α} (h : a ∈ e)
    (he : e = s(v, w)) (b : Bool) (ha : a = if b then w else v) :
    Sym2.Mem.other' h = if !b then w else v := by
  have hs := (Sym2.other_spec' h).trans he
  generalize Sym2.Mem.other' h = o at hs ⊢
  subst ha
  cases b
  · exact Sym2.congr_right.1 hs
  · exact Sym2.congr_right.1 (hs.trans Sym2.eq_swap)

/-- The other member in the image of a pair. -/
theorem other'_map {α β : Type*} [DecidableEq α] [DecidableEq β] {e : Sym2 α} {e' : Sym2 β}
    {J : α → β} {a : α} {a' : β} (h : a ∈ e) (h' : a' ∈ e') (he : e' = e.map J) (ha : a' = J a) :
    Sym2.Mem.other' h' = J (Sym2.Mem.other' h) := by
  have h1 : e.map J = s(J a, J (Sym2.Mem.other' h)) :=
    (congrArg (Sym2.map J) (Sym2.other_spec' h).symm).trans (Sym2.map_mk _ _ _)
  have hs := (Sym2.other_spec' h').trans (he.trans h1)
  generalize Sym2.Mem.other' h' = o at hs ⊢
  subst ha
  exact Sym2.congr_right.1 hs

section Left

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)
  (f : (D.composite T J ν hJ).Flip)

/-- The region on the left of a closed arc of `D`, flipped with its component. -/
def flipLeftArc (l : Fin D.toPlanarArcCode.toArcDiagram.loops) : Fin D.toPlanarArcCode.regions :=
  if f.loop ((D.loopKind T ν).symm (Sum.inl (Sum.inl l))) then Sym2.Mem.other' (D.left_mem l)
  else D.left l

/-- The region on the left of a closed curve of a piece, flipped with its component. -/
def flipLeftPiece (i : Fin d) (l : Fin (T i).arcs.loops) : Fin (T i).regions :=
  if f.loop ((D.loopKind T ν).symm (Sum.inl (Sum.inr ⟨i, l⟩))) then
    Sym2.Mem.other' ((T i).left_mem l)
  else (T i).left l

/-- The left sides of the flipped composite, from flipped directions. -/
theorem flip_composite_left
    (u : SubstEnd (Fin d) (fun i => (ss i).length) 0 (fun i => Fin (T i).numCrossings)
      (fun _ _ => 4) → Bool)
    (hu : D.toPlanarArcCode.toArcDiagram.IsColour (fun i => (T i).toTangleDiagram) ν f.point
      f.loop u) :
    ((D.composite T J ν hJ).flip f).left =
      D.toPlanarArcCode.placeLeft (fun i => (T i).toTangleDiagram) J ν
        (flipLeftArc D T J ν hJ f) (flipLeftPiece D T J ν hJ f)
        (fun z => Sum.elim (isStart ss ([] : List Bool))
          (Sigma.uncurry fun i => (T i).start) z != u z) := by
  funext l
  obtain ⟨k, rfl⟩ := (D.loopKind T ν).symm.surjective l
  change (if f.loop _ then Sym2.Mem.other' ((D.composite T J ν hJ).left_mem _)
    else OrientedPlanarArcCode.compositeLeft hJ ν _) = _
  unfold PlanarArcCode.placeLeft
  change _ = Sum.elim _ _ (D.loopKind T ν ((D.loopKind T ν).symm k))
  rw [Equiv.apply_symm_apply]
  have hk : ∀ k, OrientedPlanarArcCode.compositeLeft hJ ν ((D.loopKind T ν).symm k) =
      Sum.elim (Sum.elim (fun l₀ => J (Sum.inl (D.left l₀)))
          fun y => J (Sum.inr ⟨y.1, (T y.1).left y.2⟩))
        (fun c => (OrientedPlanarArcCode.seamCrossing hJ c).2) k :=
    OrientedPlanarArcCode.compositeLeft_symm hJ ν
  rcases k with (l₀ | ⟨i, l₀⟩) | c
  · change _ = J (Sum.inl (flipLeftArc D T J ν hJ f l₀))
    unfold flipLeftArc
    split_ifs
    · exact other'_map (J := fun a => J (Sum.inl a)) (D.left_mem l₀) _
        (OrientedPlanarArcCode.compositeSides_symm hJ ν (Sum.inl (Sum.inl l₀)))
        (hk (Sum.inl (Sum.inl l₀)))
    · exact hk (Sum.inl (Sum.inl l₀))
  · change _ = J (Sum.inr ⟨i, flipLeftPiece D T J ν hJ f i l₀⟩)
    unfold flipLeftPiece
    split_ifs
    · exact other'_map (J := fun b => J (Sum.inr ⟨i, b⟩)) ((T i).left_mem l₀) _
        (OrientedPlanarArcCode.compositeSides_symm hJ ν (Sum.inl (Sum.inr ⟨i, l₀⟩)))
        (hk (Sum.inl (Sum.inr ⟨i, l₀⟩)))
    · exact hk (Sum.inl (Sum.inr ⟨i, l₀⟩))
  · change _ = if (Sum.elim (isStart ss ([] : List Bool))
        (Sigma.uncurry fun i => (T i).start) c.1.out != u c.1.out) then
      J (D.toPlanarArcCode.placeRegion (fun i => (T i).toTangleDiagram)
        (substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) c.1.out))
      else J (D.toPlanarArcCode.placeRegion (fun i => (T i).toTangleDiagram) c.1.out)
    have hc : OrientedPlanarArcCode.seamCrossing hJ c = D.arcSides T J c.1.out := by
      unfold OrientedPlanarArcCode.seamCrossing
      conv_lhs => rw [← Quotient.out_eq c.1]
      rfl
    have hf : f.loop ((D.loopKind T ν).symm (Sum.inr c)) = u c.1.out :=
      (hu.closed (ν.symm c) c.1.out ((Quotient.out_eq c.1).trans
        (congrArg Subtype.val (ν.apply_symm_apply c).symm))).symm
    have hleft : OrientedPlanarArcCode.compositeLeft hJ ν ((D.loopKind T ν).symm (Sum.inr c)) =
        if Sum.elim (isStart ss ([] : List Bool)) (Sigma.uncurry fun i => (T i).start) c.1.out then
          J (D.toPlanarArcCode.placeRegion (fun i => (T i).toTangleDiagram)
            (substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) c.1.out))
        else J (D.toPlanarArcCode.placeRegion (fun i => (T i).toTangleDiagram) c.1.out) := by
      rw [hk]
      exact (congrArg Prod.snd hc).trans (apply_ite Prod.snd _ _ _)
    rw [hf]
    cases u c.1.out
    · exact hleft.trans (by simp)
    · refine (other'_ite ((D.composite T J ν hJ).left_mem _) ?_ _ hleft).trans ?_
      swap
      · rw [Bool.bne_true]
        generalize Sum.elim (isStart ss ([] : List Bool))
          (Sigma.uncurry fun i => (T i).start) c.1.out = b
        cases b <;> rfl
      refine (OrientedPlanarArcCode.compositeSides_symm hJ ν (Sum.inr c)).trans ?_
      change s((OrientedPlanarArcCode.seamCrossing hJ c).1,
        (OrientedPlanarArcCode.seamCrossing hJ c).2) = _
      rw [hc]
      have key : ∀ (b : Bool) (v w : Fin m),
          s((if b = true then (v, w) else (w, v)).1, (if b = true then (v, w) else (w, v)).2) =
            s(v, w) := by
        rintro (_ | _) v w
        · exact Sym2.eq_swap
        · rfl
      exact key _ _ _

end Left

/-- A relabelling is one between the records with corresponding components run backwards. -/
theorem OrientedTangleDiagram.IsRelabelling.flip {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} (h : X.IsRelabelling Y e r π) (f : X.Flip)
    (g : Y.Flip) (hp : ∀ x, g.point (TangleDiagram.relabel e r x) = f.point x)
    (hl : ∀ l, g.loop (π l) = f.loop l) :
    (X.flip f).IsRelabelling (Y.flip g) e r π := by
  obtain ⟨h₁, h₂, h₃, eR, h₄, h₅, h₆, h₇⟩ := h
  refine ⟨h₁, h₂, fun x => congrArg₂ (fun a b => a != b) (h₃ x) (hp x), eR, h₄, h₅, h₆,
    fun l => ?_⟩
  change (if g.loop (π l) then Sym2.Mem.other' (Y.left_mem (π l)) else Y.left (π l)) =
    eR (if f.loop l then Sym2.Mem.other' (X.left_mem l) else X.left l)
  rw [show g.loop (π l) = f.loop l from hl l]
  split_ifs
  · exact other'_map (X.left_mem l) _ (h₆ l) (h₇ l)
  · exact h₇ l

set_option maxHeartbeats 400000 in
-- the records of the two closed diagrams are compared entry by entry
/-- **The flipped step.**  Components chosen alike before and after a step can be run backwards in
both diagrams: they are joined by a step with the same relations and entries, and their numbers
of negative crossings change alike. -/
theorem MovieStep.exists_flip {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (f : X.Flip)
    (g : Y.Flip)
    (hdart : ∀ x y, σ.toKnot.dart x y →
      f.point (Sum.inr ⟨x.1, x.2⟩) = g.point (Sum.inr ⟨y.1, y.2⟩))
    (hloop : ∀ n n', σ.toKnot.loop n n' → f.loop n = g.loop n')
    (hloopDart : ∀ n y, σ.toKnot.loopDart n y → f.loop n = g.point (Sum.inr ⟨y.1, y.2⟩))
    (hdartLoop : ∀ x n', σ.toKnot.dartLoop x n' → f.point (Sum.inr ⟨x.1, x.2⟩) = g.loop n')
    (hκ : σ.toKnot.kind = .saddle → ∃ κ : Bool,
      (∀ n, (∀ n', ¬σ.toKnot.loop n n') → (∀ y, ¬σ.toKnot.loopDart n y) → f.loop n = κ) ∧
      ∀ n', (∀ n, ¬σ.toKnot.loop n n') → (∀ x, ¬σ.toKnot.dartLoop x n') → g.loop n' = κ) :
    ∃ σ' : MovieStep (X.flip f) (Y.flip g), (∀ a a', σ'.entry a a' = σ.entry a a') ∧
      σ'.toKnot = σ.toKnot ∧
      (X.flip f).numNegative + Y.numNegative = (Y.flip g).numNegative + X.numNegative := by
  cases σ with
  | relabel e r π h =>
    refine ⟨.relabel e r π (h.flip f g ?_ fun l => (hloop l (π l) rfl).symm),
      fun a a' => ?_, ?_, ?_⟩
    · rintro (q | ⟨c, p⟩)
      · exact q.elim0
      · exact (hdart (c, p) _ rfl).symm
    · change relabelEntry (X := X.flip f) (Y := Y.flip g) e r π a a' = relabelEntry e r π a a'
      have hrel : RelabelCurve (X := X.flip f) (Y := Y.flip g) e r π a a' =
          RelabelCurve (X := X) (Y := Y) e r π a a' := by
        funext x y
        rcases x with n | v | γ <;> rcases y with n' | v' | γ' <;> rfl
      unfold relabelEntry
      rw [hrel]
      rfl
    · rfl
    · rw [(h.flip f g (fun x => by
        rcases x with q | ⟨c, p⟩
        · exact q.elim0
        · exact (hdart (c, p) _ rfl).symm) fun l => (hloop l (π l) rfl).symm).numNegative_eq.1,
        h.numNegative_eq.1]
  | @act d s₀ ss D L L' σ₀ T m J ν hJ m' J' ν' hJ' =>
    let A := D.toPlanarArcCode.toArcDiagram
    have h : ColoursRespect A L L' T ν ν' (decide (σ₀.kind = .reidemeister)) f.point f.loop
        g.point g.loop :=
      ⟨hdart, hloop, hloopDart, hdartLoop⟩
    obtain ⟨u, hu⟩ := A.exists_isColour (pieces L T) ν f.point f.loop f.point_pair f.point_opp
    obtain ⟨u', hu'⟩ := A.exists_isColour (pieces L' T) ν' g.point g.loop g.point_pair g.point_opp
    have hend := h.hole_eq σ₀ D.oriented hu hu' fun hk => by
      obtain ⟨κ, h₁, h₂⟩ := hκ hk
      refine ⟨κ, fun n hn hy => h₁ n hn fun y hy' => hy y ?_, fun n' hn hx =>
        h₂ n' (fun n e => hn n (actLoop_swap A ν' ν e)) fun x hx' => hx x ?_⟩
      · simpa [MovieStep.toKnot, Knot.MovieStep.loopDart, hk] using hy'
      · simpa [MovieStep.toKnot, Knot.MovieStep.dartLoop, hk] using hx'
    have hc := h.agree A ν ν' hu hu' hend
    have hpc : ∀ p q, L.toTangleDiagram.LeadsTo (Sum.inl p) q →
        u (holeEnd L T p) = u (holeEnd L T q) := fun p q hq =>
      (hu.seam (holeEnd L T p)).symm.trans (hu.eq_of_leadsTo hq).symm
    obtain ⟨s₁, hs, L₁, L₁', σ₁, hkind, hL, hL', hf, hget, hl, hl', hnum⟩ :=
      σ₀.exists_flip (fun p => u (holeEnd L T p))
        ⟨hpc, fun p q hq => by
          change u (holeEnd L T p) = u (holeEnd L T q)
          rw [hend p, hend q]
          exact (hu'.seam (holeEnd L' T p)).symm.trans (hu'.eq_of_leadsTo hq).symm⟩
        (fun l => f.loop ((D.loopKind (withActive L T) ν).symm (Sum.inl (Sum.inr ⟨0, l⟩))))
        (fun l => g.loop ((D.loopKind (withActive L' T) ν').symm (Sum.inl (Sum.inr ⟨0, l⟩))))
    let ss₁ : Fin d → List Bool := fun j =>
      List.ofFn fun p : Fin (ss j).length =>
        (ss j).get p != u (Sum.inl (Sum.inr ⟨j.succ, p⟩))
    have hks : ∀ j, (withActiveString s₁ ss₁ j).length = (withActiveString s₀ ss j).length :=
      Fin.cases hs fun j => List.length_ofFn
    have hsget : ∀ j p, (withActiveString s₁ ss₁ j).get (Fin.cast (hks j).symm p) =
        ((withActiveString s₀ ss j).get p != u (Sum.inl (Sum.inr ⟨j, p⟩))) := by
      refine Fin.cases (fun p => hget (Fin.cast hs.symm p)) fun j p => ?_
      exact List.get_ofFn _ _
    let orig := fun (R : OrientedTangleDiagram s₀) (z : ActEnd R T) =>
      Sum.elim (isStart (withActiveString s₀ ss) ([] : List Bool))
        (Sigma.uncurry fun i => (withActive R T i).start) z
    let st := fun (j : Fin d) (x : ArcEnd (Fin (T j).numCrossings) (fun _ => 4) (ss j).length) =>
      (T j).start x != u (Sum.inr ⟨j.succ, x⟩)
    have hst : ∀ j, (∀ x, st j ((T j).arcs.pair x) = !st j x) ∧
        ∀ c p, st j (Sum.inr ⟨c, p + 2⟩) = !st j (Sum.inr ⟨c, p⟩) := fun j => by
      refine ⟨fun x => ?_, fun c p => ?_⟩
      · simp only [st]
        rw [(T j).start_pair]
        refine (congrArg (fun b => (!(T j).start x) != b) (hu.arc (Sum.inr ⟨j.succ, x⟩))).trans ?_
        exact Bool.not_bne _ _
      · simp only [st]
        rw [(T j).start_opp]
        refine (congrArg (fun b => (!(T j).start (Sum.inr ⟨c, p⟩)) != b)
          (hu.opp j.succ c p)).trans ?_
        exact Bool.not_bne _ _
    have hflipD : ∀ x : ArcEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0,
        (orig L (Sum.inl (A.pair x)) != u (Sum.inl (A.pair x))) =
          !(orig L (Sum.inl x) != u (Sum.inl x)) := fun x => by
      refine (congrArg₂ (fun a b => a != b) (D.oriented x) (hu.arc (Sum.inl x))).trans ?_
      change ((!orig L (Sum.inl x)) != u (Sum.inl x)) = _
      cases orig L (Sum.inl x) <;> cases u (Sum.inl x) <;> rfl
    have hinner : ∀ (R : OrientedTangleDiagram s₀) (R₁ : OrientedTangleDiagram s₁)
        (v : ActEnd R T → Bool) (_ : HEq R₁.toTangleDiagram R.toTangleDiagram)
        (_ : ∀ x, ∃ q, R.toTangleDiagram.LeadsTo x q)
        (_ : ∀ z, v (substArc A (fun i => (pieces R T i).arcs) z) = v z)
        (_ : ∀ c p, v (innerEnd R T (Sum.inr ⟨c, p + 2⟩)) = v (innerEnd R T (Sum.inr ⟨c, p⟩)))
        (_ : ∀ p, v (innerEnd R T (Sum.inl p)) = u (holeEnd L T p)),
        HEq (fun x => orig R (innerEnd R T x) != v (innerEnd R T x)) R₁.start := by
      intro R R₁ v hR hlead ha ho he
      refine heq_start R₁ hs hR (fun x => ?_) (fun c p => ?_) hlead fun q => ?_
      · change (R.start (R.arcs.pair x) != v (innerEnd R T (R.arcs.pair x))) =
          !(R.start x != v (innerEnd R T x))
        rw [R.start_pair]
        refine (congrArg (fun b => (!R.start x) != b) (ha (innerEnd R T x))).trans ?_
        cases R.start x <;> cases v (innerEnd R T x) <;> rfl
      · change (R.start (Sum.inr ⟨c, p + 2⟩) != v (innerEnd R T (Sum.inr ⟨c, p + 2⟩))) =
          !(R.start (Sum.inr ⟨c, p⟩) != v (innerEnd R T (Sum.inr ⟨c, p⟩)))
        rw [R.start_opp, ho]
        cases R.start (Sum.inr ⟨c, p⟩) <;> cases v (innerEnd R T (Sum.inr ⟨c, p⟩)) <;> rfl
      · change (R.start (Sum.inl _) != v (innerEnd R T (Sum.inl _))) = _
        rw [R.start_outer, he, hget q]
    have houter : ∀ j, (fun x => orig L' (Sum.inr ⟨j.succ, x⟩) != u' (Sum.inr ⟨j.succ, x⟩)) =
        st j := fun j => funext fun x => congrArg ((T j).start x != ·) (by
      rcases x with p | ⟨c, p⟩
      · exact (hu'.seam (Sum.inl (Sum.inr ⟨j.succ, p⟩))).trans
          ((hc (Sum.inr ⟨j.succ, p⟩)).symm.trans (hu.seam (Sum.inl (Sum.inr ⟨j.succ, p⟩))).symm)
      · exact (h.dart_outer A ν ν' hu hu' j c p).symm)
    have hlR : ∀ j : Fin d,
        (flipLeftPiece D (withActive L' T) J' ν' hJ' g j.succ :
            Fin (T j).arcs.loops → Fin (T j).regions) =
          flipLeftPiece D (withActive L T) J ν hJ f j.succ := fun j => funext fun l => by
      unfold flipLeftPiece
      rw [hloop ((D.loopKind (withActive L T) ν).symm (Sum.inl (Sum.inr ⟨j.succ, l⟩)))
        ((D.loopKind (withActive L' T) ν').symm (Sum.inl (Sum.inr ⟨j.succ, l⟩)))
        (Or.inr (Or.inl ⟨j, l, rfl, rfl⟩))]
      rfl
    have hlD : flipLeftArc D (withActive L' T) J' ν' hJ' g =
        flipLeftArc D (withActive L T) J ν hJ f := funext fun l => by
      unfold flipLeftArc
      rw [hloop ((D.loopKind (withActive L T) ν).symm (Sum.inl (Sum.inl l)))
        ((D.loopKind (withActive L' T) ν').symm (Sum.inl (Sum.inl l)))
        (Or.inl ⟨l.isLt, rfl⟩)]
    have eXl := flip_composite_left D (withActive L T) J ν hJ f u hu
    have eYl := flip_composite_left D (withActive L' T) J' ν' hJ' g u' hu'
    rw [hlD] at eYl
    have eXs := OrientedPlanarArcCode.compositeSides_eq_placeSides hJ ν
    have eYs := OrientedPlanarArcCode.compositeSides_eq_placeSides hJ' ν'
    have hregX : (D.composite (withActive L T) J ν hJ).arcs.IsRegions _
        (D.composite (withActive L T) J ν hJ).region
        (D.composite (withActive L T) J ν hJ).base
        (D.toPlanarArcCode.placeSides _ J ν) :=
      Eq.subst (motive := fun sides => (D.composite (withActive L T) J ν hJ).arcs.IsRegions
          _ (D.composite (withActive L T) J ν hJ).region
          (D.composite (withActive L T) J ν hJ).base sides) eXs
        (D.composite (withActive L T) J ν hJ).isRegions
    have hregY : (D.composite (withActive L' T) J' ν' hJ').arcs.IsRegions _
        (D.composite (withActive L' T) J' ν' hJ').region
        (D.composite (withActive L' T) J' ν' hJ').base
        (D.toPlanarArcCode.placeSides _ J' ν') :=
      Eq.subst (motive := fun sides => (D.composite (withActive L' T) J' ν' hJ').arcs.IsRegions
          _ (D.composite (withActive L' T) J' ν' hJ').region
          (D.composite (withActive L' T) J' ν' hJ').base sides) eYs
        (D.composite (withActive L' T) J' ν' hJ').isRegions
    obtain ⟨σ', he, hk, n, hn, hn'⟩ := exists_act_of_directions hks D.toPlanarArcCode
      (pieces L T) (pieces L' T) (fun j => (T j).toTangleDiagram) (fun _ => rfl) (fun _ => rfl)
      σ₁ hL hL' hf (δ := fun j => cubeDelta fun b => Cob3l.of ((T j).smoothing b))
      (fun _ => HEq.rfl) J ν hJ hregX J' ν' hJ' hregY
      (flipLeftArc D (withActive L T) J ν hJ f)
      (fun l => by
        unfold flipLeftArc
        split_ifs
        · exact Sym2.other_mem' _
        · exact D.left_mem l)
      st (fun j => flipLeftPiece D (withActive L T) J ν hJ f j.succ)
      (fun j l => by
        change flipLeftPiece D (withActive L T) J ν hJ f j.succ l ∈ _
        unfold flipLeftPiece
        split_ifs
        · exact Sym2.other_mem' _
        · exact (withActive L T j.succ).left_mem l)
      hst (fun z => orig L z != u z) (fun z => orig L' z != u' z) hflipD
      (fun i p => by
        rw [hsget]
        change ((!(withActiveString s₀ ss i).get p) != _) = _
        cases (withActiveString s₀ ss i).get p <;> cases u (Sum.inl (Sum.inr ⟨i, p⟩)) <;> rfl)
      (fun i p => by
        rw [hsget, hc]
        change ((!(withActiveString s₀ ss i).get p) != _) = _
        cases (withActiveString s₀ ss i).get p <;> cases u' (Sum.inl (Sum.inr ⟨i, p⟩)) <;> rfl)
      (hinner L L₁ u hL σ₀.exists_leadsTo.1 hu.arc (hu.opp 0) fun p => hu.seam (holeEnd L T p))
      (hinner L' L₁' u' hL' σ₀.exists_leadsTo.2 hu'.arc (hu'.opp 0) fun p =>
        (hu'.seam (holeEnd L' T p)).trans (hend p).symm)
      (fun _ => HEq.rfl) (fun j => heq_of_eq (houter j))
      (fun j p => by
        refine Eq.trans ?_ (hsget j.succ p).symm
        change ((T j).start (Sum.inl p) != _) = _
        refine (congrArg (fun b => b != _) ((T j).start_outer p)).trans ?_
        exact congrArg ((ss j).get p != ·) (hu.seam (Sum.inl (Sum.inr ⟨j.succ, p⟩))))
      (flipLeftPiece D (withActive L T) J ν hJ f) (flipLeftPiece D (withActive L' T) J' ν' hJ' g)
      hl.symm hl'.symm (fun _ => HEq.rfl) (fun j => heq_of_eq (hlR j))
      (startX := ((D.composite (withActive L T) J ν hJ).flip f).start)
      ((D.composite (withActive L T) J ν hJ).flip f).start_pair
      ((D.composite (withActive L T) J ν hJ).flip f).start_opp
      ((D.composite (withActive L T) J ν hJ).flip f).start_outer
      (fun l => by
        have h1 := ((D.composite (withActive L T) J ν hJ).flip f).left_mem l
        rw [eXl] at h1
        exact (congrFun eXs l).le h1)
      (fun y => (congrArg
        (fun b => (D.composite (withActive L T) J ν hJ).start (Sum.inr y) != b)
        (hu.dart (y.1, y.2))).symm)
      (startY := ((D.composite (withActive L' T) J' ν' hJ').flip g).start)
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_pair
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_opp
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_outer
      (fun l => by
        have h1 := ((D.composite (withActive L' T) J' ν' hJ').flip g).left_mem l
        rw [eYl] at h1
        exact (congrFun eYs l).le h1)
      (fun y => (congrArg
        (fun b => (D.composite (withActive L' T) J' ν' hJ').start (Sum.inr y) != b)
        (hu'.dart (y.1, y.2))).symm)
    have eX := OrientedTangleDiagram.eq_mk ((D.composite (withActive L T) J ν hJ).flip f)
      (TangleDiagram.eq_of_sides (D.composite (withActive L T) J ν hJ).toTangleDiagram eXs hregX)
      ((D.composite (withActive L T) J ν hJ).flip f).start_pair
      ((D.composite (withActive L T) J ν hJ).flip f).start_opp
      ((D.composite (withActive L T) J ν hJ).flip f).start_outer
      (fun l => by
        have h1 := ((D.composite (withActive L T) J ν hJ).flip f).left_mem l
        rw [eXl] at h1
        exact (congrFun eXs l).le h1)
      HEq.rfl (heq_of_eq eXl)
    have eY := OrientedTangleDiagram.eq_mk ((D.composite (withActive L' T) J' ν' hJ').flip g)
      (TangleDiagram.eq_of_sides (D.composite (withActive L' T) J' ν' hJ').toTangleDiagram eYs
        hregY)
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_pair
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_opp
      ((D.composite (withActive L' T) J' ν' hJ').flip g).start_outer
      (fun l => by
        have h1 := ((D.composite (withActive L' T) J' ν' hJ').flip g).left_mem l
        rw [eYl] at h1
        exact (congrFun eYs l).le h1)
      HEq.rfl (heq_of_eq eYl)
    have key : ∀ {A B A' B' : OrientedTangleDiagram []} (τ : MovieStep A' B') (_ : A = A')
        (_ : B = B') (entryGoal : ∀ (a : A.State) (a' : B.State),
          Cob3l.of (A.smoothing a) ⟶ Cob3l.of (B.smoothing a'))
        (knotGoal : Knot.MovieStep A.toCode B.toCode) (p q : ℕ),
        HEq τ.entry entryGoal → HEq τ.toKnot knotGoal →
        A'.numNegative + p = B'.numNegative + q →
        ∃ τ' : MovieStep A B, (∀ a a', τ'.entry a a' = entryGoal a a') ∧ τ'.toKnot = knotGoal ∧
          A.numNegative + p = B.numNegative + q := by
      rintro A B A' B' τ rfl rfl e k p q h₁ h₂ h₃
      exact ⟨τ, fun a a' => by rw [eq_of_heq h₁], eq_of_heq h₂, h₃⟩
    refine key σ' eX eY _ _ _ _ (heq_of_eq (funext fun a => funext fun a' => ?_)) ?_ ?_
    · refine (he a a').trans ((ArcDiagram.wiredEntry_parity _ _ _ _ _
        (n' := L.numNegative + L'.numNegative) ?_ a a').trans ?_)
      · exact ⟨fun e => by rw [Nat.even_iff] at e ⊢; omega,
          fun e => by rw [Nat.even_iff] at e ⊢; omega⟩
      · exact ((D.actEntry_eq σ₀.entry T J ν hJ J' ν' hJ' a a').trans
          (congrFun (congrFun (wireActEntry_eq_wiredEntry A L L' T ν ν'
            D.toPlanarArcCode.isRegions.1
            σ₀.entry) a) a')).symm
    · refine heq_of_eq (hk.trans ?_)
      show _ = (σ₀.kind, actDart L L' T, actLoop A L L' T ν ν', _, _)
      rw [hkind, actDart_eq_keptDart, actLoop_eq_keptLoop]
      rfl
    · rw [hn, hn', D.numNegative_composite_withActive T J ν hJ,
        D.numNegative_composite_withActive T J' ν' hJ']
      omega

end BarNatan
