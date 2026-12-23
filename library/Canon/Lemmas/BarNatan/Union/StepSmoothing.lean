/-
The smoothings of a composite with a still record in one more hole.
-/
import Canon.BarNatan.MovieEntry
import Canon.Lemmas.BarNatan.MovieOfRel
import Canon.Lemmas.BarNatan.MovieSameCurve
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.Union.AddHole
import Canon.Lemmas.BarNatan.Union.Smoothing
import Canon.Lemmas.BarNatan.WireActEntry

/-!
# Smoothings of a composite with a still record

The matching of the curves of a smoothing of a union with those that the code with the extra hole
composes is the matching of the composite beside the identity of the still record.

## Main results

* `BarNatan.OrientedPlanarArcCode.smoothingIso_trans_curveIso`: the square of renamings.
-/

noncomputable section

namespace BarNatan

open ArcDiagram

/-- Smoothings in equal states, read as each other. -/
def TangleDiagram.stateReading {k : ℕ} (P : TangleDiagram k) {s s' : P.State} (h : s = s') :
    Smoothing.Reading (Equiv.refl (Fin k)) (P.smoothing s) (P.smoothing s') :=
  h ▸ Smoothing.Reading.refl _

theorem TangleDiagram.stateReading_arc {k : ℕ} (P : TangleDiagram k) {s s' : P.State} (h : s = s')
    (n : Fin P.arcs.loops) : (P.stateReading h).loop (Sum.inl n) = Sum.inl n := by
  subst h
  rfl

theorem TangleDiagram.stateReading_curve {k : ℕ} (P : TangleDiagram k) {s s' : P.State}
    (h : s = s')
    (δ : P.arcs.SubstLoop fun c => (crossingSmoothing (P.oddOver c) (s c)).toArcDiagram) :
    ∃ δ' : P.arcs.SubstLoop fun c => (crossingSmoothing (P.oddOver c) (s' c)).toArcDiagram,
      (P.stateReading h).loop (Sum.inr (Sum.inr δ)) = Sum.inr (Sum.inr δ') ∧
        ∀ z, Quotient.mk _ z = δ.1 → Quotient.mk _ z = δ'.1 := by
  subst h
  exact ⟨δ, rfl, fun _ => id⟩

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])

/-- The arcs with the extra hole split off the disk with one empty hole. -/
def addHoleSplitting :
    ArcDiagram.Splitting D.addHole.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.toArcDiagram
      (ArcDiagram.radial 0) where
  hole := stillHoleEquiv
  left := Fin.cases (Equiv.refl _) fun _ => Equiv.refl _
  right _ := Equiv.refl _
  pair_eq := by
    have h : ∀ x, splitEnd (as := fun i => (withActiveString s₀ ss i).length) (bs := fun _ => 0)
        (ks := fun i => (withActiveString s₀ (stillStrings ss) i).length) stillHoleEquiv
        (Fin.cases (Equiv.refl _) fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (Sum.inl x) =
          stillEnd s₀ ss x := by
      rintro (q | ⟨i, p⟩)
      · exact q.elim0
      · cases i using Fin.cases <;> rfl
    rintro (x | (q | ⟨_, p⟩))
    · rw [Sum.map_inl, h, h]
      exact D.addHoleArcs_pair x
    · exact q.elim0
    · exact p.elim0
  loop := @Equiv.sumEmpty _ (Fin 0) inferInstance

theorem addHoleSplitting_splitEnd (x) :
    splitEnd D.addHoleSplitting.hole D.addHoleSplitting.left D.addHoleSplitting.right (Sum.inl x) =
      stillEnd s₀ ss x := by
  rcases x with q | ⟨i, p⟩
  · exact q.elim0
  · cases i using Fin.cases <;> rfl

/-- The matching of curves is one to one. -/
theorem existsUnique_sameCurve {d : ℕ} {ts : Fin d → List Bool}
    (E : OrientedPlanarArcCode (Fin d) ts []) (P : ∀ i, OrientedTangleDiagram (ts i)) {n : ℕ}
    (I : E.PieceRegion P → Fin n) (μ) (hI) (a : (E.composite P I μ hI).State) :
    (∀ l, ∃! l', E.SameCurve P I μ hI a l l') ∧ ∀ l', ∃! l, E.SameCurve P I μ hI a l l' := by
  rw [E.sameCurve_eq P I μ hI a]
  exact E.toPlanarArcCode.toArcDiagram.existsUnique_sameCurve _ _ _

/-- The matching of curves, as a renaming. -/
def curveIso {d : ℕ} {ts : Fin d → List Bool}
    (E : OrientedPlanarArcCode (Fin d) ts []) (P : ∀ i, OrientedTangleDiagram (ts i)) {n : ℕ}
    (I : E.PieceRegion P → Fin n) (μ) (hI) (a : (E.composite P I μ hI).State) :
    ((E.composite P I μ hI).smoothing a).Iso
      (E.toPlanarArcCode.toArcDiagram.smoothing fun i => (P i).smoothing (pieceState P a i)) :=
  Smoothing.Iso.ofRel (E.SameCurve P I μ hI a) (E.existsUnique_sameCurve P I μ hI a).1
    (E.existsUnique_sameCurve P I μ hI a).2

theorem curveIso_loop_eq_iff {d : ℕ} {ts : Fin d → List Bool}
    (E : OrientedPlanarArcCode (Fin d) ts []) (P : ∀ i, OrientedTangleDiagram (ts i)) {n : ℕ}
    (I : E.PieceRegion P → Fin n) (μ) (hI) (a : (E.composite P I μ hI).State) (l l') :
    (E.curveIso P I μ hI a).loop l = l' ↔ E.SameCurve P I μ hI a l l' :=
  Smoothing.Iso.ofRel_loop_eq_iff _ _ _ l l'

/-- A loop of the smoothing of a piece, among those that the code composes. -/
def pieceLoop {d : ℕ} {ts : Fin d → List Bool}
    (E : OrientedPlanarArcCode (Fin d) ts []) (P : ∀ i, OrientedTangleDiagram (ts i))
    (a : Fin (∑ i, (P i).numCrossings) → Bool) (i : Fin d)
    (x : ((P i).smoothing (pieceState P a i)).Loop) :
    (E.toPlanarArcCode.toArcDiagram.smoothing fun i => (P i).smoothing (pieceState P a i)).Loop :=
  Sum.inr (Sum.inl ⟨i, x⟩)

variable {D} {L : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {Y : OrientedTangleDiagram []} {m m₂ : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {J₂ : D.addHole.PieceRegion (withActive L (withStill Y T)) → Fin m₂}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {ν₂ : Fin (Fintype.card (D.addHole.SeamLoop (withActive L (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L (withStill Y T))}
  (hJ : D.IsRegionGluing (withActive L T) J)
  (hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂)
  (a : (D.composite (withActive L T) J ν hJ).State) (t : Y.State)

theorem pieceState_zero :
    pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) 0 =
      pieceState (withActive L T) a 0 := by
  funext c
  exact (congrArg ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
    (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨0, c⟩).symm).trans
      (OrientedTangleDiagram.Union.state_left _ a t (finSigmaFinEquiv ⟨0, c⟩))

theorem pieceState_succ_succ (j : Fin d) :
    pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) j.succ.succ =
      pieceState (withActive L T) a j.succ := by
  funext c
  exact (congrArg ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
    (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨j.succ, c⟩).symm).trans
      (OrientedTangleDiagram.Union.state_left _ a t (finSigmaFinEquiv ⟨j.succ, c⟩))

theorem pieceState_still :
    pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) (Fin.succ 0) =
      t :=
  funext fun c => OrientedTangleDiagram.Union.state_right (addHoleUnion ν ν₂ hJ hJ₂) a t c

/-- The smoothings of the old pieces, read among those of all the pieces. -/
def oldReading : ∀ i, Smoothing.Reading (D.addHoleSplitting.left i)
    ((withActive L T i).smoothing (pieceState (withActive L T) a i))
    ((withActive L (withStill Y T) (D.addHoleSplitting.hole (Sum.inl i))).smoothing
      (pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (D.addHoleSplitting.hole (Sum.inl i)))) :=
  Fin.cases (L.toTangleDiagram.stateReading (pieceState_zero hJ hJ₂ a t).symm) fun j =>
    (T j).toTangleDiagram.stateReading (pieceState_succ_succ hJ hJ₂ a t j).symm

/-- The smoothing of the still piece, read among those of all the pieces. -/
def stillReading (b : Fin 1) : Smoothing.Reading (D.addHoleSplitting.right b) (Y.smoothing t)
    ((withActive L (withStill Y T) (D.addHoleSplitting.hole (Sum.inr b))).smoothing
      (pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (D.addHoleSplitting.hole (Sum.inr b)))) :=
  Y.toTangleDiagram.stateReading (pieceState_still hJ hJ₂ a t).symm

/-- The smoothing composed with the extra piece is that composed without it beside the still
one. -/
def stillSmoothingIso :
    ((D.toPlanarArcCode.toArcDiagram.smoothing fun i =>
        (withActive L T i).smoothing (pieceState (withActive L T) a i)).union
          (Y.smoothing t)).Iso
      (D.addHole.toPlanarArcCode.toArcDiagram.smoothing fun i =>
        (withActive L (withStill Y T) i).smoothing
          (pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) i)) :=
  ((Smoothing.Iso.refl _).union (radialIso (Y.smoothing t)).symm).trans
    (D.addHoleSplitting.smoothingIso
      (O := fun i => (withActive L (withStill Y T) i).smoothing
        (pieceState (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) i))
      (oldReading hJ hJ₂ a t) (stillReading hJ hJ₂ a t))

theorem stillSmoothingIso_piece (i : Fin (d + 1))
    (x : ((withActive L T i).smoothing (pieceState (withActive L T) a i)).Loop) :
    (stillSmoothingIso hJ hJ₂ a t).loop (Sum.inl (D.pieceLoop (withActive L T) a i x)) =
      D.addHole.pieceLoop (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (D.addHoleSplitting.hole (Sum.inl i)) ((oldReading hJ hJ₂ a t i).loop x) := rfl

theorem oldReading_arc (i : Fin (d + 1)) (l : Fin (withActive L T i).arcs.loops) :
    D.addHole.pieceLoop (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (D.addHoleSplitting.hole (Sum.inl i)) ((oldReading hJ hJ₂ a t i).loop (Sum.inl l)) =
      D.addHole.pieceLoop (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (stillLoop L T Y (Sum.inl ⟨i, l⟩)).1 (Sum.inl (stillLoop L T Y (Sum.inl ⟨i, l⟩)).2) := by
  cases i using Fin.cases with
  | zero =>
    exact congrArg (D.addHole.pieceLoop (withActive L (withStill Y T)) _ 0)
      (TangleDiagram.stateReading_arc L.toTangleDiagram (pieceState_zero hJ hJ₂ a t).symm l)
  | succ j =>
    exact congrArg (D.addHole.pieceLoop (withActive L (withStill Y T)) _ j.succ.succ)
      (TangleDiagram.stateReading_arc (T j).toTangleDiagram
        (pieceState_succ_succ hJ hJ₂ a t j).symm l)

theorem sameCurve_piece_curve (γ') (i : Fin (d + 1))
    (δ : (withActive L T i).arcs.SubstLoop fun c => (crossingSmoothing
      ((withActive L T i).oddOver c) (pieceState (withActive L T) a i c)).toArcDiagram)
    (c : Fin (withActive L T i).numCrossings) (p : Fin 4)
    (h1 : Quotient.mk _ (Sum.inl (Sum.inr
      ⟨finSigmaFinEquiv (stillCrossing L T Y (Sum.inl ⟨i, c⟩)), p⟩)) = γ'.1)
    (hδ : Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1) :
    D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂
      ((addHoleUnion ν ν₂ hJ hJ₂).state a t) (Sum.inr (Sum.inr γ'))
      (D.addHole.pieceLoop (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (D.addHoleSplitting.hole (Sum.inl i))
        ((oldReading hJ hJ₂ a t i).loop (Sum.inr (Sum.inr δ)))) := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨δ', hδ', hiff⟩ := TangleDiagram.stateReading_curve L.toTangleDiagram
      (pieceState_zero (ν₂ := ν₂) hJ hJ₂ a t).symm δ
    rw [show (oldReading hJ hJ₂ a t 0).loop (Sum.inr (Sum.inr δ)) = Sum.inr (Sum.inr δ') from hδ']
    exact ⟨c, p, h1, hiff _ hδ⟩
  | succ j =>
    obtain ⟨δ', hδ', hiff⟩ := TangleDiagram.stateReading_curve (T j).toTangleDiagram
      (pieceState_succ_succ (ν₂ := ν₂) hJ hJ₂ a t j).symm δ
    rw [show (oldReading hJ hJ₂ a t j.succ).loop (Sum.inr (Sum.inr δ)) = Sum.inr (Sum.inr δ')
      from hδ']
    exact ⟨c, p, h1, hiff _ hδ⟩

theorem stillSmoothingIso_still (x : (Y.smoothing t).Loop) :
    (stillSmoothingIso hJ hJ₂ a t).loop (Sum.inr x) =
      D.addHole.pieceLoop (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
        (Fin.succ 0) ((stillReading hJ hJ₂ a t 0).loop x) := rfl

theorem sameCurve_left_arc (n : Fin (D.composite (withActive L T) J ν hJ).arcs.loops) (y)
    (h : D.SameCurve (withActive L T) J ν hJ a (Sum.inl n) y) :
    D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂
      ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
      (((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t).loop (Sum.inl (Sum.inl n)))
      ((stillSmoothingIso hJ hJ₂ a t).loop (Sum.inl y)) := by
  obtain ⟨k, rfl⟩ := (D.loopKind (withActive L T) ν).symm.surjective n
  show D.addHole.SameCurve _ _ _ _ _
    (Sum.inl (stillLoopEquiv ν ν₂ hJ hJ₂ (Sum.inl ((D.loopKind (withActive L T) ν).symm k)))) _
  rw [stillLoopEquiv_inl]
  rcases y with l₀ | ⟨i, l | v⟩ | δ
  · -- a closed arc of the code
    obtain rfl : k = Sum.inl (Sum.inl l₀) := (D.loopKind (withActive L T) ν).symm.injective
      (Fin.ext (h.trans rfl))
    rfl
  · obtain rfl : k = Sum.inl (Sum.inr ⟨i, l⟩) := (D.loopKind (withActive L T) ν).symm.injective
      (Fin.ext (h.trans rfl))
    refine (congrArg (D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂ _ _)
      ((stillSmoothingIso_piece hJ hJ₂ a t i (Sum.inl l)).trans
        (oldReading_arc hJ hJ₂ a t i l))).mpr ?_
    rfl
  · exact h.elim
  · obtain ⟨q, z, hn, hzν, hzδ⟩ := h
    obtain rfl : k = Sum.inr (ν q) := (D.loopKind (withActive L T) ν).symm.injective (Fin.ext
      (hn.trans (congrArg (fun q : Fin _ => D.toPlanarArcCode.toArcDiagram.loops +
        ∑ i, (withActive L T i).arcs.loops + (q : ℕ)) (ν.symm_apply_apply q).symm)))
    refine ⟨ν₂.symm (D.seamEquiv L T Y (ν q)), stillEnd s₀ ss z, rfl, ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact (D.mk_eq_seamEquiv_iff L T Y (Sum.inl z) (ν q)).2 hzν
    · have key := (D.addHoleSplitting.mk_eq_curveEquiv_iff
        (O := fun i => (withActive L (withStill Y T) i).smoothing (pieceState
          (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) i))
        (oldReading hJ hJ₂ a t) (stillReading hJ hJ₂ a t) (Sum.inl (Sum.inl z))
        (Sum.inl δ)).2 (Sum.LiftRel.inl hzδ)
      rw [← D.addHoleSplitting_splitEnd z]
      exact key

theorem sameCurve_left_curve
    (γ : (D.composite (withActive L T) J ν hJ).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.composite (withActive L T) J ν hJ).oddOver c) (a c)).toArcDiagram) (y)
    (h : D.SameCurve (withActive L T) J ν hJ a (Sum.inr (Sum.inr γ)) y) :
    D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂
      ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
      (((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t).loop (Sum.inl (Sum.inr (Sum.inr γ))))
      ((stillSmoothingIso hJ hJ₂ a t).loop (Sum.inl y)) := by
  let u := addHoleUnion ν ν₂ hJ hJ₂
  let γ' := u.splitting.curveEquiv (OA := fun c => crossingSmoothing
      ((D.composite (withActive L T) J ν hJ).oddOver c) (a c))
    (OB := fun c => crossingSmoothing (Y.oddOver c) (t c))
    (O := fun c => crossingSmoothing
      ((D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).oddOver c) (u.state a t c))
    (fun c => crossingReading (u.oddOver_left c) (u.state_left a t c))
    (fun c => crossingReading (u.oddOver_right c) (u.state_right a t c)) (Sum.inl γ)
  show D.addHole.SameCurve _ _ _ _ _ (Sum.inr (Sum.inr γ')) _
  have hγ' : ∀ (i : Fin (d + 1)) (c : Fin (withActive L T i).numCrossings) (p : Fin 4),
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩)) = γ.1 →
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv (stillCrossing L T Y (Sum.inl ⟨i, c⟩)),
        p⟩)) = γ'.1 := by
    intro i c p hp
    rw [← stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨i, c⟩]
    exact (u.splitting.mk_eq_curveEquiv_iff _ _
      (Sum.inl (Sum.inl (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩))) (Sum.inl γ)).2
        (Sum.LiftRel.inl hp)
  rcases y with l₀ | ⟨i, l | v | δ⟩ | δ
  · exact h.elim
  · exact h.elim
  · exact h.elim
  · obtain ⟨c, p, hγ, hδ⟩ := h
    exact (congrArg (D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂ _ _)
      (stillSmoothingIso_piece hJ hJ₂ a t i (Sum.inr (Sum.inr δ)))).mpr
        (sameCurve_piece_curve hJ hJ₂ a t _ i δ c p (hγ' i c p hγ) hδ)
  · obtain ⟨i, c, p, z, hγ, hz, hδ⟩ := h
    have h1 := hγ' i c p hγ
    refine ⟨(stillCrossing L T Y (Sum.inl ⟨i, c⟩)).1, (stillCrossing L T Y (Sum.inl ⟨i, c⟩)).2,
      p, stillEnd s₀ ss z, h1, ?_, ?_⟩
    · have := curveSetoid_map (j := fun y => stillSubstEnd L T Y (Sum.inl y))
        (substArc_involutive D.toPlanarArcCode.toArcDiagram
          fun i => (withActive L T i).arcs) substSeam_involutive
        (substArc_involutive D.addHole.toPlanarArcCode.toArcDiagram
          fun i => (withActive L (withStill Y T) i).arcs) substSeam_involutive
        (fun y => D.stillSubstEnd_substArc L T Y (Sum.inl y))
        (fun y => stillSubstEnd_substSeam L T Y (Sum.inl y)) hz
      rwa [stillSubstEnd_dart] at this
    · have key := (D.addHoleSplitting.mk_eq_curveEquiv_iff
        (O := fun i => (withActive L (withStill Y T) i).smoothing (pieceState
          (withActive L (withStill Y T)) ((addHoleUnion ν ν₂ hJ hJ₂).state a t) i))
        (oldReading hJ hJ₂ a t) (stillReading hJ hJ₂ a t) (Sum.inl (Sum.inl z))
        (Sum.inl δ)).2 (Sum.LiftRel.inl hδ)
      rw [← D.addHoleSplitting_splitEnd z]
      exact key

theorem sameCurve_right (l : (Y.smoothing t).Loop) :
    D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂
      ((addHoleUnion ν ν₂ hJ hJ₂).state a t)
      (((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t).loop (Sum.inr l))
      ((stillSmoothingIso hJ hJ₂ a t).loop (Sum.inr l)) := by
  rcases l with n | u' | γ
  · refine (congrArg (D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂ _ _)
      ((stillSmoothingIso_still hJ hJ₂ a t (Sum.inl n)).trans
        (congrArg (D.addHole.pieceLoop (withActive L (withStill Y T)) _ (Fin.succ 0))
          (TangleDiagram.stateReading_arc Y.toTangleDiagram
            (pieceState_still hJ hJ₂ a t).symm n)))).mpr ?_
    rfl
  · exact u'.2.elim0
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    obtain ⟨c, p, hcp⟩ : ∃ c p, Quotient.mk (curveSetoid (substArc_involutive Y.arcs fun c =>
        (crossingSmoothing (Y.oddOver c) (t c)).toArcDiagram) substSeam_involutive)
          (Sum.inl (Sum.inr ⟨c, p⟩)) = γ.1 := by
      rcases z with (q | ⟨c, p⟩) | ⟨c, p | e⟩
      · exact q.elim0
      · exact ⟨c, p, hz⟩
      · exact ⟨c, p, (Quotient.sound (curveSetoid_apply_b (substArc_involutive Y.arcs fun c =>
          (crossingSmoothing (Y.oddOver c) (t c)).toArcDiagram) substSeam_involutive
            (Sum.inl (Sum.inr ⟨c, p⟩)))).trans hz⟩
      · exact e.1.elim0
    obtain ⟨δ', hδ', hiff⟩ := TangleDiagram.stateReading_curve Y.toTangleDiagram
      (pieceState_still (ν₂ := ν₂) hJ hJ₂ a t).symm γ
    let u := addHoleUnion ν ν₂ hJ hJ₂
    let γ' := u.splitting.curveEquiv (OA := fun c => crossingSmoothing
        ((D.composite (withActive L T) J ν hJ).oddOver c) (a c))
      (OB := fun c => crossingSmoothing (Y.oddOver c) (t c))
      (O := fun c => crossingSmoothing
        ((D.addHole.composite (withActive L (withStill Y T)) J₂ ν₂ hJ₂).oddOver c) (u.state a t c))
      (fun c => crossingReading (u.oddOver_left c) (u.state_left a t c))
      (fun c => crossingReading (u.oddOver_right c) (u.state_right a t c)) (Sum.inr γ)
    refine (congrArg (D.addHole.SameCurve (withActive L (withStill Y T)) J₂ ν₂ hJ₂ _
      (Sum.inr (Sum.inr γ'))) ((stillSmoothingIso_still hJ hJ₂ a t (Sum.inr (Sum.inr γ))).trans
        (congrArg (D.addHole.pieceLoop (withActive L (withStill Y T)) _ (Fin.succ 0)) hδ'))).mpr ?_
    refine ⟨c, p, ?_, hiff _ hcp⟩
    exact (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inr (Sum.inl (Sum.inr ⟨c, p⟩)))
      (Sum.inr γ)).2 (Sum.LiftRel.inr hcp)

/-- **The curves of the union are matched part by part.** -/
theorem smoothingIso_trans_curveIso :
    ((addHoleUnion ν ν₂ hJ hJ₂).smoothingIso a t).trans
        (D.addHole.curveIso (withActive L (withStill Y T)) J₂ ν₂ hJ₂
          ((addHoleUnion ν ν₂ hJ hJ₂).state a t)) =
      ((D.curveIso (withActive L T) J ν hJ a).union (Smoothing.Iso.refl (Y.smoothing t))).trans
        (stillSmoothingIso hJ hJ₂ a t) := by
  refine Smoothing.Iso.ext (Equiv.ext fun l => ?_)
  refine (D.addHole.curveIso_loop_eq_iff _ _ _ _ _ _ _).2 ?_
  rcases l with l | l
  · have h := (D.curveIso_loop_eq_iff _ _ _ hJ a l _).1 rfl
    rcases l with n | v | γ
    · exact sameCurve_left_arc hJ hJ₂ a t n _ h
    · exact v.2.elim0
    · exact sameCurve_left_curve hJ hJ₂ a t γ _ h
  · exact sameCurve_right hJ hJ₂ a t l

end OrientedPlanarArcCode

end BarNatan

end
