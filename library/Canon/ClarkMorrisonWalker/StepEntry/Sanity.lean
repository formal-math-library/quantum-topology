/-
Tests for the entries of the chain maps of steps.
-/
import Canon.ClarkMorrisonWalker.StepEntry
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.CubeReorderIso
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.DottedDiscs
import Canon.Lemmas.ClarkMorrisonWalker.BesideExample
import Canon.Lemmas.ClarkMorrisonWalker.IslandExample
import Canon.Lemmas.ClarkMorrisonWalker.SaddleExample
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.Lee.Positive

/-!
# Tests for the entries of the chain maps of steps

Reordering two neighbouring crossings negates exactly the states that resolve both in the
disoriented way, renumbering twice multiplies the signs, and every isomorphism of two diagrams has
one entry between any two states, where bijections that are none have no entry.  The rule that
lists saddles in a hole, with or without ends, gives the saddles of the whole diagram, and for
equal states the identity.  A birth, a death or a saddle has one entry between any two states and
at most one map; a birth and a death give discs and a saddle from one circle to two a pair of
pants, all with coefficient one.  Beside crossings the entries keep every crossing outside, with
coefficient one in every height, and a birth beside a crossing has one chain map.  Nothing
happening is no such move.
-/

namespace ClarkMorrisonWalker.StepEntrySanity

open BarNatan BarNatan.MovieSanity CategoryTheory Sum

variable {R : Type} [CommRing R]

section outside

set_option backward.isDefEq.respectTransparency false

variable {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- What decides which resolution of a crossing follows the strands. -/
theorem isDisoriented_iff (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) (c) :
    IsDisoriented X a c ↔ a c ≠
      ((X.start (inr ⟨c, (0 : Fin 4)⟩) == X.start (inr ⟨c, (1 : Fin 4)⟩)) == X.oddOver c) := by
  refine Iff.of_eq (congrArg (fun b : Bool => a c ≠ b) ?_)
  refine (Diagram.PD.orientedState_apply X.toCode.1 X.toCode.2 c).trans ?_
  refine congrArg (fun b : Bool => (X.start (inr ⟨c, (0 : Fin 4)⟩) == X.start (inr ⟨c, (1 : Fin 4)⟩)) == b) ?_
  simp [Diagram.PD.oddOver, OrientedTangleDiagram.toCode, OrientedTangleDiagram.toPD,
    Diagram.PD.overOfOdd]

/-- A crossing outside the hole is resolved in the same way in states that agree there. -/
theorem isDisoriented_outside {a a'} (h : AgreesOutside L L' T a a') (y) :
    IsDisoriented (D.composite (withActive L T) J ν hJ) a ((holeCrossing L T).symm (inr y)) ↔
      IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
        ((holeCrossing L' T).symm (inr y)) := by
  refine (isDisoriented_iff (D.composite (withActive L T) J ν hJ) a _).trans
    (Iff.trans (Iff.of_eq ?_) (isDisoriented_iff (D.composite (withActive L' T) J' ν' hJ') a' _).symm)
  rw [h y]
  have key : ∀ M : OrientedTangleDiagram s₀, finSigmaFinEquiv.symm
      ((holeCrossing M T).symm (inr y)) = (⟨y.1.succ, y.2⟩ :
        Σ j, Fin (withActive M T j).numCrossings) := fun M =>
    finSigmaFinEquiv.symm_apply_apply _
  simp only [OrientedPlanarArcCode.composite, Sum.elim_inr]
  rw [key L, key L']
  rfl

/-- Without crossings on the two sides every pair of states has one entry for the rule of a birth,
a death or a saddle. -/
theorem existsUnique_morse_entry (hL : L.numCrossings = 0) (hL' : L'.numCrossings = 0) (a a') :
    ∃! x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
        stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a',
      IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x := by
  by_cases h : AgreesOutside L L' T a a'
  · let X := D.composite (withActive L T) J ν hJ
    let Y := D.composite (withActive L' T) J' ν' hJ'
    have outX : ∀ c : Fin X.numCrossings, ∃ y, (holeCrossing L T).symm (inr y) = c := fun c => by
      rcases hc : holeCrossing L T c with e | y
      · exact absurd e.2 (by omega)
      · exact ⟨y, (Equiv.symm_apply_eq _).2 hc.symm⟩
    have outY : ∀ c : Fin Y.numCrossings, ∃ y, (holeCrossing L' T).symm (inr y) = c := fun c => by
      rcases hc : holeCrossing L' T c with e | y
      · exact absurd e.2 (by omega)
      · exact ⟨y, (Equiv.symm_apply_eq _).2 hc.symm⟩
    have hl : ∀ y hc t,
        actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a')
          (inl (⟨(holeCrossing L T).symm (inr y), hc⟩, t)) =
        inr (⟨(holeCrossing L' T).symm (inr y),
          (isDisoriented_outside D T J ν hJ J' ν' hJ' h y).1 hc⟩, t) := fun y hc t => by
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr]
      unfold markAt
      rw [dif_pos]
      rfl
    have hr : ∀ y hc t,
        actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a')
          (inr (⟨(holeCrossing L' T).symm (inr y), hc⟩, t)) =
        inl (⟨(holeCrossing L T).symm (inr y),
          (isDisoriented_outside D T J ν hJ J' ν' hJ' h y).2 hc⟩, t) := fun y hc t => by
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr]
      unfold markAt
      rw [dif_pos]
      rfl
    have hp : IsSeamPairing (Diagram.PD.stateMate
        (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a'))) := by
      have hinv : Function.Involutive (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a')) := by
        rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
        · obtain ⟨y, rfl⟩ := outX c
          rw [hl y hc t, hr]
        · obtain ⟨y, rfl⟩ := outY c
          rw [hr y hc t, hl]
      refine ⟨fun μ => ?_, ?_⟩
      · simp only [Diagram.PD.stateMate, Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq,
          hinv _]
        simp only [Equiv.self_comp_symm, Sum.map_id_id, id_eq]
      · have key : ∀ μ : RecordMark X a ⊕ RecordMark Y a',
            EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
              (Y.toCode.1.markEquiv Y.toCode.2 a')
              (actMate D T J ν hJ J' ν' hJ' id μ)) =
            !EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
              (Y.toCode.1.markEquiv Y.toCode.2 a') μ) := by
          rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
          · obtain ⟨y, rfl⟩ := outX c
            rw [hl y hc t]; cases t <;> rfl
          · obtain ⟨y, rfl⟩ := outY c
            rw [hr y hc t]; cases t <;> rfl
        intro μ
        have := key (Sum.map (X.toCode.1.markEquiv X.toCode.2 a).symm
          (Y.toCode.1.markEquiv Y.toCode.2 a').symm μ)
        simpa [Diagram.PD.stateMate, Sum.map_map] using this
    refine ⟨_, .inl ⟨h, 1, id, fun _ _ => False, ⟨rfl, rfl, rfl⟩, hp, rfl⟩, ?_⟩
    rintro x (⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, -, rfl⟩ | ⟨hno, -⟩)
    · rfl
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno h 1 id fun _ _ => False)
  · refine ⟨0, .inr ⟨fun h' => absurd h' h, rfl⟩, ?_⟩
    rintro x (⟨h', -⟩ | ⟨-, rfl⟩)
    · exact absurd h' h
    · rfl

/-- The sides of a birth, a death or a saddle have no crossings. -/
theorem morse_noCrossings
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')} (hφ : IsMorseMap φ) :
    L.numCrossings = 0 ∧ L'.numCrossings = 0 := by
  exact ⟨hφ.1.1, hφ.1.2.1⟩

/-- A birth, a death or a saddle inside a diagram has at most one chain map. -/
theorem isMorseMap_unique
    {φ ψ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')}
    (hφ : IsMorseMap φ) (hψ : IsMorseMap ψ) : φ = ψ := by
  obtain ⟨hL, hL'⟩ := morse_noCrossings D T J ν hJ J' ν' hJ' hφ
  apply HomologicalComplex.hom_ext
  intro r
  funext s s'
  have key := (existsUnique_morse_entry (R := R) (ω := ω) D T J ν hJ J' ν' hJ' hL hL' s.1 s'.1).unique
    (hφ.2 s.1 s'.1) (hψ.2 s.1 s'.1)
  obtain ⟨a, rfl⟩ := s
  obtain ⟨a', hr⟩ := s'
  unfold chainEntry at key
  rw [dif_pos hr, dif_pos hr] at key
  exact key

end outside

section relabel

set_option backward.isDefEq.respectTransparency false

variable {ω : Rˣ} {X Y : OrientedTangleDiagram []}

/-- Keeping every name is a relabelling. -/
theorem isRelabelling_refl (X : OrientedTangleDiagram []) :
    X.IsRelabelling X (Equiv.refl _) (fun _ => 0) (Equiv.refl _) := by
  have h : ∀ x, TangleDiagram.relabel (k := 0) (Equiv.refl (Fin X.numCrossings)) (fun _ => 0) x =
      x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · simp [TangleDiagram.relabel]
  exact ⟨fun x => by rw [h, h], fun c => by simp, fun x => by rw [h],
    Equiv.refl _, fun x => by rw [h]; rfl, rfl, fun l => by simp, fun l => rfl⟩

/-- An isomorphism of diagrams keeps which crossings are resolved in the disoriented way. -/
theorem isDisoriented_relabel {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool} {c} (hc : a' (e c) = a c) :
    IsDisoriented Y a' (e c) ↔ IsDisoriented X a c := by
  obtain ⟨-, hodd, hstart, -⟩ := h
  refine (isDisoriented_iff Y a' (e c)).trans (Iff.trans (Iff.of_eq ?_)
    (isDisoriented_iff X a c).symm)
  rw [hc, hodd c]
  have key : ∀ (f g : Fin 4 → Bool) (q : Fin 4) (v : Bool), (∀ p, g (p + q) = f p) →
      (∀ p, f (p + 2) = !f p) →
      ((g 0 == g 1) == (v != decide (q = 1 ∨ q = 3))) = ((f 0 == f 1) == v) := by
    decide
  have := key (fun p => X.start (inr ⟨c, p⟩)) (fun p => Y.start (inr ⟨e c, p⟩)) (r c)
    (X.oddOver c) (fun p => hstart (inr ⟨c, p⟩)) (fun p => X.start_opp c p)
  rw [this]

/-- An isomorphism of diagrams has exactly one entry between any two states. -/
theorem existsUnique_isRelabelEntry {e : Fin X.numCrossings ≃ Fin Y.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops}
    (h : X.IsRelabelling Y e r π) (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) :
    ∃! x : stateObject R ω X a ⟶ stateObject R ω Y a', IsRelabelEntry e r π a a' x := by
  by_cases haa : ∀ c, a' (e c) = a c
  · have hd := fun c => isDisoriented_relabel h (haa c)
    have hl : ∀ c (hc : IsDisoriented X a c) t,
        relabelMate e (a := a) (a' := a') (inl (⟨c, hc⟩, t)) = inr (⟨e c, (hd c).2 hc⟩, t) :=
      fun c hc t => congrArg (fun o => (Option.map inr o).getD _)
        (dif_pos ((hd c).2 hc) : markAt Y a' (e c) t = _)
    have hr : ∀ c (hc : IsDisoriented Y a' c) t,
        relabelMate e (a := a) (a' := a') (inr (⟨c, hc⟩, t)) =
          inl (⟨e.symm c, (hd _).1 (by rwa [e.apply_symm_apply])⟩, t) :=
      fun c hc t => congrArg (fun o => (Option.map inl o).getD _)
        (dif_pos ((hd (e.symm c)).1 (by rwa [e.apply_symm_apply])) :
          markAt X a (e.symm c) t = _)
    have hp : IsSeamPairing (Diagram.PD.stateMate (relabelMate e (a := a) (a' := a'))) := by
      have hinv : Function.Involutive (relabelMate e (a := a) (a' := a')) := by
        rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩)
        · exact ((congrArg (relabelMate e) (hl c hc t)).trans (hr (e c) ((hd c).2 hc) t)).trans
            (congrArg (fun z => inl (z, t)) (Subtype.ext (e.symm_apply_apply c)))
        · exact ((congrArg (relabelMate e) (hr c hc t)).trans (hl (e.symm c) _ t)).trans
            (congrArg (fun z => inr (z, t)) (Subtype.ext (e.apply_symm_apply c)))
      refine ⟨fun m => ?_, ?_⟩
      · simp only [Diagram.PD.stateMate, Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq,
          hinv _]
        simp only [Equiv.self_comp_symm, Sum.map_id_id, id_eq]
      · rintro ((⟨c, hc⟩ | ⟨c, hc⟩) | (⟨c, hc⟩ | ⟨c, hc⟩))
        · exact congrArg (fun m => EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
            (Y.toCode.1.markEquiv Y.toCode.2 a') m)) (hl c hc false)
        · exact congrArg (fun m => EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
            (Y.toCode.1.markEquiv Y.toCode.2 a') m)) (hl c hc true)
        · exact congrArg (fun m => EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
            (Y.toCode.1.markEquiv Y.toCode.2 a') m)) (hr c hc false)
        · exact congrArg (fun m => EndMark.isEntry (Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
            (Y.toCode.1.markEquiv Y.toCode.2 a') m)) (hr c hc true)
    refine ⟨_, ⟨h, .inl ⟨haa, hp, rfl⟩⟩, ?_⟩
    rintro x ⟨-, ⟨-, -, rfl⟩ | ⟨hne, -⟩⟩
    · rfl
    · exact absurd haa hne
  · refine ⟨0, ⟨h, .inr ⟨haa, rfl⟩⟩, ?_⟩
    rintro x ⟨-, ⟨h', -⟩ | ⟨-, rfl⟩⟩
    · exact absurd h' haa
    · rfl

/-- Renumbering twice multiplies the signs. -/
theorem relabelSign_trans {Z : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (f : Fin Y.numCrossings ≃ Fin Z.numCrossings)
    (a : Fin X.numCrossings → Bool) (a' : Fin Y.numCrossings → Bool)
    (hd : ∀ c, IsDisoriented Y a' (e c) ↔ IsDisoriented X a c) :
    relabelSign (X := X) (Y := Z) (e.trans f) a = relabelSign e a * relabelSign f a' := by
  unfold relabelSign
  rw [← cubeInvSign_mul_cubeInvSign inferInstance (LinearOrder.lift' e e.injective)
    (LinearOrder.lift' (e.trans f) (e.trans f).injective)]
  congr 1
  unfold cubeInvSign cubeInv
  congr 1
  refine Set.ncard_congr' ((e.prodCongr e).subtypeEquiv fun p => ?_)
  simp [hd]
  intros
  exact Iff.rfl

/-- Switching two crossings that follow each other in the order negates the states that resolve
both in the disoriented way and no others. -/
theorem relabelSign_switch (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (a : Fin X.numCrossings → Bool) (i j : Fin X.numCrossings)
    (he : ∀ p q, p < q → (e q < e p ↔ p = i ∧ q = j)) (hij : i < j) :
    relabelSign e a = if IsDisoriented X a i ∧ IsDisoriented X a j then -1 else 1 := by
  unfold relabelSign cubeInvSign cubeInv
  split_ifs with hd
  · refine (congrArg ((-1 : ℤ) ^ ·) ((congrArg Set.ncard (?_ : _ = {(i, j)})).trans
      (Set.ncard_singleton _))).trans (pow_one _)
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨-, -, hlt, hrev⟩
      exact (he p q hlt).1 hrev
    · rintro ⟨rfl, rfl⟩
      exact ⟨hd.1, hd.2, hij, (he _ _ hij).2 ⟨rfl, rfl⟩⟩
  · refine (congrArg ((-1 : ℤ) ^ ·) ((congrArg Set.ncard (?_ : _ = ∅)).trans
      (Set.ncard_empty _))).trans (pow_zero _)
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, decide_eq_true_eq, iff_false]
    rintro ⟨hp, hq, hlt, hrev⟩
    obtain ⟨rfl, rfl⟩ := (he p q hlt).1 hrev
    exact hd ⟨hp, hq⟩

end relabel

section saddle

set_option backward.isDefEq.respectTransparency false

open BarNatan.ArcDiagram

/-- In a hole the seams of the saddles at the crossings where two states differ: vertical over the
others. -/
def holeSaddle {s : List Bool} {L : OrientedTangleDiagram s} (v w : L.State) :
    HoleMark L L → HoleMark L L
  | inl (c, t) => if v c = w c then inr (c, t) else inl (c, !t)
  | inr (c, t) => if v c = w c then inl (c, t) else inr (c, !t)

variable {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)

/-- Points on the strand through one marked point lie on the same piece in every state. -/
theorem liesOnPiece_of_isAtMarkedPoint {u v : CodePoint (D.composite (withActive L T) J ν hJ).toCode}
    {z} (hu : IsAtMarkedPoint D T J ν hJ u z) (hv : IsAtMarkedPoint D T J ν hJ v z)
    {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool} {A}
    (hA : (D.composite (withActive L T) J ν hJ).toCode.1.LiesOnPiece
      (D.composite (withActive L T) J ν hJ).toCode.2 a u A) :
    (D.composite (withActive L T) J ν hJ).toCode.1.LiesOnPiece
      (D.composite (withActive L T) J ν hJ).toCode.2 a v A := by
  let X := D.composite (withActive L T) J ν hJ
  have hcurve : ∀ p q, D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L T) false p q →
      (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun j => (pieces L T j).arcs)
        substSeam_involutive).r p q := by
    intro p q hpq
    refine (curveSetoid_iff_eqvGen _ _ p q).2 (Eq.mp (congrFun (congrFun
      (congrArg Relation.EqvGen ?_) p) q) ((curveSetoid_iff_eqvGen _ _ p q).1 hpq))
    funext x y
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩ <;> rfl
  rcases u with y | l <;> rcases v with y' | l'
  · have h := Setoid.trans' _ (Setoid.symm' _ (hcurve _ _ hu)) (hcurve _ _ hv)
    rcases eq_or_eq_through_of_curveSetoid _ substSeam_involutive
      (z := ArcDiagram.dartPoint (pieces L T) y) (y := ArcDiagram.dartPoint (pieces L T) y')
      rfl rfl h with h | h
    · obtain rfl : y' = y := by
        let g : SubstEnd (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) 0
            (fun j => Fin (pieces L T j).numCrossings) (fun _ _ => 4) →
            Option (Fin (∑ j, (pieces L T j).numCrossings) × ZMod 4)
          | inr ⟨j, inr ⟨c, p⟩⟩ => some (finSigmaFinEquiv ⟨j, c⟩, p)
          | _ => none
        have hg : ∀ w, g (dartPoint (pieces L T) w) = some w := fun w =>
          congrArg some (Prod.ext (finSigmaFinEquiv.apply_symm_apply w.1) rfl)
        exact Option.some_injective _ (((hg _).symm.trans (congrArg g h)).trans (hg _))
      exact hA
    · have he : X.toCode.1.edge y = y' := by
        show OrientedTangleDiagram.dartOf (X.arcs.pair (inr ⟨y.1, y.2⟩)) = y'
        show OrientedTangleDiagram.dartOf (reindexEnd finSigmaFinEquiv
          (substProj _ (through _ substSeam (ArcDiagram.dartPoint (pieces L T) y)))) = y'
        erw [← h]
        show (finSigmaFinEquiv (finSigmaFinEquiv.symm y'.1), _) = y'
        exact Prod.ext (finSigmaFinEquiv.apply_symm_apply _) rfl
      rw [← he]
      exact (Diagram.PD.liesOn_edge_markStop _ _ hA).1
  · obtain ⟨δ, -, hz⟩ := hv
    exact absurd rfl (δ.2 (ArcDiagram.dartPoint (pieces L T) y)
      ((Quotient.sound (Setoid.symm' _ (hcurve _ _ hu))).trans hz))
  · obtain ⟨δ, -, hz⟩ := hu
    exact absurd rfl (δ.2 (ArcDiagram.dartPoint (pieces L T) y')
      ((Quotient.sound (Setoid.symm' _ (hcurve _ _ hv))).trans hz))
  · obtain ⟨δ, hδ, hz⟩ := hu
    obtain ⟨δ', hδ', hz'⟩ := hv
    obtain rfl : δ = δ' := Subtype.ext (hz.symm.trans hz')
    obtain rfl : l = l' := (D.loopKind _ ν).injective (hδ.trans hδ'.symm)
    exact hA

/-- A rule that lists in the hole the saddles from the one state to the other, with coefficient
`κ`: seams from mark to mark at the changed crossings, vertical at the others, each point joined to
itself at the other end. -/
def SaddleRule (κ : R) (v w : L.State) (k : R) (mate : HoleMark L L → HoleMark L L)
    (join : HolePoint L L → HolePoint L L → Prop) : Prop :=
  k = κ ∧ mate = holeSaddle v w ∧ join = fun p q => ∃ u, p = inl u ∧ q = inr u

/-- **The planar operation on saddles.**  In any hole, whatever ends it has, the saddles at
crossings of the picture in the hole glued to the products outside are the saddles at these
crossings of the whole diagram; between equal states this is the product. -/
theorem isActEntry_saddle_iff (κ : R) {a a'} (h : AgreesOutside L L T a a')
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) a') :
    IsActEntry D T J ν hJ J ν hJ (SaddleRule κ) a a' x ↔
      x = κ • DisCob.ofSurface ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface
        (D.composite (withActive L T) J ν hJ).toCode.2 a a') := by
  let X := D.composite (withActive L T) J ν hJ
  have flip : ∀ p q o : Bool, p ≠ o → (q ≠ o ↔ p = q) := by decide
  have hm : actMate D T J ν hJ J ν hJ (holeSaddle (holeState L T a) (holeState L T a'))
      (a := a) (a' := a') = X.toCode.1.saddleMate X.toCode.2 a a' := by
    funext μ
    rcases μ with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
      rcases hk : holeCrossing L T c with e | y <;>
      obtain rfl : (holeCrossing L T).symm _ = c := (Equiv.symm_apply_eq _).2 hk.symm
    · have he : IsDisoriented X a' ((holeCrossing L T).symm (inl e)) ↔
          holeState L T a e = holeState L T a' e := flip _ _ _ hc
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl, holeSaddle,
        Diagram.PD.saddleMate]
      by_cases hv : holeState L T a e = holeState L T a' e
      · rw [if_pos hv]
        simp only [holeMarkOr, markAt]
        split_ifs with h1 h2
        all_goals first
          | rfl
          | exact absurd h1 h2
          | exact absurd (he.2 hv) h1
      · rw [if_neg hv]
        simp only [holeMarkOr, markAt]
        split_ifs with h1 h2
        all_goals first
          | rfl
          | exact absurd (he.1 h2) hv
          | exact absurd hc h1
    · have hy : IsDisoriented X a' ((holeCrossing L T).symm (inr y)) :=
        (isDisoriented_outside D T J ν hJ J ν hJ h y).1 hc
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr, Diagram.PD.saddleMate]
      unfold markAt
      split_ifs with h1 h2
      all_goals first
        | rfl
        | exact absurd h1 h2
        | exact absurd hy h1
    · have he : IsDisoriented X a ((holeCrossing L T).symm (inl e)) ↔
          holeState L T a e = holeState L T a' e := (flip _ _ _ hc).trans eq_comm
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl, holeSaddle,
        Diagram.PD.saddleMate]
      by_cases hv : holeState L T a e = holeState L T a' e
      · rw [if_pos hv]
        simp only [holeMarkOr, markAt]
        split_ifs with h1 h2
        all_goals first
          | rfl
          | exact absurd h1 h2
          | exact absurd (he.2 hv) h1
      · rw [if_neg hv]
        simp only [holeMarkOr, markAt]
        split_ifs with h1 h2
        all_goals first
          | rfl
          | exact absurd (he.1 h2) hv
          | exact absurd hc h1
    · have hy : IsDisoriented X a ((holeCrossing L T).symm (inr y)) :=
        (isDisoriented_outside D T J ν hJ J ν hJ h y).2 hc
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr, Diagram.PD.saddleMate]
      unfold markAt
      split_ifs with h1 h2
      all_goals first
        | rfl
        | exact absurd h1 h2
        | exact absurd hy h1
  have hs : IsSeamPairing (Diagram.PD.stateMate (actMate D T J ν hJ J ν hJ
      (holeSaddle (holeState L T a) (holeState L T a')) (a := a) (a' := a'))) := by
    rw [hm]; exact X.toCode.1.isSeamPairing_saddleMate X.toCode.2 a a'
  have hall : ∀ u : CodePoint X.toCode, ∃ v,
      ActJoin D T J ν hJ J ν hJ (fun p q => ∃ u, p = inl u ∧ q = inr u) (inl u) (inr v) ∧
        v = u := by
    intro u
    refine ⟨u, ?_, rfl⟩
    rcases u with ⟨c, i⟩ | l
    · rcases hk : holeCrossing L T c with e | y
      · obtain rfl : (holeCrossing L T).symm (inl e) = c := (Equiv.symm_apply_eq _).2 hk.symm
        exact .inr (.inr ⟨_, _, ⟨inl (e, i), rfl, rfl⟩, rfl, rfl⟩)
      · obtain rfl : (holeCrossing L T).symm (inr y) = c := (Equiv.symm_apply_eq _).2 hk.symm
        exact .inr (.inl ⟨inl ⟨y.1, y.2, i⟩, rfl, rfl⟩)
    · rcases hk : D.loopKind (withActive L T) ν l with (l' | ⟨j, l'⟩) | δ
      · obtain rfl : (D.loopKind (withActive L T) ν).symm (inl (inl l')) = l :=
          (Equiv.symm_apply_eq _).2 hk.symm
        exact .inr (.inl ⟨inr (inl l'), rfl, rfl⟩)
      · obtain rfl : (D.loopKind (withActive L T) ν).symm (inl (inr ⟨j, l'⟩)) = l :=
          (Equiv.symm_apply_eq _).2 hk.symm
        cases j using Fin.cases with
        | zero => exact .inr (.inr ⟨_, _, ⟨inr l', rfl, rfl⟩, rfl, rfl⟩)
        | succ j => exact .inr (.inl ⟨inr (inr ⟨j, l'⟩), rfl, rfl⟩)
      · obtain ⟨p, hp⟩ := Quotient.exists_rep δ.1
        rcases p with z | ⟨j, (q | w)⟩
        · exact .inl ⟨_, _, z, rfl, rfl, ⟨δ, hk, hp⟩, ⟨δ, hk, hp⟩⟩
        · refine .inl ⟨_, _, inr ⟨j, q⟩, rfl, rfl, ⟨δ, hk, ?_⟩, ⟨δ, hk, ?_⟩⟩
          all_goals exact (Quotient.sound (Or.inr (Equiv.Perm.SameCycle.refl _ _))).trans hp
        · exact absurd rfl (δ.2 _ hp)
  have key : (DisCob.ofSurface (Diagram.PD.stateSurface hs (ActJoin D T J ν hJ J ν hJ
      fun p q => ∃ u, p = inl u ∧ q = inr u)) : stateObject R ω X a ⟶ stateObject R ω X a') =
      DisCob.ofSurface (X.toCode.1.saddleSurface X.toCode.2 a a') := by
    refine congrArg DisCob.ofSurface ?_
    revert hs
    rw [hm]
    intro hs
    refine congrArg (DisorientedSurface.ofJoins hs)
      (funext fun A => funext fun B => propext ⟨?_, ?_⟩)
    · rintro ⟨p, q, hpq, hp, hq⟩
      rcases hpq with ⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨y, rfl, rfl⟩ | ⟨_, _, ⟨u, rfl, rfl⟩, rfl, rfl⟩
      · cases hp with
        | inl hp =>
          cases hq with
          | inr hq =>
            exact ⟨_, _, ⟨u, rfl, rfl⟩, .inl hp,
              .inr (liesOnPiece_of_isAtMarkedPoint D T J ν hJ hv hu hq)⟩
      · exact ⟨_, _, ⟨_, rfl, rfl⟩, hp, hq⟩
      · exact ⟨_, _, ⟨_, rfl, rfl⟩, hp, hq⟩
    · rintro ⟨p, q, ⟨u, rfl, rfl⟩, hp, hq⟩
      obtain ⟨v, hj, rfl⟩ := hall u
      exact ⟨_, _, hj, hp, hq⟩
  constructor
  · rintro (⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, hs', rfl⟩ | ⟨hno, -⟩)
    · exact congrArg (k • ·) key
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno h κ _ _)
  · rintro rfl
    exact .inl ⟨h, κ, _, _, ⟨rfl, rfl, rfl⟩, hs, congrArg (κ • ·) key.symm⟩

end saddle

/-- Swapping the two crossings of the Hopf link negates the states that resolve both in the
disoriented way and no others; keeping the order negates none. -/
theorem relabelSign_hopf (a : Fin (hopfLink true).numCrossings → Bool) :
    relabelSign (X := hopfLink true) (Y := hopfLink true) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) a =
        (if ∀ c, IsDisoriented (hopfLink true) a c then -1 else 1) ∧
      relabelSign (X := hopfLink true) (Y := hopfLink true) (Equiv.refl _) a = 1 := by
  have key : ∀ e : Fin (hopfLink true).numCrossings ≃ Fin (hopfLink true).numCrossings,
      relabelSign (X := hopfLink true) (Y := hopfLink true) e a =
        (-1) ^ (Finset.univ.filter fun p : Fin (hopfLink true).numCrossings × _ =>
          decide (IsDisoriented (hopfLink true) a p.1) = true ∧
            decide (IsDisoriented (hopfLink true) a p.2) = true ∧
              p.1 < p.2 ∧ e p.2 < e p.1).card := by
    intro e
    unfold relabelSign cubeInvSign cubeInv
    rw [← Set.ncard_coe_finset]
    congr 2
    ext p
    simp
    exact fun _ _ _ => Iff.rfl
  rw [key, key]
  clear key
  revert a
  decide +kernel

/-- The entry of exchanging the two crossings of the Hopf link is minus the product at the state
that resolves both in the disoriented way, and plus the product at the others. -/
theorem isRelabelEntry_hopf_sign {ω : Rˣ} (r : Fin (hopfLink true).numCrossings → Fin 4)
    (π : Fin (hopfLink true).arcs.loops ≃ Fin (hopfLink true).arcs.loops)
    (a a' : Fin (hopfLink true).numCrossings → Bool)
    (haa : ∀ c, a' (Equiv.swap (0 : Fin 2) (1 : Fin 2) c) = a c)
    (x : stateObject R ω (hopfLink true) a ⟶ stateObject R ω (hopfLink true) a')
    (hx : IsRelabelEntry (X := hopfLink true) (Y := hopfLink true)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2)) r π a a' x) :
    ∃ h : IsSeamPairing (Diagram.PD.stateMate (relabelMate (X := hopfLink true)
      (Y := hopfLink true)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (a := a) (a' := a'))),
      ((∀ c, IsDisoriented (hopfLink true) a c) →
        x = -DisCob.ofSurface (Diagram.PD.stateSurface h (RelabelJoin (X := hopfLink true)
          (Y := hopfLink true) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) r π))) ∧
      ((¬ ∀ c, IsDisoriented (hopfLink true) a c) →
        x = DisCob.ofSurface (Diagram.PD.stateSurface h (RelabelJoin (X := hopfLink true)
          (Y := hopfLink true) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) r π))) := by
  obtain ⟨-, ⟨-, h, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd haa hne
  refine ⟨h, fun hd => ?_, fun hd => ?_⟩
  · rw [(relabelSign_hopf a).1, if_pos hd, Int.cast_neg, Int.cast_one, neg_one_smul]
  · rw [(relabelSign_hopf a).1, if_neg hd, Int.cast_one, one_smul]

/-- A birth, a death or a saddle has coefficient one and brings no seam and no join of its own. -/
theorem morse_local {s : List Bool} {L L' : OrientedTangleDiagram s} {v : L.State} {w : L'.State}
    {k : R} {mate join} (h : MorseAllowed v w k mate join) :
    k = 1 ∧ (∀ m, mate m = m) ∧ ∀ p q, ¬ join p q := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨rfl, fun _ => rfl, fun _ _ => id⟩

section entries

variable {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- Where an interaction allows only zero coefficients, or nothing, its entry is zero. -/
theorem isActEntry_eq_zero
    {allowed : L.State → L'.State → R → (HoleMark L L' → HoleMark L L') →
      (HolePoint L L' → HolePoint L L' → Prop) → Prop} {a a'}
    {x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hk : ∀ k mate join, allowed (holeState L T a) (holeState L' T a') k mate join → k = 0)
    (h : IsActEntry D T J ν hJ J' ν' hJ' allowed a a' x) : x = 0 := by
  rcases h with ⟨-, k, mate, join, hal, _, rfl⟩ | ⟨-, rfl⟩
  · rw [hk k mate join hal, zero_smul]
  · rfl

/-- The zero map has the entries of an interaction that allows nothing. -/
theorem isActEntry_zero (a a') :
    IsActEntry D T J ν hJ J' ν' hJ' (fun _ _ _ _ _ => False) a a'
      (chainEntry (0 : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
        recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')) a a') :=
  .inr ⟨fun _ _ _ _ => id,
    by unfold chainEntry; exact dite_eq_right_iff.2 fun _ => rfl⟩

end entries

open IslandExample in
/-- On the island the empty diagram has, at coefficient one, an entry that is not zero. -/
theorem island_entries (a a' : frame.toCode.1.State)
    (x : stateObject (ZMod 2) 1 frame a ⟶ stateObject (ZMod 2) 1 frame a')
    (hx : IsActEntry code others region seam isRegionGluing region seam isRegionGluing
      MorseAllowed a a' x) : x ≠ 0 := by
  rcases hx with ⟨-, k, mate, join, ⟨rfl, -, -⟩, hs, rfl⟩ | ⟨hno, -⟩
  · rw [one_smul]
    exact IslandExample.ofSurface_ne_zero _ hs _
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)

open IslandExample in
/-- The complex of the empty diagram has one summand, the empty smoothing, in height zero and
none elsewhere. -/
theorem recordComplex_island {ω : Rˣ} (r : ℤ) :
    (r ≠ 0 → IsEmpty ((recordComplex R ω frame).X r).ι) ∧
      (r = 0 → Nat.card ((recordComplex R ω frame).X r).ι = 1) := by
  have h0 : ∀ a, frame.toCode.1.stateHeight frame.toCode.2 a = 0 := fun a =>
    Finset.sum_eq_zero fun c _ => isEmptyElim (α := Fin frame.numCrossings) c
  refine ⟨fun hr => ⟨fun s => hr (s.2.symm.trans (h0 s.1))⟩, fun hr => ?_⟩
  exact Nat.card_eq_one_iff_exists.2
    ⟨⟨fun c => isEmptyElim (α := Fin frame.numCrossings) c, hr ▸ h0 _⟩,
      fun s => Subtype.ext (funext fun c => isEmptyElim (α := Fin frame.numCrossings) c)⟩

/-- Between states that do not correspond, a relabelling has the entry zero. -/
theorem isRelabelEntry_zero {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (hiso : X.IsRelabelling Y e r π) (a a')
    (h : ¬ ∀ c, a' (e c) = a c) :
    IsRelabelEntry e r π a a' (0 : stateObject R ω X a ⟶ stateObject R ω Y a') :=
  ⟨hiso, .inr ⟨h, rfl⟩⟩

/-- Every state has an entry to itself under the relabelling by identities. -/
theorem exists_isRelabelEntry_refl {ω : Rˣ} (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool) :
    ∃ x : stateObject R ω X a ⟶ stateObject R ω X a,
      IsRelabelEntry (Equiv.refl _) (fun _ => 0) (Equiv.refl _) a a x :=
  (existsUnique_isRelabelEntry (isRelabelling_refl X) a a).exists

/-- A surface with vertical seams that joins each point to one on the same piece at the other end
is the identity. -/
theorem ofSurface_eq_id_of_samePiece {ω : Rˣ} (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool)
    {mate : RecordMark X a ⊕ RecordMark X a → RecordMark X a ⊕ RecordMark X a}
    (hm : mate = X.toCode.1.saddleMate X.toCode.2 a a)
    (hs : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint X.toCode ⊕ CodePoint X.toCode →
      CodePoint X.toCode ⊕ CodePoint X.toCode → Prop)
    (hjoin : ∀ p q, join p q → ∃ u v x, p = inl u ∧ q = inr v ∧
      X.toCode.1.LiesOnPiece X.toCode.2 a u x ∧ X.toCode.1.LiesOnPiece X.toCode.2 a v x)
    (hall : ∀ u, ∃ v x, join (inl u) (inr v) ∧
      X.toCode.1.LiesOnPiece X.toCode.2 a u x ∧ X.toCode.1.LiesOnPiece X.toCode.2 a v x) :
    (DisCob.ofSurface (Diagram.PD.stateSurface hs join) :
      stateObject R ω X a ⟶ stateObject R ω X a) = 𝟙 _ := by
  subst hm
  have e : Diagram.PD.stateSurface hs join = X.toCode.1.saddleSurface X.toCode.2 a a := by
    refine congrArg (DisorientedSurface.ofJoins hs)
      (funext fun A => funext fun B => propext ⟨?_, ?_⟩)
    · rintro ⟨p, q, h, hp, hq⟩
      obtain ⟨u, v, x, rfl, rfl, hu, hv⟩ := hjoin p q h
      cases hp with
      | inl hp =>
        cases hq with
        | inr hq =>
          obtain rfl := Diagram.PD.liesOn_unique hp hu
          obtain rfl := Diagram.PD.liesOn_unique hq hv
          exact ⟨_, _, ⟨u, rfl, rfl⟩, .inl hu, .inr hu⟩
    · rintro ⟨p, q, ⟨u, rfl, rfl⟩, hp, hq⟩
      cases hp with
      | inl hp =>
        cases hq with
        | inr hq =>
          obtain rfl := Diagram.PD.liesOn_unique hq hp
          obtain ⟨v, x, h, hu, hv⟩ := hall u
          obtain rfl := Diagram.PD.liesOn_unique hp hu
          exact ⟨_, _, h, .inl hp, .inr hv⟩
  rw [e]
  refine Eq.trans ?_ DisCob.ofSurface_product
  exact congrArg DisCob.ofCobordism
    (Quotient.sound (StateSurfaceTest.saddleSurface_self X.toCode.1 X.toCode.2 a))

/-- The same for the surface that joins each point to itself. -/
theorem ofSurface_diag_eq_id {ω : Rˣ} (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool)
    {mate : RecordMark X a ⊕ RecordMark X a → RecordMark X a ⊕ RecordMark X a}
    (hm : mate = X.toCode.1.saddleMate X.toCode.2 a a)
    (hs : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint X.toCode ⊕ CodePoint X.toCode →
      CodePoint X.toCode ⊕ CodePoint X.toCode → Prop)
    (hjoin : ∀ p q, join p q ↔ ∃ u, p = inl u ∧ q = inr u) :
    (DisCob.ofSurface (Diagram.PD.stateSurface hs join) :
      stateObject R ω X a ⟶ stateObject R ω X a) = 𝟙 _ :=
  ofSurface_eq_id_of_samePiece X a hm hs join
    (fun p q h => by
      obtain ⟨u, rfl, rfl⟩ := (hjoin p q).1 h
      obtain ⟨x, hx⟩ := Diagram.PD.exists_liesOn u
      exact ⟨u, u, x, rfl, rfl, hx, hx⟩)
    (fun u => by
      obtain ⟨x, hx⟩ := Diagram.PD.exists_liesOn u
      exact ⟨u, x, (hjoin _ _).2 ⟨u, rfl, rfl⟩, hx, hx⟩)

/-- Without crossings, the surface that joins each circle at one end to itself at the other end,
and nothing else, is the identity. -/
theorem ofSurface_eq_id {ω : Rˣ} (X : OrientedTangleDiagram []) [IsEmpty (Fin X.numCrossings)]
    {a : Fin X.numCrossings → Bool}
    {mate : RecordMark X a ⊕ RecordMark X a → RecordMark X a ⊕ RecordMark X a}
    (hs : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint X.toCode ⊕ CodePoint X.toCode →
      CodePoint X.toCode ⊕ CodePoint X.toCode → Prop)
    (hjoin : ∀ p q, join p q ↔ ∃ l, p = inl (inr l) ∧ q = inr (inr l)) :
    (DisCob.ofSurface (Diagram.PD.stateSurface hs join) :
      stateObject R ω X a ⟶ stateObject R ω X a) = 𝟙 _ := by
  refine ofSurface_diag_eq_id X a (funext ?_) hs join fun p q =>
    ⟨fun h => ?_, ?_⟩
  · rintro (⟨⟨c, -⟩, -⟩ | ⟨⟨c, -⟩, -⟩) <;>
      exact (IsEmpty.false (α := Fin X.numCrossings) c).elim
  · obtain ⟨l, rfl, rfl⟩ := (hjoin p q).1 h
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨u, rfl, rfl⟩
    rcases u with ⟨c, -⟩ | l
    · exact (IsEmpty.false (α := Fin X.numCrossings) c).elim
    · exact (hjoin _ _).2 ⟨l, rfl, rfl⟩

/-- Three circles without crossings. -/
abbrev threeCircles : OrientedTangleDiagram [] := OrientedTangleDiagram.circles 3 fun _ => true

/-- Relabelling three circles by identities has the identity as its entry. -/
theorem isRelabelEntry_refl {ω : Rˣ} (r : Fin threeCircles.numCrossings → Fin 4)
    (a : Fin threeCircles.numCrossings → Bool)
    (x : stateObject R ω threeCircles a ⟶ stateObject R ω threeCircles a)
    (hx : IsRelabelEntry (Equiv.refl _) r (Equiv.refl _) a a x) : x = 𝟙 _ := by
  obtain ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd (fun _ => rfl) hne
  have : IsEmpty (Fin threeCircles.numCrossings) := Fin.isEmpty'
  have hk : relabelSign (X := threeCircles) (Y := threeCircles) (Equiv.refl _) a = 1 := by
    simp [relabelSign, cubeInvSign, cubeInv, Set.eq_empty_of_isEmpty]
  rw [hk, Int.cast_one, one_smul]
  refine ofSurface_eq_id threeCircles hs _ fun p q => ⟨?_, ?_⟩
  · rintro ⟨w | w, rfl, rfl⟩
    · exact Fin.elim0 w.1
    · exact ⟨w, rfl, rfl⟩
  · rintro ⟨l, rfl, rfl⟩
    exact ⟨inr l, rfl, rfl⟩

open BesideExample in
/-- In a hole with nothing in it beside the trefoil the rule gives the identity at every state of
the trefoil: crossings outside the hole bring vertical seams and no sign. -/
theorem morse_entry_beside_trefoil {ω : Rˣ}
    (a : Fin (code.composite (withActive BesideExample.empty others) region seam
      isRegionGluing).numCrossings → Bool)
    (x : stateObject R ω (code.composite (withActive BesideExample.empty others) region seam
      isRegionGluing) a ⟶ stateObject R ω (code.composite (withActive BesideExample.empty others)
      region seam isRegionGluing) a)
    (hx : IsActEntry code others region seam isRegionGluing region seam isRegionGluing
      MorseAllowed a a x) : x = 𝟙 _ := by
  obtain ⟨-, k, mate, join, ⟨rfl, -, rfl⟩, hs, rfl⟩ | ⟨hno, -⟩ := hx
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun _ => rfl) 1 id fun _ _ => False)
  rw [one_smul]
  let X := code.composite (withActive BesideExample.empty others) region seam isRegionGluing
  have hmate : actMate code others region seam isRegionGluing region seam isRegionGluing mate
      (a := a) (a' := a) = X.toCode.1.saddleMate X.toCode.2 a a := by
    funext m
    rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
      rcases h : holeCrossing BesideExample.empty others c with e | y
    · exact e.elim0
    · have hy : (holeCrossing BesideExample.empty others).symm (inr y) = c :=
        (Equiv.symm_apply_eq _).2 h.symm
      subst hy
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr, Diagram.PD.saddleMate]
      unfold markAt
      split_ifs with h'
      · rfl
      · exact absurd hc h'
    · exact e.elim0
    · have hy : (holeCrossing BesideExample.empty others).symm (inr y) = c :=
        (Equiv.symm_apply_eq _).2 h.symm
      subst hy
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr, Diagram.PD.saddleMate]
      unfold markAt
      split_ifs with h'
      · rfl
      · exact absurd hc h'
  have hjoin : ActJoin code others region seam isRegionGluing region seam isRegionGluing
      (fun _ _ => False) = fun p q => ∃ u : CodePoint X.toCode, p = inl u ∧ q = inr u := by
    funext p q
    refine propext ⟨?_, ?_⟩
    · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨y, rfl, rfl⟩ | ⟨_, _, h, -, -⟩)
      · rcases z with z | ⟨j, z⟩
        · exact z.elim0
        · fin_cases j <;> exact z.elim0
      · exact ⟨_, rfl, rfl⟩
      · exact h.elim
    · rintro ⟨u, rfl, rfl⟩
      rcases u with ⟨c, i⟩ | l
      · rcases h : holeCrossing BesideExample.empty others c with e | y
        · exact e.elim0
        · refine .inr (.inl ⟨inl ⟨y.1, y.2, i⟩, ?_, ?_⟩)
          all_goals
            refine congrArg _ (congrArg inl (Prod.ext ?_ rfl))
            exact (Equiv.eq_symm_apply _).2 h
      · exact ((Fin.isEmpty' : IsEmpty (Fin 0)).false (Fin.cast (by decide +kernel) l)).elim
  refine Eq.trans ?_ DisCob.ofSurface_product
  refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
  have := StateSurfaceTest.saddleSurface_self X.toCode.1 X.toCode.2 a
  revert hs
  rw [hmate, hjoin]
  exact fun _ => this

open BesideExample in
/-- A birth, a death or a saddle rule applied to an empty hole beside a circle gives the identity
of the circle: outside the hole the surface is the product. -/
theorem morse_entry_beside_circle {ω : Rˣ}
    (a : Fin circleFrame.numCrossings → Bool) (x : stateObject R ω circleFrame a ⟶
      stateObject R ω circleFrame a)
    (hx : IsActEntry code circleOthers circleRegion circleSeam isRegionGluing_circle circleRegion
      circleSeam isRegionGluing_circle MorseAllowed a a x) : x = 𝟙 _ := by
  obtain ⟨-, k, mate, join, ⟨rfl, -, rfl⟩, hs, rfl⟩ | ⟨hno, -⟩ := hx
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun _ => rfl) 1 id fun _ _ => False)
  rw [one_smul]
  refine ofSurface_eq_id circleFrame hs _ fun p q => ⟨?_, ?_⟩
  · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨y, rfl, rfl⟩ | ⟨_, _, h, -, -⟩)
    · rcases z with z | ⟨j, z⟩
      · exact z.elim0
      · fin_cases j <;> exact z.elim0
    · rcases y with ⟨j, c, -⟩ | y
      · exact c.elim0
      · rcases y with l | ⟨j, l⟩ <;> exact ⟨_, rfl, rfl⟩
    · exact h.elim
  · rintro ⟨l, rfl, rfl⟩
    rcases h : code.loopKind (withActive BesideExample.empty circleOthers)
        circleSeam l with (l' | ⟨j, l'⟩) | δ
    · exact l'.elim0
    · fin_cases j
      · exact l'.elim0
      · refine .inr (.inl ⟨inr (inr ⟨0, l'⟩), ?_, ?_⟩)
        all_goals
          refine congrArg _ (congrArg inr ?_)
          exact (Equiv.eq_symm_apply _).2 h
    · exact ((Fintype.card_eq_zero_iff.1 card_circleSeamLoop).false δ).elim

open BesideExample in
/-- Beside an empty hole, between states of the trefoil that differ at a crossing outside the hole
the entry is zero. -/
theorem morse_entry_disagree {ω : Rˣ} :
    IsActEntry (L := BesideExample.empty) (L' := BesideExample.empty) BesideExample.code
      BesideExample.others BesideExample.region BesideExample.seam BesideExample.isRegionGluing
      BesideExample.region BesideExample.seam BesideExample.isRegionGluing (R := R) (ω := ω)
      MorseAllowed (fun _ => false)
      (fun k : Fin (∑ j, (withActive BesideExample.empty BesideExample.others j).numCrossings) =>
        decide (k = (holeCrossing BesideExample.empty BesideExample.others).symm
        (inr ⟨(0 : Fin 1), ⟨0, Nat.succ_pos 2⟩⟩))) 0 :=
  .inr ⟨fun h => absurd (h ⟨(0 : Fin 1), ⟨0, Nat.succ_pos 2⟩⟩) (by decide +kernel), rfl⟩

/-- Between diagrams without crossings there are seam pairings of every kind, there being no
marks. -/
theorem isSeamPairing_of_noCrossings {X Y : OrientedTangleDiagram []}
    [IsEmpty (Fin X.numCrossings)] [IsEmpty (Fin Y.numCrossings)]
    {a : Fin X.numCrossings → Bool} {a' : Fin Y.numCrossings → Bool}
    (mate : RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a') :
    IsSeamPairing (Diagram.PD.stateMate mate) := by
  constructor <;> intro m <;> rcases m with (x | x) | (x | x)
  all_goals first
    | exact (IsEmpty.false (α := Fin X.numCrossings) x.1).elim
    | exact (IsEmpty.false (α := Fin Y.numCrossings) x.1).elim

/-- The step without crossings on both sides has a map. -/
theorem exists_isMorseMap_of_noCrossings {ω : Rˣ} {d : ℕ} {s₀ : List Bool}
    {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
    {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
    {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
    {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
    {hJ : D.IsRegionGluing (withActive L T) J}
    {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
    {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
    {hJ' : D.IsRegionGluing (withActive L' T) J'}
    [IsEmpty (Fin (D.composite (withActive L T) J ν hJ).numCrossings)]
    [IsEmpty (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings)]
    (hL : L.numCrossings = 0) (hL' : L'.numCrossings = 0) (σ : LocalStep L L') :
    ∃ φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ'), IsMorseMap φ := by
  let X := D.composite (withActive L T) J ν hJ
  let Y := D.composite (withActive L' T) J' ν' hJ'
  have h0 : ∀ a, X.toCode.1.stateHeight X.toCode.2 a = 0 := fun a =>
    Finset.sum_eq_zero fun c _ => (IsEmpty.false (α := Fin X.numCrossings) c).elim
  have h0' : ∀ a, Y.toCode.1.stateHeight Y.toCode.2 a = 0 := fun a =>
    Finset.sum_eq_zero fun c _ => (IsEmpty.false (α := Fin Y.numCrossings) c).elim
  let F (a : X.toCode.1.State) (a' : Y.toCode.1.State) :
      stateObject R ω X a ⟶ stateObject R ω Y a' :=
    DisCob.ofSurface (Diagram.PD.stateSurface
      (isSeamPairing_of_noCrossings (X := X) (Y := Y)
        (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a')))
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False))
  refine ⟨{ f := fun r s s' => F s.1 s'.1, comm' := fun r r' hrr => ?_ }, ⟨hL, hL', ⟨σ⟩⟩,
    fun a a' => .inl ⟨fun y => ?_, ?_⟩⟩
  · ext s s'
    have e₁ := s.2.symm.trans (h0 s.1)
    have e₂ := s'.2.symm.trans (h0' s'.1)
    simp only [ComplexShape.up_Rel] at hrr
    omega
  · exact (IsEmpty.false (α := Fin X.numCrossings) ((holeCrossing L T).symm (inr y))).elim
  · refine ⟨1, id, fun _ _ => False, ⟨rfl, rfl, rfl⟩,
      isSeamPairing_of_noCrossings (X := X) (Y := Y) _, ?_⟩
    have hh := (h0' a').trans (h0 a).symm
    simp [chainEntry, hh, F, X, Y]

open IslandExample in
/-- The birth of a circle on the island has a map. -/
theorem exists_isMorseMap_birth {ω : Rˣ} :
    ∃ φ : recordComplex R ω frame ⟶ recordComplex R ω circleFrame,
      IsMorseMap (D := IslandExample.code) (T := others) (L := IslandExample.empty)
        (L' := IslandExample.circle) (J := region) (ν := seam) (hJ := isRegionGluing)
        (J' := circleRegion) (ν' := circleSeam) (hJ' := isRegionGluing_circle) φ :=
  exists_isMorseMap_of_noCrossings rfl rfl (.birth true)

/-- The identity of a circle in a hole is none of the three moves and so has no map of one. -/
theorem not_isMorseMap_circle {ω : Rˣ}
    (φ : recordComplex R ω IslandExample.circleFrame ⟶ recordComplex R ω IslandExample.circleFrame) :
    ¬ IsMorseMap (D := IslandExample.code) (T := IslandExample.others)
      (L := IslandExample.circle) (L' := IslandExample.circle) (J := IslandExample.circleRegion)
      (ν := IslandExample.circleSeam) (hJ := IslandExample.isRegionGluing_circle)
      (J' := IslandExample.circleRegion) (ν' := IslandExample.circleSeam)
      (hJ' := IslandExample.isRegionGluing_circle) φ := by
  have key : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}, LocalStep L L' →
      L.numCrossings = 0 → L'.numCrossings = 0 → s = [] → L.arcs.loops ≠ L'.arcs.loops := by
    intro s L L' σ h h' hs
    cases σ with
    | birth b => exact Nat.zero_ne_one
    | death b => exact Nat.one_ne_zero
    | _ => simp at hs
  rintro ⟨⟨h, h', ⟨σ⟩⟩, -⟩
  exact key σ h h' rfl rfl

/-- An elementary interaction without crossings on both sides is a birth, a death or a saddle, and
these three have none. -/
theorem crossingless_iff_morse {s : List Bool} {L L' : OrientedTangleDiagram s}
    (σ : LocalStep L L') :
    (L.numCrossings = 0 ∧ L'.numCrossings = 0) ↔ σ.kind ≠ Knot.MoveKind.reidemeister := by
  cases σ <;>
    simp [LocalStep.kind, OrientedTangleDiagram.circles, TangleDiagram.circles,
      OrientedTangleDiagram.flat, OrientedTangleDiagram.turnback, TangleDiagram.parallel,
      TangleDiagram.turnback, TangleDiagram.ofTable, OrientedTangleDiagram.kink,
      OrientedTangleDiagram.bigon, OrientedTangleDiagram.triangle,
      OrientedTangleDiagram.triangle', TangleDiagram.kink, TangleDiagram.bigon,
      TangleDiagram.triangle, TangleDiagram.triangle']

open IslandExample in
/-- Over the field with two elements zero is no map of the birth of a circle on the island. -/
theorem not_isMorseMap_zero :
    ¬ IsMorseMap (D := IslandExample.code) (T := others) (L := IslandExample.empty)
      (L' := IslandExample.circle) (J := region) (ν := seam) (hJ := isRegionGluing)
      (J' := circleRegion) (ν' := circleSeam) (hJ' := isRegionGluing_circle)
      (0 : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame) := by
  intro h
  have h0 : ∀ a a', chainEntry (R := ZMod 2) (ω := 1)
      (0 : recordComplex (ZMod 2) 1 frame ⟶ recordComplex (ZMod 2) 1 circleFrame) a a' = 0 :=
    fun a a' => by unfold chainEntry; exact dite_eq_right_iff.2 fun _ => rfl
  let a : frame.toCode.1.State := fun c => isEmptyElim (α := Fin frame.numCrossings) c
  let a' : circleFrame.toCode.1.State := fun c => isEmptyElim (α := Fin circleFrame.numCrossings) c
  rcases h.2 a a' with ⟨-, k, mate, join, ⟨rfl, -, -⟩, hs, hx⟩ | ⟨hno, -⟩
  · replace hx := (h0 a a').symm.trans hx
    rw [one_smul] at hx
    exact ofSurface_circle_ne_zero _ hs _ hx.symm
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)

set_option synthInstance.maxSize 1024 in
/-- Exchanging the two crossings of the Hopf link and turning them accordingly carries each of
the two circles of the oriented resolution to itself, so its entry there is the identity. -/
theorem isRelabelEntry_hopf_turn {ω : Rˣ} (a : Fin (hopfLink true).numCrossings → Bool)
    (ha : ∀ c, ¬ IsDisoriented (hopfLink true) a c)
    (x : stateObject R ω (hopfLink true) a ⟶ stateObject R ω (hopfLink true) a)
    (hx : IsRelabelEntry (X := hopfLink true) (Y := hopfLink true)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2)) ![3, 1] (Equiv.refl _) a a x) : x = 𝟙 _ := by
  let H := hopfLink true
  have fix' : ∀ b : Fin H.numCrossings → Bool, (∀ c, ¬ IsDisoriented H b c) →
      ∀ c c' : Fin H.numCrossings, b c = b c' := by decide +kernel
  obtain ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd (fun c => fix' a ha _ _) hne
  rw [(relabelSign_hopf a).1, if_neg (fun h => ha (0 : Fin 2) (h (0 : Fin 2))), Int.cast_one,
    one_smul]
  have turn : ∀ b : H.toCode.1.State, (∀ c, ¬ H.toCode.1.IsDisorientedAt H.toCode.2 b c) →
      ∀ y y' : H.toCode.1.Dart, y.1.val + y'.1.val = 1 →
        y'.2 = y.2 + (if y.1.val = 0 then 3 else 1) →
        H.toCode.1.dartCircle b y = H.toCode.1.dartCircle b y' := by
    decide +kernel
  have same : ∀ y : H.toCode.1.Dart, H.toCode.1.dartCircle a y =
      H.toCode.1.dartCircle a (OrientedTangleDiagram.dartOf (TangleDiagram.relabel (k := 0)
        (Equiv.swap (0 : Fin 2) (1 : Fin 2)) ![3, 1] (inr ⟨y.1, y.2⟩))) := by
    rintro ⟨c, i⟩
    refine turn a ha _ _ ?_ ?_
    · exact (by decide : ∀ c : Fin 2, c.val + (Equiv.swap (0 : Fin 2) 1 c).val = 1) c
    · exact (by decide : ∀ (c : Fin 2) (i : Fin 4),
        i + (![3, 1] : Fin 2 → Fin 4) c = i + (if c.val = 0 then 3 else 1)) c i
  have main : ∀ u : CodePoint H.toCode, ∃ C : H.toCode.1.UnmarkedCircle H.toCode.2 a,
      H.toCode.1.LiesOnPiece H.toCode.2 a u (inl C) ∧
      H.toCode.1.LiesOnPiece H.toCode.2 a (Sum.map (fun y => OrientedTangleDiagram.dartOf
        (TangleDiagram.relabel (Equiv.swap (0 : Fin 2) (1 : Fin 2)) ![3, 1] (inr ⟨y.1, y.2⟩)))
        (Equiv.refl _) u) (inl C) := by
    rintro (y | l)
    · exact ⟨⟨_, fun d h => absurd h (ha d.1)⟩, rfl, (same y).symm⟩
    · exact (l.elim0 : _)
  refine ofSurface_eq_id_of_samePiece H a (funext ?_) hs _ ?_ ?_
  · rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩) <;> exact absurd hc (ha c)
  · rintro p q ⟨u, rfl, rfl⟩
    obtain ⟨C, h₁, h₂⟩ := main u
    exact ⟨u, _, _, rfl, rfl, h₁, h₂⟩
  · intro u
    obtain ⟨C, h₁, h₂⟩ := main u
    exact ⟨_, _, ⟨u, rfl, rfl⟩, h₁, h₂⟩

/-- The regions of the trefoil in the only hole of the island. -/
def knottedRegion : IslandExample.code.PieceRegion (withActive BesideExample.trefoil
    IslandExample.others) → Fin 5
  | Sum.inl _ => 3
  | Sum.inr ⟨⟨0, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 1, h⟩, _⟩ => absurd h (by omega)

/-- No closed curve runs through seams. -/
theorem card_knottedLoop : Fintype.card (IslandExample.code.SeamLoop
    (withActive BesideExample.trefoil IslandExample.others)) = 0 := by decide +kernel

/-- The numbering of no closed curves through seams. -/
def knottedSeam : Fin (Fintype.card (IslandExample.code.SeamLoop
      (withActive BesideExample.trefoil IslandExample.others))) ≃
    IslandExample.code.SeamLoop (withActive BesideExample.trefoil IslandExample.others) where
  toFun i := (Fin.cast card_knottedLoop i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_knottedLoop).false x).elim
  left_inv i := (Fin.cast card_knottedLoop i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_knottedLoop).false x).elim

set_option synthInstance.maxSize 1024 in
/-- It numbers the regions. -/
theorem isRegionGluing_knotted : IslandExample.code.IsRegionGluing
    (withActive BesideExample.trefoil IslandExample.others) knottedRegion := by
  unfold OrientedPlanarArcCode.IsRegionGluing; decide +kernel

/-- The trefoil in the hole of the island, as one diagram. -/
abbrev knottedFrame : OrientedTangleDiagram [] :=
  IslandExample.code.composite (withActive BesideExample.trefoil IslandExample.others)
    knottedRegion knottedSeam isRegionGluing_knotted

/-- A rule that lists in the hole the identity: equal states, coefficient one, each mark seamed
to itself at the other end and each point joined to itself there. -/
def IdentityRule (L : OrientedTangleDiagram []) (v w : L.State) (k : R)
    (mate : HoleMark L L → HoleMark L L)
    (join : HolePoint L L → HolePoint L L → Prop) : Prop :=
  v = w ∧ k = 1 ∧ mate = Sum.swap ∧ join = fun x y => ∃ u, x = inl u ∧ y = inr u

/-- In a disk without marked points, the rule that does nothing to whatever diagram is in the hole
gives the identity: the seams and joins that a rule lists are those of the surface. -/
theorem keep_entry_eq_id {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool} (hss : ∀ j, ss j = [])
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (L : OrientedTangleDiagram []) (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) a)
    : IsActEntry D T J ν hJ J ν hJ (IdentityRule L) a a x ↔ x = 𝟙 _ := by
  let X := D.composite (withActive L T) J ν hJ
  have noPoint : ∀ i : Fin (d + 1),
      IsEmpty (Fin ((withActiveString [] ss i).length)) := fun i => by
    cases i using Fin.cases with
    | zero => exact Fin.isEmpty'
    | succ j => exact ⟨fun z => absurd z.2 (by simp [withActiveString, hss j])⟩
  have noLoop : IsEmpty (D.SeamLoop (withActive L T)) := by
    refine ⟨fun δ => ?_⟩
    obtain ⟨z, hz⟩ := Quotient.exists_rep δ.1
    refine δ.2 z hz ?_
    rcases z with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
    · exact q.elim0
    · exact (noPoint i).elim p
    · exact (noPoint i).elim p
    · rfl
  have hm : actMate D T J ν hJ J ν hJ Sum.swap (a := a) (a' := a) =
      X.toCode.1.saddleMate X.toCode.2 a a := by
    funext μ
    revert μ
    rintro (⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩) <;>
      rcases h : holeCrossing L T c with e | y
    all_goals
      obtain rfl : (holeCrossing L T).symm _ = c := (Equiv.symm_apply_eq _).2 h.symm
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, Sum.swap_inl,
        Sum.swap_inr, holeMarkOr,
        Diagram.PD.saddleMate]
      unfold markAt
      split_ifs with h'
      · rfl
      · exact absurd hc h'
  have hs : IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J ν hJ Sum.swap (a := a) (a' := a))) := by
    rw [hm]; exact X.toCode.1.isSeamPairing_saddleMate X.toCode.2 a a
  have key : (DisCob.ofSurface (Diagram.PD.stateSurface hs (ActJoin D T J ν hJ J ν hJ
      fun p q => ∃ u, p = inl u ∧ q = inr u)) : stateObject R ω X a ⟶ stateObject R ω X a)
        = 𝟙 _ := by
    refine ofSurface_diag_eq_id _ a hm hs _ fun p q => ⟨?_, ?_⟩
    · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨y, rfl, rfl⟩ |
        ⟨_, _, ⟨u, rfl, rfl⟩, rfl, rfl⟩)
      · rcases z with z | ⟨j, z⟩
        · exact z.elim0
        · exact (noPoint j).elim z
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
    · rintro ⟨u, rfl, rfl⟩
      rcases u with ⟨c, i⟩ | l
      · rcases h : holeCrossing L T c with e | y
        · obtain rfl : (holeCrossing L T).symm (inl e) = c := (Equiv.symm_apply_eq _).2 h.symm
          exact .inr (.inr ⟨_, _, ⟨inl (e, i), rfl, rfl⟩, rfl, rfl⟩)
        · obtain rfl : (holeCrossing L T).symm (inr y) = c := (Equiv.symm_apply_eq _).2 h.symm
          exact .inr (.inl ⟨inl ⟨y.1, y.2, i⟩, rfl, rfl⟩)
      · rcases h : D.loopKind (withActive L T) ν l with (l' | ⟨j, l'⟩) | δ
        · obtain rfl : (D.loopKind (withActive L T) ν).symm (inl (inl l')) = l :=
            (Equiv.symm_apply_eq _).2 h.symm
          exact .inr (.inl ⟨inr (inl l'), rfl, rfl⟩)
        · obtain rfl : (D.loopKind (withActive L T) ν).symm (inl (inr ⟨j, l'⟩)) = l :=
            (Equiv.symm_apply_eq _).2 h.symm
          cases j using Fin.cases with
          | zero => exact .inr (.inr ⟨_, _, ⟨inr l', rfl, rfl⟩, rfl, rfl⟩)
          | succ j => exact .inr (.inl ⟨inr (inr ⟨j, l'⟩), rfl, rfl⟩)
        · exact noLoop.elim δ
  refine ⟨?_, ?_⟩
  · rintro (⟨-, k, mate, join, ⟨-, rfl, rfl, rfl⟩, hs', rfl⟩ | ⟨hno, -⟩)
    · rw [one_smul]; exact key
    · exact absurd ⟨rfl, rfl, rfl, rfl⟩ (hno (fun _ => rfl) 1 _ _)
  · rintro rfl
    exact .inl ⟨fun _ => rfl, 1, _, _, ⟨rfl, rfl, rfl, rfl⟩, hs,
      by rw [one_smul]; exact key.symm⟩

/-- With the identity of the trefoil listed in the hole, the entry from a state to itself is the
identity and no other morphism: the seams and joins of the rule are those of the surface. -/
theorem isActEntry_identity_iff {ω : Rˣ} (a : Fin knottedFrame.numCrossings → Bool)
    (x : stateObject R ω knottedFrame a ⟶ stateObject R ω knottedFrame a) :
    IsActEntry IslandExample.code IslandExample.others knottedRegion knottedSeam
      isRegionGluing_knotted knottedRegion knottedSeam isRegionGluing_knotted
      (IdentityRule BesideExample.trefoil) a a x ↔ x = 𝟙 _ :=
  keep_entry_eq_id (fun j => j.elim0) IslandExample.code BesideExample.trefoil
    IslandExample.others knottedRegion knottedSeam isRegionGluing_knotted a x

/-- Between equal states the saddles are none: in every hole, with or without ends, the rule that
lists the picture's identity gives the identity of the whole diagram. -/
theorem isActEntry_saddle_self {ω : Rˣ} {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J) (κ : R) (a)
    (x : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L T) J ν hJ) a) :
    IsActEntry D T J ν hJ J ν hJ (SaddleRule κ) a a x ↔ x = κ • 𝟙 _ := by
  refine (isActEntry_saddle_iff D T J ν hJ κ (fun _ => rfl) x).trans (Iff.of_eq (congrArg (x = ·) ?_))
  refine congrArg (κ • ·) (Eq.trans ?_ DisCob.ofSurface_product)
  exact congrArg DisCob.ofCobordism (Quotient.sound (StateSurfaceTest.saddleSurface_self
    (D.composite (withActive L T) J ν hJ).toCode.1 (D.composite (withActive L T) J ν hJ).toCode.2 a))

/-- In the saddle on the island a hole with four ends and no crossing keeps the identity. -/
theorem isActEntry_saddle_flat {ω : Rˣ} (a : Fin SaddleExample.flatFrame.numCrossings → Bool)
    (x : stateObject R ω SaddleExample.flatFrame a ⟶ stateObject R ω SaddleExample.flatFrame a) :
    IsActEntry SaddleExample.code IslandExample.others SaddleExample.flatRegion
      SaddleExample.flatSeam SaddleExample.isRegionGluing_flat SaddleExample.flatRegion
      SaddleExample.flatSeam SaddleExample.isRegionGluing_flat (SaddleRule 1) a a x ↔ x = 𝟙 _ :=
  (isActEntry_saddle_self SaddleExample.code IslandExample.others SaddleExample.flatRegion
    SaddleExample.flatSeam SaddleExample.isRegionGluing_flat 1 a x).trans (by rw [one_smul])

open IslandExample in
/-- On the island the saddle rule between equal states of the circle is the annulus. -/
theorem isActEntry_saddle_circle {ω : Rˣ} (a : Fin circleFrame.numCrossings → Bool)
    (x : stateObject R ω circleFrame a ⟶ stateObject R ω circleFrame a) :
    IsActEntry IslandExample.code others circleRegion circleSeam isRegionGluing_circle circleRegion
      circleSeam isRegionGluing_circle (SaddleRule 1) a a x ↔ x = 𝟙 _ :=
  (isActEntry_saddle_self IslandExample.code others circleRegion circleSeam isRegionGluing_circle
    1 a x).trans (by rw [one_smul])

/-- Seams that leave a mark at a disoriented crossing in the hole fixed give no surface, so that a
rule that lists only those has no entry there. -/
theorem not_isActEntry_fixed {ω : Rˣ} (a : Fin knottedFrame.numCrossings → Bool)
    (hd : IsDisoriented knottedFrame a ((holeCrossing BesideExample.trefoil
      IslandExample.others).symm (inl ⟨0, Nat.succ_pos 2⟩))) (k : R) (join)
    (x : stateObject R ω knottedFrame a ⟶ stateObject R ω knottedFrame a) :
    ¬ IsActEntry IslandExample.code IslandExample.others knottedRegion knottedSeam
      isRegionGluing_knotted knottedRegion knottedSeam isRegionGluing_knotted
      (fun _ _ k' mate join' => k' = k ∧ mate = id ∧ join' = join) a a x := by
  rintro (⟨-, k', mate, join', ⟨rfl, rfl, rfl⟩, h, -⟩ | ⟨hno, -⟩)
  · have h2 := h.2 (Sum.map (Diagram.PD.markEquiv _ _ _) (Diagram.PD.markEquiv _ _ _)
      (inl (⟨_, hd⟩, true)))
    simp [Diagram.PD.stateMate, actMate, holeMarkOr, markAt, hd] at h2
  · exact hno (fun _ => rfl) k id join ⟨rfl, rfl, rfl⟩

/-- A renumbering that keeps track of which crossings are resolved in the disoriented way has an
entry between corresponding states, and in it each mark is joined by a seam to the mark of the
same kind at the renumbered crossing. -/
theorem isRelabelEntry_seams {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (a : Fin X.numCrossings → Bool)
    (a' : Fin Y.numCrossings → Bool) (haa : ∀ c, a' (e c) = a c)
    (hd : ∀ c, IsDisoriented Y a' (e c) ↔ IsDisoriented X a c) :
    ∀ x : stateObject R ω X a ⟶ stateObject R ω Y a', IsRelabelEntry e r π a a' x →
      ∃ Z : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
          (Y.toCode.1.disorientedSmoothing Y.toCode.2 a'),
        x = (relabelSign e a : R) • DisCob.ofSurface Z ∧
        ∀ c (hc : IsDisoriented X a c) (t : Bool),
          Z.seamOf (inl (X.toCode.1.markEquiv X.toCode.2 a (⟨c, hc⟩, t))) =
            Z.seamOf (inr (Y.toCode.1.markEquiv Y.toCode.2 a' (⟨e c, (hd c).2 hc⟩, t))) := by
  have hl : ∀ c (hc : IsDisoriented X a c) t,
      relabelMate e (a := a) (a' := a') (inl (⟨c, hc⟩, t)) = inr (⟨e c, (hd c).2 hc⟩, t) :=
    fun c hc t => congrArg (fun o => (Option.map inr o).getD _)
      (dif_pos ((hd c).2 hc) : markAt Y a' (e c) t = _)
  rintro x ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩
  swap
  · exact absurd haa hne
  refine ⟨_, rfl, fun c hc t => ?_⟩
  have hm : Diagram.PD.stateMate (relabelMate e (a := a) (a' := a'))
      (inl (X.toCode.1.markEquiv X.toCode.2 a (⟨c, hc⟩, t))) =
      inr (Y.toCode.1.markEquiv Y.toCode.2 a' (⟨e c, (hd c).2 hc⟩, t)) := by
    refine (congrArg (fun m => Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
      (Y.toCode.1.markEquiv Y.toCode.2 a') (relabelMate e m))
      (congrArg inl (Equiv.symm_apply_apply _ _))).trans ?_
    exact congrArg (Sum.map _ _) (hl c hc t)
  rw [← hm]
  show hs.seamOf _ = hs.seamOf _
  refine ((hs.seamOf_eq_iff _ _).2 ?_).symm
  rcases (hs.seamOf_eq_iff _ _).1 rfl with h | h
  · exact .inr (congrArg _ h)
  · exact .inl ((congrArg _ h).trans (hs.1 _))

/-- Exchanging the crossings of the Hopf link and turning them accordingly is an isomorphism of
diagrams; exchanging them without turning them is none. -/
theorem isRelabelling_hopf :
    (hopfLink true).IsRelabelling (hopfLink true)
      (Equiv.swap (0 : Fin 2) (1 : Fin 2)) ![3, 1] (Equiv.refl _) := by
  unfold OrientedTangleDiagram.IsRelabelling; decide +kernel

/-- Bijections that are no isomorphism of the two diagrams have no entries: so it is for turning
each crossing of the trefoil by a quarter, which exchanges the upper and the lower strands. -/
theorem not_isRelabelEntry_turned {ω : Rˣ}
    (a a' : Fin BesideExample.trefoil.numCrossings → Bool)
    (x : stateObject R ω BesideExample.trefoil a ⟶ stateObject R ω BesideExample.trefoil a') :
    ¬ IsRelabelEntry (X := BesideExample.trefoil) (Y := BesideExample.trefoil)
      (Equiv.refl _) (fun _ => 1) (Equiv.refl _) a a' x := by
  rintro ⟨⟨-, h, -⟩, -⟩
  revert h
  decide +kernel

/-- Exchanging the first and the last crossing of the trefoil is three switches of neighbours, so
it negates the states that resolve an odd number of the three pairs in the disoriented way: all
but those with at most one disoriented crossing. -/
theorem relabelSign_trefoil (a : Fin BesideExample.trefoil.numCrossings → Bool) :
    relabelSign (X := BesideExample.trefoil) (Y := BesideExample.trefoil)
      (Equiv.swap (0 : Fin 3) (2 : Fin 3)) a =
      if 2 ≤ (Finset.univ.filter fun c => IsDisoriented BesideExample.trefoil a c).card then -1
        else 1 := by
  have key : ∀ b : Fin BesideExample.trefoil.numCrossings → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun p : Fin BesideExample.trefoil.numCrossings × _ =>
        decide (IsDisoriented BesideExample.trefoil b p.1) = true ∧
          decide (IsDisoriented BesideExample.trefoil b p.2) = true ∧ p.1 < p.2 ∧
            Equiv.swap (0 : Fin 3) (2 : Fin 3) p.2 < Equiv.swap (0 : Fin 3) (2 : Fin 3) p.1).card =
      if 2 ≤ (Finset.univ.filter fun c => IsDisoriented BesideExample.trefoil b c).card then -1
        else 1 := by decide +kernel
  refine Eq.trans ?_ (key a)
  unfold relabelSign cubeInvSign cubeInv
  rw [← Set.ncard_coe_finset]
  congr 2
  ext p
  simp
  exact fun _ _ _ => Iff.rfl

/-- Exchanging the crossings of the Hopf link has an entry at every state, minus a surface where
both are resolved in the disoriented way and plus one elsewhere, whose seams run from each
crossing to the other. -/
theorem isRelabelEntry_hopf_seams {ω : Rˣ} (a : Fin (hopfLink true).numCrossings → Bool) :
    let e : Fin (hopfLink true).numCrossings ≃ Fin (hopfLink true).numCrossings :=
      Equiv.swap (0 : Fin 2) (1 : Fin 2)
    (∃ x : stateObject R ω (hopfLink true) a ⟶ stateObject R ω (hopfLink true) (a ∘ e.symm),
      IsRelabelEntry (X := hopfLink true) (Y := hopfLink true) e ![3, 1] (Equiv.refl _) a
        (a ∘ e.symm) x) ∧
    ∀ x : stateObject R ω (hopfLink true) a ⟶ stateObject R ω (hopfLink true) (a ∘ e.symm),
      IsRelabelEntry (X := hopfLink true) (Y := hopfLink true) e ![3, 1] (Equiv.refl _) a
        (a ∘ e.symm) x →
      ∃ Z : DisorientedSurface
          ((hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 a)
          ((hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 (a ∘ e.symm)),
        x = (if ∀ c, IsDisoriented (hopfLink true) a c then (-1 : R) else 1) •
          DisCob.ofSurface Z ∧
        ∀ c (hc : IsDisoriented (hopfLink true) a c) (t : Bool),
          ∃ hc' : IsDisoriented (hopfLink true) (a ∘ e.symm) (e c),
            Z.seamOf (inl ((hopfLink true).toCode.1.markEquiv _ a (⟨c, hc⟩, t))) =
              Z.seamOf (inr ((hopfLink true).toCode.1.markEquiv _ (a ∘ e.symm)
                (⟨e c, hc'⟩, t))) := by
  intro e
  have same : ∀ (b b' : Fin (hopfLink true).numCrossings → Bool)
      (c c' : Fin (hopfLink true).numCrossings), b' c' = b c →
        (IsDisoriented (hopfLink true) b' c' ↔ IsDisoriented (hopfLink true) b c) := by
    decide +kernel
  have haa : ∀ c, (a ∘ e.symm) (e c) = a c := fun c => congrArg a (e.symm_apply_apply c)
  have hd := fun c => same a (a ∘ e.symm) c (e c) (haa c)
  have h₂ := isRelabelEntry_seams (R := R) (ω := ω) e ![3, 1] (Equiv.refl _) a
    (a ∘ e.symm) haa hd
  refine ⟨(existsUnique_isRelabelEntry isRelabelling_hopf a (a ∘ e.symm)).exists,
    fun x hx => ?_⟩
  obtain ⟨Z, hZ, hseam⟩ := h₂ x hx
  refine ⟨Z, hZ.trans ?_, fun c hc t => ⟨(hd c).2 hc, hseam c hc t⟩⟩
  refine congrArg (· • _) ?_
  rw [(relabelSign_hopf a).1]
  split_ifs <;> simp

/-- If the joins connect all `n + 1` circles of two diagrams without crossings, the surface with
these joins has one region, without dots, and Euler characteristic `1 - n`. -/
theorem stateSurface_connected {X Y : OrientedTangleDiagram []}
    [IsEmpty (Fin X.numCrossings)] [IsEmpty (Fin Y.numCrossings)]
    {a : X.toCode.1.State} {a' : Y.toCode.1.State}
    {mate : RecordMark X a ⊕ RecordMark Y a' → RecordMark X a ⊕ RecordMark Y a'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    (join : CodePoint X.toCode ⊕ CodePoint Y.toCode →
      CodePoint X.toCode ⊕ CodePoint Y.toCode → Prop) (n : ℕ)
    (hn : Fintype.card (X.toCode.1.UnmarkedCircle X.toCode.2 a) +
      Fintype.card (Y.toCode.1.UnmarkedCircle Y.toCode.2 a') = n + 1)
    (hconn : ∀ C C' : X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕
        Y.toCode.1.UnmarkedCircle Y.toCode.2 a', (Diagram.PD.stateSurface h join).regionOf
        (C.elim inl fun x => inr (inl x)) =
      (Diagram.PD.stateSurface h join).regionOf (C'.elim inl fun x => inr (inl x))) :
    Subsingleton (Diagram.PD.stateSurface h join).Region ∧
      (Diagram.PD.stateSurface h join).eulerChar = 1 - (n : ℤ) ∧
      ∀ r, (Diagram.PD.stateSurface h join).dots r = 0 := by
  let S := X.toCode.1.disorientedSmoothing X.toCode.2 a
  let T := Y.toCode.1.disorientedSmoothing Y.toCode.2 a'
  set Z := Diagram.PD.stateSurface h join
  have noMk : IsEmpty (EndMark S T) := ⟨fun m => by
    rcases m with (x | x) | (x | x)
    all_goals first
      | exact (IsEmpty.false (α := Fin X.numCrossings) x.1).elim
      | exact (IsEmpty.false (α := Fin Y.numCrossings) x.1).elim⟩
  have noSeam : IsEmpty Z.Seam := ⟨fun z => noMk.false z.1⟩
  obtain ⟨C⟩ : Nonempty (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕
      Y.toCode.1.UnmarkedCircle Y.toCode.2 a') :=
    Fintype.card_pos_iff.1 (by rw [Fintype.card_sum, hn]; omega)
  let r : Z.Region := Z.regionOf (C.elim inl fun x => inr (inl x))
  have hr : ∀ g, g = r := Quot.ind fun p => by
    rcases p with p | p | ⟨z, b⟩
    · exact hconn (inl p) C
    · exact hconn (inr p) C
    · exact (noSeam.false z).elim
  have hsub : Subsingleton Z.Region := ⟨fun p q => (hr p).trans (hr q).symm⟩
  have hcurve : Nat.card (Z.BoundaryCurve r) = n + 1 := by
    let e : Z.BoundaryCurve r ≃ S.Circle ⊕ T.Circle :=
      { toFun := Quot.lift (fun p => p.1.elim inl (Sum.elim inr fun z => noSeam.elim z.1))
          fun p q hpq => by
            rcases hpq with ⟨x, -, -⟩ | ⟨x, -, -⟩
            · exact (noMk.false (inl (inl x.1))).elim
            · exact (noMk.false (inr (inl x.1))).elim
        invFun := fun x => Quot.mk _ ⟨x.elim inl fun y => inr (inl y), hr _⟩
        left_inv := Quot.ind fun p => by
          rcases p with ⟨p | p | ⟨z, b⟩, hp⟩
          · rfl
          · rfl
          · exact (noSeam.false z).elim
        right_inv := fun x => by rcases x with x | x <;> rfl }
    exact (Nat.card_congr (e.trans (Equiv.refl (X.toCode.1.UnmarkedCircle X.toCode.2 a ⊕
      Y.toCode.1.UnmarkedCircle Y.toCode.2 a')))).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_sum.trans hn))
  refine ⟨hsub, ?_, fun _ => rfl⟩
  have : IsEmpty {m : EndMark S T // m.isEntry = true} := ⟨fun m => noMk.false m.1⟩
  rw [DisorientedSurface.eulerChar, finsum_eq_single _ r fun q hq => absurd (hr q) hq,
    Nat.card_of_isEmpty]
  show (2 : ℤ) - (Nat.card (Z.BoundaryCurve r) : ℤ) - 0 = 1 - (n : ℤ)
  rw [hcurve]
  push_cast; ring

/-- Without crossings the circles of the smoothing are the closed curves of the diagram. -/
theorem card_unmarkedCircle {X : OrientedTangleDiagram []} [IsEmpty (Fin X.numCrossings)]
    (a : X.toCode.1.State) :
    Fintype.card (X.toCode.1.UnmarkedCircle X.toCode.2 a) = X.toCode.1.loops := by
  refine ((Fintype.card_congr (Equiv.ofBijective (fun l => (⟨X.toCode.1.loopCircle a l, fun d _ =>
    X.toCode.1.dartCircle_ne_loopCircle a d l⟩ : X.toCode.1.UnmarkedCircle X.toCode.2 a))
    ⟨fun l l' h => Sum.inr_injective (congrArg Subtype.val h), fun C => ?_⟩)).symm.trans
    (Fintype.card_fin _))
  rcases X.toCode.1.exists_eq_dartCircle_or_eq_loopCircle a C.1 with ⟨y, -⟩ | ⟨l, hl⟩
  · exact (IsEmpty.false (α := Fin X.numCrossings) y.1).elim
  · exact ⟨l, Subtype.ext hl.symm⟩

open SaddleExample in
/-- The saddle from one circle to two has a map, and all entries of every such map are pairs of
pants: one region without dots, of Euler characteristic minus one. -/
theorem isMorseMap_saddle {ω : Rˣ} :
    (∃ φ : recordComplex R ω flatFrame ⟶ recordComplex R ω turnbackFrame, IsMorseMap φ) ∧
    ∀ φ : recordComplex R ω flatFrame ⟶ recordComplex R ω turnbackFrame, IsMorseMap φ →
      ∀ a a', ∃ Z : DisorientedSurface
          (flatFrame.toCode.1.disorientedSmoothing flatFrame.toCode.2 a)
          (turnbackFrame.toCode.1.disorientedSmoothing turnbackFrame.toCode.2 a'),
        chainEntry φ a a' = DisCob.ofSurface Z ∧ Subsingleton Z.Region ∧ Z.eulerChar = -1 ∧
          ∀ r, Z.dots r = 0 := by
  refine ⟨exists_isMorseMap_of_noCrossings rfl rfl (.saddle true), fun φ hφ a a' => ?_⟩
  obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, hs, hx⟩ | ⟨hno, -⟩ := hφ.2 a a'
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)
  rw [one_smul] at hx
  have hk : ∀ (L : OrientedTangleDiagram [true, false, true, false]), L.arcs.loops = 0 →
      ∀ (ν : Fin (Fintype.card (code.SeamLoop (withActive L IslandExample.others))) ≃
        code.SeamLoop (withActive L IslandExample.others)) (l), ∃ δ,
          code.loopKind (withActive L IslandExample.others) ν l = inr δ := by
    intro L hL ν l
    rcases code.loopKind (withActive L IslandExample.others) ν l with (l' | ⟨j, l'⟩) | δ
    · exact l'.elim0
    · cases j using Fin.cases with
      | zero => exact (Fin.cast hL l').elim0
      | succ j => exact j.elim0
    · exact ⟨δ, rfl⟩
  set Z := Diagram.PD.stateSurface hs (ActJoin code IslandExample.others flatRegion flatSeam
    isRegionGluing_flat turnbackRegion turnbackSeam isRegionGluing_turnback fun _ _ => False)
  obtain ⟨h1, h2⟩ := card_seamLoop
  have e1 : flatFrame.toCode.1.loops = 1 :=
    (Fintype.card_fin _).symm.trans ((Fintype.card_congr
      (code.loopKind (withActive flat IslandExample.others) flatSeam)).trans
      (by rw [Fintype.card_sum, h1]; decide +kernel))
  have e2 : turnbackFrame.toCode.1.loops = 2 :=
    (Fintype.card_fin _).symm.trans ((Fintype.card_congr
      (code.loopKind (withActive turnback IslandExample.others) turnbackSeam)).trans
      (by rw [Fintype.card_sum, h2]; decide +kernel))
  have count : Fintype.card (flatFrame.toCode.1.UnmarkedCircle flatFrame.toCode.2 a) +
      Fintype.card (turnbackFrame.toCode.1.UnmarkedCircle turnbackFrame.toCode.2 a') = 2 + 1 := by
    rw [card_unmarkedCircle, card_unmarkedCircle, e1, e2]
  have hC₀ : Subsingleton (flatFrame.toCode.1.UnmarkedCircle flatFrame.toCode.2 a) :=
    Fintype.card_le_one_iff_subsingleton.1 ((card_unmarkedCircle _).trans e1).le
  obtain ⟨h₁, h₂, h₃⟩ := stateSurface_connected hs _ 2 count (fun C C' => by
    have key : ∀ C, ∃ C₀ : flatFrame.toCode.1.UnmarkedCircle flatFrame.toCode.2 a,
        Z.regionOf (Sum.elim inl (fun x => inr (inl x)) C) = Z.regionOf (inl C₀) := by
      rintro (C | C)
      · exact ⟨C, rfl⟩
      · rcases turnbackFrame.toCode.1.exists_eq_dartCircle_or_eq_loopCircle a' C.1 with
          ⟨y, -⟩ | ⟨l, hl⟩
        · exact (IsEmpty.false (α := Fin turnbackFrame.numCrossings) y.1).elim
        · obtain ⟨δ, hδ⟩ := hk turnback rfl turnbackSeam l
          obtain ⟨z, hz⟩ := exists_turnbackPoint δ
          obtain ⟨δ₀, hδ₀⟩ := exists_flatLoop z
          let l₀ := (code.loopKind (withActive flat IslandExample.others) flatSeam).symm
            (inr δ₀)
          refine ⟨⟨flatFrame.toCode.1.loopCircle a l₀, fun d _ =>
            flatFrame.toCode.1.dartCircle_ne_loopCircle a d l₀⟩, ?_⟩
          exact (Quot.sound (.inr ⟨inl (inl ⟨_, _⟩), inr (inl C),
            ⟨inl (inr l₀), inr (inr l),
            .inl ⟨_, _, z, rfl, rfl, ⟨δ₀, Equiv.apply_symm_apply _ _, hδ₀⟩,
              ⟨δ, hδ, hz⟩⟩,
            .inl rfl, .inr hl.symm⟩, rfl, rfl⟩)).symm
    obtain ⟨A, hA⟩ := key C
    obtain ⟨B, hB⟩ := key C'
    rw [hA, hB, hC₀.elim A B])
  exact ⟨Z, hx, h₁, by rw [h₂]; norm_num, h₃⟩

open IslandExample in
/-- The death of a circle on the island has a map, and its entries are discs: one region without
dots, of Euler characteristic one; so is every entry of a birth there. -/
theorem isMorseMap_death {ω : Rˣ} :
    (∃ φ : recordComplex R ω circleFrame ⟶ recordComplex R ω frame,
      IsMorseMap (D := IslandExample.code) (T := others) (L := IslandExample.circle)
        (L' := IslandExample.empty) (J := circleRegion) (ν := circleSeam)
        (hJ := isRegionGluing_circle) (J' := region) (ν' := seam) (hJ' := isRegionGluing) φ) ∧
    (∀ φ : recordComplex R ω circleFrame ⟶ recordComplex R ω frame,
      IsMorseMap (D := IslandExample.code) (T := others) (L := IslandExample.circle)
        (L' := IslandExample.empty) (J := circleRegion) (ν := circleSeam)
        (hJ := isRegionGluing_circle) (J' := region) (ν' := seam) (hJ' := isRegionGluing) φ →
      ∀ a a', ∃ Z : DisorientedSurface
          (circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a)
          (frame.toCode.1.disorientedSmoothing frame.toCode.2 a'),
        chainEntry φ a a' = DisCob.ofSurface Z ∧ Subsingleton Z.Region ∧ Z.eulerChar = 1 ∧
          ∀ r, Z.dots r = 0) ∧
    ∀ φ : recordComplex R ω frame ⟶ recordComplex R ω circleFrame,
      IsMorseMap (D := IslandExample.code) (T := others) (L := IslandExample.empty)
        (L' := IslandExample.circle) (J := region) (ν := seam) (hJ := isRegionGluing)
        (J' := circleRegion) (ν' := circleSeam) (hJ' := isRegionGluing_circle) φ →
      ∀ a a', ∃ Z : DisorientedSurface (frame.toCode.1.disorientedSmoothing frame.toCode.2 a)
          (circleFrame.toCode.1.disorientedSmoothing circleFrame.toCode.2 a'),
        chainEntry φ a a' = DisCob.ofSurface Z ∧ Subsingleton Z.Region ∧ Z.eulerChar = 1 ∧
          ∀ r, Z.dots r = 0 := by
  refine ⟨exists_isMorseMap_of_noCrossings rfl rfl (.death true), fun φ hφ a a' => ?_,
    fun φ hφ a a' => ?_⟩
  all_goals
    obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, hs, hx⟩ | ⟨hno, -⟩ := hφ.2 a a'
    swap
    · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)
  all_goals rw [one_smul] at hx
  · obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.1 (card_circle_circle a)
    have := Fintype.card_eq_zero_iff.1 (card_circle a')
    have count : Fintype.card (circleFrame.toCode.1.UnmarkedCircle circleFrame.toCode.2 a) +
        Fintype.card (frame.toCode.1.UnmarkedCircle frame.toCode.2 a') = 0 + 1 := by
      rw [card_circle_circle, card_circle]
    obtain ⟨h₁, h₂, h₃⟩ := stateSurface_connected hs _ 0 count (by
      rintro (A | A) (B | B)
      · rw [hC A, hC B]
      all_goals first
        | exact (this.false A).elim
        | exact (this.false B).elim)
    exact ⟨_, hx, h₁, by rw [h₂]; norm_num, h₃⟩
  · obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.1 (card_circle_circle a')
    have := Fintype.card_eq_zero_iff.1 (card_circle a)
    have count : Fintype.card (frame.toCode.1.UnmarkedCircle frame.toCode.2 a) +
        Fintype.card (circleFrame.toCode.1.UnmarkedCircle circleFrame.toCode.2 a') = 0 + 1 := by
      rw [card_circle_circle, card_circle]
    obtain ⟨h₁, h₂, h₃⟩ := stateSurface_connected hs _ 0 count (by
      rintro (A | A) (B | B)
      on_goal 4 => rw [hC A, hC B]
      all_goals first
        | exact (this.false A).elim
        | exact (this.false B).elim)
    exact ⟨_, hx, h₁, by rw [h₂]; norm_num, h₃⟩

open IslandExample in
/-- In an empty hole of the island the rule gives the identity, with coefficient one. -/
theorem morse_entry_island {ω : Rˣ} (a : frame.toCode.1.State)
    (x : stateObject R ω frame a ⟶ stateObject R ω frame a)
    (hx : IsActEntry IslandExample.code others region seam isRegionGluing region seam isRegionGluing
      MorseAllowed a a x) : x = 𝟙 _ := by
  obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, hs, rfl⟩ | ⟨hno, -⟩ := hx
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (fun z => z.1.elim0) 1 id fun _ _ => False)
  rw [one_smul]
  have hl : ∀ l : Fin frame.toCode.1.loops, False := fun l =>
    (Fintype.card_eq_zero_iff.1 ((card_unmarkedCircle (X := frame) a).symm.trans (card_circle a) |>
      (Fintype.card_fin _).trans)).false l
  refine ofSurface_eq_id frame hs _ fun p q => ⟨?_, fun ⟨l, _, _⟩ => (hl l).elim⟩
  rintro (⟨u, v, z, rfl, rfl, -, -⟩ | ⟨y, rfl, rfl⟩ | ⟨_, _, h, -, -⟩)
  · rcases u with ⟨c, -⟩ | l
    · exact (IsEmpty.false (α := Fin frame.numCrossings) c).elim
    · exact (hl l).elim
  · rcases outsidePoint IslandExample.code others region seam isRegionGluing y with ⟨c, -⟩ | l
    · exact (IsEmpty.false (α := Fin frame.numCrossings) c).elim
    · exact (hl l).elim
  · exact h.elim

/-- Keeping all names gives the identity, whatever the crossings: for a diagram with the trivial
renumbering every entry between equal states is the product. -/
theorem isRelabelEntry_keep_iff {ω : Rˣ} (X : OrientedTangleDiagram [])
    (a : Fin X.numCrossings → Bool) (x : stateObject R ω X a ⟶ stateObject R ω X a) :
    IsRelabelEntry (Equiv.refl _) (fun _ => 0) (Equiv.refl _) a a x ↔ x = 𝟙 _ := by
  have hmate : relabelMate (X := X) (Y := X) (Equiv.refl _) (a := a) (a' := a) =
      X.toCode.1.saddleMate X.toCode.2 a a := by
    funext m
    rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩ <;>
      simp only [relabelMate, Diagram.PD.saddleMate, Equiv.refl_symm] <;>
      unfold markAt <;> split_ifs with h' <;>
      first
        | rfl
        | exact absurd hc h'
  have hjoin : RelabelJoin (X := X) (Y := X) (Equiv.refl _) (fun _ => 0) (Equiv.refl _) =
      fun p q => ∃ u : CodePoint X.toCode, p = inl u ∧ q = inr u := by
    funext p q
    refine propext ⟨?_, ?_⟩ <;> rintro ⟨u, rfl, rfl⟩ <;> refine ⟨u, rfl, ?_⟩ <;>
      rcases u with ⟨c, i⟩ | l
    all_goals first
      | rfl
      | (simp [TangleDiagram.relabel, OrientedTangleDiagram.dartOf]; rfl)
  have hk : relabelSign (X := X) (Y := X) (Equiv.refl _) a = 1 := by
    have he : cubeInvSign inferInstance
        (LinearOrder.lift' (Equiv.refl (Fin X.numCrossings)) (Equiv.refl _).injective)
        (fun c => decide (IsDisoriented X a c)) = 1 := by
      simp only [cubeInvSign, cubeInv]
      refine (congrArg ((-1 : ℤ) ^ ·) ((congrArg Set.ncard (Set.eq_empty_of_forall_notMem
        fun p h => ?_)).trans (Set.ncard_empty _))).trans (pow_zero _)
      obtain ⟨-, -, h₁, h₂⟩ := h
      exact lt_asymm h₁ h₂
    exact he
  have hsame := StateSurfaceTest.saddleSurface_self X.toCode.1 X.toCode.2 a
  have hone : ∀ hs, (DisCob.ofSurface (Diagram.PD.stateSurface
      (mate := relabelMate (X := X) (Y := X) (Equiv.refl _) (a := a) (a' := a)) hs
      (RelabelJoin (X := X) (Y := X) (Equiv.refl _) (fun _ => 0) (Equiv.refl _))) :
      stateObject R ω X a ⟶ stateObject R ω X a) = 𝟙 _ := by
    intro hs
    refine Eq.trans ?_ DisCob.ofSurface_product
    refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
    revert hs
    rw [hmate, hjoin]
    exact fun _ => hsame
  constructor
  · rintro ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩
    · rw [hk, Int.cast_one, one_smul]
      exact hone hs
    · exact absurd (fun _ => rfl) hne
  · rintro rfl
    refine ⟨isRelabelling_refl X, .inl ⟨fun _ => rfl, hmate.symm ▸
      X.toCode.1.isSeamPairing_saddleMate X.toCode.2 a a, ?_⟩⟩
    rw [hk, Int.cast_one, one_smul, hone]

/-- A renumbering carries each crossing and each of its darts, turned as it says, to the new ones:
the region of the surface at an old piece is the region at the new piece through the renamed
dart. -/
theorem isRelabelEntry_regions {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) {a a'} (haa : ∀ c, a' (e c) = a c)
    (x : stateObject R ω X a ⟶ stateObject R ω Y a') (hx : IsRelabelEntry e r π a a' x) :
    ∃ S : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
        (Y.toCode.1.disorientedSmoothing Y.toCode.2 a'),
      x = (relabelSign e a : R) • DisCob.ofSurface S ∧
      ∀ c i u v, X.toCode.1.LiesOnPiece X.toCode.2 a (inl (c, i)) u →
        Y.toCode.1.LiesOnPiece Y.toCode.2 a' (inl (e c, i + (id (r c) : ZMod 4))) v →
        S.regionOf (endPiece S.seamOf (inl u)) = S.regionOf (endPiece S.seamOf (inr v)) := by
  obtain ⟨-, ⟨-, h, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd haa hne
  refine ⟨_, rfl, fun c i u v hu hv => ?_⟩
  have he : OrientedTangleDiagram.dartOf (TangleDiagram.relabel e r (inr ⟨c, i⟩)) =
      (e c, i + (id (r c) : ZMod 4)) := by
    rfl
  exact Quot.sound (.inr ⟨inl u, inr v,
    ⟨_, _, ⟨inl (c, i), rfl, rfl⟩, .inl hu, .inr hv⟩, rfl, rfl⟩)

section composite

/-- Renumberings compose: the entries of two of them and of their composite have coefficients of
which the last is the product of the others. -/
theorem isRelabelEntry_trans_sign {ω : Rˣ} {X Y Z : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (f : Fin Y.numCrossings ≃ Fin Z.numCrossings)
    (r' : Fin Y.numCrossings → Fin 4) (π' : Fin Y.arcs.loops ≃ Fin Z.arcs.loops)
    (r'' : Fin X.numCrossings → Fin 4) (π'' : Fin X.arcs.loops ≃ Fin Z.arcs.loops)
    {a a' a''} (haa : ∀ c, a' (e c) = a c) (haa' : ∀ c, a'' (f c) = a' c)
    {x : stateObject R ω X a ⟶ stateObject R ω Y a'}
    {y : stateObject R ω Y a' ⟶ stateObject R ω Z a''}
    {z : stateObject R ω X a ⟶ stateObject R ω Z a''}
    (hx : IsRelabelEntry e r π a a' x) (hy : IsRelabelEntry f r' π' a' a'' y)
    (hz : IsRelabelEntry (e.trans f) r'' π'' a a'' z) :
    ∃ (k l : R) (S : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
        (Y.toCode.1.disorientedSmoothing Y.toCode.2 a'))
      (S' : DisorientedSurface (Y.toCode.1.disorientedSmoothing Y.toCode.2 a')
        (Z.toCode.1.disorientedSmoothing Z.toCode.2 a''))
      (S'' : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
        (Z.toCode.1.disorientedSmoothing Z.toCode.2 a'')),
      k = relabelSign e a ∧ l = relabelSign f a' ∧
        x = k • DisCob.ofSurface S ∧ y = l • DisCob.ofSurface S' ∧
          z = (k * l) • DisCob.ofSurface S'' := by
  obtain ⟨h, ⟨-, -, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd haa hne
  obtain ⟨h', ⟨-, -, rfl⟩ | ⟨hne, -⟩⟩ := hy
  swap
  · exact absurd haa' hne
  obtain ⟨-, ⟨-, -, rfl⟩ | ⟨hne, -⟩⟩ := hz
  swap
  · exact absurd (fun c => (haa' (e c)).trans (haa c)) hne
  exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, congrArg (fun k : R => k • DisCob.ofSurface _)
    (by rw [relabelSign_trans e f a a' fun c => isDisoriented_relabel h (haa c), Int.cast_mul])⟩

/-- A renumbering preserves the heights of the states: only between states of one height can it
have an entry that is not zero. -/
theorem isRelabelEntry_height {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} {a a'}
    {x : stateObject R ω X a ⟶ stateObject R ω Y a'} (hx : IsRelabelEntry e r π a a' x)
    (hne : x ≠ 0) :
    Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a := by
  obtain ⟨h, ⟨haa, -, -⟩ | ⟨-, hx0⟩⟩ := hx
  swap
  · exact absurd hx0 hne
  refine (Fintype.sum_equiv e _ _ fun c => ?_).symm
  have hd : (a' (e c) ≠ Y.toCode.1.orientedState Y.toCode.2 (e c)) ↔
      (a c ≠ X.toCode.1.orientedState X.toCode.2 c) := isDisoriented_relabel h (haa c)
  rw [haa c] at hd
  have ho : ∀ u v w : Bool, (u ≠ v ↔ u ≠ w) → v = w := by decide
  have hs := ho _ _ _ hd
  have hsign := decide_eq_decide.1 (((Y.toCode.1.orientedState_eq_decide_sign Y.toCode.2
    (e c)).symm.trans hs).trans (X.toCode.1.orientedState_eq_decide_sign X.toCode.2 c))
  rw [haa c]
  refine congrArg (fun i : ℤ => (if a c then (1 : ℤ) else 0) - i) ?_
  rcases X.toCode.1.sign_eq_one_or X.toCode.2 c with h₁ | h₁ <;>
    rcases Y.toCode.1.sign_eq_one_or Y.toCode.2 (e c) with h₂ | h₂ <;>
    simp_all

/-- Moving each crossing of the trefoil to the next is an isomorphism of diagrams. -/
theorem isRelabelling_trefoil :
    BesideExample.trefoil.IsRelabelling BesideExample.trefoil (finRotate 3) (fun _ => 0)
      (Equiv.refl _) := by
  unfold OrientedTangleDiagram.IsRelabelling; decide +kernel

/-- Moving each crossing of the trefoil to the next is two switches: where all three are resolved
in the disoriented way the coefficient is one again, and it is minus one exactly where the last and
one of the others are. -/
theorem isRelabelEntry_trefoil {ω : Rˣ} (a a' : Fin BesideExample.trefoil.numCrossings → Bool)
    (haa : ∀ c, a' (finRotate 3 c) = a c)
    (x : stateObject R ω BesideExample.trefoil a ⟶ stateObject R ω BesideExample.trefoil a')
    (hx : IsRelabelEntry (X := BesideExample.trefoil) (Y := BesideExample.trefoil) (finRotate 3)
      (fun _ => 0) (Equiv.refl _) a a' x) :
    ∃ S : DisorientedSurface
        (BesideExample.trefoil.toCode.1.disorientedSmoothing BesideExample.trefoil.toCode.2 a)
        (BesideExample.trefoil.toCode.1.disorientedSmoothing BesideExample.trefoil.toCode.2 a'),
      ((∀ c, IsDisoriented BesideExample.trefoil a c) → x = DisCob.ofSurface S) ∧
      ((IsDisoriented BesideExample.trefoil a ⟨2, by decide⟩ ∧
          (IsDisoriented BesideExample.trefoil a ⟨0, by decide⟩ ↔
            ¬ IsDisoriented BesideExample.trefoil a ⟨1, by decide⟩)) →
        x = -DisCob.ofSurface S) := by
  have key : ∀ b : Fin BesideExample.trefoil.numCrossings → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun p : Fin BesideExample.trefoil.numCrossings × _ =>
        decide (IsDisoriented BesideExample.trefoil b p.1) = true ∧
          decide (IsDisoriented BesideExample.trefoil b p.2) = true ∧ p.1 < p.2 ∧
            finRotate 3 p.2 < finRotate 3 p.1).card =
      if IsDisoriented BesideExample.trefoil b ⟨2, by decide⟩ ∧
          (IsDisoriented BesideExample.trefoil b ⟨0, by decide⟩ ↔
            ¬ IsDisoriented BesideExample.trefoil b ⟨1, by decide⟩) then -1 else 1 := by
    decide +kernel
  have hσ : relabelSign (X := BesideExample.trefoil) (Y := BesideExample.trefoil) (finRotate 3) a =
      if IsDisoriented BesideExample.trefoil a ⟨2, by decide⟩ ∧
          (IsDisoriented BesideExample.trefoil a ⟨0, by decide⟩ ↔
            ¬ IsDisoriented BesideExample.trefoil a ⟨1, by decide⟩) then -1 else 1 := by
    refine Eq.trans ?_ (key a)
    unfold relabelSign cubeInvSign cubeInv
    rw [← Set.ncard_coe_finset]
    congr 2
    ext p
    simp
    exact fun _ _ _ => Iff.rfl
  obtain ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩ := hx
  swap
  · exact absurd haa hne
  refine ⟨Diagram.PD.stateSurface hs (RelabelJoin (X := BesideExample.trefoil)
    (Y := BesideExample.trefoil) (finRotate 3) (fun _ => 0) (Equiv.refl _)), fun hall => ?_,
    fun h => ?_⟩
  · rw [hσ, if_neg fun h => h.2.1 (hall _) (hall _), Int.cast_one, one_smul]
  · rw [hσ, if_pos h, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- The trefoil moved on by one crossing has an entry between corresponding states. -/
theorem exists_isRelabelEntry_trefoil {ω : Rˣ}
    (a : Fin BesideExample.trefoil.numCrossings → Bool) :
    ∃! x : stateObject R ω BesideExample.trefoil a ⟶
        stateObject R ω BesideExample.trefoil (a ∘ (finRotate 3).symm),
      IsRelabelEntry (X := BesideExample.trefoil) (Y := BesideExample.trefoil) (finRotate 3)
        (fun _ => 0) (Equiv.refl _) a (a ∘ (finRotate 3).symm) x :=
  existsUnique_isRelabelEntry isRelabelling_trefoil a _

end composite

section beside

set_option backward.isDefEq.respectTransparency false

open BarNatan.OrientedTangleDiagram (circles)

variable {ω : Rˣ}

/-- Beside crossings a birth, a death or a saddle does nothing to them: between states that differ
at one of them the entry is zero, and between states that agree it is, in every height, a surface
with coefficient one and without dots in which each mark outside goes straight up by a seam and the
pieces through each dart outside bound the same region. -/
theorem isMorseMap_outside {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
    {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J')
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')} (hφ : IsMorseMap φ) (a a') :
    (¬ AgreesOutside L L' T a a' → chainEntry φ a a' = 0) ∧
    (AgreesOutside L L' T a a' →
      let X := D.composite (withActive L T) J ν hJ
      let Y := D.composite (withActive L' T) J' ν' hJ'
      ∃ Z : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 a)
          (Y.toCode.1.disorientedSmoothing Y.toCode.2 a'),
        chainEntry φ a a' = DisCob.ofSurface Z ∧ (∀ g, Z.dots g = 0) ∧
        (∀ y (hc : IsDisoriented X a ((holeCrossing L T).symm (inr y)))
            (hc' : IsDisoriented Y a' ((holeCrossing L' T).symm (inr y))) (t : Bool),
          Z.seamOf (inl (X.toCode.1.markEquiv X.toCode.2 a (⟨_, hc⟩, t))) =
            Z.seamOf (inr (Y.toCode.1.markEquiv Y.toCode.2 a' (⟨_, hc'⟩, t)))) ∧
        ∀ j c i u v,
          X.toCode.1.LiesOnPiece X.toCode.2 a
            (inl ((holeCrossing L T).symm (inr ⟨j, c⟩), i)) u →
          Y.toCode.1.LiesOnPiece Y.toCode.2 a'
            (inl ((holeCrossing L' T).symm (inr ⟨j, c⟩), i)) v →
          Z.regionOf (endPiece Z.seamOf (inl u)) = Z.regionOf (endPiece Z.seamOf (inr v))) := by
  refine ⟨fun hn => ?_, fun hag => ?_⟩
  · rcases hφ.2 a a' with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hn
    · exact h
  intro X Y
  obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, hs, hx⟩ | ⟨hno, -⟩ := hφ.2 a a'
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno hag 1 id fun _ _ => False)
  rw [one_smul] at hx
  refine ⟨_, hx, fun _ => rfl, fun y hc hc' t => ?_, fun j c i u v hu hv => ?_⟩
  · have hm : actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a') (inl (⟨_, hc⟩, t)) =
        inr (⟨_, hc'⟩, t) := by
      simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inr]
      unfold markAt
      rw [dif_pos hc']
      rfl
    have hm' : Diagram.PD.stateMate (actMate D T J ν hJ J' ν' hJ' id (a := a) (a' := a'))
        (inl (X.toCode.1.markEquiv X.toCode.2 a (⟨_, hc⟩, t))) =
        inr (Y.toCode.1.markEquiv Y.toCode.2 a' (⟨_, hc'⟩, t)) := by
      refine (congrArg (fun z => Sum.map (X.toCode.1.markEquiv X.toCode.2 a)
        (Y.toCode.1.markEquiv Y.toCode.2 a') (actMate D T J ν hJ J' ν' hJ' id z))
        (congrArg inl (Equiv.symm_apply_apply _ _))).trans ?_
      exact congrArg (Sum.map _ _) hm
    rw [← hm']
    show hs.seamOf _ = hs.seamOf _
    refine ((hs.seamOf_eq_iff _ _).2 ?_).symm
    rcases (hs.seamOf_eq_iff _ _).1 rfl with h | h
    · exact .inr (congrArg _ h)
    · exact .inl ((congrArg _ h).trans (hs.1 _))
  · exact Quot.sound (.inr ⟨inl u, inr v,
      ⟨_, _, .inr (.inl ⟨inl ⟨j, c, i⟩, rfl, rfl⟩), .inl hu, .inr hv⟩, rfl, rfl⟩)

end beside

section besideKink

set_option backward.isDefEq.respectTransparency false

open Diagram.PD
open BarNatan.OrientedTangleDiagram (circles)

namespace KinkBeside

/-- A closed curve with one positive crossing. -/
def kink : OrientedTangleDiagram [] where
  toTangleDiagram := TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => false) 3 ![0, 1, 2, 1] 0
    (hr := by unfold BarNatan.ArcDiagram.IsRegions; decide +revert)
  start := OrientedTangleDiagram.tableStart 0 1 ![false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- The closed curve in the further hole. -/
abbrev others : ∀ j : Fin 1, OrientedTangleDiagram (BesideExample.strings j) := fun _ => kink

/-- The empty diagram, before the birth. -/
abbrev before : OrientedTangleDiagram [] := circles 0 Fin.elim0

/-- The circle that is born. -/
abbrev born : OrientedTangleDiagram [] := circles 1 fun _ => true

theorem card_seamLoop :
    Fintype.card (BesideExample.code.SeamLoop (withActive before others)) = 0 ∧
    Fintype.card (BesideExample.code.SeamLoop (withActive born others)) = 0 := by
  constructor <;> decide +kernel

/-- The numbering of no closed curves, before. -/
def seam : Fin (Fintype.card (BesideExample.code.SeamLoop (withActive before others))) ≃
    BesideExample.code.SeamLoop (withActive before others) where
  toFun i := (Fin.cast card_seamLoop.1 i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop.1).false x).elim
  left_inv i := (Fin.cast card_seamLoop.1 i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop.1).false x).elim

/-- The numbering of no closed curves, after. -/
def bornSeam : Fin (Fintype.card (BesideExample.code.SeamLoop (withActive born others))) ≃
    BesideExample.code.SeamLoop (withActive born others) where
  toFun i := (Fin.cast card_seamLoop.2 i).elim0
  invFun x := ((Fintype.card_eq_zero_iff.1 card_seamLoop.2).false x).elim
  left_inv i := (Fin.cast card_seamLoop.2 i).elim0
  right_inv x := ((Fintype.card_eq_zero_iff.1 card_seamLoop.2).false x).elim

/-- The regions before. -/
def region : BesideExample.code.PieceRegion (withActive before others) → Fin 3
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, _⟩ => 0
  | Sum.inr ⟨⟨1, _⟩, r⟩ => r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

/-- The regions after, with the inside of the circle. -/
def bornRegion : BesideExample.code.PieceRegion (withActive born others) → Fin 4
  | Sum.inl _ => 0
  | Sum.inr ⟨⟨0, _⟩, r⟩ => ![(0 : Fin 4), 3] r
  | Sum.inr ⟨⟨1, _⟩, r⟩ => Fin.castSucc r
  | Sum.inr ⟨⟨n + 2, h⟩, _⟩ => absurd h (by omega)

set_option synthInstance.maxSize 1024 in
theorem isRegionGluing :
    BesideExample.code.IsRegionGluing (withActive before others) region ∧
      BesideExample.code.IsRegionGluing (withActive born others) bornRegion := by
  constructor <;> unfold OrientedPlanarArcCode.IsRegionGluing <;> decide +kernel

/-- The closed curve alone. -/
abbrev frame : OrientedTangleDiagram [] :=
  BesideExample.code.composite (withActive before others) region seam isRegionGluing.1

/-- The closed curve beside the circle. -/
abbrev bornFrame : OrientedTangleDiagram [] :=
  BesideExample.code.composite (withActive born others) bornRegion bornSeam isRegionGluing.2

/-- The joins of the birth. -/
abbrev BirthJoin : CodePoint frame.toCode ⊕ CodePoint bornFrame.toCode →
    CodePoint frame.toCode ⊕ CodePoint bornFrame.toCode → Prop :=
  ActJoin (L := before) (L' := born) BesideExample.code others region seam isRegionGluing.1
    bornRegion bornSeam isRegionGluing.2 fun _ _ => False

/-- The seams of the birth. -/
abbrev birthMate (a : Fin frame.numCrossings → Bool) (a' : Fin bornFrame.numCrossings → Bool) :
    RecordMark frame a ⊕ RecordMark bornFrame a' → RecordMark frame a ⊕ RecordMark bornFrame a' :=
  actMate (L := before) (L' := born) BesideExample.code others region seam isRegionGluing.1
    bornRegion bornSeam isRegionGluing.2 id

/-- The label of a dart: `u` at the two darts on the outer edge, `v` at the two others. -/
def dartLabel {n : ℕ} (u v : Fin n) (i : ZMod 4) : Fin n := if i = 0 ∨ i = 3 then u else v

/-- Labels for the birth. -/
def birthLabel {n : ℕ} (l : Fin 5 → Fin n) : TwoPoint frame.toCode.1 bornFrame.toCode.1 → Fin n
  | Sum.inl (Sum.inl d) => dartLabel (l 0) (l 1) d.2
  | Sum.inr (Sum.inl d) => dartLabel (l 2) (l 3) d.2
  | Sum.inl (Sum.inr _) => l 4
  | Sum.inr (Sum.inr _) => l 4

/-- Labels for a saddle of one of the two diagrams. -/
def saddleLabel (P : Diagram.PD) {n : ℕ} (l : Fin 6 → Fin n) : TwoPoint P P → Fin n
  | Sum.inl (Sum.inl d) => dartLabel (l 0) (l 1) d.2
  | Sum.inr (Sum.inl d) => dartLabel (l 2) (l 3) d.2
  | Sum.inl (Sum.inr _) => l 4
  | Sum.inr (Sum.inr _) => l 5

theorem loops_frame : frame.toCode.1.loops = 0 := by decide +kernel

/-- The crossing, in either diagram. -/
abbrev cross : Fin frame.numCrossings := Fin.cast (by decide +kernel) (0 : Fin 1)

/-- The crossing, beside the circle. -/
abbrev bornCross : Fin bornFrame.numCrossings := Fin.cast (by decide +kernel) (0 : Fin 1)

instance : Subsingleton (Fin frame.numCrossings) :=
  Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)

instance : Subsingleton (Fin bornFrame.numCrossings) :=
  Fintype.card_le_one_iff_subsingleton.1 (by decide +kernel)

instance : Subsingleton frame.toCode.1.Crossing :=
  inferInstanceAs (Subsingleton (Fin frame.numCrossings))

instance : Subsingleton bornFrame.toCode.1.Crossing :=
  inferInstanceAs (Subsingleton (Fin bornFrame.numCrossings))

/-- The joins of the birth join each dart to the same dart. -/
theorem birthJoin_iff (p q) :
    BirthJoin p q ↔ ∃ i : ZMod 4, p = inl (inl (cross, i)) ∧ q = inr (inl (bornCross, i)) := by
  constructor
  · rintro (⟨u, v, z, -, -, -, -⟩ | ⟨y, rfl, rfl⟩ | ⟨_, _, h, -, -⟩)
    · rcases z with z | ⟨j, z⟩
      · exact z.elim0
      · fin_cases j <;> exact z.elim0
    · rcases y with ⟨j, c, i⟩ | y
      · exact ⟨i, congrArg (fun e => inl (inl (e, i))) (Subsingleton.elim _ _),
          congrArg (fun e => inr (inl (e, i))) (Subsingleton.elim _ _)⟩
      · rcases y with l | ⟨j, l⟩
        · exact l.elim0
        · fin_cases j
          exact l.elim0
    · exact h.elim
  · rintro ⟨i, rfl, rfl⟩
    refine .inr (.inl ⟨inl ⟨0, ⟨0, Nat.one_pos⟩, i⟩, ?_, ?_⟩)
    · exact congrArg (fun e => inl (inl (e, i))) (Subsingleton.elim _ _)
    · exact congrArg (fun e => inr (inl (e, i))) (Subsingleton.elim _ _)

/-- Across a join of the birth, and back. -/
def birthJump : TwoPoint frame.toCode.1 bornFrame.toCode.1 →
    TwoPoint frame.toCode.1 bornFrame.toCode.1
  | Sum.inl (Sum.inl d) => inr (inl (bornCross, d.2))
  | Sum.inr (Sum.inl d) => inl (inl (cross, d.2))
  | p => p

theorem birthJump_spec (p) :
    birthJump p = p ∨ BirthJoin p (birthJump p) ∨ BirthJoin (birthJump p) p := by
  rcases p with (⟨c, i⟩ | l) | (⟨c, i⟩ | l)
  · exact .inr (.inl ((birthJoin_iff _ _).2 ⟨i, by rw [Subsingleton.elim c cross], rfl⟩))
  · exact .inl rfl
  · exact .inr (.inr ((birthJoin_iff _ _).2 ⟨i, rfl, by rw [Subsingleton.elim c bornCross]⟩))
  · exact .inl rfl

theorem birthLabel_join {n : ℕ} (l : Fin 5 → Fin n) (h : l 0 = l 2 ∧ l 1 = l 3) (p q)
    (hpq : BirthJoin p q) : birthLabel l p = birthLabel l q := by
  obtain ⟨i, rfl, rfl⟩ := (birthJoin_iff p q).1 hpq
  show dartLabel (l 0) (l 1) i = dartLabel (l 2) (l 3) i
  rw [h.1, h.2]

/-- The joins of a saddle. -/
abbrev EdgeJoin (P : Diagram.PD) (p q : TwoPoint P P) : Prop := ∃ x, p = inl x ∧ q = inr x

theorem edgeJoin_swap {P : Diagram.PD} (p : TwoPoint P P) :
    p.swap = p ∨ EdgeJoin P p p.swap ∨ EdgeJoin P p.swap p := by
  rcases p with x | x
  exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)]

/-- The states of the closed curve. -/
abbrev lo : Fin frame.numCrossings → Bool := fun _ => false

/-- The state against the directions. -/
abbrev hi : Fin frame.numCrossings → Bool := fun _ => true

/-- The states beside the circle. -/
abbrev bornLo : Fin bornFrame.numCrossings → Bool := fun _ => false

/-- The state against the directions beside the circle. -/
abbrev bornHi : Fin bornFrame.numCrossings → Bool := fun _ => true

local instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (RecordMark X a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

local instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (X.toCode.1.StateMark X.toCode.2 a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

set_option synthInstance.maxSize 32768

/-- The regions of the birth in the oriented state. -/
noncomputable def lowRegions : PointLabelling (birthMate lo bornLo) BirthJoin (Fin 3) :=
  .ofReach (birthLabel ![0, 1, 0, 1, 2])
    ![inl (inl (cross, 0)), inl (inl (cross, 1)),
      inr (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    birthJump 6 (by decide +kernel) (birthLabel_join _ (by decide)) birthJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the birth in the oriented state. -/
noncomputable def lowCurves : PointLabelling (birthMate lo bornLo) (fun _ _ => False) (Fin 5) :=
  .ofReach (birthLabel ![0, 1, 2, 3, 4])
    ![inl (inl (cross, 0)), inl (inl (cross, 1)), inr (inl (bornCross, 0)),
      inr (inl (bornCross, 1)), inr (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by decide +kernel) (by decide +kernel)

/-- The regions of the birth in the other state, which are also its curves. -/
noncomputable def highRegions : PointLabelling (birthMate hi bornHi) BirthJoin (Fin 3) :=
  .ofReach (birthLabel ![0, 1, 0, 1, 2])
    ![inl (inl (cross, 0)), inl (inl (cross, 1)),
      inr (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    birthJump 6 (by decide +kernel) (birthLabel_join _ (by decide)) birthJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the birth in the other state. -/
noncomputable def highCurves : PointLabelling (birthMate hi bornHi) (fun _ _ => False) (Fin 3) :=
  .ofReach (birthLabel ![0, 1, 0, 1, 2])
    ![inl (inl (cross, 0)), inl (inl (cross, 1)),
      inr (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by decide +kernel) (by decide +kernel)

/-- The seams of the saddle of the closed curve. -/
abbrev edgeMate := frame.toCode.1.saddleMate frame.toCode.2 lo hi

/-- The seams of the saddle beside the circle. -/
abbrev bornEdgeMate := bornFrame.toCode.1.saddleMate bornFrame.toCode.2 bornLo bornHi

/-- The regions of the saddle of the closed curve. -/
noncomputable def edgeRegions :
    PointLabelling edgeMate (EdgeJoin frame.toCode.1) (Fin 2) :=
  .ofReach (saddleLabel _ ![0, 1, 0, 1, 0, 0]) ![inl (inl (cross, 0)), inl (inl (cross, 1))]
    Sum.swap 6 (by decide +kernel) (by decide +kernel) edgeJoin_swap
    (by decide +kernel) (by decide +kernel)

/-- The curves of the saddle of the closed curve. -/
noncomputable def edgeCurves : PointLabelling edgeMate (fun _ _ => False) (Fin 4) :=
  .ofReach (saddleLabel _ ![0, 1, 2, 3, 0, 0])
    ![inl (inl (cross, 0)), inl (inl (cross, 1)), inr (inl (cross, 0)), inr (inl (cross, 1))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle beside the circle. -/
noncomputable def bornEdgeRegions :
    PointLabelling bornEdgeMate (EdgeJoin bornFrame.toCode.1) (Fin 3) :=
  .ofReach (saddleLabel _ ![0, 1, 0, 1, 2, 2])
    ![inl (inl (bornCross, 0)), inl (inl (bornCross, 1)),
      inl (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    Sum.swap 6 (by decide +kernel) (by decide +kernel) edgeJoin_swap
    (by decide +kernel) (by decide +kernel)

/-- The curves of the saddle beside the circle. -/
noncomputable def bornEdgeCurves : PointLabelling bornEdgeMate (fun _ _ => False) (Fin 6) :=
  .ofReach (saddleLabel _ ![0, 1, 2, 3, 4, 5])
    ![inl (inl (bornCross, 0)), inl (inl (bornCross, 1)), inr (inl (bornCross, 0)),
      inr (inl (bornCross, 1)), inl (inr (Fin.cast (by decide +kernel) (0 : Fin 1))),
      inr (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl)
    (by decide +kernel) (by decide +kernel)

/-- The saddle and then the birth. -/
noncomputable def glued₁ : GlueLabelling edgeRegions highRegions (Fin 3) :=
  .ofReach _ _ (Sum.elim ![0, 1] id) ![inl 0, inl 1, inr 2]
    [Sum.elim (fun r => inr (![0, 1] r)) fun r => ![inl 0, inl 1, inr 2] r] 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The birth and then the saddle. -/
noncomputable def glued₂ : GlueLabelling lowRegions bornEdgeRegions (Fin 3) :=
  .ofReach _ _ (Sum.elim id id) ![inl 0, inl 1, inl 2]
    [Sum.elim inr inl] 4
    (by decide +kernel)
    (fun f hf a => by
      obtain rfl := List.mem_singleton.1 hf
      refine .inr ⟨Sum.elim
        ![inl (bornCross, 0), inl (bornCross, 1), inr (Fin.cast (by decide +kernel) (0 : Fin 1))]
        ![inl (bornCross, 0), inl (bornCross, 1), inr (Fin.cast (by decide +kernel) (0 : Fin 1))]
        a, ?_⟩
      rcases a with a | a <;> fin_cases a
      exacts [.inl ⟨by decide +kernel, by decide +kernel⟩,
        .inl ⟨by decide +kernel, by decide +kernel⟩, .inl ⟨by decide +kernel, by decide +kernel⟩,
        .inr ⟨by decide +kernel, by decide +kernel⟩, .inr ⟨by decide +kernel, by decide +kernel⟩,
        .inr ⟨by decide +kernel, by decide +kernel⟩])
    (by decide +kernel) (by decide +kernel)

theorem glued_euler : ∀ g, glued₁.eulerValue ![0, 1, 0, 1] id g =
    glued₂.eulerValue ![0, 1, 0, 1, 2] ![0, 1, 0, 1, 2, 2] g := by
  intro g
  fin_cases g
  · exact Eq.trans (b := 0) (by decide +kernel) (Eq.symm (by decide +kernel))
  · exact Eq.trans (b := 0) (by decide +kernel) (Eq.symm (by decide +kernel))
  · exact Eq.trans (b := 1) (by decide +kernel) (Eq.symm (by decide +kernel))

/-- A mark of the last state. -/
noncomputable def topMark : bornFrame.toCode.1.StateMark bornFrame.toCode.2 bornHi :=
  (⟨bornCross, show IsDisoriented bornFrame bornHi bornCross by decide +kernel⟩, false)

/-- The birth commutes with the saddle at the crossing beside it. -/
theorem isHomeomorphic_square (h₀ : IsSeamPairing (stateMate (birthMate lo bornLo)))
    (h₁ : IsSeamPairing (stateMate (birthMate hi bornHi))) :
    ((frame.toCode.1.saddleSurface frame.toCode.2 lo hi).comp
        (stateSurface h₁ BirthJoin)).IsHomeomorphic
      ((stateSurface h₀ BirthJoin).comp
        (bornFrame.toCode.1.saddleSurface bornFrame.toCode.2 bornLo bornHi)) := by
  refine glue_isHomeomorphic (h := frame.toCode.1.isSeamPairing_saddleMate _ _ _) (h' := h₁)
    (h₂ := h₀) (h₂' := bornFrame.toCode.1.isSeamPairing_saddleMate _ _ _) glued₁ glued₂
    (by decide +kernel) (by decide +kernel)
    (subsingleton_glueSeam (inr (inr topMark)) 6 (by decide +kernel))
    (subsingleton_glueSeam (inr (inr topMark)) 6 (by decide +kernel))
    (bornFrame.toCode.1.markEquiv _ _ topMark) fun C => ?_
  rw [glued₂.euler_comp lowCurves bornEdgeCurves (ρ := ![0, 1, 0, 1, 2])
      (ρ' := ![0, 1, 0, 1, 2, 2]) (by decide +kernel) (by decide +kernel),
    glued₁.euler_comp edgeCurves highCurves (ρ := ![0, 1, 0, 1]) (ρ' := id)
      (by decide +kernel) (by decide +kernel),
    Equiv.apply_symm_apply]
  exact (glued_euler _).symm

end KinkBeside

/-- Entries that commute with the signed saddles, height by height, are those of a chain map. -/
theorem exists_chainEntry_eq {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    (F : ∀ a a', stateObject R ω X a ⟶ stateObject R ω Y a')
    (h : ∀ r (s : X.toCode.1.StateLayer X.toCode.2 r)
      (u : Y.toCode.1.StateLayer Y.toCode.2 (r + 1)),
      ∑ t : Y.toCode.1.StateLayer Y.toCode.2 r,
        F s.1 t.1 ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω t.1 u.1 =
      ∑ t : X.toCode.1.StateLayer X.toCode.2 (r + 1),
        X.toCode.1.edgeMap X.toCode.2 R ω s.1 t.1 ≫ F t.1 u.1) :
    ∃ φ : recordComplex R ω X ⟶ recordComplex R ω Y, ∀ a a',
      (Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a →
        chainEntry φ a a' = F a a') ∧
      (¬ Y.toCode.1.stateHeight Y.toCode.2 a' = X.toCode.1.stateHeight X.toCode.2 a →
        chainEntry φ a a' = 0) := by
  refine ⟨{ f := fun _ s s' => F s.1 s'.1, comm' := fun r r' hrr => ?_ }, fun a a' =>
    ⟨fun hh => dif_pos hh, fun hh => dif_neg hh⟩⟩
  simp only [ComplexShape.up_Rel] at hrr
  subst hrr
  have e : (recordComplex R ω X).d r (r + 1) =
      X.toCode.1.cubeDifferential X.toCode.2 R ω r :=
    CochainComplex.of_d _ _ _
  have e' : (recordComplex R ω Y).d r (r + 1) =
      Y.toCode.1.cubeDifferential Y.toCode.2 R ω r :=
    CochainComplex.of_d _ _ _
  refine Eq.trans (congrArg _ e') (Eq.trans ?_ (congrArg (· ≫ _) e).symm)
  funext s u
  erw [Mat_.comp_apply, Mat_.comp_apply]
  exact h r s u

open KinkBeside in
/-- Entries of the birth beside the crossing commute with the saddle there. -/
theorem square {ω : Rˣ} (F : ∀ a a', stateObject R ω frame a ⟶ stateObject R ω bornFrame a')
    (hF : ∀ a a', IsActEntry (L := before) (L' := born) BesideExample.code others region seam
      isRegionGluing.1 bornRegion bornSeam isRegionGluing.2 MorseAllowed a a' (F a a'))
    (r : ℤ) (s : frame.toCode.1.StateLayer frame.toCode.2 r)
    (u : bornFrame.toCode.1.StateLayer bornFrame.toCode.2 (r + 1)) :
    ∑ t : bornFrame.toCode.1.StateLayer bornFrame.toCode.2 r,
      F s.1 t.1 ≫ bornFrame.toCode.1.edgeMap bornFrame.toCode.2 R ω t.1 u.1 =
    ∑ t : frame.toCode.1.StateLayer frame.toCode.2 (r + 1),
      frame.toCode.1.edgeMap frame.toCode.2 R ω s.1 t.1 ≫ F t.1 u.1 := by
  have hX : ∀ a : frame.toCode.1.State,
      (frame.toCode.1.stateHeight frame.toCode.2 a = 0 ∧ ∀ c, a c = lo c) ∨
        (frame.toCode.1.stateHeight frame.toCode.2 a = 1 ∧ ∀ c, a c = hi c) := by decide +kernel
  have hY : ∀ a : bornFrame.toCode.1.State,
      (bornFrame.toCode.1.stateHeight bornFrame.toCode.2 a = 0 ∧ ∀ c, a c = bornLo c) ∨
        (bornFrame.toCode.1.stateHeight bornFrame.toCode.2 a = 1 ∧ ∀ c, a c = bornHi c) := by
    decide +kernel
  have hr : r = 0 := by
    rcases hX s.1 with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases hY u.1 with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [s.2] at h <;> rw [u.2] at h' <;> omega
  subst hr
  have hu : u.1 = bornHi := by
    rcases hY u.1 with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd (u.2.symm.trans h') (by decide)
    · exact funext h'
  have hs : s.1 = lo := by
    rcases hX s.1 with ⟨-, h'⟩ | ⟨h', -⟩
    · exact funext h'
    · exact absurd (s.2.symm.trans h') (by decide)
  let t₀ : bornFrame.toCode.1.StateLayer bornFrame.toCode.2 0 :=
    ⟨bornLo, by
      rcases hY bornLo with ⟨h, -⟩ | ⟨-, h⟩; exacts [h, absurd (h bornCross) (by simp)]⟩
  let t₁ : frame.toCode.1.StateLayer frame.toCode.2 (0 + 1) :=
    ⟨hi, by rcases hX hi with ⟨-, h⟩ | ⟨h, -⟩; exacts [absurd (h cross) (by simp), h]⟩
  refine (Fintype.sum_eq_single t₀ fun t ht => absurd (Subtype.ext ((hY t.1).elim
      (fun h => funext h.2) fun h => absurd (t.2.symm.trans h.1) (by decide))) ht).trans
    (Eq.trans ?_ (Fintype.sum_eq_single t₁ fun t ht => absurd (Subtype.ext ((hX t.1).elim
      (fun h => absurd (t.2.symm.trans h.1) (by decide)) fun h => funext h.2)) ht).symm)
  show F s.1 bornLo ≫ bornFrame.toCode.1.edgeMap bornFrame.toCode.2 R ω bornLo u.1 =
    frame.toCode.1.edgeMap frame.toCode.2 R ω s.1 hi ≫ F hi u.1
  rw [hs, hu]
  have edge : frame.toCode.1.edgeMap frame.toCode.2 R ω lo hi =
      DisCob.ofSurface (frame.toCode.1.saddleSurface frame.toCode.2 lo hi) := by
    unfold Diagram.PD.edgeMap
    refine (Fintype.sum_eq_single (cross : frame.toCode.1.Crossing)
      fun d hd => absurd (Subsingleton.elim d _) hd).trans ?_
    rw [if_pos ⟨rfl, funext fun d => by
        rw [Subsingleton.elim d (cross : frame.toCode.1.Crossing)]; simp⟩,
      (by decide +kernel : frame.toCode.1.laterDisoriented frame.toCode.2 lo cross = 0),
      pow_zero, one_smul]
  have edge' : bornFrame.toCode.1.edgeMap bornFrame.toCode.2 R ω bornLo bornHi =
      DisCob.ofSurface (bornFrame.toCode.1.saddleSurface bornFrame.toCode.2 bornLo bornHi) := by
    unfold Diagram.PD.edgeMap
    refine (Fintype.sum_eq_single (bornCross : bornFrame.toCode.1.Crossing)
      fun d hd => absurd (Subsingleton.elim d _) hd).trans ?_
    rw [if_pos ⟨rfl, funext fun d => by
        rw [Subsingleton.elim d (bornCross : bornFrame.toCode.1.Crossing)]; simp⟩,
      (by decide +kernel :
        bornFrame.toCode.1.laterDisoriented bornFrame.toCode.2 bornLo bornCross = 0),
      pow_zero, one_smul]
  have agree : ∀ b : Bool, AgreesOutside before born others (fun _ => b) fun _ => b :=
    fun b _ => rfl
  obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, h₀, e₀⟩ | ⟨hno, -⟩ := hF lo bornLo
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (agree false) 1 id fun _ _ => False)
  obtain ⟨-, k, mate, join, ⟨rfl, rfl, rfl⟩, h₁, e₁⟩ | ⟨hno, -⟩ := hF hi bornHi
  swap
  · exact absurd ⟨rfl, rfl, rfl⟩ (hno (agree true) 1 id fun _ _ => False)
  refine (congrArg₂ (· ≫ ·) (e₀.trans (one_smul R _)) edge').trans (Eq.trans ?_
    (congrArg₂ (· ≫ ·) edge (e₁.trans (one_smul R _))).symm)
  exact (DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).trans
    ((congrArg DisCob.ofCobordism (Quotient.sound (isHomeomorphic_square h₀ h₁) :
      DisorientedCobordism.mk _ = DisorientedCobordism.mk _).symm).trans
      (DisCob.ofCobordism_comp (DisorientedCobordism.mk _) (DisorientedCobordism.mk _)).symm)

open KinkBeside in
/-- The birth of a circle beside a closed curve with one crossing has exactly one map. -/
theorem existsUnique_isMorseMap_beside_crossing {ω : Rˣ} :
    ∃! φ : recordComplex R ω frame ⟶ recordComplex R ω bornFrame,
      IsMorseMap (D := BesideExample.code) (T := others) (L := before) (L' := born)
        (J := region) (ν := seam) (hJ := isRegionGluing.1) (J' := bornRegion) (ν' := bornSeam)
        (hJ' := isRegionGluing.2) φ := by
  have hXY : ∀ a a', AgreesOutside before born others a a' ↔ a' bornCross = a cross := by
    intro a a'
    refine ⟨fun h => ?_, fun h y => ?_⟩
    · exact ((congrArg a' (Fin.ext (by decide +kernel))).trans
        (h ⟨0, ⟨0, Nat.one_pos⟩⟩).symm).trans (congrArg a (Fin.ext (by decide +kernel)))
    · refine ((congrArg a (Fin.ext ?_)).trans h.symm).trans (congrArg a' (Fin.ext ?_))
      all_goals
        obtain ⟨j, c⟩ := y
        fin_cases j
        fin_cases c
        decide +kernel
  let F (a : Fin frame.numCrossings → Bool) (a' : Fin bornFrame.numCrossings → Bool) :
      stateObject R ω frame a ⟶ stateObject R ω bornFrame a' :=
    (existsUnique_morse_entry (L := before) (L' := born) BesideExample.code others region seam
      isRegionGluing.1 bornRegion bornSeam isRegionGluing.2 rfl rfl a a').exists.choose
  have hF : ∀ a a', IsActEntry (L := before) (L' := born) BesideExample.code others region seam
      isRegionGluing.1 bornRegion bornSeam isRegionGluing.2 MorseAllowed a a' (F a a') :=
    fun a a' => (existsUnique_morse_entry (L := before) (L' := born) BesideExample.code others
      region seam isRegionGluing.1 bornRegion bornSeam isRegionGluing.2 rfl rfl a
      a').exists.choose_spec
  have hheight : ∀ (a : frame.toCode.1.State) (a' : bornFrame.toCode.1.State),
      a' bornCross = a cross →
        bornFrame.toCode.1.stateHeight bornFrame.toCode.2 a' =
          frame.toCode.1.stateHeight frame.toCode.2 a := by decide +kernel
  have hzero : ∀ a a', ¬ a' bornCross = a cross → F a a' = 0 := fun a a' h => by
    rcases hF a a' with ⟨h', -⟩ | ⟨-, h'⟩
    · exact absurd ((hXY a a').1 h') h
    · exact h'
  obtain ⟨φ, hφ⟩ := exists_chainEntry_eq F (fun r s u => square F hF r s u)
  refine existsUnique_of_exists_of_unique ⟨φ, ⟨rfl, rfl, ⟨.birth true⟩⟩, fun a a' => ?_⟩
    fun φ ψ hφ hψ => isMorseMap_unique _ _ _ _ _ _ _ _ hφ hψ
  by_cases hh : bornFrame.toCode.1.stateHeight bornFrame.toCode.2 a' =
      frame.toCode.1.stateHeight frame.toCode.2 a
  · rw [(hφ a a').1 hh]
    exact hF a a'
  · rw [(hφ a a').2 hh, ← hzero a a' fun h => hh (hheight a a' h)]
    exact hF a a'

end besideKink


/-- Exchanging the crossings of the Hopf link has coefficient minus one exactly where both are
resolved in the disoriented way; keeping the order has coefficient one. -/
theorem isRelabelEntry_hopf_coefficient :
    (∀ a : Fin (hopfLink true).numCrossings → Bool,
      relabelSign (X := hopfLink true) (Y := hopfLink true) (Equiv.swap (0 : Fin 2) (1 : Fin 2)) a =
          (if ∀ c, IsDisoriented (hopfLink true) a c then -1 else 1) ∧
        relabelSign (X := hopfLink true) (Y := hopfLink true) (Equiv.refl _) a = 1) ∧
      ∀ (R : Type) [CommRing R] (ω : Rˣ) (r : Fin (hopfLink true).numCrossings → Fin 4)
        (π : Fin (hopfLink true).arcs.loops ≃ Fin (hopfLink true).arcs.loops)
        (a a' : Fin (hopfLink true).numCrossings → Bool)
        (x : stateObject R ω (hopfLink true) a ⟶ stateObject R ω (hopfLink true) a'),
        (∀ c, a' (Equiv.swap (0 : Fin 2) (1 : Fin 2) c) = a c) →
        IsRelabelEntry (X := hopfLink true) (Y := hopfLink true)
            (Equiv.swap (0 : Fin 2) (1 : Fin 2)) r π a a' x →
        ∃ S : DisorientedSurface
            ((hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 a)
            ((hopfLink true).toCode.1.disorientedSmoothing (hopfLink true).toCode.2 a'),
          x = ((if ∀ c, IsDisoriented (hopfLink true) a c then -1 else 1 : ℤ) : R) •
            DisCob.ofSurface S := by
  refine ⟨relabelSign_hopf, fun R _ ω r π a a' x haa hx => ?_⟩
  obtain ⟨-, ⟨-, hs, rfl⟩ | ⟨hne, -⟩⟩ := hx
  · exact ⟨_, by rw [(relabelSign_hopf a).1]⟩
  · exact absurd haa hne

/-- Coefficient zero gives the entry zero, and zero is no map of the birth: the coefficient of a
birth is one. -/
theorem zero_rule_and_not_isMorseMap :
    (∀ (R : Type) [CommRing R] (ω : Rˣ) (a a' : IslandExample.frame.toCode.1.State)
        (x : stateObject R ω IslandExample.frame a ⟶ stateObject R ω IslandExample.frame a'),
        IsActEntry IslandExample.code IslandExample.others IslandExample.region IslandExample.seam
            IslandExample.isRegionGluing IslandExample.region IslandExample.seam
            IslandExample.isRegionGluing (fun _ _ k _ _ => k = 0) a a' x →
          x = 0) ∧
      ¬ IsMorseMap (D := IslandExample.code) (T := IslandExample.others)
        (L := IslandExample.empty) (L' := IslandExample.circle) (J := IslandExample.region)
        (ν := IslandExample.seam) (hJ := IslandExample.isRegionGluing)
        (J' := IslandExample.circleRegion) (ν' := IslandExample.circleSeam)
        (hJ' := IslandExample.isRegionGluing_circle)
        (0 : recordComplex (ZMod 2) 1 IslandExample.frame ⟶
          recordComplex (ZMod 2) 1 IslandExample.circleFrame) :=
  ⟨fun R _ ω a a' x h => isActEntry_eq_zero _ _ _ _ _ _ _ _ (fun _ _ _ hk => hk) h,
    not_isMorseMap_zero⟩

/-- The rule that keeps the trefoil in the hole gives the identity, with its seams and its regions,
and this is no birth, death or saddle: a trefoil has crossings. -/
theorem identity_rule_and_not_isMorseMap :
    (∀ (R : Type) [CommRing R] (ω : Rˣ) (a : Fin knottedFrame.numCrossings → Bool)
        (x : stateObject R ω knottedFrame a ⟶ stateObject R ω knottedFrame a),
        IsActEntry IslandExample.code IslandExample.others knottedRegion knottedSeam
          isRegionGluing_knotted knottedRegion knottedSeam isRegionGluing_knotted
          (IdentityRule BesideExample.trefoil) a a x ↔ x = 𝟙 _) ∧
      ∀ (R : Type) [CommRing R] (ω : Rˣ)
        (φ : recordComplex R ω knottedFrame ⟶ recordComplex R ω knottedFrame),
        ¬ IsMorseMap (D := IslandExample.code) (T := IslandExample.others)
          (L := BesideExample.trefoil) (L' := BesideExample.trefoil) (J := knottedRegion)
          (ν := knottedSeam) (hJ := isRegionGluing_knotted) (J' := knottedRegion)
          (ν' := knottedSeam) (hJ' := isRegionGluing_knotted) φ :=
  ⟨fun R _ ω => isActEntry_identity_iff, fun R _ ω φ h => absurd h.1.1 (by decide +kernel)⟩

/-- An empty hole beside the trefoil gives zero between states that differ outside it, and keeping
the hole empty is no birth, death or saddle. -/
theorem disagree_and_not_isMorseMap :
    (∀ (R : Type) [CommRing R] (ω : Rˣ),
      IsActEntry (L := BesideExample.empty) (L' := BesideExample.empty) BesideExample.code
        BesideExample.others BesideExample.region BesideExample.seam BesideExample.isRegionGluing
        BesideExample.region BesideExample.seam BesideExample.isRegionGluing (R := R) (ω := ω)
        MorseAllowed (fun _ => false)
        (fun k : Fin (∑ j, (withActive BesideExample.empty BesideExample.others j).numCrossings) =>
          decide (k = (holeCrossing BesideExample.empty BesideExample.others).symm
            (inr ⟨(0 : Fin 1), ⟨0, Nat.succ_pos 2⟩⟩))) 0) ∧
      ∀ (R : Type) [CommRing R] (ω : Rˣ)
        (φ : recordComplex R ω (BesideExample.code.composite (withActive BesideExample.empty BesideExample.others)
          BesideExample.region BesideExample.seam BesideExample.isRegionGluing) ⟶
          recordComplex R ω (BesideExample.code.composite (withActive BesideExample.empty BesideExample.others)
          BesideExample.region BesideExample.seam BesideExample.isRegionGluing)),
        ¬ IsMorseMap (D := BesideExample.code) (T := BesideExample.others)
          (L := BesideExample.empty) (L' := BesideExample.empty) (J := BesideExample.region)
          (ν := BesideExample.seam) (hJ := BesideExample.isRegionGluing)
          (J' := BesideExample.region) (ν' := BesideExample.seam)
          (hJ' := BesideExample.isRegionGluing) φ := by
  refine ⟨fun R _ ω => morse_entry_disagree, fun R _ ω φ h => ?_⟩
  have key : ∀ {s : List Bool} {L L' : OrientedTangleDiagram s}, LocalStep L L' →
      L.numCrossings = 0 → L'.numCrossings = 0 → s = [] → L.arcs.loops ≠ L'.arcs.loops := by
    intro s L L' σ h h' hs
    cases σ with
    | birth b => exact Nat.zero_ne_one
    | death b => exact Nat.one_ne_zero
    | _ => simp at hs
  obtain ⟨⟨h₁, h₂, ⟨σ⟩⟩, -⟩ := h
  exact key σ h₁ h₂ rfl rfl

end ClarkMorrisonWalker.StepEntrySanity
