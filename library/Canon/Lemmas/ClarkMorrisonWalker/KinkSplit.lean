/-
At `ω ^ 2 = -1` the two terms of the map that adds a positive curl are one surface.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Lemmas.ClarkMorrisonWalker.NeckCut

/-!
# The circle split off by a positive curl

At `ω ^ 2 = -1` the price of the dot on the strand in the map of a positive curl is `-1`, so the
sum of its two terms is, by neck cutting, the surface that joins the circle of the curl to the
strand.  So there the maps that add a curl have one surface as each entry, `KinkAllowed`.

## Main definitions and results

* `ClarkMorrisonWalker.KinkAllowed`: what a first move then allows in its hole.
* `ClarkMorrisonWalker.loop_region_ne_strand_region`: circle and strand lie on two regions.
* `ClarkMorrisonWalker.isKinkMap_iff_isActEntry`: the two forms of the maps agree.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram CategoryTheory Sum Diagram.PD
open BarNatan.OrientedTangleDiagram (strand kink)

variable {R : Type} [CommRing R]

/-- What the first move that adds the curl `kink b a` allows in its hole at `ω ^ 2 = -1`: into
the resolution along the directions the coefficient one, no seams, and at a positive curl the
circle of the curl joined to the strand; into the other resolution nothing. -/
def KinkAllowed (b a : Bool) :
    LocalComponents R (strand a) (kink b a) :=
  fun _ w k mate join =>
  (∀ c, w c = decide ((kink b a).sign c ≠ 1)) ∧ k = 1 ∧ mate = id ∧
      join = fun x y => ∃ c, (kink b a).sign c = 1 ∧
        x = inr (inl (c, 0)) ∧ y = inr (inl (c, 1))

theorem kinkDotCoeff_eq_neg_one {ω : Rˣ} (hω : (ω : R) ^ 2 = -1) (a : Bool) :
    kinkDotCoeff R ω a = -1 := by
  have h : ((ω⁻¹ : Rˣ) : R) ^ 2 = -1 := by
    have h₁ : ((ω⁻¹ : Rˣ) : R) ^ 2 * (ω : R) ^ 2 = 1 := by
      rw [← mul_pow, ω.inv_mul, one_pow]
    rw [hω, mul_neg_one] at h₁
    exact neg_eq_iff_eq_neg.1 h₁
  cases a <;> simp [kinkDotCoeff, h, hω]

/-- A function kept by both involutions is constant on curves. -/
theorem apply_eq_of_curveSetoid {Z K : Type*} [Finite Z] {f g : Z → Z}
    (hf : Function.Involutive f) (hg : Function.Involutive g) (q : Z → K) (hqf : ∀ z, q (f z) = q z)
    (hqg : ∀ z, q (g z) = q z) {x y : Z} (h : (curveSetoid hf hg).r x y) : q x = q y := by
  have key : ∀ {x y}, (throughPerm hf hg).SameCycle x y → q x = q y := fun {x y} h => by
    obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _)), pow_succ', Equiv.Perm.mul_apply,
        throughPerm_apply, hqf, hqg]
  rcases h with h | h
  exacts [key h, (hqg x).symm.trans (key h)]

section curl

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')

/-- The two darts of the circle of the curl. -/
def IsLoopDart (v : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.Dart) : Prop :=
  ∃ c, v.1 = (holeCrossing (kink b a) T).symm (inl c) ∧ (v.2 = 1 ∨ v.2 = 2)

variable (b a) in
/-- The ends of the arcs of the pieces of a composite with the curl. -/
abbrev CurlEnd : Type := SubstEnd (Fin (d + 1))
  (fun j => (withActiveString [a, !a] ss j).length) 0
  (fun i => Fin (withActive (kink b a) T i).numCrossings) (fun _ _ => 4)

/-- The crossing of the curl, among those of the pieces. -/
theorem symm_holeCrossing (c : Fin (kink b a).numCrossings) :
    finSigmaFinEquiv.symm ((holeCrossing (kink b a) T).symm (inl c)) =
      (⟨0, c⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings) :=
  Equiv.symm_apply_apply finSigmaFinEquiv _

/-- The ends of the pieces at the darts of the circle of the curl. -/
def IsLoopEnd (z : CurlEnd b a T) : Prop :=
  ∃ c p, (p = (1 : Fin 4) ∨ p = 2) ∧ z = inr ⟨0, inr ⟨c, p⟩⟩

theorem isLoopEnd_dartPoint
    (v : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.Dart) :
    IsLoopEnd T (dartPoint (pieces (kink b a) T) v) ↔ IsLoopDart D T J' ν' hJ' v := by
  obtain ⟨k, p⟩ := v
  obtain ⟨e, rfl⟩ := (holeCrossing (kink b a) T).symm.surjective k
  rcases e with c | ⟨j, c⟩
  · have h₀ : dartPoint (pieces (kink b a) T) ((holeCrossing (kink b a) T).symm (inl c), p) =
        inr ⟨0, inr ⟨c, (p : Fin 4)⟩⟩ := by
      exact congrArg (fun x : Σ i, Fin (withActive (kink b a) T i).numCrossings =>
        (inr ⟨x.1, inr ⟨x.2, (p : Fin 4)⟩⟩ : CurlEnd b a T)) (symm_holeCrossing T c)
    refine ⟨fun ⟨c', p', hp', h⟩ => ⟨c, rfl, ?_⟩,
      fun ⟨_, _, h⟩ => ⟨c, p, h, h₀⟩⟩
    have h' := h₀.symm.trans h
    simp at h'
    obtain ⟨-, rfl⟩ := h'
    exact hp'
  · refine iff_of_false ?_ ?_
    · rintro ⟨c', p', -, h⟩
      simp [dartPoint, holeCrossing] at h
    · rintro ⟨c', h, -⟩
      exact inr_ne_inl ((Equiv.injective _) h)

theorem pair_kink (p : Fin 4) (hp : p = 1 ∨ p = 2) (c : Fin (kink b a).numCrossings) :
    (kink b a).arcs.pair (inr ⟨c, p⟩) = inr ⟨c, if p = 1 then 2 else 1⟩ := by
  revert c p
  revert b a
  decide +kernel

/-- The circle of the curl is a whole curve of the pieces. -/
theorem isLoopEnd_substArc (z) :
    IsLoopEnd T (substArc D.toPlanarArcCode.toArcDiagram
        (fun i => (withActive (kink b a) T i).arcs) z) ↔ IsLoopEnd (a := a) (b := b) T z := by
  have key : ∀ z, IsLoopEnd (a := a) (b := b) T z → IsLoopEnd (a := a) (b := b) T
      (substArc D.toPlanarArcCode.toArcDiagram (fun i => (withActive (kink b a) T i).arcs) z) := by
    rintro z ⟨c, p, hp, rfl⟩
    refine ⟨c, if p = 1 then 2 else 1, by rcases hp with rfl | rfl <;> simp, ?_⟩
    show (inr ⟨0, (kink b a).arcs.pair (inr ⟨c, p⟩)⟩ : CurlEnd b a T) = _
    rw [pair_kink p hp c]
    rfl
  refine ⟨fun h => ?_, key z⟩
  have := key _ h
  rwa [substArc_involutive] at this

theorem isLoopEnd_substSeam (z : CurlEnd b a T) :
    IsLoopEnd T (substSeam z) ↔ IsLoopEnd T z := by
  have key : ∀ z, IsLoopEnd (a := a) (b := b) T z → IsLoopEnd (a := a) (b := b) T (substSeam z) :=
    fun z ⟨c, p, hp, e⟩ => ⟨c, p, hp, by subst e; rfl⟩
  refine ⟨fun h => ?_, key z⟩
  have := key _ h
  rwa [substSeam_involutive] at this

/-- The circle of the curl does not pass through the marked points. -/
theorem not_isLoopDart_of_isAtMarkedPoint {z}
    {v : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.Dart}
    (h : IsAtMarkedPoint D T J' ν' hJ' (inl v) z) : ¬ IsLoopDart D T J' ν' hJ' v := by
  intro hv
  have e := apply_eq_of_curveSetoid
    (substArc_involutive _ fun i => (pieces (kink b a) T i).arcs)
    (strandSeam_involutive (pieces (kink b a) T) false) (IsLoopEnd (a := a) (b := b) T)
    (fun y => propext (isLoopEnd_substArc D T y))
    (fun y => propext (by
      refine Iff.trans ?_ (isLoopEnd_substSeam T y)
      rcases y with y | ⟨i, (y | ⟨c, p⟩)⟩ <;> rfl)) h
  obtain ⟨_, _, -, e'⟩ := (iff_of_eq e).2 ((isLoopEnd_dartPoint D T J' ν' hJ' v).2 hv)
  exact inl_ne_inr e'

/-- An arc of the composite leads from one dart of the circle to the other. -/
theorem isLoopDart_edge (v : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.Dart) :
    IsLoopDart D T J' ν' hJ' ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.edge v) ↔
      IsLoopDart D T J' ν' hJ' v := by
  have key : ∀ v, IsLoopDart D T J' ν' hJ' v →
      IsLoopDart D T J' ν' hJ'
        ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.edge v) := by
    rintro ⟨k, p⟩ ⟨c, rfl, hp⟩
    refine ⟨c, ?_⟩
    let q : Fin 4 := if (p : Fin 4) = 1 then 2 else 1
    have e : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.edge
        ((holeCrossing (kink b a) T).symm (inl c), p) =
        ((holeCrossing (kink b a) T).symm (inl c), q) := by
      have hthrough : through (substArc D.toPlanarArcCode.toArcDiagram
          fun i => (withActive (kink b a) T i).arcs) substSeam
            (inr ⟨(0 : Fin (d + 1)), inr ⟨c, (p : Fin 4)⟩⟩) =
          inr ⟨(0 : Fin (d + 1)), inr ⟨c, q⟩⟩ := by
        show (throughStep _ substSeam)^[_]
          (inr ⟨0, (kink b a).arcs.pair (inr ⟨c, (p : Fin 4)⟩)⟩ : CurlEnd b a T) = _
        rw [pair_kink (p : Fin 4) hp c]
        exact iterate_throughStep_fixed rfl _
      let x₀ : ArcEnd (Σ i, Fin (withActive (kink b a) T i).numCrossings) (fun _ => 4) 0 :=
        inr ⟨⟨0, c⟩, (p : Fin 4)⟩
      have hpair : (D.toPlanarArcCode.toArcDiagram.subst fun i =>
          (withActive (kink b a) T i).arcs).pair x₀ = inr ⟨⟨0, c⟩, q⟩ := by
        simp only [ArcDiagram.subst]
        erw [hthrough]
        rfl
      show OrientedTangleDiagram.dartOf (reindexEnd finSigmaFinEquiv
        ((D.toPlanarArcCode.toArcDiagram.subst fun i => (withActive (kink b a) T i).arcs).pair
          ((fun x : Σ i, Fin (withActive (kink b a) T i).numCrossings =>
            (inr ⟨x, (p : Fin 4)⟩ : ArcEnd _ (fun _ => 4) 0))
            (finSigmaFinEquiv.symm ((holeCrossing (kink b a) T).symm (inl c)))))) = _
      rw [symm_holeCrossing]
      erw [hpair]
      rfl
    rw [e]
    refine ⟨rfl, ?_⟩
    rcases hp with hp | hp <;> subst hp
    exacts [.inr rfl, .inl rfl]
  refine ⟨fun h => ?_, key v⟩
  have := key _ h
  rwa [Diagram.PD.edge_edge] at this

variable {s : (D.composite (withActive (strand a) T) J ν hJ).toCode.1.State}
  {t : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.State}
  (hw : ∀ c, holeState (kink b a) T t c = decide ((kink b a).sign c ≠ 1))

/-- The resolution along the directions pairs the two darts of the circle. -/
theorem smooth_kink_pair (b a : Bool) (c : Fin (kink b a).numCrossings) (p : Fin 4)
    (hp : p = 1 ∨ p = 2) :
    (crossingSmoothing ((kink b a).oddOver c) (decide ((kink b a).sign c ≠ 1))).pair p =
      if p = 1 then 2 else 1 := by
  revert c p
  revert b a
  decide +kernel

include hw in
/-- So does the arc of the state. -/
theorem isLoopDart_smooth (v : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.Dart) :
    IsLoopDart D T J' ν' hJ'
        ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.smooth t v) ↔
      IsLoopDart D T J' ν' hJ' v := by
  have key : ∀ v, IsLoopDart D T J' ν' hJ' v → IsLoopDart D T J' ν' hJ'
      ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.smooth t v) := by
    rintro ⟨k, p⟩ ⟨c, rfl, hp⟩
    refine ⟨c, Diagram.PD.smooth_fst _ _ _, ?_⟩
    have e := smooth_kink_pair b a c p hp
    rw [← hw c] at e
    rw [show ((D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.smooth t
        ((holeCrossing (kink b a) T).symm (inl c), p)).2 = if (p : Fin 4) = 1 then 2 else 1 from ?_]
    · rcases hp with hp | hp <;> subst hp
      exacts [.inr rfl, .inl rfl]
    · refine Eq.trans ?_ e
      have hodd : (D.composite (withActive (kink b a) T) J' ν' hJ').oddOver
          ((holeCrossing (kink b a) T).symm (inl c)) = (kink b a).oddOver c := by
        exact congrArg (fun x : Σ i, Fin (withActive (kink b a) T i).numCrossings =>
          (withActive (kink b a) T x.1).oddOver x.2) (symm_holeCrossing T c)
      have hs : ∀ (o w : Bool) (p : ZMod 4),
          (bif (decide (p = 1 ∨ p = 3) == o) == w then p + 1 else p - 1 : ZMod 4) =
            (crossingSmoothing o w).pair (p : Fin 4) := by
        intro o w p
        fin_cases p <;> cases o <;> cases w <;> rfl
      rw [← hs, ← hodd]
      refine (apply_ite Prod.snd _ _ _).trans ?_
      simp only [cond_eq_ite, beq_iff_eq]
      exact if_congr Iff.rfl rfl rfl
  refine ⟨fun h => ?_, key v⟩
  have := key _ h
  rwa [Diagram.PD.smooth_involutive] at this

include hw in
/-- **The circle of the curl and the strand lie on two regions.** -/
theorem loop_region_ne_strand_region
    (h : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))))
    (c : Fin (kink b a).numCrossings) {p q}
    (hp : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.LiesOnPiece
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2 t
      (holePoint D T J' ν' hJ' (inl (c, 1))) p)
    (hq : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.LiesOnPiece
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2 t
      (holePoint D T J' ν' hJ' (inl (c, 0))) q) :
    (stateSurface h (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
        (endPiece h.seamOf (inr q)) ≠
      (stateSurface h (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
        (endPiece h.seamOf (inr p)) := by
  intro e
  let lab : TwoPoint (D.composite (withActive (strand a) T) J ν hJ).toCode.1
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1 → Prop
    | inr (inl v) => IsLoopDart D T J' ν' hJ' v
    | _ => False
  have hor : ∀ v, IsLoopDart D T J' ν' hJ' v → ¬ IsDisoriented _ t v.1 := by
    rintro ⟨k, i⟩ ⟨c, rfl, -⟩ hd
    refine hd ?_
    rw [Diagram.PD.orientedState_apply]
    refine Eq.trans (hw c) ?_
    show decide (OrientedTangleDiagram.sign (kink b a) c ≠ 1) =
      (((D.composite (withActive (kink b a) T) J' ν' hJ').start
          (inr ⟨(holeCrossing (kink b a) T).symm (inl c), (0 : Fin 4)⟩) ==
        (D.composite (withActive (kink b a) T) J' ν' hJ').start
          (inr ⟨(holeCrossing (kink b a) T).symm (inl c), (1 : Fin 4)⟩)) ==
        (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.oddOver
          ((holeCrossing (kink b a) T).symm (inl c)))
    have key : ∀ x y o : Bool, decide ((if ((x == y) != o) = true then (1 : ℤ) else -1) ≠ 1) =
        ((x == y) == (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == o)) := by
      intro x y o; cases x <;> cases y <;> cases o <;> rfl
    refine (key _ _ _).trans ?_
    exact congrArg (fun x : Σ i, Fin (withActive (kink b a) T i).numCrossings =>
      (((withActive (kink b a) T x.1).start (inr ⟨x.2, (0 : Fin 4)⟩) ==
        (withActive (kink b a) T x.1).start (inr ⟨x.2, (1 : Fin 4)⟩)) ==
        (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) ==
          (withActive (kink b a) T x.1).oddOver x.2))) (symm_holeCrossing T c).symm
  have hstep : ∀ x y, PointStep (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))
      (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False) x y → lab x = lab y := by
    rintro x y (rfl | rfl | rfl | hj)
    · rcases x with x | (v | l)
      exacts [by rcases x with v | l <;> rfl, propext (isLoopDart_edge D T J' ν' hJ' v).symm, rfl]
    · rcases x with x | (v | l)
      · rcases x with v | l <;> rfl
      · refine propext (Iff.symm ?_)
        show IsLoopDart D T J' ν' hJ' (Diagram.PD.markStop _ _ t v) ↔ _
        by_cases hd : IsDisoriented _ t v.1
        · rw [Diagram.PD.markStop, if_pos (show Diagram.PD.IsDisorientedAt _ _ t v.1 from hd)]
        · rw [Diagram.PD.markStop, if_neg (show ¬ Diagram.PD.IsDisorientedAt _ _ t v.1 from hd)]
          exact isLoopDart_smooth D T J' ν' hJ' hw v
      · rfl
    · have hfix : ∀ u, lab u → pointSeam
          (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t)) u = u := by
        rintro ((v | l) | (v | l)) hu
        exacts [hu.elim, hu.elim, dif_neg (hor v hu), hu.elim]
      have hmark : ∀ (μ : RecordMark (D.composite (withActive (strand a) T) J ν hJ) s ⊕
          RecordMark (D.composite (withActive (kink b a) T) J' ν' hJ') t) (i : Bool),
          ¬ lab (markPoint μ i) := by
        rintro (y | y) i hy
        · exact hy
        · exact hor _ hy (Diagram.PD.markDart _ _ t (y, i)).2
      refine propext ⟨fun hx => (hfix x hx).symm ▸ hx, fun hy => ?_⟩
      rcases x with (v | l) | (v | l)
      · simp only [pointSeam] at hy
        split at hy
        exacts [absurd hy (hmark _ _), hy]
      · exact hy
      · simp only [pointSeam] at hy
        split at hy
        exacts [absurd hy (hmark _ _), hy]
      · exact hy
    · rcases hj with ⟨u, v, z, rfl, rfl, -, hv⟩ | ⟨x, rfl, rfl⟩ | ⟨_, _, hf, -⟩
      · rcases v with v | l
        · exact propext (iff_of_false not_false (not_isLoopDart_of_isAtMarkedPoint D T J' ν' hJ' hv))
        · rfl
      · rcases x with ⟨j, c', i⟩ | l | ⟨j, l⟩
        · refine propext (iff_of_false not_false ?_)
          rintro ⟨c'', h, -⟩
          exact inr_ne_inl ((Equiv.injective _) h)
        all_goals rfl
      · exact hf.elim
  have e' := congrArg (pieceClassEquiv h _ _ fun _ _ => Iff.rfl) e
  change Quot.mk _ (piecePoint (endPiece h.seamOf (inr q))) =
    Quot.mk _ (piecePoint (endPiece h.seamOf (inr p))) at e'
  rw [mk_piecePoint_endPiece h _ (.inr hq), mk_piecePoint_endPiece h _ (.inr hp)] at e'
  have e'' := congrArg (Quot.lift lab hstep) e'
  obtain ⟨_, -, h₀⟩ := (iff_of_eq e'').2 ⟨c, rfl, .inl rfl⟩
  rcases h₀ with h₀ | h₀ <;> exact absurd h₀ (by decide : ¬ (0 : ZMod 4) = _)

variable {ω : Rˣ}

include hw in
/-- The circle joined to the strand is the sum of the two dots. -/
theorem ofSurface_split
    (h : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' id (a := s) (a' := t))))
    {c : Fin (kink b a).numCrossings} (hc : (kink b a).sign c = 1) {p q}
    (hp : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.LiesOnPiece
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2 t
      (holePoint D T J' ν' hJ' (inl (c, 1))) p)
    (hq : (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.1.LiesOnPiece
      (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2 t
      (holePoint D T J' ν' hJ' (inl (c, 0))) q) :
    let Y := stateSurface h (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)
    (DisCob.ofSurface (stateSurface h (ActJoin D T J ν hJ J' ν' hJ' fun x y =>
        ∃ c, (kink b a).sign c = 1 ∧ x = inr (inl (c, 0)) ∧ y = inr (inl (c, 1)))) :
      stateObject R ω (D.composite (withActive (strand a) T) J ν hJ) s ⟶
        stateObject R ω (D.composite (withActive (kink b a) T) J' ν' hJ') t) =
      DisCob.ofSurface (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf (inr q))) 1)) +
        DisCob.ofSurface (Y.withDots (Pi.single (Y.regionOf (endPiece Y.seamOf (inr p))) 1)) := by
  refine ofSurface_ofJoins_neck h (loop_region_ne_strand_region D T J ν hJ J' ν' hJ' hw h c hp hq)
    (fun u v ⟨x, y, hxy, hu, hv⟩ => ⟨x, y, hxy.imp_right (Or.imp_right
      fun ⟨_, _, hf, _⟩ => hf.elim), hu, hv⟩) (fun u v huv => ?_) ?_
  · obtain ⟨x, y, hxy, hu, hv⟩ := huv
    rcases hxy with hxy | hxy | ⟨x', y', ⟨c', -, rfl, rfl⟩, rfl, rfl⟩
    · exact .inl ⟨x, y, .inl hxy, hu, hv⟩
    · exact .inl ⟨x, y, .inr (.inl hxy), hu, hv⟩
    · obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) c c'
      cases hu with | inr hu => cases hv with | inr hv =>
      rw [liesOn_unique hu hq, liesOn_unique hv hp]
      exact .inr ⟨rfl, rfl⟩
  · exact ⟨inr q, inr p, ⟨_, _, .inr (.inr ⟨inr (inl (c, 0)), inr (inl (c, 1)),
      ⟨c, hc, rfl, rfl⟩, rfl, rfl⟩), .inr hq, .inr hp⟩, rfl, rfl⟩

/-- **At `ω ^ 2 = -1` an entry of a first move is the one surface with the split circle.** -/
theorem isKinkMap_iff_isActEntry (hω : (ω : R) ^ 2 = -1)
    {φ : recordComplex R ω (D.composite (withActive (strand a) T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive (kink b a) T) J' ν' hJ')} :
    IsKinkMap b a φ ↔
      ∀ s t, IsActEntry D T J ν hJ J' ν' hJ' (KinkAllowed b a) s t (chainEntry φ s t) := by
  refine forall_congr' fun s => forall_congr' fun t => ?_
  constructor
  · rintro (⟨⟨hout, hw⟩, hcase⟩ | ⟨hno, hx⟩)
    · rcases hcase with ⟨hneg, h, hx⟩ | ⟨c, y, z, hc, ⟨h, e, hp, rfl⟩, ⟨_, e', hq, rfl⟩, hx⟩
      · refine .inl ⟨hout, 1, id, _, ⟨hw, rfl, rfl, rfl⟩, h, hx.trans ?_⟩
        rw [one_smul]
        exact congrArg DisCob.ofSurface (congrArg (fun j => stateSurface h
          (ActJoin D T J ν hJ J' ν' hJ' j)) (funext fun x => funext fun y =>
            propext ⟨False.elim, fun ⟨c, hc, _⟩ => hneg c hc⟩))
      · refine .inl ⟨hout, 1, id, _, ⟨hw, rfl, rfl, rfl⟩, h, hx.trans ?_⟩
        rw [one_smul, kinkDotCoeff_eq_neg_one hω, neg_one_smul, sub_neg_eq_add]
        cases hp with | inr hp => cases hq with | inr hq =>
        exact (add_comm _ _).trans (ofSurface_split D T J ν hJ J' ν' hJ' hw h hc hp hq).symm
    · exact .inr ⟨fun hout k mate join hk => hno ⟨hout, hk.1⟩, hx⟩
  · rintro (⟨hout, k, mate, join, ⟨hw, rfl, rfl, rfl⟩, h, hx⟩ | ⟨hno, hx⟩)
    · refine .inl ⟨⟨hout, hw⟩, ?_⟩
      rw [one_smul] at hx
      by_cases hc : ∃ c, (kink b a).sign c = 1
      · obtain ⟨c, hc⟩ := hc
        obtain ⟨p, hp⟩ := exists_liesOn
          (o := (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2) (s := t)
          (holePoint D T J' ν' hJ' (inl (c, 1)))
        obtain ⟨q, hq⟩ := exists_liesOn
          (o := (D.composite (withActive (kink b a) T) J' ν' hJ').toCode.2) (s := t)
          (holePoint D T J' ν' hJ' (inl (c, 0)))
        refine .inr ⟨c, _, _, hc, ⟨h, _, .inr hp, rfl⟩, ⟨h, _, .inr hq, rfl⟩, hx.trans ?_⟩
        rw [kinkDotCoeff_eq_neg_one hω, neg_one_smul, sub_neg_eq_add]
        exact (ofSurface_split D T J ν hJ J' ν' hJ' hw h hc hp hq).trans (add_comm _ _)
      · exact .inl ⟨not_exists.1 hc, h, hx.trans (congrArg DisCob.ofSurface (congrArg
          (fun j => stateSurface h (ActJoin D T J ν hJ J' ν' hJ' j)) (funext fun x => funext fun y =>
            propext ⟨fun ⟨c, h', _⟩ => hc ⟨c, h'⟩, False.elim⟩)))⟩
    · exact .inr ⟨fun hall => hno hall.1 1 id _ ⟨hall.2, rfl, rfl, rfl⟩, hx⟩

end curl

end ClarkMorrisonWalker

end
