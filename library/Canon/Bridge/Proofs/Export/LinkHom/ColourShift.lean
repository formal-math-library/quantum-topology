/-
Labellings of the pieces that agree outside the hole of a step, and the readings of the step.
-/
import Canon.Bridge.Proofs.BarNatan.ActLoop
import Canon.Bridge.Proofs.BarNatan.DressedTwist
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ActJoins
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeSmoothing

/-!
# Colours that agree outside the hole of a step

The colours on the left of two records agree outside the hole of an interaction between them.
Labellings of the pieces of the two diagrams that agree there agree along all the relations of the
step between the codes, so a reading of a Reidemeister step keeps every pair of left colourings
that agree outside the hole.

## Main results

* `Export.leftColour_eq_of_actJoin`: the colours on the left agree outside the hole;
* `Export.relAgree_toKnot_of_actJoin`: so do labellings, along the relations of the step;
* `Export.compat_xor_of_relAgree`: readings of moves keep the colours changed by such labellings.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Export

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode
open ClarkMorrisonWalker (codePoint ActJoin outsidePoint outsideKind outsidePoint_eq)
open Canon.LinkHomology (MarkedPoint SameThrough DressedStep ReidemeisterMove StepRel)

section Labels

variable {E : Canon.LinkDiagram} {δ : MarkedPoint E.toUnorientedDiagram → Bool}

/-- Points joined through crossings have one label. -/
theorem apply_eq_of_sameThrough (hδ : E.IsPieceLabelling δ) {S : Finset (Fin E.numCrossings)}
    {p q : MarkedPoint E.toUnorientedDiagram} (h : SameThrough E.toUnorientedDiagram S p q) :
    δ p = δ q := by
  rcases h with rfl | ⟨x, y, rfl, rfl, h⟩
  · rfl
  induction h with
  | rel x y h =>
    rcases h with rfl | rfl
    · exact (hδ.edge x).symm
    · exact (Canon.LinkHomology.label_slot hδ x.1 x.2).trans
        ((congrArg (fun c => δ (.inl (c, 0)))
          (show (E.toUnorientedDiagram.passThrough S x).1 = x.1 by
            simp only [Canon.UnorientedDiagram.passThrough]; split <;> rfl)).symm.trans
          (Canon.LinkHomology.label_slot hδ _ _).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Two names of one place have one label. -/
theorem apply_eq_of_samePlace (hδ : ∀ x, δ (.inl (E.edge x)) = δ (.inl x))
    {p q : MarkedPoint E.toUnorientedDiagram} (h : E.SamePlace p q) : δ p = δ q := by
  rcases h with rfl | ⟨z, rfl, rfl⟩
  · rfl
  · exact hδ z

end Labels

section Strands

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (P : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion P → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop P)) ≃ D.SeamLoop P) (hJ : D.IsRegionGluing P J)
  {δ : MarkedPoint (D.composite P J ν hJ).linkCode.toUnorientedDiagram → Bool}

/-- The label of a place is that of the strand through it. -/
theorem apply_placePoint_of_onStrand (hδ : (D.composite P J ν hJ).linkCode.IsPieceLabelling δ)
    {through : Bool} {u v : Place P}
    (h : D.toPlanarArcCode.toArcDiagram.OnStrand (fun i => (P i).toTangleDiagram) through u v) :
    δ (D.placePoint P J ν hJ u) = δ (D.placePoint P J ν hJ v) := by
  replace h := (curveSetoid_iff_eqvGen _ _ u v).1 h
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · exact apply_eq_of_sameThrough hδ (D.sameThrough_placePoint_of_curve P J ν hJ
        ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl rfl))) ∅)
    · rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      iterate 3
        exact apply_eq_of_sameThrough hδ (D.sameThrough_placePoint_of_curve P J ν hJ
          ((curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inr rfl))) ∅)
      refine (apply_eq_of_sameThrough hδ (D.sameThrough_placePoint_dart P J ν hJ i c p ∅)).trans
        (Eq.trans ?_ (apply_eq_of_sameThrough hδ
          (D.sameThrough_placePoint_dart P J ν hJ i c _ ∅)).symm)
      have hslot : ∀ q q' : Fin 4,
          δ (Sum.inl ((D.composite P J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) q)) =
            δ (Sum.inl ((D.composite P J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) q')) :=
        fun _ _ =>
        (Canon.LinkHomology.label_slot hδ _ _).trans (Canon.LinkHomology.label_slot hδ _ _).symm
      exact hslot _ _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The label at the marked point of a dart is that of the point of the dart. -/
theorem apply_placePoint_dartPoint (hδ : (D.composite P J ν hJ).linkCode.IsPieceLabelling δ)
    (y : Fin (D.composite P J ν hJ).numCrossings × ZMod 4) :
    δ (D.placePoint P J ν hJ (dartPoint (fun i => (P i).toTangleDiagram) y)) =
      δ ((codePoint (D.composite P J ν hJ)).symm (Sum.inl y)) := by
  obtain ⟨k, p⟩ := y
  obtain ⟨⟨i, c⟩, rfl⟩ := (finSigmaFinEquiv (n := fun i => (P i).numCrossings)).surjective k
  have e : dartPoint (fun i => (P i).toTangleDiagram)
      (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings), p) =
        (Sum.inr ⟨i, Sum.inr ⟨c, (p : Fin 4)⟩⟩ : Place P) := by
    show (fun w : Σ i, Fin (P i).numCrossings =>
      (Sum.inr ⟨w.1, Sum.inr ⟨w.2, (p : Fin 4)⟩⟩ : Place P))
        (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings))) = _
    rw [Equiv.symm_apply_apply]
  rw [e]
  refine (apply_eq_of_sameThrough hδ (D.sameThrough_placePoint_dart P J ν hJ i c p ∅)).trans
    (congrArg δ ((Equiv.eq_symm_apply _).2 ?_))
  exact congrArg Sum.inl ((D.composite P J ν hJ).slotDart_dartSlot _ _)

end Strands

/-- Labellings of two codes agree along the relations of a step between them. -/
structure RelAgree {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y)
    (f : X.1.Dart ⊕ Fin X.1.loops → Bool) (g : Y.1.Dart ⊕ Fin Y.1.loops → Bool) : Prop where
  /-- A kept dart keeps its label. -/
  dart : ∀ x y, s.dart x y → g (Sum.inl y) = f (Sum.inl x)
  /-- A kept circle keeps its label. -/
  loop : ∀ k l, s.loop k l → g (Sum.inr l) = f (Sum.inr k)
  /-- A circle has the label of the darts onto whose strands it comes. -/
  loopDart : ∀ k y, s.loopDart k y → g (Sum.inl y) = f (Sum.inr k)
  /-- A dart has the label of the circles that come off its strand. -/
  dartLoop : ∀ x l, s.dartLoop x l → g (Sum.inr l) = f (Sum.inl x)

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A strand followed to an end of the hole lies on the strand through that end. -/
theorem onStrand_of_leadsTo {x : ArcEnd (Fin L.numCrossings) (fun _ => 4) s₀.length}
    {q : Fin s₀.length} (h : L.toTangleDiagram.LeadsTo x q) :
    D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L T) true
      (Sum.inr ⟨0, x⟩) (Sum.inl (Sum.inr ⟨0, q⟩)) := by
  let r := (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
    fun i => (pieces L T i).arcs) (strandSeam_involutive (pieces L T) true))
  have hrel : ∀ u v, (v = substArc D.toPlanarArcCode.toArcDiagram
      (fun i => (pieces L T i).arcs) u ∨ v = strandSeam (pieces L T) true u) → r.r u v :=
    fun u v h => (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ h)
  have key : ∀ n, r.r (Sum.inr ⟨0, x⟩) (Sum.inr ⟨0, L.toTangleDiagram.follow n x⟩) := by
    intro n
    induction n with
    | zero => exact hrel _ _ (.inl rfl)
    | succ n ih =>
      refine r.trans ih ?_
      rw [show L.toTangleDiagram.follow (n + 1) x =
        Sum.elim Sum.inl (fun y => L.arcs.pair (Sum.inr ⟨y.1, y.2 + 2⟩))
          (L.toTangleDiagram.follow n x) from Function.iterate_succ_apply' _ _ _]
      rcases L.toTangleDiagram.follow n x with p | ⟨c, p⟩
      · exact r.refl _
      · exact r.trans (hrel _ (Sum.inr ⟨0, Sum.inr ⟨c, p + 2⟩⟩) (.inr rfl))
          (hrel _ _ (.inl rfl))
  refine r.trans ((congrArg (fun y => r.r (Sum.inr ⟨0, x⟩) (Sum.inr ⟨0, y⟩))
    (h : L.toTangleDiagram.follow (2 * L.numCrossings) x = Sum.inl q)).mp (key _)) ?_
  exact hrel _ _ (.inr rfl)

/-- The colours on the left agree outside the hole. -/
theorem leftColour_eq_of_actJoin
    {p : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram}
    {q : MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram}
    (h : ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
      (Sum.inr (codePoint _ q))) :
    (D.composite (withActive L' T) J' ν' hJ').leftColour q =
      (D.composite (withActive L T) J ν hJ).leftColour p := by
  rcases h with ⟨u, v, z, hu, hv, hp, hq⟩ | ⟨x, hx, hy⟩ | ⟨_, _, hf, -, -⟩
  · obtain rfl := Sum.inl_injective hu
    obtain rfl := Sum.inr_injective hv
    rw [ClarkMorrisonWalker.isAtMarkedPoint_iff] at hp hq
    exact (apply_eq_of_samePlace (OrientedTangleDiagram.isLeftColouring_leftColour _).edge
        hq).symm.trans ((D.leftColour_placePoint_inl_eq T J ν hJ J' ν' hJ' z).trans
      (apply_eq_of_samePlace (OrientedTangleDiagram.isLeftColouring_leftColour _).edge hp))
  · replace hx := (Sum.inl_injective hx).trans (outsidePoint_eq D T J ν hJ x)
    replace hy := (Sum.inr_injective hy).trans (outsidePoint_eq D T J' ν' hJ' x)
    obtain rfl := (codePoint _).injective hx
    obtain rfl := (codePoint _).injective hy
    rcases x with ⟨j, c, v⟩ | l | ⟨j, l⟩
    · exact D.leftColour_dart_eq T J ν hJ J' ν' hJ' j c v
    · exact D.leftColour_arcLoopNumber_eq T J ν hJ J' ν' hJ' l
    · exact D.leftColour_pieceLoopNumber_eq T J ν hJ J' ν' hJ' j l
  · exact hf.elim

variable
  {δ : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint
    (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Bool}

variable (hδ : (D.composite (withActive L T) J ν hJ).linkCode.IsPieceLabelling δ)
  (hδ' : (D.composite (withActive L' T) J' ν' hJ').linkCode.IsPieceLabelling δ')
  (hag : ∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
    (Sum.inr (codePoint _ q)) → δ' q = δ p)

include hδ hδ' hag

/-- **Labellings that agree outside the hole agree along the step.** -/
theorem relAgree_toKnot_of_actJoin (σ : LocalStep L L') :
    RelAgree (MovieStep.act D σ T J ν hJ J' ν' hJ').toKnot
      (δ ∘ (codePoint _).symm) (δ' ∘ (codePoint _).symm) := by
  have hz : ∀ z, δ' (D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z)) =
      δ (D.placePoint (withActive L T) J ν hJ (Sum.inl z)) := fun z =>
    hag _ _ (.inl ⟨_, _, z, rfl, rfl,
      (ClarkMorrisonWalker.isAtMarkedPoint_iff D T J ν hJ _ z).2 (.inl rfl),
      (ClarkMorrisonWalker.isAtMarkedPoint_iff D T J' ν' hJ' _ z).2 (.inl rfl)⟩)
  refine ⟨fun x y h => ?_, fun k l h => ?_, fun k y h => ?_, fun x l h => ?_⟩
  · rcases h with ⟨j, c, h1, h2, h3⟩ | ⟨c, c', h1, h2, q, -, hq, hq', -, -⟩
    · refine hag _ _ (.inr (.inl ⟨Sum.inl ⟨j, c, x.2⟩, ?_, ?_⟩))
      · rw [Equiv.apply_symm_apply]
        exact congrArg (fun y => Sum.inl (Sum.inl y)) (Prod.ext (Fin.ext h1) rfl)
      · rw [Equiv.apply_symm_apply]
        exact congrArg (fun y => Sum.inr (Sum.inl y)) (Prod.ext (Fin.ext h2) h3)
    · obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      obtain rfl := Fin.ext h1
      obtain rfl := Fin.ext h2
      refine (apply_placePoint_dartPoint D _ J' ν' hJ' hδ' _).symm.trans
        (Eq.trans ?_ (apply_placePoint_dartPoint D _ J ν hJ hδ _))
      have e : ∀ (M : OrientedTangleDiagram s₀) (c : Fin M.numCrossings) (p : ZMod 4),
          dartPoint (pieces M T) (finSigmaFinEquiv
            (⟨0, c⟩ : Σ i, Fin (pieces M T i).numCrossings), p) =
          Sum.inr ⟨0, Sum.inr ⟨c, (p : Fin 4)⟩⟩ := fun M c p => by
        show (fun w : Σ i, Fin (pieces M T i).numCrossings =>
          (Sum.inr ⟨w.1, Sum.inr ⟨w.2, (p : Fin 4)⟩⟩ : Place (withActive M T)))
            (finSigmaFinEquiv.symm (finSigmaFinEquiv _)) = _
        rw [Equiv.symm_apply_apply]
      erw [e L' c' y₂, e L c x₂]
      exact (apply_placePoint_of_onStrand D _ J' ν' hJ' hδ' (onStrand_of_leadsTo D T hq')).trans
        ((hz _).trans
          (apply_placePoint_of_onStrand D _ J ν hJ hδ (onStrand_of_leadsTo D T hq)).symm)
  · rcases D.eq_numbers_of_actLoop T J ν hJ J' ν' hJ' h with
      ⟨a, rfl, rfl⟩ | ⟨j, a, rfl, rfl⟩ | ⟨z, e, e'⟩
    · exact hag _ _ (.inr (.inl ⟨Sum.inr (Sum.inl a),
        congrArg Sum.inl (outsidePoint_eq D T J ν hJ (Sum.inr (Sum.inl a))).symm,
        congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' (Sum.inr (Sum.inl a))).symm⟩))
    · exact hag _ _ (.inr (.inl ⟨Sum.inr (Sum.inr ⟨j, a⟩),
        congrArg Sum.inl (outsidePoint_eq D T J ν hJ (Sum.inr (Sum.inr ⟨j, a⟩))).symm,
        congrArg Sum.inr (outsidePoint_eq D T J' ν' hJ' (Sum.inr (Sum.inr ⟨j, a⟩))).symm⟩))
    · exact (congrArg δ' e').trans ((hz z).trans (congrArg δ e).symm)
  · obtain ⟨q, z, h1, h2, h3⟩ := h
    have e : (Sum.inr k : MarkedPoint _) = D.placePoint (withActive L T) J ν hJ (Sum.inl z) := by
      rw [D.val_seamNumber T J ν hJ q h1]
      exact ((D.placePoint_eq_seam_iff _ J ν hJ _ _).2 h2).symm
    exact (apply_placePoint_dartPoint D _ J' ν' hJ' hδ' _).symm.trans
      ((apply_placePoint_of_onStrand D _ J' ν' hJ' hδ' h3).symm.trans
        ((hz z).trans (congrArg δ e).symm))
  · obtain ⟨q, z, h1, h2, h3⟩ := h
    have e : (Sum.inr l : MarkedPoint _) =
        D.placePoint (withActive L' T) J' ν' hJ' (Sum.inl z) := by
      rw [D.val_seamNumber T J' ν' hJ' q h1]
      exact ((D.placePoint_eq_seam_iff _ J' ν' hJ' _ _).2 h2).symm
    exact (congrArg δ' e).trans ((hz z).trans
      ((apply_placePoint_of_onStrand D _ J ν hJ hδ h3).trans
        (apply_placePoint_dartPoint D _ J ν hJ hδ _)))

end Act

section Readings

open Canon.LinkHomology (mirrorPoint)

variable {E E' : Canon.LinkDiagram}

/-- Labellings of the marked points agree along the relations of a step. -/
structure LabelsAgree (R : StepRel E E') (f : MarkedPoint E.toUnorientedDiagram → Bool)
    (g : MarkedPoint E'.toUnorientedDiagram → Bool) : Prop where
  /-- A kept crossing keeps its labels. -/
  crossing : ∀ c e, R.crossing c e → ∀ i, g (.inl (e, i)) = f (.inl (c, i))
  /-- A kept circle keeps its label. -/
  circle : ∀ k l, R.circle k l → g (.inr l) = f (.inr k)
  /-- A circle has the label of the slots onto whose strand it comes. -/
  circleSlot : ∀ k y, R.circleSlot k y → g (.inl y) = f (.inr k)
  /-- A slot has the label of the circles that come off its strand. -/
  slotCircle : ∀ x l, R.slotCircle x l → g (.inr l) = f (.inl x)

theorem LabelsAgree.of_swap {R : StepRel E E'} {f : MarkedPoint E.toUnorientedDiagram → Bool}
    {g : MarkedPoint E'.toUnorientedDiagram → Bool} (h : LabelsAgree R f g) :
    LabelsAgree R.swap g f :=
  ⟨fun c e hr i => (h.crossing e c hr i).symm, fun k l hr => (h.circle l k hr).symm,
    fun k y hr => (h.slotCircle y k hr).symm, fun x l hr => (h.circleSlot l x hr).symm⟩

variable {δ : MarkedPoint E.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint E'.toUnorientedDiagram → Bool} (hδ : E.IsPieceLabelling δ)
  (hδ' : E'.IsPieceLabelling δ')

include hδ hδ'

omit hδ' in
/-- Labellings that agree along a third move agree off its triangle. -/
theorem compatThree_of_labelsAgree (M : Canon.LinkHomology.ReidemeisterThreeData E E')
    (hc : ∀ c i, δ' (.inl (M.samePlace (Equiv.swap M.crossingA M.crossingB c), i)) =
      δ (.inl (c, i)))
    (hk : ∀ k, δ' (.inr (Fin.cast M.numFreeCircles_eq k)) = δ (.inr k)) :
    ReidemeisterMove.CompatThree M δ δ' := by
  refine ⟨fun x _ _ => ?_, hk⟩
  have slot : ∀ (c : Fin E.numCrossings) i, δ (.inl (c, i)) = δ (.inl (c, 0)) := fun c i =>
    Canon.LinkHomology.label_slot hδ c i
  have corners : ∀ k, δ (.inl (M.corner k, 0)) = δ (.inl (M.crossingA, 0)) := by
    intro k
    match k with
    | 0 => exact rfl
    | 1 =>
      rw [← slot _ M.t, show (M.corner 1, M.t) = E.edge (M.crossingA, M.s) from M.edge_ab.symm,
        hδ.edge, slot]
    | 2 =>
      rw [← slot _ (M.u + Canon.LinkHomology.cornerTurn M.s), ← hδ.edge,
        show E.edge (M.corner 2, M.u + Canon.LinkHomology.cornerTurn M.s) = _ from M.edge_ca, slot]
      rfl
  by_cases hx : ∃ k, M.corner k = x.1
  · obtain ⟨l, rfl⟩ := (M.corner_or_not x).2 hx
    rw [M.slidPoint_inl, M.slideEquiv_localSlot]
    obtain ⟨j, hj⟩ : ∃ j, j = Equiv.swap (0 : Fin 3) 1
        (Canon.LinkHomology.Triangle.slide l).1 := ⟨_, rfl⟩
    rw [← hj]
    have e : M.samePlace (M.corner j) = M.samePlace (Equiv.swap M.crossingA M.crossingB
        (M.corner (Equiv.swap 0 1 j))) := by
      refine congrArg M.samePlace ?_
      rw [show Equiv.swap M.crossingA M.crossingB (M.corner (Equiv.swap 0 1 j)) =
        M.corner (Equiv.swap 0 1 (Equiv.swap 0 1 j)) from M.corner_injective.swap_apply 0 1 _,
        Equiv.swap_apply_self]
    rw [e, hc, slot, corners]
    exact ((slot _ _).trans (corners l.1)).symm
  · have hx' : ∀ k, M.corner k ≠ x.1 := fun k e => hx ⟨k, e⟩
    have e : Equiv.swap M.crossingA M.crossingB x.1 = x.1 :=
      Equiv.swap_apply_of_ne_of_ne (fun e => hx' 0 e.symm) fun e => hx' 1 e.symm
    rw [M.slidPoint_inl, M.slideEquiv_of_not hx', ← e, hc]

/-- **Labellings that agree along a move are compatible with it.** -/
theorem moveCompat_of_labelsAgree (m : ReidemeisterMove E E')
    (h : LabelsAgree m.stepRel δ δ') : m.Compat δ δ' := by
  cases m with
  | one M =>
    rintro (x | k)
    · exact h.crossing x.1 _ rfl x.2
    · show δ' (Canon.LinkHomology.kinkPoint M.crossing M.s k) = δ (.inr k)
      rcases hp : Canon.LinkHomology.kinkPoint (D' := E'.toUnorientedDiagram) M.crossing M.s k
        with y | l
      · exact h.circleSlot k y ⟨y, hp,
          (Canon.UnorientedDiagram.mem_closureUnder_opposite_iff _ _).2 (Setoid.refl' _ _)⟩
      · exact h.circle k l hp
  | two M =>
    refine ⟨fun x => h.crossing x.1 _ rfl x.2, fun k q hq _ => ?_⟩
    refine (Canon.LinkHomology.label_eq_of_markedCircle hδ' hq).trans ?_
    rcases hp : M.freeCircle k with y | l
    · exact h.circleSlot k y ⟨y, hp,
        (Canon.UnorientedDiagram.mem_closureUnder_opposite_iff _ _).2 (Setoid.refl' _ _)⟩
    · exact h.circle k l hp
  | three M =>
    exact compatThree_of_labelsAgree hδ M (fun c i => h.crossing c _ rfl i)
      fun k => h.circle k _ rfl
  | mirrorThree M =>
    refine compatThree_of_labelsAgree (Canon.LinkHomology.isPieceLabelling_mirror hδ) M
      (fun c i => ?_) fun k => h.circle k _ rfl
    exact (Canon.LinkHomology.label_slot hδ' _ _).trans
      (((Canon.LinkHomology.label_slot hδ' _ i).symm.trans (h.crossing c _ rfl i)).trans
        ((Canon.LinkHomology.label_slot hδ _ _).trans
          (Canon.LinkHomology.label_slot hδ _ _).symm))

end Readings

/-- **A reading of a move keeps colours changed by labellings that agree along it.** -/
theorem compat_xor_of_relAgree {X Y : Σ P : Diagram.PD, P.Orientation}
    {s : Knot.MovieStep X Y} (μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))
    (hu : μ.Underlies s) (hs : s.kind = .reidemeister)
    {c δ : MarkedPoint (X.1.toLinkDiagram X.2).toUnorientedDiagram → Bool}
    {c' δ' : MarkedPoint (Y.1.toLinkDiagram Y.2).toUnorientedDiagram → Bool}
    (hδ : (X.1.toLinkDiagram X.2).IsPieceLabelling δ)
    (hδ' : (Y.1.toLinkDiagram Y.2).IsPieceLabelling δ') (hc : μ.Compat c c')
    (hag : RelAgree s (δ ∘ (Diagram.PD.codeDartPoint (P := X.1) (o := X.2)).symm)
      (δ' ∘ (Diagram.PD.codeDartPoint (P := Y.1) (o := Y.2)).symm)) :
    μ.Compat (fun p => c p ^^ δ p) fun p => c' p ^^ δ' p := by
  obtain ⟨hk, hd, hl, hld, hdl⟩ := hu
  obtain ⟨c₁, c₂, e₁, hstep, e₂⟩ := hc
  obtain ⟨S, S', pre, step, post⟩ := μ
  let δ₁ := fun q => δ (pre.inverse.point q)
  let δ₂ := fun q => δ' (post.point q)
  have a₁ : ∀ p, δ₁ (pre.point p) = δ p := fun p => congrArg δ (pre.point_inverse_point p)
  have hδ₁ : S.IsPieceLabelling δ₁ := Canon.LinkDiagram.IsPieceLabelling.of_point pre hδ a₁
  have hδ₂ : S'.IsPieceLabelling δ₂ :=
    Canon.LinkDiagram.IsPieceLabelling.point post hδ' fun _ => rfl
  have hX : ∀ x, (Diagram.PD.codeDartPoint (P := X.1) (o := X.2)).symm
      (.inl (X.1.slotDart X.2 x)) = .inl x := fun x => (Equiv.symm_apply_eq _).2 rfl
  have hY : ∀ y, (Diagram.PD.codeDartPoint (P := Y.1) (o := Y.2)).symm
      (.inl (Y.1.slotDart Y.2 y)) = .inl y := fun y => (Equiv.symm_apply_eq _).2 rfl
  have agree : LabelsAgree step.stepRel δ₁ δ₂ := by
    refine ⟨fun d e h i => ?_, fun k l h => ?_, fun k y h => ?_, fun x l h => ?_⟩
    · obtain ⟨a, rfl⟩ := pre.crossing.surjective d
      have := hag.dart _ _ ((hd (a, i) (post.crossing e, i)).2
        ⟨⟨e, ⟨_, rfl, h⟩, rfl⟩, rfl⟩)
      rw [Function.comp_apply, Function.comp_apply, hX, hY] at this
      exact this.trans (a₁ (.inl (a, i))).symm
    · obtain ⟨a, rfl⟩ := pre.circle.surjective k
      exact (hag.loop a (post.circle l) ((hl a _).2 ⟨l, ⟨_, rfl, h⟩, rfl⟩)).trans
        (a₁ (.inr a)).symm
    · obtain ⟨a, rfl⟩ := pre.circle.surjective k
      have := hag.loopDart a _ ((hld a (post.crossing y.1, y.2)).2
        (.inr ⟨y.1, .inl ⟨_, rfl, h⟩, rfl⟩))
      rw [Function.comp_apply, Function.comp_apply, hY] at this
      exact this.trans (a₁ (.inr a)).symm
    · obtain ⟨a, ha⟩ := pre.crossing.surjective x.1
      have := hag.dartLoop _ (post.circle l) ((hdl (a, x.2) _).2
        (.inl ⟨l, .inr ⟨_, rfl,
          (show (pre.crossing a, x.2) = x from Prod.ext ha rfl).symm ▸ h⟩,
          rfl⟩))
      rw [Function.comp_apply, Function.comp_apply, hX] at this
      refine this.trans ((a₁ (.inl (a, x.2))).symm.trans (congrArg δ₁ ?_))
      exact congrArg Sum.inl (Prod.ext ha rfl)
  refine ⟨fun q => c₁ q ^^ δ₁ q, fun q => c₂ q ^^ δ₂ q,
    fun p => congrArg₂ xor (e₁ p) (a₁ p), ?_, fun p => congrArg₂ xor (e₂ p) rfl⟩
  cases step with
  | move m => exact hstep.xor (moveCompat_of_labelsAgree hδ₁ hδ₂ m agree)
  | unmove m => exact hstep.xor (moveCompat_of_labelsAgree hδ₂ hδ₁ m agree.of_swap)
  | _ => exact absurd (hk.trans hs) Knot.MoveKind.noConfusion

section Keeps

open OrientedTangleDiagram (leftColour isLeftColouring_leftColour)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- **A reading of a move keeps all left colourings that agree outside the hole.** -/
theorem compat_of_actJoin (σ : LocalStep L L') (hσ : σ.kind = .reidemeister)
    (μ : DressedStep (D.composite (withActive L T) J ν hJ).linkCode
      (D.composite (withActive L' T) J' ν' hJ').linkCode)
    (hu : μ.Underlies (MovieStep.act D σ T J ν hJ J' ν' hJ').toKnot)
    (hc : μ.Compat (D.composite (withActive L T) J ν hJ).leftColour
      (D.composite (withActive L' T) J' ν' hJ').leftColour)
    {k : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram → Bool}
    {k' :
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Bool}
    (hk : (D.composite (withActive L T) J ν hJ).linkCode.IsLeftColouring k)
    (hk' : (D.composite (withActive L' T) J' ν' hJ').linkCode.IsLeftColouring k')
    (hag : ∀ p q, ActJoin D T J ν hJ J' ν' hJ' (fun _ _ => False) (Sum.inl (codePoint _ p))
      (Sum.inr (codePoint _ q)) → k' q = k p) :
    μ.Compat k k' := by
  have hδ := (isLeftColouring_leftColour _).isPieceLabelling hk
  have hδ' := (isLeftColouring_leftColour _).isPieceLabelling hk'
  have h := compat_xor_of_relAgree (X := (D.composite (withActive L T) J ν hJ).toCode)
    (Y := (D.composite (withActive L' T) J' ν' hJ').toCode)
    (s := (MovieStep.act D σ T J ν hJ J' ν' hJ').toKnot) μ hu hσ hδ hδ' hc
    (relAgree_toKnot_of_actJoin D T J ν hJ J' ν' hJ' hδ hδ' (fun p q hpq =>
      congrArg₂ xor (leftColour_eq_of_actJoin D T J ν hJ J' ν' hJ' hpq) (hag p q hpq)) σ)
  have e : ∀ {α : Type} (f g : α → Bool), (fun p => f p ^^ (f p ^^ g p)) = g := fun f g =>
    funext fun p => (by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) _ _
  exact e _ k ▸ e _ k' ▸ h

end Keeps

end Export

end

