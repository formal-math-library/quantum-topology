/-
The coloured complex of a composite tangle diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableSubst
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CompositeForm
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TangleMoves

/-!
# Coloured complexes of composites

With projectors in the boxes, the boxed complex of a composite tangle diagram is the operation of
the cabled outer diagram, with a box on each of its arcs, on the complexes of the pieces.

## Main results

* `BarNatan.OrientedTangleDiagram.compositesCompose`.
-/

open CategoryTheory

namespace BarNatan

open ArcDiagram

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The boxes of a tangle diagram are a start cut of its arcs. -/
theorem isStartCut_boxArc : IsStartCut T.arcs T.start T.boxArc where
  start_pair := T.start_pair
  isCut := T.isParallel_boxArc.isCut
  given_iff x := by
    refine ⟨fun hx => ⟨toLex (Sum.inl ⟨TangleDiagram.pointEquiv s.length T.numCrossings x, by
      rw [Equiv.symm_apply_apply]; exact hx⟩), _, rfl, Equiv.symm_apply_apply _ x⟩, ?_⟩
    rintro ⟨i | l, f, hf, rfl⟩
    · obtain rfl := Option.some_inj.1 hf
      exact i.2
    · cases hf
  card_none := by
    refine (Nat.card_congr (β := Fin T.arcs.loops) ?_).trans (Nat.card_fin _)
    exact
      { toFun := fun
          | ⟨Sum.inl _, h⟩ => absurd h (Option.some_ne_none _)
          | ⟨Sum.inr l, _⟩ => l
        invFun := fun l => ⟨toLex (Sum.inr l), rfl⟩
        left_inv := by
          rintro ⟨i | l, h⟩
          · exact absurd h (Option.some_ne_none _)
          · rfl
        right_inv := fun _ => rfl }

/-- In the cable with boxes every end of the diagram is joined to a hole. -/
theorem exists_colouredArcs_pair_inl (m : ℕ) (q : Fin (s.length * m)) :
    ∃ x, (T.colouredArcs m).pair (Sum.inl q) = Sum.inr x := by
  obtain ⟨⟨q₀, π⟩, rfl⟩ := finProdFinEquiv.surjective q
  obtain ⟨y, hy⟩ : ∃ y, (cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut).pair
      (Sum.inl q₀) = Sum.inr y := by
    have ho : ∀ u, ∃ j p, cutPair T.isParallel_boxArc.isCut (cutOld (fun _ : T.ArcBox => 1) u) =
        cutBox (fun _ : T.ArcBox => 1) (fun _ => 4) s.length j p := fun u => by
      rcases given_or_pair_given_or_not_cut (A := T.arcs) T.boxArc u with
        ⟨j, f, hf, p, rfl⟩ | ⟨j, f, hf, p, rfl⟩ | ⟨h2, h3⟩
      · exact ⟨_, _, cutPair_of_given _ hf p⟩
      · exact ⟨_, _, cutPair_of_pair_given _ hf p⟩
      · exfalso
        rcases hs : T.start u with _ | _
        · obtain ⟨j, f, hf, e⟩ := (T.isStartCut_boxArc.given_iff (T.arcs.pair u)).1
            (by rw [T.start_pair, hs]; rfl)
          exact h3 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨f, hf, e⟩)
        · obtain ⟨j, f, hf, e⟩ := (T.isStartCut_boxArc.given_iff u).1 hs
          exact h2 ⟨j, 0⟩ (cutPoint_eq_some_iff.2 ⟨f, hf, e⟩)
    obtain ⟨j, p, h⟩ := ho (Sum.inl q₀)
    exact ⟨_, h⟩
  have h1 := cable_pair_cableEnd m (T.colouredSizes_eq m)
    (cutBands T.arcs T.boxArc T.isParallel_boxArc.isCut) (Sum.inl q₀) π.rev
  rw [cableEnd_inl_val, Fin.rev_rev, hy] at h1
  exact ⟨_, h1⟩

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i)) (m : ℕ)

/-- The outer diagram with a box on every arc, cabled. -/
abbrev outerCable :
    ArcDiagram (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length * m) fun _ => m)
      (s.length * m) :=
  boxedCable (fun _ => rfl)
    (cutBands D.toPlanarArcCode.toArcDiagram D.outerArc D.isStartCut_outerArc.isCut)

/-- The boxes on the outer arcs are parallel. -/
theorem isParallel_outerArc :
    D.toPlanarArcCode.toArcDiagram.IsParallel (n := fun _ : D.OuterBox => 1) D.outerArc where
  isCut := D.isStartCut_outerArc.isCut
  next p p' _ hp := absurd hp (by omega)
  side_ne p p' _ hp := absurd hp (by omega)

/-- The cable of the outer diagram is drawable. -/
theorem isDrawable_outerCable : (D.outerCable m).IsDrawable :=
  ArcDiagram.isDrawable_cable _
    (ArcDiagram.isDrawable_cutBands D.isParallel_outerArc D.toPlanarArcCode.isRegions.1)

/-- The sizes of the holes of the cabled pieces. -/
abbrev cablePieceSizes : ∀ c, D.PieceHole T c → ℕ
  | Sum.inl i => fun x => (T i).colouredSizes m x
  | Sum.inr _ => fun _ => m + m

/-- The cabled pieces. -/
def cablePieceParts : ∀ c, ArcDiagram (D.PieceHole T c) (D.cablePieceSizes T m c)
    (cutSizes (fun i => (ss i).length * m) (fun _ : D.OuterBox => m) c)
  | Sum.inl i => (T i).colouredArcs m
  | Sum.inr _ => radial (m + m)

/-- The cabled pieces are drawable. -/
theorem isDrawable_cablePieceParts : ∀ c, (D.cablePieceParts T m c).IsDrawable
  | Sum.inl i => (T i).isDrawable_colouredArcs m
  | Sum.inr _ => isDrawable_radial _

/-- A cabled piece has the multiplied sizes. -/
theorem cablePieceSizes_eq : ∀ c x, D.cablePieceSizes T m c x = D.pieceSizes T c x * m
  | Sum.inl i, x => (T i).colouredSizes_eq m x
  | Sum.inr _, _ => (Nat.two_mul m).symm

/-- The directions at the marked points of the outer diagram and of the pieces with their
boxes. -/
def pieceOut : SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1)
    s.length (D.PieceHole T) (D.pieceSizes T) → Bool
  | Sum.inl x => boxedOut (isStart ss s) x
  | Sum.inr ⟨Sum.inl i, x⟩ => boxedOut (T i).start x
  | Sum.inr ⟨Sum.inr _, Sum.inl q⟩ => !decide ((q : ℕ) = 1)
  | Sum.inr ⟨Sum.inr _, Sum.inr y⟩ => decide ((y.2 : ℕ) = 1)

/-- The outer cable has the multiplied sizes. -/
theorem outerCable_sizes : ∀ c,
    cutSizes (fun i => (ss i).length * m) (fun _ : D.OuterBox => m) c =
      cutSizes (fun i => (ss i).length) (fun _ : D.OuterBox => 1) c * m :=
  boxedCable_sizes fun _ => rfl

/-- The outer cable pairs copies as the outer diagram with reversed index. -/
theorem outerCable_pair (x : BoxedEnd (Fin d) D.OuterBox (fun i => (ss i).length) s.length)
    (p : Fin m) :
    (D.outerCable m).pair (cableEnd m (D.outerCable_sizes m) (x, p)) =
      cableEnd m (D.outerCable_sizes m) ((cutBands D.toPlanarArcCode.toArcDiagram D.outerArc
        D.isStartCut_outerArc.isCut).pair x, p.rev) :=
  cable_pair_cableEnd m _ _ x p

/-- A cabled piece pairs copies as the piece with reversed index. -/
theorem cablePieceParts_pair : ∀ c x (p : Fin m), (D.cablePieceParts T m c).pair
      (innerCableEnd (D.outerCable_sizes m) (D.cablePieceSizes_eq T m) c (x, p)) =
    innerCableEnd (D.outerCable_sizes m) (D.cablePieceSizes_eq T m) c
      ((D.pieceParts T c).pair x, p.rev)
  | Sum.inl i, x, p => by
    have key : ∀ y, innerCableEnd (D.outerCable_sizes m) (D.cablePieceSizes_eq T m)
        (toLex (Sum.inl i)) y = cableEnd m ((T i).colouredSizes_eq m) y := by
      rintro ⟨_ | _, _⟩ <;> rfl
    refine (congrArg ((T i).colouredArcs m).pair (key _)).trans
      ((cable_pair_cableEnd m _ _ x p).trans (key _).symm)
  | Sum.inr j, Sum.inl q, p =>
    congrArg (fun q : Fin (m + m) =>
      (Sum.inr ⟨(0 : Fin 1), q⟩ : ArcEnd (Fin 1) (fun _ => m + m) (m + m))) (Fin.ext rfl)
  | Sum.inr j, Sum.inr ⟨u, q⟩, p =>
    congrArg (fun q : Fin (m + m) => (Sum.inl q : ArcEnd (Fin 1) (fun _ => m + m) (m + m)))
      (Fin.ext (congrArg (fun r : Fin m => (r : ℕ) + m * (q : ℕ)) (Fin.rev_rev p).symm))

/-- A cabled piece has no loops. -/
theorem cablePieceParts_loops : ∀ c, (D.cablePieceParts T m c).loops = 0
  | Sum.inl _ => Nat.mul_zero m
  | Sum.inr _ => rfl

/-- An arc reverses the direction between its ends. -/
theorem pieceOut_substArc : ∀ z, D.pieceOut T (substArc (cutBands D.toPlanarArcCode.toArcDiagram
      D.outerArc D.isStartCut_outerArc.isCut) (D.pieceParts T) z) = !D.pieceOut T z
  | Sum.inl x => D.isStartCut_outerArc.boxedOut_cutPair x
  | Sum.inr ⟨Sum.inl i, x⟩ => (T i).isStartCut_boxArc.boxedOut_cutPair x
  | Sum.inr ⟨Sum.inr _, Sum.inl _⟩ => (Bool.not_not _).symm
  | Sum.inr ⟨Sum.inr _, Sum.inr _⟩ => rfl

/-- A seam reverses the direction between its two sides. -/
theorem pieceOut_seam : ∀ c q, D.pieceOut T (Sum.inr ⟨c, Sum.inl q⟩) =
    !D.pieceOut T (Sum.inl (Sum.inr ⟨c, q⟩))
  | Sum.inl i, q => ((T i).start_outer q).trans (Bool.not_not _).symm
  | Sum.inr _, _ => rfl

variable {R : Type} [CommRing R] {C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
  (hC : boundedAbove C)

/-- The complexes in the holes of the cabled pieces. -/
noncomputable def pieceSlots (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) :
    ∀ c x, CochainComplex (Mat_ (ShiftedDotted R (D.cablePieceSizes T m c x))) ℤ
  | Sum.inl i => (T i).colouredSlots R m C
  | Sum.inr _ => fun _ => C

include hC in
/-- The complexes in the slots of the pieces are bounded above. -/
theorem boundedAbove_pieceSlots : ∀ c x, boundedAbove (D.pieceSlots T m C c x)
  | Sum.inl i => (T i).boundedAbove_colouredSlots R m C hC
  | Sum.inr _ => fun _ => hC

/-- The cable of the joined pieces has the multiplied sizes. -/
theorem cableSigmaSizes_eq (x : Σ c, D.PieceHole T c) :
    D.cablePieceSizes T m x.1 x.2 = D.pieceSizes T x.1 x.2 * m :=
  D.cablePieceSizes_eq T m x.1 x.2

/-- The holes of the cabled composite have the cabled sizes. -/
theorem compositeHole_cableSizes (c : Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T) :
    D.cablePieceSizes T m ((D.compositeHole T).symm c).1 ((D.compositeHole T).symm c).2 =
      cutSizes (fun _ => 4 * m) (fun _ : D.CompositeBox T => m) c := by
  rw [D.cablePieceSizes_eq T m, D.compositeHole_sizes T c,
    boxedCable_sizes (ksm := fun _ => 4 * m) (ks := fun _ => 4) (fun _ => rfl) c]

/-- The directions of the pieces are those of the composite. -/
theorem pieceOut_substIncl {n : ℕ} (J : D.PieceRegion T → Fin n)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J) :
    ∀ u, D.pieceOut T (substIncl u) = boxedOut (D.composite T J ν hJ).start
      (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) u) := by
  rintro (q | ⟨⟨i | j, x⟩, r⟩)
  · rfl
  · rcases x with c | b
    · exact congrArg (fun y : Σ i, Fin (T i).numCrossings =>
        (T y.1).start (Sum.inr ⟨y.2, (r : Fin 4)⟩)) (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩).symm
    · rfl
  · rfl

/-- Joining commutes with cabling of ends. -/
theorem joinEnd_cableEnd
    (u : ArcEnd (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length) (π : Fin m) :
    joinEnd (D.compositeHole T) (D.compositeHole_cableSizes T m)
        (cableEnd m (D.cableSigmaSizes_eq T m) (u, π)) =
      cableEnd m (boxedCable_sizes fun _ => rfl)
        (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) u, π) := by
  rcases u with q | ⟨x, r⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext rfl))

/-- The cable of the boxed composite pairs as the substituted cables. -/
theorem boxedCable_pair_joinEnd {n : ℕ} {J : D.PieceRegion T → Fin n}
    {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T} {hJ : D.IsRegionGluing T J}
    {G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
      (cutSizes (fun _ => 4) fun _ => 1) s.length}
    (hform : IsBoxedForm (D.composite T J ν hJ).arcs (boxedOut (D.composite T J ν hJ).start) G)
    (hGp : ∀ x, G.pair (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) =
      joinEnd (D.compositeHole T) (D.compositeHole_sizes T) (((cutBands
        D.toPlanarArcCode.toArcDiagram D.outerArc
        D.isStartCut_outerArc.isCut).subst (D.pieceParts T)).pair x)) :
    ∀ z, (boxedCable (ksm := fun _ => 4 * m) (fun _ => rfl) G).pair
        (joinEnd (D.compositeHole T) (D.compositeHole_cableSizes T m) z) =
      joinEnd (D.compositeHole T) (D.compositeHole_cableSizes T m)
        (((D.outerCable m).subst (D.cablePieceParts T m)).pair z) := by
  classical
  refine joinEnd_pair_of_rel fun z => ?_
  obtain ⟨⟨u, π⟩, rfl⟩ :=
    (cableEnd m (k := s.length) fun x : Σ c, D.PieceHole T c =>
      D.cablePieceSizes_eq T m x.1 x.2).surjective z
  obtain ⟨p, rfl⟩ : ∃ p, (if (D.pieceOut T) (substIncl u) then p else Fin.rev p) = π :=
    ⟨if (D.pieceOut T) (substIncl u) then π else π.rev,
      by cases (D.pieceOut T) (substIncl u) <;> simp⟩
  let W := (cutBands D.toPlanarArcCode.toArcDiagram D.outerArc
    D.isStartCut_outerArc.isCut).subst (D.pieceParts T)
  refine ⟨_, cableEnd m (D.cableSigmaSizes_eq T m)
    (W.pair u, if (D.pieceOut T) (substIncl (W.pair u)) then p else p.rev), Or.inl rfl, ?_, ?_⟩
  · rw [← cablePoint_substIncl (D.outerCable_sizes m) (D.cablePieceSizes_eq T m) (D.pieceOut T) u p,
      ← cablePoint_substIncl (D.outerCable_sizes m) (D.cablePieceSizes_eq T m) (D.pieceOut T)
        (W.pair u) p]
    refine substRel_cablePoint _ _ (D.outerCable_pair m) (D.cablePieceParts_pair T m)
      (D.pieceOut_substArc T) (D.pieceOut_seam T) ?_ p
    have hr := curveSetoid_through (substArc_involutive
      (cutBands D.toPlanarArcCode.toArcDiagram D.outerArc D.isStartCut_outerArc.isCut)
      (D.pieceParts T)) substSeam_involutive (substSeam_substIncl u)
    rw [substIncl_subst_pair]
    convert hr using 3
  · rw [D.joinEnd_cableEnd, D.joinEnd_cableEnd, D.pieceOut_substIncl T J ν hJ,
      D.pieceOut_substIncl T J ν hJ]
    exact (boxedCable_pair_bandEnd (fun _ => rfl) hform.out_pair _ p).trans
      (congrArg (fun y => bandEnd (fun _ => rfl) _ y p) (hGp u))

/-- The cable of the boxed composite has the loops of the substituted cables. -/
theorem boxedCable_loops {n : ℕ} {J : D.PieceRegion T → Fin n}
    {ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T} {hJ : D.IsRegionGluing T J}
    {G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
      (cutSizes (fun _ => 4) fun _ => 1) s.length}
    (hform : IsBoxedForm (D.composite T J ν hJ).arcs (boxedOut (D.composite T J ν hJ).start) G) :
    (boxedCable (ksm := fun _ => 4 * m) (fun _ => rfl) G).loops =
      ((D.outerCable m).subst (D.cablePieceParts T m)).loops := by
  rw [subst_loops_of_rel, Finset.sum_eq_zero fun c _ => D.cablePieceParts_loops T m c, Nat.add_zero]
  · show m * G.loops = m * 0
    rw [hform.loops]
  · rintro (i | j) q
    · obtain ⟨x, hx⟩ := (T i).exists_colouredArcs_pair_inl m q
      exact ⟨Sum.inr ⟨⟨toLex (Sum.inl i), x.1⟩, x.2⟩,
        substRel_arc (toLex (Sum.inl i)) (E := D.cablePieceParts T m) hx⟩
    · exact ⟨Sum.inr ⟨⟨toLex (Sum.inr j), (0 : Fin 1)⟩, q⟩,
        substRel_arc (toLex (Sum.inr j)) (E := D.cablePieceParts T m)
          (z := Sum.inl q) (w := Sum.inr ⟨(0 : Fin 1), q⟩) rfl⟩

/-- Boxed forms with drawable cables have homotopy equivalent brackets. -/
theorem nonempty_homotopyEquiv_boxedBracket {s : List Bool} (U : OrientedTangleDiagram s)
    {κ : Type} [Fintype κ] [LinearOrder κ]
    {G : ArcDiagram (Fin U.numCrossings ⊕ₗ κ) (cutSizes (fun _ => 4) fun _ => 1) s.length}
    (hform : IsBoxedForm U.arcs (boxedOut U.start) G)
    (hG : (boxedCable (ksm := fun _ => 4 * m) (fun _ => rfl) G).IsDrawable)
    {C Q : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ} (hC : boundedAbove C)
    (hQ : IsCategorifiedProjector (Or.inl rfl) Q) (hCQ : Nonempty (HomotopyEquiv C Q)) :
    Nonempty (HomotopyEquiv
      (boundedAboveOperation ((boxedCable (ksm := fun _ => 4 * m) (fun _ => rfl) G).shiftedDotOp hG)
        (isSlotAdditive_shiftedDotOp R _ hG) (Or.inl rfl)
        (keptSlots (fun c => cabledCrossing R m (U.oddOver c)) C Finset.univ)
        (boundedAbove_keptSlots (fun _ => boundedAbove_cabledCrossing R m _) hC _))
      (U.boxedBracket R m C hC)) := by
  obtain ⟨e₁⟩ := hform.nonempty_homotopyEquiv_cutBands (fun _ => rfl)
    (fun c => boundedAbove_cabledCrossing R m (U.oddOver c)) hC hQ hCQ hG U.isStartCut_boxArc
    (U.isDrawable_colouredArcs m)
  obtain ⟨e₂⟩ : Nonempty (HomotopyEquiv
      (boundedAboveOperation ((U.colouredArcs m).shiftedDotOp (U.isDrawable_colouredArcs m))
        (isSlotAdditive_shiftedDotOp R _ (U.isDrawable_colouredArcs m)) (Or.inl rfl)
        (keptSlots (fun c => cabledCrossing R m (U.oddOver c)) C Finset.univ)
        (boundedAbove_keptSlots (fun _ => boundedAbove_cabledCrossing R m _) hC _))
      (U.boxedBracket R m C hC)) :=
    nonempty_homotopyEquiv_boundedAboveOperation _ _
      (isSlotAdditive_shiftedDotOp R _ (U.isDrawable_colouredArcs m)) (Or.inl rfl) fun
      | Sum.inl c => ⟨HomotopyEquiv.refl _⟩
      | Sum.inr j => ⟨HomotopyEquiv.ofIso (eqToIso (if_pos (Finset.mem_univ j)))⟩
  exact ⟨e₁.trans e₂⟩

/-- **The coloured complex of a composite**, with projectors in the boxes. -/
theorem nonempty_homotopyEquiv_composite
    {Q : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hQ : IsCategorifiedProjector (Or.inl rfl) Q) (hCQ : Nonempty (HomotopyEquiv C Q)) {n : ℕ}
    (J : D.PieceRegion T → Fin n) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J)
    (Ω : ∀ c, CochainComplex (Mat_ (ShiftedDotted R
      (cutSizes (fun i => (ss i).length * m) (fun _ : D.OuterBox => m) c))) ℤ)
    (hΩ : ∀ c, boundedAbove (Ω c))
    (hin : ∀ i, Ω (toLex (Sum.inl i)) = (T i).boxedBracket R m C hC)
    (hbox : ∀ j, Ω (toLex (Sum.inr j)) = C) :
    Nonempty (HomotopyEquiv ((D.composite T J ν hJ).boxedBracket R m C hC)
      ((D.outerCable m).aboveComplexOp (D.isDrawable_outerCable m) (Or.inl rfl) Ω hΩ)) := by
  obtain ⟨G, hG, hform, hGp, hGl⟩ := D.exists_isBoxedForm_composite T ν hJ
  let U := D.composite T J ν hJ
  have hGc : (boxedCable (ksm := fun _ => 4 * m) (fun _ => rfl) G).IsDrawable :=
    isDrawable_cable _ hG
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_boxedBracket m U hform hGc hC hQ hCQ
  obtain ⟨e₃⟩ := nonempty_boundedAboveOperation_compose (R := R) (D.outerCable m)
    (D.isDrawable_outerCable m) (D.cablePieceParts T m) (D.isDrawable_cablePieceParts T m)
    (D.compositeHole T)
    (D.compositeHole_cableSizes T m) (boxedCable (fun _ => rfl) G) hGc
    (D.boxedCable_pair_joinEnd T m hform hGp) (D.boxedCable_loops T m hform) (Or.inl rfl)
    (D.pieceSlots T m C) (D.boundedAbove_pieceSlots T m hC)
    (keptSlots (fun c => cabledCrossing R m (U.oddOver c)) C Finset.univ)
    (boundedAbove_keptSlots (fun _ => boundedAbove_cabledCrossing R m _) hC _) (by
      rintro (c | j | b)
      · exact HEq.rfl
      · exact heq_of_eq (if_pos (Finset.mem_univ _)).symm
      · exact heq_of_eq (if_pos (Finset.mem_univ _)).symm)
  have hslot : ∀ c, Nonempty (HomotopyEquiv
      (boundedAboveOperation ((D.cablePieceParts T m c).shiftedDotOp
          (D.isDrawable_cablePieceParts T m c))
        (isSlotAdditive_shiftedDotOp R _ (D.isDrawable_cablePieceParts T m c)) (Or.inl rfl)
        (D.pieceSlots T m C c) (D.boundedAbove_pieceSlots T m hC c))
      (Ω c)) := by
    rintro (i | j)
    · exact ⟨HomotopyEquiv.ofIso (eqToIso (hin i).symm)⟩
    · obtain ⟨r⟩ := nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (m + m))
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) C hC
      exact ⟨HomotopyEquiv.ofIso (r ≪≫ eqToIso (hbox j).symm)⟩
  obtain ⟨e₄⟩ := nonempty_homotopyEquiv_boundedAboveOperation
    (F := (D.outerCable m).shiftedDotOp (D.isDrawable_outerCable m))
    (fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) hΩ
    (isSlotAdditive_shiftedDotOp R _ (D.isDrawable_outerCable m))
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) hslot
  exact ⟨e₁.symm.trans ((HomotopyEquiv.ofIso e₃).trans e₄)⟩

end OrientedPlanarArcCode

namespace OrientedTangleDiagram

/-- **Composites compose**, with projectors in the boxes. -/
theorem compositesCompose (R : Type) [CommRing R] (m : ℕ)
    (C : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ) (hC : boundedAbove C)
    (hP : ∃ Q, IsCategorifiedProjector (Or.inl rfl) Q ∧ Nonempty (HomotopyEquiv C Q)) :
    CompositesCompose R m C hC := by
  obtain ⟨Q, hQ, hCQ⟩ := hP
  exact fun D => ⟨D.OuterBox, inferInstance, inferInstance, D.outerCable m,
    D.isDrawable_outerCable m, fun T _ J ν hJ Ω hΩ hin hbox =>
      D.nonempty_homotopyEquiv_composite T m hC hQ hCQ J ν hJ Ω hΩ hin hbox⟩

end OrientedTangleDiagram

end BarNatan
