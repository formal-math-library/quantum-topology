/-
The boxed form of a composite tangle diagram: the boxes of the pieces and of the outer diagram.
-/
import Canon.BarNatan.TangleComposite
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxChains
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StartCuts
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Mathlib.Data.Sigma.Order

/-!
# Boxed forms of composite tangle diagrams

Tangle diagrams with a box on every arc placed into an oriented planar arc diagram with a box on
every arc make up a boxed form of the composite diagram.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.outerArc`: one box on every arc of the outer diagram.
* `BarNatan.OrientedPlanarArcCode.exists_isBoxedForm_composite`: the boxed form.
-/

namespace BarNatan

set_option synthInstance.maxSize 1024

namespace OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))

/-- The number of a marked point of the outer diagram. -/
def outerPoint : ArcEnd (Fin d) (fun i => (ss i).length) s.length ≃
    Fin (s.length + ∑ i, (ss i).length) :=
  (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv

/-- The boxes on the outer diagram: one for each end at which an arc sets out and one for each
closed arc. -/
abbrev OuterBox : Type :=
  {i : Fin (s.length + ∑ i, (ss i).length) //
      isStart ss s ((outerPoint (ss := ss) (s := s)).symm i) = true} ⊕ₗ
    Fin D.toPlanarArcCode.toArcDiagram.loops

/-- The arc that carries a box of the outer diagram. -/
def outerArc (j : D.OuterBox) :
    Option (Fin 1 → ArcEnd (Fin d) (fun i => (ss i).length) s.length) :=
  Sum.elim (fun i => some fun _ => (outerPoint (ss := ss) (s := s)).symm i.1) (fun _ => none)
    (ofLex j)

/-- The boxes on the outer arcs cut each arc at its start. -/
theorem isStartCut_outerArc :
    IsStartCut D.toPlanarArcCode.toArcDiagram (isStart ss s) D.outerArc :=
  isStartCut_of_equiv (outerPoint (ss := ss) (s := s)) D.oriented

/-- A piece with a box on every arc has its boxes where its arcs set out. -/
theorem isStartCut_boxArc (i : Fin d) : IsStartCut (T i).arcs (T i).start (T i).boxArc :=
  isStartCut_of_equiv (TangleDiagram.pointEquiv (ss i).length (T i).numCrossings) (T i).start_pair

/-- The numbers of holes put into the holes and boxes of the outer diagram: the crossings and
boxes of each piece, and one box. -/
abbrev PieceHole : Fin d ⊕ₗ D.OuterBox → Type
  | Sum.inl i => Fin (T i).numCrossings ⊕ₗ (T i).ArcBox
  | Sum.inr _ => Fin 1

/-- Their sizes, for one strand. -/
abbrev pieceSizes : ∀ c, D.PieceHole T c → ℕ
  | Sum.inl i => fun x => cutSizes (fun _ => 4) (fun _ : (T i).ArcBox => 1) x
  | Sum.inr _ => fun _ => 1 + 1

instance : ∀ c, Fintype (D.PieceHole T c)
  | Sum.inl i => inferInstanceAs (Fintype (Fin (T i).numCrossings ⊕ₗ (T i).ArcBox))
  | Sum.inr _ => inferInstanceAs (Fintype (Fin 1))

instance : ∀ c, LinearOrder (D.PieceHole T c)
  | Sum.inl i => inferInstanceAs (LinearOrder (Fin (T i).numCrossings ⊕ₗ (T i).ArcBox))
  | Sum.inr _ => inferInstanceAs (LinearOrder (Fin 1))

/-- A piece with a box on every arc at a hole, nothing new at a box. -/
def pieceParts : ∀ c, ArcDiagram (D.PieceHole T c) (D.pieceSizes T c)
    (cutSizes (fun i => (ss i).length) (fun _ : D.OuterBox => 1) c)
  | Sum.inl i => cutBands (T i).arcs (T i).boxArc (T i).isParallel_boxArc.isCut
  | Sum.inr _ => radial (1 + 1)

/-- The boxes of the composite: those of the outer diagram and those of the pieces. -/
abbrev CompositeBox : Type := D.OuterBox ⊕ₗ Σₗ i, (T i).ArcBox

/-- The holes of the composite with all boxes. -/
def compositeHole :
    (Σ c, D.PieceHole T c) ≃ Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T where
  toFun
    | ⟨Sum.inl i, Sum.inl c⟩ => toLex (Sum.inl (finSigmaFinEquiv ⟨i, c⟩))
    | ⟨Sum.inl i, Sum.inr b⟩ => toLex (Sum.inr (toLex (Sum.inr (toLex ⟨i, b⟩))))
    | ⟨Sum.inr j, _⟩ => toLex (Sum.inr (toLex (Sum.inl j)))
  invFun
    | Sum.inl c => ⟨toLex (Sum.inl (finSigmaFinEquiv.symm c).1),
        toLex (Sum.inl (finSigmaFinEquiv.symm c).2)⟩
    | Sum.inr (Sum.inl j) => ⟨toLex (Sum.inr j), (0 : Fin 1)⟩
    | Sum.inr (Sum.inr b) => ⟨toLex (Sum.inl (ofLex b).1), toLex (Sum.inr (ofLex b).2)⟩
  left_inv := by
    rintro ⟨i | j, x⟩
    · rcases x with c | b
      · exact congrArg (fun y : Σ i, Fin (T i).numCrossings =>
          (⟨toLex (Sum.inl y.1), toLex (Sum.inl y.2)⟩ : Σ c, D.PieceHole T c))
          (finSigmaFinEquiv.symm_apply_apply ⟨i, c⟩)
      · rfl
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)
  right_inv := by
    rintro (c | j | b)
    · exact congrArg (fun c => toLex (Sum.inl c)) (finSigmaFinEquiv.apply_symm_apply c)
    · rfl
    · rfl

/-- The holes of the composite have the sizes of its crossings and boxes. -/
theorem compositeHole_sizes : ∀ c,
    D.pieceSizes T ((D.compositeHole T).symm c).1 ((D.compositeHole T).symm c).2 =
      cutSizes (fun _ => 4) (fun _ : D.CompositeBox T => 1) c := by
  rintro (c | j | b) <;> rfl

/-- The outer diagram with its boxes. -/
abbrev outerCut :
    ArcDiagram (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length :=
  cutBands D.toPlanarArcCode.toArcDiagram D.outerArc D.isStartCut_outerArc.isCut

/-- The outer diagram with boxes, the pieces with boxes in its holes. -/
abbrev boxedSubst : ArcDiagram (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length :=
  D.outerCut.subst (D.pieceParts T)

/-- The pieces with boxes can be drawn. -/
theorem isDrawable_pieceParts : ∀ c, (D.pieceParts T c).IsDrawable
  | Sum.inl i => isDrawable_cutBands (T i).isParallel_boxArc (T i).isRegions.1
  | Sum.inr _ => isDrawable_radial (1 + 1)

/-- The outer diagram with boxes can be drawn. -/
theorem isDrawable_outerCut : D.outerCut.IsDrawable :=
  isDrawable_cutBands (b := D.outerArc)
    ⟨D.isStartCut_outerArc.isCut, fun p p' _ hp => absurd hp (by omega),
      fun p p' _ hp => absurd hp (by omega)⟩
    D.toPlanarArcCode.planar

/-- On the rim of every hole an arc of what is put there leads to a hole in it. -/
theorem exists_pieceParts_pair_rim : ∀ c (p : Fin _),
    ∃ y, (D.pieceParts T c).pair (Sum.inl p) = Sum.inr y
  | Sum.inl i, p => by
    obtain ⟨j, q, h⟩ := (isStartCut_boxArc T i).pair_oldEnd (Sum.inl p)
    exact ⟨⟨toLex (Sum.inr j), q⟩, h⟩
  | Sum.inr _, _ => ⟨_, rfl⟩

/-- The boxed composite has no closed arcs. -/
theorem boxedSubst_loops : (D.boxedSubst T).loops = 0 := by
  refine (subst_loops_of_forall_exists_inner (D.exists_pieceParts_pair_rim T)).trans ?_
  refine (congrArg (0 + ·) (Finset.sum_eq_zero fun c _ => ?_)).trans rfl
  rcases c with i | j <;> rfl

/-- A marked point of the composite, among those of the boxed composite. -/
def compositeOld :
    ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length →
      ArcEnd (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨⟨i, c⟩, p⟩ => Sum.inr ⟨⟨toLex (Sum.inl i), toLex (Sum.inl c)⟩, p⟩

/-- Its name in the composite. -/
theorem joinEnd_compositeOld
    (v : ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length) :
    joinEnd (D.compositeHole T) (D.compositeHole_sizes T) (D.compositeOld T v) =
      oldEnd (κ := D.CompositeBox T) (reindexEnd finSigmaFinEquiv v) := by
  rcases v with q | ⟨⟨i, c⟩, p⟩ <;> rfl

/-- Every arc of the boxed composite at a marked point leads to a box. -/
theorem boxedSubst_pair_compositeOld
    (v v' : ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length) :
    (D.boxedSubst T).pair (D.compositeOld T v) ≠ D.compositeOld T v' := by
  rcases v with q | ⟨⟨i, c⟩, p⟩
  · obtain ⟨j, r, h⟩ := D.isStartCut_outerArc.pair_oldEnd (Sum.inl q)
    have e : (D.boxedSubst T).pair (D.compositeOld T (Sum.inl q)) =
        Sum.inr ⟨⟨toLex (Sum.inr j), (0 : Fin 1)⟩, r⟩ :=
      subst_pair_outer_inner (D := D.outerCut) (E := D.pieceParts T) (q := q)
        (i := toLex (Sum.inr j)) (p := r)
        (y := ⟨(0 : Fin 1), r⟩) h rfl
    rw [e]
    rcases v' with q' | ⟨⟨i', c'⟩, p'⟩
    · exact Sum.inr_ne_inl
    · exact fun he =>
        Sum.inr_ne_inl (toLex.injective (Sigma.mk.inj (Sigma.mk.inj (Sum.inr_injective he)).1).1)
  · obtain ⟨j, r, h⟩ := (isStartCut_boxArc T i).pair_oldEnd (Sum.inr ⟨c, p⟩)
    have e : (D.boxedSubst T).pair (D.compositeOld T (Sum.inr ⟨⟨i, c⟩, p⟩)) =
        Sum.inr ⟨⟨toLex (Sum.inl i), toLex (Sum.inr j)⟩, r⟩ :=
      subst_pair_inner_self (D := D.outerCut) (E := D.pieceParts T) (i := toLex (Sum.inl i))
        (j := toLex (Sum.inl c)) (p := p)
        (y := ⟨toLex (Sum.inr j), r⟩) h
    rw [e]
    rcases v' with q' | ⟨⟨i', c'⟩, p'⟩
    · exact Sum.inr_ne_inl
    · intro he
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj (Sigma.mk.inj (Sum.inr_injective he)).1
      obtain rfl : i = i' := Sum.inl_injective (toLex.injective h₁)
      exact Sum.inr_ne_inl (toLex.injective (eq_of_heq h₂))

variable {m : ℕ} {J : D.PieceRegion T → Fin m}

section Directions

variable (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The directions on the marked points of the outer diagram with boxes and of what is put into
its holes. -/
def boxedDirection :
    SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length
      (D.PieceHole T) (D.pieceSizes T) → Bool
  | Sum.inl y => boxedOut (isStart ss s) y
  | Sum.inr ⟨Sum.inl i, y⟩ => boxedOut (T i).start y
  | Sum.inr ⟨Sum.inr _, Sum.inl q⟩ => !decide ((q : ℕ) = 1)
  | Sum.inr ⟨Sum.inr _, Sum.inr ⟨_, q⟩⟩ => decide ((q : ℕ) = 1)

/-- In the composite these are the directions of its record. -/
theorem boxedOut_joinEnd
    (x : ArcEnd (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length) :
    boxedOut (D.composite T J ν hJ).start
        (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) =
      D.boxedDirection T (substIncl x) := by
  rcases x with q | ⟨⟨(i | j), c⟩, p⟩
  · rfl
  · rcases c with c | c
    · have key : ∀ (z : Σ i, Fin (T i).numCrossings) (q : Fin 4), z = ⟨i, c⟩ →
          (T z.1).start (Sum.inr ⟨z.2, q⟩) = (T i).start (Sum.inr ⟨c, q⟩) := by
        rintro _ q rfl
        rfl
      exact key (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, c⟩)) p
        (Equiv.symm_apply_apply _ _)
    · rfl
  · rfl

/-- The directions are reversed along every arc. -/
theorem boxedDirection_arc :
    ∀ z, D.boxedDirection T (substArc D.outerCut (D.pieceParts T) z) = !D.boxedDirection T z
  | Sum.inl y => D.isStartCut_outerArc.boxedOut_pair y
  | Sum.inr ⟨Sum.inl i, y⟩ => (isStartCut_boxArc T i).boxedOut_pair y
  | Sum.inr ⟨Sum.inr _, Sum.inl _⟩ => (Bool.not_not _).symm
  | Sum.inr ⟨Sum.inr _, Sum.inr _⟩ => rfl

/-- The directions are reversed across the seams. -/
theorem boxedDirection_seam :
    ∀ z, substSeam z ≠ z → D.boxedDirection T (substSeam z) = !D.boxedDirection T z
  | Sum.inl (Sum.inl _), h => absurd rfl h
  | Sum.inl (Sum.inr ⟨Sum.inl i, p⟩), _ =>
    ((T i).start_outer p).trans (Bool.not_not _).symm
  | Sum.inl (Sum.inr ⟨Sum.inr _, _⟩), _ => rfl
  | Sum.inr ⟨Sum.inl i, Sum.inl p⟩, _ => congrArg (!·) ((T i).start_outer p).symm
  | Sum.inr ⟨Sum.inr _, Sum.inl _⟩, _ => (Bool.not_not _).symm
  | Sum.inr ⟨Sum.inl _, Sum.inr _⟩, h => absurd rfl h
  | Sum.inr ⟨Sum.inr _, Sum.inr _⟩, h => absurd rfl h

end Directions

section Curves

/-- Every point lies on a curve with a free end. -/
theorem exists_substRel_free
    (z : SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length
      (D.PieceHole T) (D.pieceSizes T)) :
    ∃ x, SubstRel D.outerCut (D.pieceParts T) z (substIncl x) := by
  have rim : ∀ c p, ∃ x,
      SubstRel D.outerCut (D.pieceParts T) (Sum.inr ⟨c, Sum.inl p⟩) (substIncl x) :=
    fun c p => by
    obtain ⟨⟨j, r⟩, h⟩ := D.exists_pieceParts_pair_rim T c p
    exact ⟨Sum.inr ⟨⟨c, j⟩, r⟩, substRel_arc c h⟩
  rcases z with (q | ⟨c, p⟩) | ⟨c, (p | ⟨j, p⟩)⟩
  · exact ⟨Sum.inl q, (curveSetoid _ _).refl' _⟩
  · obtain ⟨x, hx⟩ := rim c p
    exact ⟨x, (show SubstRel D.outerCut (D.pieceParts T) (Sum.inl (Sum.inr ⟨c, p⟩))
      (Sum.inr ⟨c, Sum.inl p⟩) from
      curveSetoid_apply_seam (substArc_involutive _ _) substSeam_involutive _).trans hx⟩
  · exact rim c p
  · exact ⟨Sum.inr ⟨⟨c, j⟩, p⟩, (curveSetoid _ _).refl' _⟩

/-- A point of the outer diagram or of a piece, among those of the boxed ones. -/
def pieceEmb :
    SubstEnd (Fin d) (fun i => (ss i).length) s.length (fun i => Fin (T i).numCrossings)
        (fun _ _ => 4) →
      SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length
        (D.PieceHole T) (D.pieceSizes T)
  | Sum.inl y => Sum.inl (oldEnd y)
  | Sum.inr ⟨i, y⟩ => Sum.inr ⟨toLex (Sum.inl i), oldEnd y⟩

/-- The seams are carried to seams. -/
theorem pieceEmb_seam : ∀ w, D.pieceEmb T (substSeam w) = substSeam (D.pieceEmb T w)
  | Sum.inl (Sum.inl _) => rfl
  | Sum.inl (Sum.inr _) => rfl
  | Sum.inr ⟨_, Sum.inl _⟩ => rfl
  | Sum.inr ⟨_, Sum.inr _⟩ => rfl

/-- A free end is carried to the free end of its name. -/
theorem pieceEmb_substIncl :
    ∀ v, D.pieceEmb T (substIncl v) = substIncl (D.compositeOld T v)
  | Sum.inl _ => rfl
  | Sum.inr ⟨⟨_, _⟩, _⟩ => rfl

/-- The points of the outer diagram and the pieces. -/
abbrev PlainEnd : Type :=
  SubstEnd (Fin d) (fun i => (ss i).length) s.length (fun i => Fin (T i).numCrossings)
    (fun _ _ => 4)

/-- A marked point of the composite, named by its piece. -/
abbrev pieceEnd (u : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length :=
  reindexEndSymm (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) finSigmaFinEquiv u

/-- The piece of a marked point names it back. -/
theorem reindexEnd_pieceEnd (u : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    reindexEnd finSigmaFinEquiv (pieceEnd T u) = u :=
  reindexEnd_reindexEndSymm (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) finSigmaFinEquiv u

/-- A marked point of a piece is named back. -/
theorem pieceEnd_reindexEnd (v : ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length) :
    pieceEnd T (reindexEnd finSigmaFinEquiv v) = v :=
  reindexEndSymm_reindexEnd finSigmaFinEquiv v

/-- The curves of the outer diagram and the pieces. -/
abbrev plainCurves :=
  curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
    (substSeam_involutive (ι := Fin d) (ks := fun i => (ss i).length) (k := s.length)
      (κ := fun i => Fin (T i).numCrossings) (ls := fun _ _ => 4))

/-- The boxes on closed arcs. -/
abbrev LoopBox : Type :=
  {j : D.OuterBox // D.outerArc j = none} ⊕ Σ i, {j : (T i).ArcBox // (T i).boxArc j = none}

/-- The curve through a box of the outer diagram, or the box if it is on a closed arc. -/
def outerBoxValue (j : D.OuterBox) : Quotient (D.plainCurves T) ⊕ D.LoopBox T :=
  bandValue (fun x => Sum.inl (Quotient.mk _ (Sum.inl x))) (D.outerArc j)
    fun h => Sum.inr (Sum.inl ⟨j, h⟩)

/-- The curve through a box of a piece, or the box if it is on a closed curve. -/
def pieceBoxValue (i : Fin d) (j : (T i).ArcBox) : Quotient (D.plainCurves T) ⊕ D.LoopBox T :=
  bandValue (fun x => Sum.inl (Quotient.mk _ (Sum.inr ⟨i, x⟩))) ((T i).boxArc j)
    fun h => Sum.inr (Sum.inr ⟨i, j, h⟩)

/-- The curve through a point of the boxed composite, before its seams are contracted. -/
def boxedCurve :
    SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length
        (D.PieceHole T) (D.pieceSizes T) →
      Quotient (D.plainCurves T) ⊕ D.LoopBox T
  | Sum.inl y => cutValue (fun x => Sum.inl (Quotient.mk _ (Sum.inl x))) (D.outerBoxValue T) y
  | Sum.inr ⟨Sum.inl i, y⟩ =>
    cutValue (fun x => Sum.inl (Quotient.mk _ (Sum.inr ⟨i, x⟩))) (D.pieceBoxValue T i) y
  | Sum.inr ⟨Sum.inr j, _⟩ => D.outerBoxValue T j

/-- On the points of the outer diagram and the pieces it is their curve. -/
theorem boxedCurve_pieceEmb :
    ∀ w, D.boxedCurve T (D.pieceEmb T w) = Sum.inl (Quotient.mk _ w)
  | Sum.inl y => by rcases y with q | ⟨i, p⟩ <;> rfl
  | Sum.inr ⟨i, y⟩ => by rcases y with q | ⟨c, p⟩ <;> rfl

/-- The curve through the boxes is the same along the arcs. -/
theorem boxedCurve_arc :
    ∀ z, D.boxedCurve T (substArc D.outerCut (D.pieceParts T) z) = D.boxedCurve T z
  | Sum.inl y => D.isStartCut_outerArc.cutValue_pair
      (g := fun x => Sum.inl (Quotient.mk (D.plainCurves T) (Sum.inl x)))
      (v := D.outerBoxValue T) (fun j f hj => by
        have e : D.outerBoxValue T j = Sum.inl (Quotient.mk _ (Sum.inl (f 0))) :=
          bandValue_of_some _ _ hj
        exact ⟨e.symm, (congrArg Sum.inl (Quotient.sound ((D.plainCurves T).symm'
          (curveSetoid_apply_arc _ _ (Sum.inl (f 0)))))).trans e.symm⟩) y
  | Sum.inr ⟨Sum.inl i, y⟩ => (isStartCut_boxArc T i).cutValue_pair
      (g := fun x => Sum.inl (Quotient.mk (D.plainCurves T) (Sum.inr ⟨i, x⟩)))
      (v := D.pieceBoxValue T i) (fun j f hj => by
        have e : D.pieceBoxValue T i j = Sum.inl (Quotient.mk _ (Sum.inr ⟨i, f 0⟩)) :=
          bandValue_of_some _ _ hj
        exact ⟨e.symm, (congrArg Sum.inl (Quotient.sound ((D.plainCurves T).symm'
          (curveSetoid_apply_arc _ _ (Sum.inr ⟨i, f 0⟩ : PlainEnd (s := s) T))))).trans
            e.symm⟩) y
  | Sum.inr ⟨Sum.inr _, Sum.inl _⟩ => rfl
  | Sum.inr ⟨Sum.inr _, Sum.inr _⟩ => rfl

/-- The curve through the boxes is the same across the seams. -/
theorem boxedCurve_seam : ∀ z, D.boxedCurve T (substSeam z) = D.boxedCurve T z
  | Sum.inl (Sum.inl _) => rfl
  | Sum.inl (Sum.inr ⟨Sum.inl i, p⟩) =>
    congrArg Sum.inl (Quotient.sound ((D.plainCurves T).symm'
      (curveSetoid_apply_seam _ _ (Sum.inl (Sum.inr ⟨i, p⟩) : PlainEnd (s := s) T))))
  | Sum.inl (Sum.inr ⟨Sum.inr _, _⟩) => rfl
  | Sum.inr ⟨Sum.inl i, Sum.inl p⟩ =>
    congrArg Sum.inl (Quotient.sound ((D.plainCurves T).symm'
      (curveSetoid_apply_seam _ _ (Sum.inr ⟨i, Sum.inl p⟩ : PlainEnd (s := s) T))))
  | Sum.inr ⟨Sum.inr _, Sum.inl _⟩ => rfl
  | Sum.inr ⟨Sum.inl _, Sum.inr _⟩ => rfl
  | Sum.inr ⟨Sum.inr _, Sum.inr _⟩ => rfl

/-- The curve through a point of the composite with boxes. -/
def compositeCurve :
    BoxedEnd (Fin (∑ i, (T i).numCrossings)) (D.CompositeBox T) (fun _ => 4) s.length →
      Quotient (D.plainCurves T) ⊕ D.LoopBox T :=
  cutValue (fun u => Sum.inl (Quotient.mk _ (substIncl (pieceEnd T u))))
    fun j => Sum.elim (D.outerBoxValue T)
      (fun z => D.pieceBoxValue T (ofLex z).1 (ofLex z).2) (ofLex j)

/-- It is the curve through the boxes. -/
theorem compositeCurve_joinEnd
    (x : ArcEnd (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length) :
    D.compositeCurve T (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) =
      D.boxedCurve T (substIncl x) := by
  rcases x with q | ⟨⟨(i | j), c⟩, p⟩
  · rfl
  · rcases c with c | c
    · exact congrArg (fun w => Sum.inl (Quotient.mk (D.plainCurves T) (substIncl w)))
        (reindexEndSymm_reindexEnd (ks := fun _ : Σ i, Fin (T i).numCrossings => 4)
          finSigmaFinEquiv (Sum.inr ⟨⟨i, c⟩, p⟩))
    · rfl
  · rfl

variable {D T}
  {G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
    (cutSizes (fun _ => 4) fun _ => 1) s.length}
  (hG : ∀ x, G.pair (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) =
    joinEnd (D.compositeHole T) (D.compositeHole_sizes T) ((D.boxedSubst T).pair x))
include hG

/-- The curve is the same along the arcs of the composite with boxes. -/
theorem compositeCurve_pair
    (w : BoxedEnd (Fin (∑ i, (T i).numCrossings)) (D.CompositeBox T) (fun _ => 4) s.length) :
    D.compositeCurve T (G.pair w) = D.compositeCurve T w := by
  obtain ⟨x, rfl⟩ := joinEnd_surjective (D.compositeHole T) (D.compositeHole_sizes T) w
  rw [hG, D.compositeCurve_joinEnd T, D.compositeCurve_joinEnd T]
  exact (curveSetoid_eq_of_forall (substArc_involutive D.outerCut (D.pieceParts T))
    substSeam_involutive (D.boxedCurve T) (D.boxedCurve_arc T) (D.boxedCurve_seam T)
    ((substIncl_subst_pair D.outerCut (D.pieceParts T) x).symm ▸
      curveSetoid_through (substArc_involutive _ _) substSeam_involutive
        (substSeam_substIncl x))).symm

omit hG in
/-- The curves of the composite with boxes. -/
abbrev throughCurves (G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
    (cutSizes (fun _ => 4) fun _ => 1) s.length) :=
  curveSetoid G.pair_pair boxSwap_involutive

/-- Free ends on one curve give marked points on one curve. -/
theorem throughCurves_of_substRel
    {x x' : ArcEnd (Σ c, D.PieceHole T c) (fun x => D.pieceSizes T x.1 x.2) s.length}
    (h : SubstRel D.outerCut (D.pieceParts T) (substIncl x) (substIncl x')) :
    (throughCurves G).r (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x)
      (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x') := by
  by_cases he : x = x'
  · rw [he]
  · rw [← subst_pair_eq_of_rel he h, ← hG]
    exact curveSetoid_apply_arc _ _ _

omit hG in
/-- The curve of the composite with boxes through the free ends on the curve of a point. -/
noncomputable def freeCurve
    (G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
      (cutSizes (fun _ => 4) fun _ => 1) s.length)
    (z : SubstEnd (Fin d ⊕ₗ D.OuterBox) (cutSizes (fun i => (ss i).length) fun _ => 1) s.length
      (D.PieceHole T) (D.pieceSizes T)) : Quotient (throughCurves G) :=
  Quotient.mk _ (joinEnd (D.compositeHole T) (D.compositeHole_sizes T)
    (D.exists_substRel_free T z).choose)

/-- Any free end on the curve of a point gives it. -/
theorem freeCurve_eq {z x} (h : SubstRel D.outerCut (D.pieceParts T) z (substIncl x)) :
    freeCurve G z =
      Quotient.mk _ (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) :=
  Quotient.sound
    (throughCurves_of_substRel hG ((D.exists_substRel_free T z).choose_spec.symm.trans h))

/-- It is the same for all points of a curve. -/
theorem freeCurve_eq_of_rel {z z'} (h : SubstRel D.outerCut (D.pieceParts T) z z') :
    freeCurve G z = freeCurve G z' := by
  obtain ⟨x, hx⟩ := D.exists_substRel_free T z'
  rw [freeCurve_eq hG (h.trans hx), freeCurve_eq hG hx]

/-- The curve through the two ends of an arc of the outer diagram runs through its box. -/
theorem freeCurve_outer {j : D.OuterBox} {f} (hf : D.outerArc j = some f) :
    freeCurve G (D.pieceEmb T (Sum.inl (f 0))) =
        Quotient.mk _ (botEnd (fun _ => 4) s.length (toLex (Sum.inl j))) ∧
      freeCurve G (D.pieceEmb T (Sum.inl (D.toPlanarArcCode.toArcDiagram.pair (f 0)))) =
        Quotient.mk _ (botEnd (fun _ => 4) s.length (toLex (Sum.inl j))) := by
  have key : ∀ (y : ArcEnd (Fin d) (fun i => (ss i).length) s.length) (q : Fin (1 + 1)),
      D.outerCut.pair (oldEnd y) = cutBox (fun _ => 1) _ s.length j q →
      freeCurve G (D.pieceEmb T (Sum.inl y)) =
        Quotient.mk _ (cutBox (fun _ => 1) (fun _ => 4) s.length (toLex (Sum.inl j)) q) :=
    fun y q hy => freeCurve_eq hG (x := Sum.inr ⟨⟨toLex (Sum.inr j), (0 : Fin 1)⟩, q⟩)
      ((show SubstRel D.outerCut (D.pieceParts T) (Sum.inl (oldEnd y))
          (Sum.inl (cutBox (fun _ => 1) _ s.length j q)) from
        hy ▸ curveSetoid_apply_arc (substArc_involutive _ _) substSeam_involutive _).trans
        ((show SubstRel D.outerCut (D.pieceParts T) (Sum.inl (cutBox (fun _ => 1) _ s.length j q))
            (Sum.inr ⟨toLex (Sum.inr j), Sum.inl q⟩) from
          curveSetoid_apply_seam (substArc_involutive _ _) substSeam_involutive _).trans
          (substRel_arc (toLex (Sum.inr j)) rfl)))
  refine ⟨key _ _ (D.isStartCut_outerArc.pair_given hf),
    (key _ _ (D.isStartCut_outerArc.pair_pair_given hf)).trans ?_⟩
  exact Quotient.sound ((throughCurves G).symm'
    (curveSetoid_apply_seam _ _ (botEnd (fun _ => 4) s.length (toLex (Sum.inl j)))))

/-- The curve through the two ends of an arc of a piece runs through its box. -/
theorem freeCurve_piece {i : Fin d} {j : (T i).ArcBox} {f} (hf : (T i).boxArc j = some f) :
    freeCurve G (D.pieceEmb T (Sum.inr ⟨i, f 0⟩)) =
        Quotient.mk _ (botEnd (fun _ => 4) s.length (toLex (Sum.inr (toLex ⟨i, j⟩)))) ∧
      freeCurve G (D.pieceEmb T (Sum.inr ⟨i, (T i).arcs.pair (f 0)⟩)) =
        Quotient.mk _ (botEnd (fun _ => 4) s.length (toLex (Sum.inr (toLex ⟨i, j⟩)))) := by
  have key : ∀ (y : ArcEnd (Fin (T i).numCrossings) (fun _ => 4) (ss i).length)
      (q : Fin (1 + 1)),
      (cutBands (T i).arcs (T i).boxArc (isStartCut_boxArc T i).isCut).pair (oldEnd y) =
        cutBox (fun _ => 1) _ (ss i).length j q →
      freeCurve G (D.pieceEmb T (Sum.inr ⟨i, y⟩)) =
        Quotient.mk _ (cutBox (fun _ => 1) (fun _ => 4) s.length
          (toLex (Sum.inr (toLex ⟨i, j⟩))) q) :=
    fun y q hy => freeCurve_eq hG
      (x := Sum.inr ⟨⟨toLex (Sum.inl i), toLex (Sum.inr j)⟩, q⟩)
      (substRel_arc (toLex (Sum.inl i)) hy)
  refine ⟨key _ _ ((isStartCut_boxArc T i).pair_given hf),
    (key _ _ ((isStartCut_boxArc T i).pair_pair_given hf)).trans ?_⟩
  exact Quotient.sound ((throughCurves G).symm'
    (curveSetoid_apply_seam _ _ (botEnd (fun _ => 4) s.length
      (toLex (Sum.inr (toLex (⟨i, j⟩ : Σ i, (T i).ArcBox)) : _ ⊕ _) : D.CompositeBox T))))

/-- The curve of the boxed composite is the same along the curves without boxes. -/
theorem freeCurve_pieceEmb {w w'} (h : (D.plainCurves T).r w w') :
    freeCurve G (D.pieceEmb T w) = freeCurve G (D.pieceEmb T w') := by
  refine curveSetoid_eq_of_forall
    (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs) substSeam_involutive
    (fun w => freeCurve G (D.pieceEmb T w)) (fun w => ?_) (fun w => ?_) h
  · rcases w with y | ⟨i, y⟩
    · obtain ⟨j, f, hf, rfl | rfl⟩ := D.isStartCut_outerArc.exists_box y
      · exact (freeCurve_outer hG hf).2.trans (freeCurve_outer hG hf).1.symm
      · refine Eq.trans ?_ (freeCurve_outer hG hf).2.symm
        exact (congrArg (fun y => freeCurve G (D.pieceEmb T (Sum.inl y)))
          (D.toPlanarArcCode.toArcDiagram.pair_pair (f 0))).trans (freeCurve_outer hG hf).1
    · obtain ⟨j, f, hf, rfl | rfl⟩ := (isStartCut_boxArc T i).exists_box y
      · exact (freeCurve_piece hG hf).2.trans (freeCurve_piece hG hf).1.symm
      · refine Eq.trans ?_ (freeCurve_piece hG hf).2.symm
        exact (congrArg (fun y => freeCurve G (D.pieceEmb T (Sum.inr ⟨i, y⟩)))
          ((T i).arcs.pair_pair (f 0))).trans (freeCurve_piece hG hf).1
  · refine freeCurve_eq_of_rel hG ?_
    rw [D.pieceEmb_seam T]
    exact SubstRel.symm (show SubstRel D.outerCut (D.pieceParts T) (D.pieceEmb T w)
      (substSeam (D.pieceEmb T w)) from
      curveSetoid_apply_seam (substArc_involutive _ _) substSeam_involutive _)

/-- A marked point of the composite gives the curve of its free end. -/
theorem freeCurve_substIncl (v : ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length) :
    freeCurve G (D.pieceEmb T (substIncl v)) =
      Quotient.mk _ (oldEnd (reindexEnd finSigmaFinEquiv v)) := by
  rw [D.pieceEmb_substIncl T, freeCurve_eq hG ((curveSetoid _ _).refl' _),
    D.joinEnd_compositeOld T]

/-- **The curves of the composite with boxes** are the curves of the outer diagram and the pieces
and the boxes on closed arcs. -/
theorem exists_curveEquiv :
    ∃ Φ : Quotient (throughCurves G) ≃ Quotient (D.plainCurves T) ⊕ D.LoopBox T,
      ∀ w, Φ (Quotient.mk _ w) = D.compositeCurve T w := by
  let Ψ : Quotient (D.plainCurves T) ⊕ D.LoopBox T → Quotient (throughCurves G) :=
    Sum.elim (Quotient.lift (fun w => freeCurve G (D.pieceEmb T w))
        fun _ _ h => freeCurve_pieceEmb hG h)
      (Sum.elim (fun j => Quotient.mk _ (botEnd (fun _ => 4) s.length (toLex (Sum.inl j.1))))
        fun z => Quotient.mk _
          (botEnd (fun _ => 4) s.length (toLex (Sum.inr (toLex ⟨z.1, z.2.1⟩)))))
  have hbox : ∀ (j : D.CompositeBox T) (q : Fin (1 + 1)),
      Quotient.mk (throughCurves G) (cutBox (fun _ => 1) (fun _ => 4) s.length j q) =
        Quotient.mk _ (botEnd (fun _ => 4) s.length j) := fun j q => by
    rcases eq_zero_or_eq_one q with rfl | rfl
    · rfl
    · exact Quotient.sound ((throughCurves G).symm'
        (curveSetoid_apply_seam _ _ (botEnd (fun _ => 4) s.length j)))
  have left : ∀ w, Ψ (D.compositeCurve T w) = Quotient.mk _ w := fun w => by
    induction w using cut_cases with
    | old u =>
      rw [compositeCurve, cutValue_oldEnd]
      exact (freeCurve_substIncl hG _).trans
        (congrArg (fun u => Quotient.mk (throughCurves G) (oldEnd u))
          (reindexEnd_pieceEnd T u))
    | box j q =>
      rw [hbox j q]
      rcases j with j | ⟨i, j⟩
      · change Ψ (D.outerBoxValue T j) = _
        rcases hj : D.outerArc j with - | f
        · rw [outerBoxValue, bandValue_of_none _ _ hj]
          rfl
        · rw [outerBoxValue, bandValue_of_some _ _ hj]
          exact (freeCurve_outer hG hj).1
      · change Ψ (D.pieceBoxValue T i j) = _
        rcases hj : (T i).boxArc j with - | f
        · rw [pieceBoxValue, bandValue_of_none _ _ hj]
          rfl
        · rw [pieceBoxValue, bandValue_of_some _ _ hj]
          exact (freeCurve_piece hG hj).1
  let L : Quotient (throughCurves G) → Quotient (D.plainCurves T) ⊕ D.LoopBox T :=
    Quotient.lift (D.compositeCurve T) fun _ _ h =>
      curveSetoid_eq_of_forall G.pair_pair boxSwap_involutive (D.compositeCurve T)
        (compositeCurve_pair hG) (cutValue_boxSwap _ _) h
  refine ⟨⟨L, Ψ, fun c => ?_, fun c => ?_⟩, fun _ => rfl⟩
  · induction c using Quotient.inductionOn with
    | _ w => exact left w
  · rcases c with c | ⟨j, hj⟩ | ⟨i, j, hj⟩
    · induction c using Quotient.inductionOn with
      | _ w =>
        obtain ⟨x, hx⟩ := D.exists_substRel_free T (D.pieceEmb T w)
        change L (freeCurve G (D.pieceEmb T w)) = _
        rw [freeCurve_eq hG hx]
        exact (D.compositeCurve_joinEnd T x).trans
          ((curveSetoid_eq_of_forall (substArc_involutive D.outerCut (D.pieceParts T))
            substSeam_involutive (D.boxedCurve T) (D.boxedCurve_arc T) (D.boxedCurve_seam T)
            hx).symm.trans (D.boxedCurve_pieceEmb T w))
    · exact (show L (Ψ _) = D.outerBoxValue T j from rfl).trans (bandValue_of_none _ _ hj)
    · exact (show L (Ψ _) = D.pieceBoxValue T i j from rfl).trans (bandValue_of_none _ _ hj)

/-- The arcs of the composite are curves through boxes. -/
theorem throughCurves_pair (u : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    (throughCurves G).r (oldEnd u) (oldEnd
      (((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).reindex
        finSigmaFinEquiv).pair u)) := by
  obtain ⟨v, rfl⟩ : ∃ v : ArcEnd (Σ i, Fin (T i).numCrossings) (fun _ => 4) s.length,
      reindexEnd finSigmaFinEquiv v = u :=
    ⟨pieceEnd T u, reindexEnd_pieceEnd T u⟩
  refine Quotient.exact ((freeCurve_substIncl hG v).symm.trans
    ((freeCurve_pieceEmb hG (w' := substIncl
      ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair v)) ?_).trans
      ((freeCurve_substIncl hG
        ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair v)).trans ?_)))
  · exact (substIncl_subst_pair D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) v).symm ▸
      curveSetoid_through (substArc_involutive _ _) substSeam_involutive
        (substSeam_substIncl (κ := fun i => Fin (T i).numCrossings) (ls := fun _ _ => 4) v)
  · exact congrArg (fun w => Quotient.mk (throughCurves G) (oldEnd (reindexEnd finSigmaFinEquiv
      ((D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair w))))
      (pieceEnd_reindexEnd T v).symm

/-- Every arc at a marked point of the composite meets a box. -/
theorem pair_oldEnd_ne
    (u v : ArcEnd (Fin (∑ i, (T i).numCrossings)) (fun _ => 4) s.length) :
    G.pair (oldEnd u) ≠ oldEnd v := by
  intro he
  rw [← reindexEnd_pieceEnd T u, ← reindexEnd_pieceEnd T v] at he
  refine D.boxedSubst_pair_compositeOld T (pieceEnd T u) (pieceEnd T v)
    (joinEnd_injective (D.compositeHole T) (D.compositeHole_sizes T) ((hG _).symm.trans ?_))
  rw [D.joinEnd_compositeOld T, D.joinEnd_compositeOld T]
  exact he

/-- The closed curves through boxes are the closed arcs of the composite. -/
theorem card_closedCurve_throughCurves :
    Nat.card (ClosedCurve G.pair_pair boxSwap_involutive) =
      (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).loops := by
  obtain ⟨Φ, hΦ⟩ := exists_curveEquiv hG
  have h1 : ∀ c, (∀ x, Quotient.mk (throughCurves G) x = c → boxSwap x ≠ x) ↔
      ∀ v, Φ c ≠ Sum.inl (Quotient.mk _ (substIncl v)) := fun c => by
    constructor
    · intro h v he
      refine h (oldEnd (reindexEnd finSigmaFinEquiv v)) (Φ.injective ?_) (boxSwap_oldEnd _)
      rw [he, hΦ, compositeCurve, cutValue_oldEnd, pieceEnd_reindexEnd]
    · intro h x hx e
      obtain ⟨u, rfl⟩ := exists_oldEnd_of_boxSwap_eq e
      refine h (pieceEnd T u) ?_
      rw [← hx, hΦ, compositeCurve, cutValue_oldEnd]
  have h2 : ∀ c : Quotient (D.plainCurves T),
      (∀ x, Quotient.mk (D.plainCurves T) x = c → substSeam x ≠ x) ↔
        ∀ v, c ≠ Quotient.mk _ (substIncl v) := fun c => by
    constructor
    · exact fun h v he => h (substIncl v) he.symm (substSeam_substIncl (κ := fun i =>
        Fin (T i).numCrossings) (ls := fun _ _ => 4) v)
    · intro h x hx e
      rcases x with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
      · exact h (Sum.inl q) hx.symm
      · exact Sum.inr_ne_inl e
      · exact Sum.inl_ne_inr e
      · exact h (Sum.inr ⟨⟨i, j⟩, p⟩) hx.symm
  let e : ClosedCurve G.pair_pair boxSwap_involutive ≃
      ClosedCurve (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
        substSeam_involutive ⊕ D.LoopBox T :=
    (Φ.subtypeEquiv
        (q := fun y => ∀ v, y ≠ Sum.inl (Quotient.mk _ (substIncl v))) h1).trans
      (Equiv.subtypeSum.trans (Equiv.sumCongr
        (Equiv.subtypeEquivRight fun c => (forall_congr' fun v =>
          not_congr Sum.inl_injective.eq_iff).trans (h2 c).symm)
        (Equiv.subtypeUnivEquiv fun _ _ => Sum.inr_ne_inl)))
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum, Nat.card_sigma,
    D.isStartCut_outerArc.card_none,
    Finset.sum_congr rfl fun i _ => (isStartCut_boxArc T i).card_none, Nat.card_eq_fintype_card]
  exact Nat.add_comm _ _

end Curves

/-- **The boxed form of a composite**: the outer diagram with boxes, the pieces with boxes in its
holes. -/
theorem exists_isBoxedForm_composite (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    (hJ : D.IsRegionGluing T J) :
    ∃ G : ArcDiagram (Fin (∑ i, (T i).numCrossings) ⊕ₗ D.CompositeBox T)
        (cutSizes (fun _ => 4) fun _ => 1) s.length,
      G.IsDrawable ∧
      IsBoxedForm (D.composite T J ν hJ).arcs (boxedOut (D.composite T J ν hJ).start) G ∧
      (∀ x, G.pair (joinEnd (D.compositeHole T) (D.compositeHole_sizes T) x) =
        joinEnd (D.compositeHole T) (D.compositeHole_sizes T)
          (((cutBands D.toPlanarArcCode.toArcDiagram D.outerArc
            D.isStartCut_outerArc.isCut).subst (D.pieceParts T)).pair x)) ∧
      G.loops = ((cutBands D.toPlanarArcCode.toArcDiagram D.outerArc
          D.isStartCut_outerArc.isCut).subst (D.pieceParts T)).loops := by
  obtain ⟨G, hG, hl⟩ := exists_joinEnd_pair (D.boxedSubst T) (D.compositeHole T)
    (D.compositeHole_sizes T)
  refine ⟨G, IsDrawable.of_joinEnd D.isDrawable_outerCut (D.isDrawable_pieceParts T) _ _ G hG hl,
    ⟨hl.trans (D.boxedSubst_loops T), fun w => ?_, fun _ _ => rfl, fun u v => ?_,
      throughCurves_pair hG, card_closedCurve_throughCurves hG⟩, hG, hl⟩
  · obtain ⟨x, rfl⟩ := joinEnd_surjective (D.compositeHole T) (D.compositeHole_sizes T) w
    refine ((congrArg (boxedOut (D.composite T J ν hJ).start) (hG x)).trans
      (D.boxedOut_joinEnd T ν hJ _)).trans
      (Eq.trans ?_ (congrArg (!·) (D.boxedOut_joinEnd T ν hJ x)).symm)
    rw [substIncl_subst_pair]
    exact through_flip (D.boxedDirection_arc T) (D.boxedDirection_seam T) _
  · exact pair_oldEnd_ne hG u v

end OrientedPlanarArcCode

end BarNatan
