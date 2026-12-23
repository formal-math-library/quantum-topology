/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClarkMorrisonWalker.BesideSurface
import Canon.Lemmas.ClarkMorrisonWalker.HalvedHandles
import Canon.Lemmas.ClarkMorrisonWalker.SplitSlide
import Canon.Lemmas.FurtherTheory.UnevaluatedGenusThree.ClosedDegrees

/-!
# Handles and dots across a seam

A surface with two seam arcs outside a disc, closed by facing seams in the disc, has one closed seam
with a handle on one side or two closed seams, and closed by their reconnection it is the other way
round.  So two reconnections carry a handle across a closed seam around a disc.  Where a dot is half
a handle it crosses the seam at the same cost, and no further relation is needed for it.

## Main results

* `ClarkMorrisonWalker.HandleCrossing.handled_sub_mem`: a handle crosses a closed seam.
* `ClarkMorrisonWalker.HandleCrossing.dot_sub_mem`: so does a dot.
* `ClarkMorrisonWalker.HandleCrossing.relationSpan_localRelations`: the local relations are those
  without dots, a dot being half a handle.
-/

noncomputable section

namespace ClarkMorrisonWalker.HandleCrossing

open CategoryTheory Sum Relation LocalPicture DisorientedSurface DotReplacement HalvedHandles

/-- One circle without marks. -/
abbrev circle : DisorientedSmoothing := DisorientedSmoothing.ofCircles Unit

/-- The four marks on the boundary of a disc, with nothing beside them. -/
abbrev marks : DisorientedSmoothing := DisorientedSmoothing.empty.disjointUnion fourMarks

variable (o u : Bool)

/-- The side of a piece of boundary, the circle being on the side `o`. -/
def pieceSide {Z : Type} : BoundaryPiece circle marks Z → Bool
  | inl _ => o
  | inr (inl (inl c)) => c.elim
  | inr (inl (inr c)) => c.elim
  | inr (inr (_, b)) => b

/-- The two seams outside a disc crossed by seams: they join its marks along the top and the bottom
if `u` is true, and on the left and on the right if not. -/
def outerSeam : EndMark circle marks → Bool
  | inl (inl s) => s.elim
  | inl (inr s) => s.elim
  | inr (inl (inl s)) => s.elim
  | inr (inl (inr s)) => s
  | inr (inr (inl t)) => t.elim
  | inr (inr (inr t)) => t == u

/-- Outside a disc crossed by seams: one region on each side of the seams. -/
def outside : DisorientedSurface circle marks :=
  ofColouring (Z := Bool) (K := Bool) (outerSeam u) (pieceSide o)
    (fun p q h => by
      rcases h with ⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩
      exacts [x.1.elim, s.elim, rfl])
    (fun z => by
      refine .inr ⟨inr (inl (inr z)), inr (inr (inr (z == u))), rfl, rfl, fun m => ?_⟩
      rcases m with (s | t) | ((s | s) | (t | t))
      · exact s.elim
      · exact t.elim
      · exact s.elim
      · exact ⟨fun h => .inl (congrArg (fun s => inr (inl (inr s))) h), by
          rintro (h | h)
          exacts [inr.inj (inl.inj (inr.inj h)), nomatch h]⟩
      · exact t.elim
      · exact ⟨fun h => .inr (congrArg (fun t => inr (inr (inr t))) (by
          change (t == u) = z at h
          subst h
          cases t <;> cases u <;> rfl)), by
          rintro (h | h)
          · exact nomatch h
          · have h' : t = (z == u) := inr.inj (inr.inj (inr.inj h))
            subst h'
            cases z <;> cases u <;> rfl⟩)

/-- The Euler characteristics outside a disc. -/
theorem euler_outside (b : Bool) :
    (outside o u).euler b = (if b = u then 0 else 1) - if b = o then 1 else 0 := by
  show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ b) = _
  rw [natCard_curves (seamOf := outerSeam u) (regionOf := pieceSide o) (C := Option (Option Bool))
    (fun p q h => (outside o u).regionOf_step p q h)
    (fun p => match p with
      | inl _ => none
      | inr (inl (inl c)) => c.elim
      | inr (inl (inr c)) => c.elim
      | inr (inr (z, b)) => some (if b = u then some z else none))
    (fun c => match c with
      | none => inl ()
      | some none => inr (inr (true, !u))
      | some (some z) => inr (inr (z, u))) ?_ ?_ ?_]
  · rw [Nat.card_eq_fintype_card]
    revert o u b
    decide
  · rintro p q (⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩)
    · exact x.1.elim
    · exact s.elim
    · revert s b u
      decide
  · revert u
    decide
  · rintro (c | (c | c) | ⟨z, b⟩)
    · exact .refl _
    · exact c.elim
    · exact c.elim
    · have key : EqvGen (IntervalStep (outerSeam u)) (inr (inr (false, !u)))
          (inr (inr (true, !u))) :=
        .symm _ _ (.rel _ _ (.inr ⟨(inr true, !u), rfl, by cases u <;> rfl⟩))
      cases u <;> cases b <;> cases z
      exacts [.refl _, .refl _, key, .refl _, key, .refl _, .refl _, .refl _]

/-- The side of a piece of boundary of a surface that closes the circle. -/
def closedSide {Z : Type} : BoundaryPiece circle DisorientedSmoothing.empty Z → Bool
  | inl _ => o
  | inr (inl c) => c.elim
  | inr (inr (_, b)) => b

/-- There are no marks at the ends. -/
def noMark : EndMark circle DisorientedSmoothing.empty → Bool :=
  isEmptyElim

/-- Two closed seams between two regions, the circle on the side `o`. -/
def twoClosed : DisorientedSurface circle DisorientedSmoothing.empty :=
  ofColouring (Z := Bool) (K := Bool) noMark (closedSide o)
    (fun p q h => by rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim)
    (fun _ => .inl fun m => isEmptyElim m)

/-- The Euler characteristics between two closed seams. -/
theorem euler_twoClosed (b : Bool) : (twoClosed o).euler b = -if b = o then 1 else 0 := by
  show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ b) = _
  rw [natCard_curves (seamOf := noMark) (regionOf := closedSide o)
    (C := Option (Bool × Bool)) (fun p q h => (twoClosed o).regionOf_step p q h)
    (fun p => match p with
      | inl _ => none
      | inr (inl c) => c.elim
      | inr (inr x) => some x)
    (fun c => c.elim (inl ()) fun x => inr (inr x))
    (fun p q h => by rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim)
    (fun c => by cases c <;> rfl) ?_]
  · rw [Nat.card_eq_fintype_card]
    revert o b
    decide
  · rintro (c | c | ⟨z, b⟩)
    exacts [.refl _, c.elim, .refl _]

/-- A closed seam around a disc, with a handle on the side `h` of the seam. -/
def handled (h : Bool) : DisorientedSurface circle DisorientedSmoothing.empty :=
  addHandle (seamDisc !o) (h == !o)

/-- The Euler characteristics with the handle; the region `true` is on the side of the disc. -/
theorem euler_handled (h r : Bool) :
    (handled o h).euler r = (if r then 1 else 0) - if r = (h == !o) then 2 else 0 := by
  refine congrArg (_ - ·) ?_
  by_cases e : r = (h == !o)
  · exact (if_pos e).trans (if_pos e).symm
  · exact (if_neg e).trans (if_neg e).symm

section glue

local instance : IsEmpty DisorientedSmoothing.empty.Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

variable {seamOf : EndMark fourMarks DisorientedSmoothing.empty → Bool} {v : Bool}
  {hstep : ∀ x : Bool × Bool, twoSeamPiece (!v) (sidePiece seamOf (inl (inl x.1)) x.2) =
    twoSeamPiece (!v)
      (sidePiece seamOf (inl (inr (fourMarks.interval x).1)) (fourMarks.interval x).2)}
  {hmiddle : ∃ s, seamOf (inl (inl s)) = true ∧
    seamOf (inl (inr (fourMarks.interval (s, !v)).1)) = false}
  {hends : ∀ z, ∃ s t, ∀ m, seamOf m = z ↔ m = inl (inr t) ∨ m = inl (inl s)}
  (hs : ∀ s, seamOf (inl (inl s)) = s) (ht : ∀ t, seamOf (inl (inr t)) = (t == v))

include hs ht

open scoped Classical in
/-- Closed by seams that join the same marks the outside has two closed seams. -/
theorem comp_twoClosed :
    ((outside o v).comp ((twoSeams seamOf (!v) hstep hmiddle hends).insertPicture
      DisorientedSmoothing.empty)).IsHomeomorphic (twoClosed o) := by
  let P := twoSeams seamOf (!v) hstep hmiddle hends
  let f := outside o v
  let g := P.insertPicture DisorientedSmoothing.empty
  let _ : Fintype f.Region := (inferInstance : Fintype Bool)
  let _ : Fintype g.Region :=
    (inferInstance : Fintype ((PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool))
  let _ : Fintype (marks.Source × Bool) := (inferInstance : Fintype ((PEmpty ⊕ Bool) × Bool))
  let φ : Bool ⊕ DisorientedSmoothing.empty.Mark ⊕ Bool → Bool :=
    Sum.elim id (Sum.elim isEmptyElim id)
  let ψ : Bool ⊕ (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool → Bool
    | inl b => b
    | inr (inl (inl x)) => x.elim
    | inr (inl (inr x)) => x.1.elim
    | inr (inr r) => r.isNone == !v
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := twoClosed o) φ (fun z : Bool => inl z) ψ
    (fun b : Bool => inl b) ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    · exact s.elim
    · exact (hs s).symm
    · exact t.elim
    · exact (ht t).symm
  · rintro (c | c) <;> exact c.elim
  · rintro ((s | s) | (t | t)) i
    · exact s.elim
    · show i = ((twoSeamPiece (!v) (inr (inr (seamOf (inl (inl s)), i)))).isNone == !v)
      cases v <;> cases i <;> rfl
    · exact t.elim
    · show i = ((twoSeamPiece (!v) (inr (inr (seamOf (inl (inr t)), i)))).isNone == !v)
      cases v <;> cases i <;> rfl
  · rintro (z | m | z)
    · rfl
    · exact isEmptyElim m
    · exact (Quot.sound ⟨inl (inr z), rfl, congrArg (fun z => inr (inr z)) (hs z).symm⟩).symm
  · have hr : ∀ (m : fourMarks.Mark) (i : Bool) (r : Option Bool),
        twoSeamPiece (!v) (inr (inr (seamOf (inl m), i))) = r →
        Quot.mk (f.RegionJoined g) (inr (inr r)) = Quot.mk _ (inl i) := by
      rintro (s | t) i r rfl
      · exact (Quot.sound (.inr ⟨inl (inr s), i, rfl, rfl⟩)).symm
      · exact (Quot.sound (.inr ⟨inr (inr t), i, rfl, rfl⟩)).symm
    rintro (b | (x | x) | r)
    · rfl
    · exact x.elim
    · exact x.1.elim
    · change Option Bool at r
      rcases r with _ | z
      · exact (hr (inl true) (!v) none (if_pos rfl)).trans
          (congrArg (fun b : Bool => Quot.mk _ (inl b)) (by cases v <;> rfl))
      · exact (hr (inl z) v (some z) (by rw [hs]; cases v <;> rfl)).trans
          (congrArg (fun b : Bool => Quot.mk _ (inl b)) (by cases v <;> rfl))
  · exact fun m => isEmptyElim (α := EndMark circle DisorientedSmoothing.empty) (inl m)
  · exact fun m => isEmptyElim m
  · exact fun _ => rfl
  · exact fun c => c.elim
  · exact fun z i => rfl
  · rintro (m | z) i
    · exact isEmptyElim m
    · show ((twoSeamPiece (!v) (inr (inr (z, i)))).isNone == !v) = i
      cases v <;> cases i <;> rfl
  · intro r
    show (twoClosed o).euler r = (∑ a : Bool, if a = r then (outside o v).euler a else 0) +
      (∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool, if ψ (inr a) = r then
        Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) (fun _ => 1) a else 0) -
      ∑ x : (PEmpty ⊕ Bool) × Bool, if x.2 = r then 1 else 0
    refine (euler_twoClosed o r).trans ?_
    simp only [euler_outside, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_empty, Fintype.sum_option, Sum.elim_inr, ψ]
    change Bool at r
    cases r <;> cases v <;> cases o <;> simp
  · intro r
    show 0 = (∑ a : Bool, if a = r then 0 else 0) +
      ∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool, if ψ (inr a) = r then
        Sum.elim (fun _ => 0) (fun _ => 0) a else 0
    simp

open scoped Classical in
/-- Closed by seams that join the other marks the outside has one closed seam, with a handle on one
side. -/
theorem comp_handled :
    ((outside o !v).comp ((twoSeams seamOf (!v) hstep hmiddle hends).insertPicture
      DisorientedSmoothing.empty)).IsHomeomorphic (handled o !v) := by
  let P := twoSeams seamOf (!v) hstep hmiddle hends
  let f := outside o !v
  let g := P.insertPicture DisorientedSmoothing.empty
  let _ : Fintype f.Region := (inferInstance : Fintype Bool)
  let _ : Fintype g.Region :=
    (inferInstance : Fintype ((PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool))
  let _ : Fintype (marks.Source × Bool) := (inferInstance : Fintype ((PEmpty ⊕ Bool) × Bool))
  let ψ : Bool ⊕ (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool → Bool
    | inl b => b == !o
    | inr (inl (inl x)) => x.elim
    | inr (inl (inr x)) => x.1.elim
    | inr (inr r) => (r.isNone == !v) == !o
  have hb : ∀ b : Bool, ((b == !o) == !o) = b := by cases o <;> decide
  refine comp_isHomeomorphic_of (f := f) (g := g) (M := handled o !v) (fun _ => ())
    (fun _ => inl true) ψ (fun b : Bool => inl (b == !o)) (fun _ => rfl) ?_ ?_ (fun _ => rfl) ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (c | c) <;> exact c.elim
  · rintro ((s | s) | (t | t)) i
    · exact s.elim
    · show (i == !o) = (((twoSeamPiece (!v) (inr (inr (seamOf (inl (inl s)), i)))).isNone == !v) ==
        !o)
      cases v <;> cases i <;> rfl
    · exact t.elim
    · show (i == !o) = (((twoSeamPiece (!v) (inr (inr (seamOf (inl (inr t)), i)))).isNone == !v) ==
        !o)
      cases v <;> cases i <;> rfl
  · exact hb
  · have h₁ : ∀ z : Bool, Quot.mk (f.SeamJoined g) (inr (inr z)) = Quot.mk _ (inl z) := fun z =>
      (Quot.sound ⟨inl (inr z), rfl, congrArg (fun z => inr (inr z)) (hs z).symm⟩).symm
    have h₂ : Quot.mk (f.SeamJoined g) (inl false) = Quot.mk _ (inl true) :=
      (Quot.sound ⟨inr (inr v), congrArg inl (show false = (v == !v) by cases v <;> rfl),
        congrArg (fun z => inr (inr z))
          ((show true = (v == v) by cases v <;> rfl).trans (ht v).symm)⟩).trans (h₁ true)
    rintro ((_ | _) | m | (_ | _))
    exacts [h₂, rfl, isEmptyElim m, (h₁ false).trans h₂, h₁ true]
  · have hr : ∀ (m : fourMarks.Mark) (i : Bool) (r : Option Bool),
        twoSeamPiece (!v) (inr (inr (seamOf (inl m), i))) = r →
        Quot.mk (f.RegionJoined g) (inr (inr r)) = Quot.mk _ (inl i) := by
      rintro (s | t) i r rfl
      · exact (Quot.sound (.inr ⟨inl (inr s), i, rfl, rfl⟩)).symm
      · exact (Quot.sound (.inr ⟨inr (inr t), i, rfl, rfl⟩)).symm
    rintro (b | (x | x) | r)
    · exact congrArg (fun b : Bool => Quot.mk _ (inl b)) (hb b).symm
    · exact x.elim
    · exact x.1.elim
    · change Option Bool at r
      rcases r with _ | z
      · exact (hr (inl true) (!v) none (if_pos rfl)).trans
          (congrArg (fun b : Bool => Quot.mk _ (inl b)) ((hb _).trans (by cases v <;> rfl)).symm)
      · exact (hr (inl z) v (some z) (by rw [hs]; cases v <;> rfl)).trans
          (congrArg (fun b : Bool => Quot.mk _ (inl b)) ((hb _).trans (by cases v <;> rfl)).symm)
  · exact fun m => isEmptyElim (α := EndMark circle DisorientedSmoothing.empty) (inl m)
  · exact fun m => isEmptyElim m
  · intro _
    show (o == !o) = false
    cases o <;> rfl
  · exact fun c => c.elim
  · exact fun z i => rfl
  · rintro (m | z) i
    · exact isEmptyElim m
    · show (((twoSeamPiece (!v) (inr (inr (z, i)))).isNone == !v) == !o) = (i == !o)
      cases v <;> cases i <;> rfl
  · intro r
    refine (euler_handled o (!v) r).trans ?_
    show _ = (∑ a : Bool, if (a == !o) = r then (outside o !v).euler a else 0) +
      (∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool, if ψ (inr a) = r then
        Sum.elim (Sum.elim (fun _ => (0 : ℤ)) fun _ => 1) (fun _ => 1) a else 0) -
      ∑ x : (PEmpty ⊕ Bool) × Bool, if (x.2 == !o) = r then 1 else 0
    simp only [euler_outside, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_empty, Fintype.sum_option, Sum.elim_inr, ψ]
    change Bool at r
    cases r <;> cases v <;> cases o <;> simp
  · intro r
    show 0 = (∑ a : Bool, if (a == !o) = r then 0 else 0) +
      ∑ a : (PEmpty ⊕ PEmpty × Bool) ⊕ Option Bool, if ψ (inr a) = r then
        Sum.elim (fun _ => 0) (fun _ => 0) a else 0
    simp

end glue

variable {R : Type} [CommRing R] {ω : Rˣ} {L : Set (LocalCombination R)}

/-- Facing seams, less their reconnection. -/
abbrev reconnection (ω : Rˣ) : LocalCombination R :=
  ⟨fourMarks, Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩

/-- **A handle crosses a closed seam around a disc** at the cost of two reconnections. -/
theorem handled_sub_mem (h : reconnection ω ∈ L) :
    (single (handled o true) : Free.of R circle ⟶ Free.of R DisorientedSmoothing.empty) -
      (((ω⁻¹ : Rˣ) : R) ^ 2) • single (handled o false) ∈ relationSpan L _ _ := by
  have key : ∀ {X A B : DisorientedSurface _ _},
      (X.comp (facingSeams.insertPicture DisorientedSmoothing.empty)).IsHomeomorphic A →
      (X.comp (turnedSeams.insertPicture DisorientedSmoothing.empty)).IsHomeomorphic B →
      (single A : Free.of R circle ⟶ Free.of R DisorientedSmoothing.empty) -
        ((ω⁻¹ : Rˣ) : R) • single B ∈ relationSpan L _ _ := fun {X A B} hA hB => by
    have := comp_glue_mem (T := DisorientedSmoothing.empty) h (single X)
    rwa [glueRelation_sub, Preadditive.comp_sub, Linear.comp_smul, single_comp hA,
      single_comp hB] at this
  have h₁ := key (comp_handled o (v := false) (fun _ => rfl) fun t => by cases t <;> rfl)
    (comp_twoClosed o (v := true) (fun _ => rfl) fun t => by cases t <;> rfl)
  have h₂ := key (comp_twoClosed o (v := false) (fun _ => rfl) fun t => by cases t <;> rfl)
    (comp_handled o (v := true) (fun _ => rfl) fun t => by cases t <;> rfl)
  convert add_mem h₁ (Submodule.smul_mem _ ((ω⁻¹ : Rˣ) : R) h₂) using 1
  rw [smul_sub, smul_smul, ← sq]
  abel

open FurtherTheory.UnevaluatedGenusThree (dropEmpty)

/-- Two families of curves in the other order. -/
def swapEnds (M T : DisorientedSmoothing) :
    SmoothingIso (M.disjointUnion T) (T.disjointUnion M) where
  circle := Equiv.sumComm M.Circle T.Circle
  source := Equiv.sumComm M.Source T.Source
  sink := Equiv.sumComm M.Sink T.Sink
  interval_source := by rintro (s | s) b <;> rfl

variable {M S T S' T' : DisorientedSmoothing}

/-- A picture beside a product is the picture put beside it, its ends renamed. -/
theorem beside_carry_isHomeomorphic (P : DisorientedSurface M DisorientedSmoothing.empty)
    (T : DisorientedSmoothing) :
    ((P.beside T).carry (swapEnds M T) (dropEmpty T)).IsHomeomorphic (P.insertPicture T) := by
  refine ⟨Equiv.sumComm _ _, Equiv.sumComm _ _, ?_, ?_, ?_, ?_⟩
  · rintro (((s | s) | (t | t)) | (s | s)) <;> rfl
  · rintro ((c | c) | c | ⟨z | m | m, b⟩) <;> rfl
  · rintro (r | r) <;> rfl
  · rintro (r | r) <;> rfl

/-- A surface carried along bijections of its ends is the surface between two products. -/
theorem single_carry (Y : DisorientedSurface S T) (σ : SmoothingIso S S') (τ : SmoothingIso T T') :
    (single (Y.carry σ τ) : Free.of R S' ⟶ Free.of R T') =
      (single ((product S).carry σ (.refl S)) ≫ single Y) ≫
        single ((product T).carry (.refl T) τ) := by
  rw [← single_comp ((carry_comp_carry Y (product T) σ (.refl T) τ).trans
      ((isHomeomorphic_comp_product Y).carry σ τ)),
    ← single_comp ((carry_comp_carry (product S) Y σ (.refl S) (.refl T)).trans
      ((isHomeomorphic_product_comp Y).carry σ (.refl T))), single_congr (carry_refl Y)]

/-- **Relations between pictures hold beside every product.** -/
theorem insertPicture_sub_mem {A B : DisorientedSurface M DisorientedSmoothing.empty} {c : R}
    (h : (single A : Free.of R M ⟶ Free.of R DisorientedSmoothing.empty) - c • single B ∈
      relationSpan L _ _) (T : DisorientedSmoothing) :
    (single (A.insertPicture T) : Free.of R (T.disjointUnion M) ⟶ Free.of R T) -
      c • single (B.insertPicture T) ∈ relationSpan L _ _ := by
  rw [← single_congr (beside_carry_isHomeomorphic A T),
    ← single_congr (beside_carry_isHomeomorphic B T), single_carry (A.beside T),
    single_carry (B.beside T),
    ← Linear.smul_comp, ← Linear.comp_smul, ← Preadditive.sub_comp, ← Preadditive.comp_sub]
  refine mem_relationSpan_comp (comp_mem_relationSpan _ ?_) _
  have := besideMap_mem_relationSpan T h
  have key : ∀ Y : DisorientedSurface M DisorientedSmoothing.empty,
      besideMap T (single Y : Free.of R M ⟶ Free.of R DisorientedSmoothing.empty) =
        single (Y.beside T) := fun Y => Finsupp.mapDomain_single
  rwa [map_sub, map_smul, key, key] at this

variable [Invertible (2 : R)]

/-- **A dot crosses a closed seam around a disc** at the cost `ω⁻²`: where it is half a handle this
follows from the reconnection of facing seams. -/
theorem dot_sub_mem (h : reconnection ω ∈ L) (hd : dotAsHandle ∈ L) (o : Bool) {d e : Bool → ℕ}
    (h₁ : ∀ r, d r = if r = (true == !o) then 1 else 0)
    (h₂ : ∀ r, e r = if r = (false == !o) then 1 else 0) (T : DisorientedSmoothing) :
    glueRelation T (⟨circle, Finsupp.single ((seamDisc !o).withDots d) 1 -
      Finsupp.single ((seamDisc !o).withDots e) (((ω⁻¹ : Rˣ) : R) ^ 2)⟩ : LocalCombination R) ∈
        relationSpan L _ _ := by
  have key : ∀ (i : Bool) {d : Bool → ℕ}, (∀ r, d r = if r = (i == !o) then 1 else 0) →
      (single (((seamDisc !o).withDots d).insertPicture T) : Free.of R _ ⟶ Free.of R T) -
        (⅟2 : R) • single ((handled o i).insertPicture T) ∈ relationSpan L _ _ := fun i d h => by
    have := addDot_sub_mem hd ((seamDisc !o).insertPicture T) (inr (i == !o))
    rwa [single_congr (addDot_insertPicture (seamDisc !o) (i == !o) d (fun r => (h r).trans (by
        refine Eq.trans ?_ (zero_add _).symm
        congr)) T),
      single_congr (addHandle_insertPicture (seamDisc !o) (i == !o) T)] at this
  rw [glueRelation_sub]
  convert add_mem (sub_mem (key true h₁)
      (Submodule.smul_mem _ (((ω⁻¹ : Rˣ) : R) ^ 2) (key false h₂)))
    (Submodule.smul_mem _ (⅟2 : R) (insertPicture_sub_mem (handled_sub_mem o h) T)) using 1
  module

/-- **Where two is invertible the local relations say no more than the undotted ones**: a sphere, a
torus less two, the neck with halved handles, genus three and the three relations of the fringes,
with half a handle for a dot.  That a dot crosses a seam at the cost `ω⁻²` follows from these. -/
theorem relationSpan_localRelations (ω : Rˣ) (X Y : Free R DisorientedSmoothing) :
    relationSpan (localRelations R ω) X Y = relationSpan
      ({dotAsHandle, ⟨DisorientedSmoothing.empty, Finsupp.single sphere 1⟩, torusRelation,
        halvedNeck, ⟨DisorientedSmoothing.empty, Finsupp.single genusThree 1⟩,
        ⟨DisorientedSmoothing.ofCircles Unit,
          Finsupp.single (seamDisc true) 1 - Finsupp.single disc (ω : R)⟩,
        ⟨DisorientedSmoothing.ofCircles Unit,
          Finsupp.single (seamDisc false) 1 - Finsupp.single disc ((ω⁻¹ : Rˣ) : R)⟩,
        ⟨fourMarks,
          Finsupp.single facingSeams 1 - Finsupp.single turnedSeams ((ω⁻¹ : Rˣ) : R)⟩} :
        Set (LocalCombination R)) X Y := by
  have self : ∀ {L : Set (LocalCombination R)} {r} (T), r ∈ L → glueRelation T r ∈
      relationSpan L _ _ := fun T h => by simpa using comp_glue_mem (T := T) h (𝟙 _)
  refine (relationSpan_eq ω X Y).symm.trans (le_antisymm
    (relationSpan_le (fun r hr T => ?_) X Y) (relationSpan_le (fun r hr T => self T ?_) X Y))
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    iterate 8 exact self T (by simp)
    · exact dot_sub_mem (by simp) (by simp) false (by decide) (by decide) T
    · exact dot_sub_mem (by simp) (by simp) true (by decide) (by decide) T
  · rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [relations]

end ClarkMorrisonWalker.HandleCrossing
