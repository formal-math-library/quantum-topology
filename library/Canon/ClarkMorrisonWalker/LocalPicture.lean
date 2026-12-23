/-
The local pictures of the relations between disoriented surfaces.
-/
import Canon.ClarkMorrisonWalker.Surface
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic

/-!
# Local pictures of disoriented surfaces

The relations between disoriented surfaces take place in a small ball.  A picture is the part of a
surface inside the ball, a surface from the curves on the boundary of the ball to nothing.  A
picture is put into a larger surface by setting it beside the product on the rest of the curves.

## Main definitions

* `ClarkMorrisonWalker.LocalPicture.insert`: a picture beside a product.
* `ClarkMorrisonWalker.LocalPicture.sphere`, `disc`, `tube`, `discPair`, `seamDisc`,
  `facingSeams`, `turnedSeams`: the pictures of the relations.
-/

namespace ClarkMorrisonWalker

open Sum

/-- The same surface with other numbers of dots on its regions. -/
def DisorientedSurface.withDots {S T : DisorientedSmoothing} (Y : DisorientedSurface S T)
    (d : Y.Region → ℕ) : DisorientedSurface S T :=
  { Y with dots := d }

namespace DisorientedSurface

variable {S T : DisorientedSmoothing}

/-- Without marks at the ends every piece of boundary is a curve of its own. -/
theorem natCard_boundaryCurve_of_isEmpty [IsEmpty (EndMark S T)] {Z R : Type}
    (seamOf : EndMark S T → Z) (regionOf : BoundaryPiece S T Z → R) (r : R) :
    Nat.card (BoundaryCurveOf seamOf regionOf r) = Nat.card {p // regionOf p = r} := by
  have h : ∀ p q : {p // regionOf p = r}, IntervalStep seamOf p.1 q.1 → p = q := by
    rintro p q (⟨x, -, -⟩ | ⟨x, -, -⟩)
    · exact isEmptyElim (α := EndMark S T) (inl (inl x.1))
    · exact isEmptyElim (α := EndMark S T) (inr (inl x.1))
  exact Nat.card_congr ⟨Quot.lift id h, Quot.mk _,
    fun q => Quot.inductionOn q fun _ => rfl, fun _ => rfl⟩

end DisorientedSurface

namespace LocalPicture

instance : IsEmpty (EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

instance (C : Type) [Finite C] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- A sphere without seams. -/
noncomputable def sphere :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := Unit
  seamOf := isEmptyElim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 2
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty, Nat.card_eq_zero.2 (.inl ⟨?_⟩)]
    · norm_num
    · rintro ⟨c | c | ⟨z, -⟩, -⟩
      exacts [c.elim, c.elim, z.elim]

/-- The pieces of boundary of a picture on circles without seams are the circles. -/
def circlePiece (C : Type) [Finite C] :
    BoundaryPiece (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty PEmpty → C
  | inl c => c
  | inr (inl c) => c.elim
  | inr (inr z) => z.1.elim

/-- Discs on the circles of a family. -/
noncomputable def discs (C : Type) [Finite C] :
    DisorientedSurface (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := C
  seamOf := isEmptyElim
  regionOf := circlePiece C
  regionOf_step := fun _ _ h => by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty, Nat.card_eq_one_iff_exists.2
      ⟨⟨inl r, rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨c | c | ⟨z, -⟩, h⟩
      exacts [Subtype.ext (congrArg inl h), c.elim, z.elim]

/-- The disc on one circle. -/
noncomputable def disc :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty :=
  discs Unit

/-- The discs on two circles. -/
noncomputable def discPair :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty :=
  discs Bool

/-- The tube between two circles. -/
noncomputable def tube :
    DisorientedSurface (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := Unit
  seamOf := isEmptyElim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 0
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    let e : Bool ≃ {p : BoundaryPiece (DisorientedSmoothing.ofCircles Bool)
        DisorientedSmoothing.empty PEmpty // () = r} :=
      ⟨fun b => ⟨inl b, rfl⟩, fun p => circlePiece Bool p.1, fun _ => rfl, by
        rintro ⟨c | c | ⟨z, -⟩, h⟩
        exacts [rfl, c.elim, z.elim]⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    show (0 : ℤ) = 2 - 2 * 0 -
      (Nat.card {p : BoundaryPiece (DisorientedSmoothing.ofCircles Bool)
        DisorientedSmoothing.empty PEmpty // () = r} : ℤ)
    rw [← Nat.card_congr e]
    simp

/-- The region of a piece of boundary in the disc with a small seam: `true` for the small disc. -/
def seamDiscPiece (inward : Bool) :
    BoundaryPiece (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty Unit → Bool
  | inl _ => false
  | inr (inl c) => c.elim
  | inr (inr (_, b)) => b == inward

/-- The disc on a circle with a small closed seam in it, the fringe pointing into the small disc
that the seam bounds if `inward` holds.  The region `true` is the small disc. -/
noncomputable def seamDisc (inward : Bool) :
    DisorientedSurface (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf := isEmptyElim
  regionOf := seamDiscPiece inward
  regionOf_step := fun _ _ h => by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler r := if r then 1 else 0
  dots _ := 0
  seam_ends _ := .inl fun m => isEmptyElim m
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    cases r
    · let e : Bool ≃ {p : BoundaryPiece (DisorientedSmoothing.ofCircles Unit)
          DisorientedSmoothing.empty Unit // seamDiscPiece inward p = false} :=
        ⟨fun b => bif b then ⟨inl (), rfl⟩
            else ⟨inr (inr ((), !inward)), by cases inward <;> rfl⟩,
          fun p => p.1.isLeft, fun b => by cases b <;> rfl, by
            rintro ⟨c | c | ⟨z, b⟩, h⟩
            · rfl
            · exact c.elim
            · refine Subtype.ext ?_
              cases inward <;> cases b <;> simp [seamDiscPiece] at h ⊢⟩
      show (0 : ℤ) = 2 - 2 * 0 - (Nat.card {p : BoundaryPiece (DisorientedSmoothing.ofCircles Unit)
          DisorientedSmoothing.empty Unit // seamDiscPiece inward p = false} : ℤ)
      rw [← Nat.card_congr e]
      simp
    · show (1 : ℤ) = 2 - 2 * 0 - (Nat.card {p : BoundaryPiece (DisorientedSmoothing.ofCircles Unit)
          DisorientedSmoothing.empty Unit // seamDiscPiece inward p = true} : ℤ)
      rw [Nat.card_eq_one_iff_exists.2
        ⟨⟨inr (inr ((), inward)), by cases inward <;> rfl⟩, ?_⟩]
      · norm_num
      · rintro ⟨c | c | ⟨z, b⟩, h⟩
        · simp [seamDiscPiece] at h
        · exact c.elim
        · refine Subtype.ext ?_
          cases inward <;> cases b <;> simp [seamDiscPiece] at h ⊢

/-- A circle with four marks, the boundary of a disc crossed by two seams: the sources are at the
top left (`true`) and the bottom right (`false`), the sinks at the top right (`true`) and the
bottom left (`false`), and the fringes face each other along the top and along the bottom. -/
@[reducible]
def fourMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Bool
  Sink := Bool
  interval :=
    { toFun := fun x => (if x.2 then x.1 else !x.1, x.2)
      invFun := fun x => (if x.2 then x.1 else !x.1, x.2)
      left_inv := by decide
      right_inv := by decide }

/-- The ends of two upright seams: `true` is the left seam. -/
def uprightSeam : EndMark fourMarks DisorientedSmoothing.empty → Bool :=
  Sum.elim (Sum.elim id (!·)) fun m => m.elim PEmpty.elim PEmpty.elim

/-- The ends of the turned seams: `true` is the top seam. -/
def turnedSeam : EndMark fourMarks DisorientedSmoothing.empty → Bool :=
  Sum.elim (Sum.elim id id) fun m => m.elim PEmpty.elim PEmpty.elim

/-- The region of a piece of boundary in a disc with two seams whose sides `middle` face each
other: `none` between the seams, `some z` beyond the seam `z`. -/
def twoSeamPiece (middle : Bool) :
    BoundaryPiece fourMarks DisorientedSmoothing.empty Bool → Option Bool
  | inl c => c.elim
  | inr (inl c) => c.elim
  | inr (inr (z, b)) => if b = middle then none else some z

/-- A disc crossed by two seam arcs has three regions, each a disc. -/
noncomputable def twoSeams (seamOf : EndMark fourMarks DisorientedSmoothing.empty → Bool)
    (middle : Bool) (hstep : ∀ x : Bool × Bool,
      twoSeamPiece middle (sidePiece seamOf (inl (inl x.1)) x.2) =
        twoSeamPiece middle
          (sidePiece seamOf (inl (inr (fourMarks.interval x).1)) (fourMarks.interval x).2))
    (hmiddle : ∃ s, seamOf (inl (inl s)) = true ∧
      seamOf (inl (inr (fourMarks.interval (s, middle)).1)) = false)
    (hends : ∀ z, ∃ s t, ∀ m, seamOf m = z ↔ m = inl (inr t) ∨ m = inl (inl s)) :
    DisorientedSurface fourMarks DisorientedSmoothing.empty where
  Seam := Bool
  Region := Option Bool
  seamOf := seamOf
  regionOf := twoSeamPiece middle
  regionOf_step := fun p q h => by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · exact hstep x
    · exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends z := by
    obtain ⟨s, t, h⟩ := hends z
    exact .inr ⟨_, _, rfl, rfl, h⟩
  exists_genus r := by
    refine ⟨0, ?_⟩
    have hq : ∀ p q : {p : BoundaryPiece fourMarks DisorientedSmoothing.empty Bool //
        twoSeamPiece middle p = r},
        Relation.EqvGen (fun p q => IntervalStep seamOf p.1 q.1) p q := by
      rintro ⟨c | c | ⟨z, b⟩, hp⟩ ⟨c' | c' | ⟨z', b'⟩, hq⟩
      all_goals first | exact c.elim | exact c'.elim | skip
      rcases r with _ | r
      · obtain ⟨hb, hb'⟩ : b = middle ∧ b' = middle := by
          simp [twoSeamPiece] at hp hq
          exact ⟨hp, hq⟩
        subst b b'
        obtain ⟨s, hs, hs'⟩ := hmiddle
        have hi : (fourMarks.interval (s, middle)).2 = middle := rfl
        have step : Relation.EqvGen (fun p q : {p : BoundaryPiece fourMarks
            DisorientedSmoothing.empty Bool // twoSeamPiece middle p = none} =>
              IntervalStep seamOf p.1 q.1)
            ⟨inr (inr (true, middle)), by simp [twoSeamPiece]⟩
            ⟨inr (inr (false, middle)), by simp [twoSeamPiece]⟩ :=
          .rel _ _ (.inl ⟨(s, middle), by simp [sidePiece, hs], by rw [sidePiece, hs', hi]⟩)
        cases z <;> cases z'
        exacts [.refl _, .symm _ _ step, step, .refl _]
      · obtain ⟨rfl, rfl⟩ : z = r ∧ z' = r := by
          simp [twoSeamPiece] at hp hq
          exact ⟨hp.2, hq.2⟩
        obtain rfl : b = b' := by
          simp [twoSeamPiece] at hp hq
          exact (Bool.eq_not.2 hp).trans (Bool.eq_not.2 hq).symm
        exact .refl _
    show (1 : ℤ) = 2 - 2 * 0 - (Nat.card (Quot fun p q : {p : BoundaryPiece fourMarks
        DisorientedSmoothing.empty Bool // twoSeamPiece middle p = r} =>
          IntervalStep seamOf p.1 q.1) : ℤ)
    let a : {p : BoundaryPiece fourMarks DisorientedSmoothing.empty Bool //
        twoSeamPiece middle p = r} :=
      match r with
      | none => ⟨inr (inr (true, middle)), if_pos rfl⟩
      | some z => ⟨inr (inr (z, !middle)), by cases middle <;> rfl⟩
    rw [Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ a, fun q => ?_⟩]
    · norm_num
    · induction q using Quot.ind with
      | mk p => exact Quot.eqvGen_sound (hq p a)

/-- Two upright seams in a disc with fringes facing each other. -/
noncomputable def facingSeams : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  twoSeams uprightSeam true (by decide) ⟨true, rfl, rfl⟩ fun z => by
    refine ⟨z, !z, ?_⟩
    rintro ((s | t) | (e | e))
    · simp [uprightSeam]
    · cases z <;> cases t <;> simp [uprightSeam]
    · exact e.elim
    · exact e.elim

/-- The reconnection of the facing seams: one seam along the top and one along the bottom, each
with its fringe towards its own side. -/
noncomputable def turnedSeams : DisorientedSurface fourMarks DisorientedSmoothing.empty :=
  twoSeams turnedSeam false (by decide) ⟨true, rfl, rfl⟩ fun z => by
    refine ⟨z, z, ?_⟩
    rintro ((s | t) | (e | e))
    · simp [turnedSeam]
    · simp [turnedSeam]
    · exact e.elim
    · exact e.elim

end LocalPicture

end ClarkMorrisonWalker
