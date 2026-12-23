/-
The closed curl has a comparison with the formal complex, coloured by the alternating colour.
-/
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.ClosedCurlSurfaces

/-!
# A comparison of the closed curl

The isomorphisms at the two states make a comparison over every ring and unit.  Its surfaces are
coloured `false` at the alternately oriented ends and `true` at the inner circle of the oriented
resolution and on the inner side of each mark.

## Main results

* `Export.ClosedCurl.comparison`, `Export.ClosedCurl.comparison_isColouredBy`.
-/

noncomputable section

namespace Export.ClosedCurl

open CategoryTheory BarNatan ClarkMorrisonWalker Sum CurlPictures CurlMerge CurlFlip

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The comparison of the closed curl. -/
def comparison : FormalComparison R ω curl where
  iso := stateIso R ω
  hom_mem s := (stateIso_mem R ω s).1
  inv_mem s := (stateIso_mem R ω s).2
  comm := stateIso_comm R ω

/-- The colour of a region by its side of the seam: `true` away from the outer circle. -/
def sideColour (r : Bool) : Bool := r != outerSide

/-- A point of a circle of the oriented state has the colour and the loop of the circle. -/
theorem points_false (C : curlCode.UnmarkedCircle curlOut (curlState false))
    (p : CodePoint curl.toCode) (hp : curlCode.LiesOnPiece curlOut (curlState false) p (inl C)) :
    (!(splitIso.circle.symm C)) = colour false p ∧
      loopsA.circle.symm (loopThrough curl (curlState false) p) = splitIso.circle.symm C := by
  rcases p with ⟨c, i⟩ | l
  · obtain rfl := curlCrossing_eq c
    exact circle_points C i hp
  · exact isEmptyElim l

/-- The comparison is coloured by the alternating colour. -/
theorem comparison_isColouredBy : (comparison R ω).IsColouredBy (colour false) := by
  intro s
  have e := eq_curlState s
  generalize s ⟨0, by decide⟩ = b at e
  subst e
  cases b
  · have : IsEmpty (curlCode.disorientedSmoothing curlOut (curlState false)).Mark :=
      ⟨fun m => m.elim (fun x => not_isDisorientedAt x.1 x.2) fun x => not_isDisorientedAt x.1 x.2⟩
    have : IsEmpty (DisorientedSmoothing.ofCircles (curl.smoothing (curlState false)).Loop).Mark :=
      ⟨Sum.elim PEmpty.elim PEmpty.elim⟩
    have hk : (outerSide != outerSide) = false ∧ ((!outerSide) != outerSide) = true := by decide
    refine ⟨Sum.elim (fun C => !(splitIso.circle.symm C)) fun _ => false, ?_, ?_, ?_⟩
    · rintro (C | ⟨m, i⟩) p hp
      · exact (points_false C p hp).1
      · exact isEmptyElim m
    · obtain ⟨hlow, -, hsame⟩ := flip_components loopsA splitIso outerSide
      refine ⟨1, (twoFlip outerSide).carry loopsA splitIso,
        ((stateIso_false R ω).1).trans (by rw [Units.val_one, one_smul]), fun _ => rfl,
        (degree_carry _ _ _).trans (degree_pictures _).1, ?_, hlow, ?_⟩
      · have h := flip_isColouredBy loopsA splitIso outerSide outerSide
        simp only [hk.1, hk.2, Bool.and_false, Bool.and_true] at h
        obtain ⟨col, ⟨h₁, -⟩, h₂, -⟩ := h
        exact ⟨col, ⟨h₁, fun m => isEmptyElim m⟩, h₂, fun m => isEmptyElim m⟩
      · rintro (C | ⟨m, i⟩) p hp
        · exact hsame _ C (points_false C p hp).2.symm
        · exact isEmptyElim m
    · obtain ⟨-, hup, hsame⟩ := flip_components splitIso loopsA (!outerSide)
      refine ⟨1, (twoFlip (!outerSide)).carry splitIso loopsA,
        ((stateIso_false R ω).2).trans (by rw [Units.val_one, one_smul]), fun _ => rfl,
        (degree_carry _ _ _).trans (degree_pictures _).1, ?_, hup, ?_⟩
      · have h := flip_isColouredBy splitIso loopsA (!outerSide) outerSide
        simp only [Bool.not_not, hk.1, hk.2, Bool.and_false, Bool.and_true] at h
        obtain ⟨col, ⟨h₁, -⟩, h₂, -⟩ := h
        exact ⟨col, ⟨h₁, fun m => isEmptyElim m⟩, h₂, fun m => isEmptyElim m⟩
      · rintro (C | ⟨m, i⟩) p hp
        · exact (hsame C _ (points_false C p hp).2).symm
        · exact isEmptyElim m
  · have one_comp : ∀ a b : Bool,
        ((toMarkedAt outerSide).carry loopsB markedIso).compOf a =
          ((toMarkedAt outerSide).carry loopsB markedIso).compOf b ∧
        ((ofMarkedAt outerSide).carry markedIso loopsB).compOf a =
          ((ofMarkedAt outerSide).carry markedIso loopsB).compOf b := by
      intro a b
      constructor <;> cases a <;> cases b <;>
        first
        | rfl
        | exact Quot.sound ⟨(), rfl, rfl⟩
        | exact (Quot.sound ⟨(), rfl, rfl⟩).symm
    obtain ⟨c, c', hc, hc'⟩ := stateIso_true R ω
    have hpoint : ∀ (m : (curlCode.disorientedSmoothing curlOut (curlState true)).Mark) (i : Bool),
        sideColour i = colour false
          (inl (curlCode.markDart curlOut (curlState true)
            ((curlCode.markEquiv curlOut (curlState true)).symm m, i)).1) := by
      rintro (x | x) i <;> rw [eq_curlMark x] <;> cases i <;> decide +kernel
    refine ⟨Sum.elim (fun _ => false) fun x => sideColour x.2, ?_, ?_, ?_⟩
    · rintro (C | ⟨m, i⟩) p hp
      · exact (isEmpty_unmarked C).elim
      · subst hp
        exact hpoint m i
    · refine ⟨c, (toMarkedAt outerSide).carry loopsB markedIso, hc, fun _ => rfl,
        (degree_carry _ _ _).trans (degree_pictures _).2.1, ?_, ?_, fun a p _ => (one_comp _ _).1⟩
      · refine ⟨⟨sideColour, fun z => by cases z; rfl⟩, ⟨fun C => ?_,
          fun m => m.elim PEmpty.elim PEmpty.elim⟩, fun C => (isEmpty_unmarked C).elim,
          fun m i => rfl⟩
        show sideColour outerSide = false
        rfl
      · refine ⟨fun l l' _ => loopsB.circle.symm.injective (Subsingleton.elim (α := Unit) _ _),
          fun C => ⟨dartLoop _ 0, ?_⟩⟩
        induction C using Quot.ind with | mk a => exact (one_comp _ _).1
    · refine ⟨c', (ofMarkedAt outerSide).carry markedIso loopsB, hc', fun _ => rfl,
        (degree_carry _ _ _).trans (degree_pictures _).2.2, ?_, ?_, fun a p _ => (one_comp _ _).2⟩
      · refine ⟨⟨sideColour, fun z => by cases z; rfl⟩, ⟨fun C => (isEmpty_unmarked C).elim,
          fun m i => rfl⟩, fun C => ?_, fun m => m.elim PEmpty.elim PEmpty.elim⟩
        show sideColour outerSide = false
        rfl
      · refine ⟨fun l l' _ => loopsB.circle.symm.injective (Subsingleton.elim (α := Unit) _ _),
          fun C => ⟨dartLoop _ 0, ?_⟩⟩
        induction C using Quot.ind with | mk a => exact (one_comp _ _).2

end Export.ClosedCurl

end
