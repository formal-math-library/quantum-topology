/-
Skein triples and moves on the standard diagrams.
-/
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Diagram.SkeinTriples

/-!
# Skein triples and moves on the standard diagrams

Closed facts about the standard oriented diagrams, for tests of invariants that are characterised
by a skein relation: the skein triples at the first crossing of the kink, of the Hopf link, of the
trefoils and of the figure-eight knot, and the curls and bigons by which the other diagrams of
these triples reduce to smaller standard diagrams.
-/

namespace Diagram

namespace Example

open PD

/-! ### Planarity -/

/-- The standard diagrams of the unknot with one crossing, of the Hopf link and of the trefoils
are planar, and so are these diagrams with their first crossing changed. -/
theorem isPlanar_standard :
    kink.IsPlanar ∧ kinkNeg.IsPlanar ∧ hopf.IsPlanar ∧ trefoilLeft.IsPlanar ∧
      trefoilRight.IsPlanar ∧ (kink.crossingChange (0 : Fin 1)).IsPlanar ∧
      (hopf.crossingChange (0 : Fin 2)).IsPlanar ∧
      (trefoilLeft.crossingChange (0 : Fin 3)).IsPlanar ∧
      (trefoilRight.crossingChange (0 : Fin 3)).IsPlanar := by
  decide

/-! ### The diagrams of the unknot with one crossing -/

/-- Erasing the crossing of the positive kink leaves the round circle. -/
theorem erasesVia_kink :
    kink.ErasesVia [(0 : Fin 1)] (unlink 1) (fun x => x.elim0) (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- Erasing the crossing of the negative kink leaves the round circle. -/
theorem erasesVia_kinkNeg :
    kinkNeg.ErasesVia [(0 : Fin 1)] (unlink 1) (fun x => x.elim0) (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- Erasing the crossing of the positive kink with its crossing changed leaves the round
circle. -/
theorem erasesVia_kinkChanged :
    (kink.crossingChange (0 : Fin 1)).ErasesVia [(0 : Fin 1)] (unlink 1) (fun x => x.elim0)
      (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- The diagram of the unknot with one positive crossing is the round circle with a curl
added. -/
theorem isOrientedMove_unknot_kink (dir : Fin 1 → Bool) :
    IsOrientedMove (.inl (false, true)) ⟨unlink 1, unlinkOrientation 1 dir⟩
      ⟨kink, kinkOrientation⟩ :=
  ⟨((0 : Fin 1), (0 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_kink, fun x => x.elim0⟩

/-- The diagram of the unknot with one negative crossing is the round circle with a curl
added. -/
theorem isOrientedMove_unknot_kinkNeg (dir : Fin 1 → Bool) :
    IsOrientedMove (.inl (false, false)) ⟨unlink 1, unlinkOrientation 1 dir⟩
      ⟨kinkNeg, kinkNegOrientation⟩ :=
  ⟨((0 : Fin 1), (0 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_kinkNeg, fun x => x.elim0⟩

/-- The positive kink with its crossing changed is the round circle with a curl added. -/
theorem isOrientedMove_unknot_kinkChanged (dir : Fin 1 → Bool) :
    IsOrientedMove (.inl (false, false)) ⟨unlink 1, unlinkOrientation 1 dir⟩
      ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩ :=
  ⟨((0 : Fin 1), (0 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_kinkChanged, fun x => x.elim0⟩

/-- The orientation of the smoothing of the positive kink: two circles. -/
def kinkSmoothed : (kink.resolve (0 : Fin 1) false).Orientation :=
  ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0, fun i => decide (i.1 = 1)⟩

/-- The smoothing of the positive kink has no crossings and two circles. -/
theorem kinkSmoothed_data :
    (kink.resolve (0 : Fin 1) false).numCrossings = 0 ∧
      (kink.resolve (0 : Fin 1) false).loops = 2 := by
  decide

/-- The skein triple at the crossing of the positive kink: two diagrams of the unknot and a
diagram of two circles. -/
theorem isSkeinTriple_kink :
    IsSkeinTriple ⟨kink, kinkOrientation⟩
      ⟨kink.crossingChange (0 : Fin 1), kinkOrientation.crossingChange (0 : Fin 1)⟩
      ⟨kink.resolve (0 : Fin 1) false, kinkSmoothed⟩ :=
  isSkeinTriple_of_pos kink kinkOrientation (0 : Fin 1) false (by decide) (by decide) kinkSmoothed
    ⟨fun x => x.1.elim0, fun i h => absurd h (Nat.not_lt_zero i), fun j h => by
      have hj : j = 0 ∨ j = 1 := by
        have h2 : (0 : ℕ) + j < 2 := h
        omega
      rcases hj with rfl | rfl <;> rfl⟩

/-! ### The Hopf link with two positive crossings -/

/-- The directions induced on the smoothing of the first crossing of the positive Hopf link. -/
def hopfSmoothed : (hopf.resolve (0 : Fin 2) false).Orientation :=
  ⟨fun x => hopfOrientation.out (hopf.resolveDart (0 : Fin 2) false x), by decide, by decide,
    fun _ => true⟩

/-- The skein triple at the first crossing of the positive Hopf link. -/
theorem isSkeinTriple_hopf :
    IsSkeinTriple ⟨hopf, hopfOrientation⟩
      ⟨hopf.crossingChange (0 : Fin 2), hopfOrientation.crossingChange (0 : Fin 2)⟩
      ⟨hopf.resolve (0 : Fin 2) false, hopfSmoothed⟩ :=
  isSkeinTriple_of_pos hopf hopfOrientation (0 : Fin 2) false (by decide) (by decide) hopfSmoothed
    ⟨fun _ => rfl, fun i h => absurd h (Nat.not_lt_zero i),
      fun j h => absurd (show (0 : ℕ) + j < 0 from h) (Nat.not_lt_zero _)⟩

/-- Erasing the two crossings of the Hopf link diagram with one crossing changed leaves two
circles. -/
theorem erasesVia_hopfChanged :
    (hopf.crossingChange (0 : Fin 2)).ErasesVia [(0 : Fin 2), (1 : Fin 2)] (unlink 2)
      (fun x => x.elim0) (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- The positive Hopf link diagram with its first crossing changed is a diagram of two circles
with one pushed over the other. -/
theorem isOrientedMove_unlink_hopfChanged (dir : Fin 2 → Bool) :
    IsOrientedMove (.inr (.inl (false, true))) ⟨unlink 2, unlinkOrientation 2 dir⟩
      ⟨hopf.crossingChange (0 : Fin 2), hopfOrientation.crossingChange (0 : Fin 2)⟩ :=
  ⟨⟨((0 : Fin 2), (0 : ZMod 4)), ((1 : Fin 2), (2 : ZMod 4)), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun x => x.elim0, fun x => x.elim0,
    erasesVia_hopfChanged, fun x => x.elim0⟩,
    show SameGenus (unlink 2) (hopf.crossingChange (0 : Fin 2)) by decide⟩

/-- Erasing the crossing of the smoothing of the Hopf link diagram leaves the round circle. -/
theorem erasesVia_hopfSmoothed :
    (hopf.resolve (0 : Fin 2) false).ErasesVia [(0 : Fin 1)] (unlink 1) (fun x => x.elim0)
      (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- The smoothing of the first crossing of the positive Hopf link is the round circle with a curl
added. -/
theorem isOrientedMove_unknot_hopfSmoothed (dir : Fin 1 → Bool) :
    IsOrientedMove (.inl (true, false)) ⟨unlink 1, unlinkOrientation 1 dir⟩
      ⟨hopf.resolve (0 : Fin 2) false, hopfSmoothed⟩ :=
  ⟨((0 : Fin 1), (0 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_hopfSmoothed, fun x => x.elim0⟩

/-! ### The Hopf link with two negative crossings -/

/-- The directions induced on the smoothing of the first crossing of the negative Hopf link,
after this crossing has been changed. -/
def hopfNegSmoothed : ((hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false).Orientation :=
  ⟨fun x => hopfOrientationNeg.out ((hopf.crossingChange (0 : Fin 2)).resolveDart (0 : Fin 2)
    false x), by decide, by decide, fun _ => true⟩

/-- The skein triple at the first crossing of the negative Hopf link, which is its `L₋`. -/
theorem isSkeinTriple_hopfNeg :
    IsSkeinTriple
      ⟨hopf.crossingChange (0 : Fin 2), hopfOrientationNeg.crossingChange (0 : Fin 2)⟩
      ⟨hopf, hopfOrientationNeg⟩
      ⟨(hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false, hopfNegSmoothed⟩ :=
  isSkeinTriple_of_neg hopf hopfOrientationNeg (0 : Fin 2) false (by decide) (by decide)
    hopfNegSmoothed ⟨fun _ => rfl, fun i h => absurd h (Nat.not_lt_zero i),
      fun j h => absurd (show (0 : ℕ) + j < 0 from h) (Nat.not_lt_zero _)⟩

/-- The negative Hopf link diagram with its first crossing changed is a diagram of two circles
with one pushed over the other. -/
theorem isOrientedMove_unlink_hopfNegChanged (dir : Fin 2 → Bool) :
    IsOrientedMove (.inr (.inl (true, false))) ⟨unlink 2, unlinkOrientation 2 dir⟩
      ⟨hopf.crossingChange (0 : Fin 2), hopfOrientationNeg.crossingChange (0 : Fin 2)⟩ :=
  ⟨⟨((0 : Fin 2), (0 : ZMod 4)), ((1 : Fin 2), (2 : ZMod 4)), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun x => x.elim0, fun x => x.elim0,
    erasesVia_hopfChanged, fun x => x.elim0⟩,
    show SameGenus (unlink 2) (hopf.crossingChange (0 : Fin 2)) by decide⟩

/-- Erasing the crossing of the smoothing of the changed Hopf link diagram leaves the round
circle. -/
theorem erasesVia_hopfNegSmoothed :
    ((hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false).ErasesVia [(0 : Fin 1)]
      (unlink 1) (fun x => x.elim0) (fun x => x.elim0) :=
  ⟨by decide, fun x => x.elim0, by decide, fun x => x.elim0, fun x => x.elim0⟩

/-- The smoothing in the skein triple of the negative Hopf link is the round circle with a curl
added. -/
theorem isOrientedMove_unknot_hopfNegSmoothed (dir : Fin 1 → Bool) :
    IsOrientedMove (.inl (false, false)) ⟨unlink 1, unlinkOrientation 1 dir⟩
      ⟨(hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false, hopfNegSmoothed⟩ :=
  ⟨((0 : Fin 1), (1 : ZMod 4)), by decide, by decide, by decide, fun x => x.elim0,
    fun x => x.elim0, erasesVia_hopfNegSmoothed, fun x => x.elim0⟩

/-- The smoothings in the skein triples of the two Hopf links are planar. -/
theorem isPlanar_hopfSmoothed :
    (hopf.resolve (0 : Fin 2) false).IsPlanar ∧
      ((hopf.crossingChange (0 : Fin 2)).resolve (0 : Fin 2) false).IsPlanar := by
  decide

/-! ### The left-handed trefoil -/

/-- The directions induced on the smoothing of the first crossing of the left-handed trefoil,
after this crossing has been changed. -/
def trefoilLeftSmoothed :
    ((trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false).Orientation :=
  ⟨fun x => trefoilLeftOrientation.out ((trefoilLeft.crossingChange (0 : Fin 3)).resolveDart
    (0 : Fin 3) false x), by decide, by decide, fun _ => true⟩

/-- The skein triple at the first crossing of the left-handed trefoil, which is its `L₋`. -/
theorem isSkeinTriple_trefoilLeft :
    IsSkeinTriple
      ⟨trefoilLeft.crossingChange (0 : Fin 3), trefoilLeftOrientation.crossingChange (0 : Fin 3)⟩
      ⟨trefoilLeft, trefoilLeftOrientation⟩
      ⟨(trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false, trefoilLeftSmoothed⟩ :=
  isSkeinTriple_of_neg trefoilLeft trefoilLeftOrientation (0 : Fin 3) false (by decide)
    (by decide) trefoilLeftSmoothed ⟨fun _ => rfl, fun i h => absurd h (Nat.not_lt_zero i),
      fun j h => absurd (show (0 : ℕ) + j < 0 from h) (Nat.not_lt_zero _)⟩

/-- Erasing the first two crossings of the left-handed trefoil diagram with its first crossing
changed leaves the negative kink. -/
theorem erasesVia_trefoilLeftChanged :
    (trefoilLeft.crossingChange (0 : Fin 3)).ErasesVia [(0 : Fin 3), (1 : Fin 3)] kinkNeg
      (fun _ => (2 : Fin 3)) (fun _ => (1 : ZMod 4)) :=
  ⟨by decide, fun x y _ => Subsingleton.elim (α := Fin 1) x y,
    by
      show ∀ b : Fin 3, b ∈ [(0 : Fin 3), 1] ↔ ∀ _ : Fin 1, (2 : Fin 3) ≠ b
      decide,
    by decide, by decide⟩

/-- The left-handed trefoil diagram with its first crossing changed is the negative kink with a
strand pushed over another. -/
theorem isOrientedMove_kinkNeg_trefoilLeftChanged :
    IsOrientedMove (.inr (.inl (true, false))) ⟨kinkNeg, kinkNegOrientation⟩
      ⟨trefoilLeft.crossingChange (0 : Fin 3),
        trefoilLeftOrientation.crossingChange (0 : Fin 3)⟩ :=
  ⟨⟨((0 : Fin 3), (0 : ZMod 4)), ((1 : Fin 3), (2 : ZMod 4)), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun _ => (2 : Fin 3), fun _ => (1 : ZMod 4),
    erasesVia_trefoilLeftChanged, by decide⟩, by decide⟩

/-- The smoothing in the skein triple of the left-handed trefoil is the negative Hopf link
diagram. -/
theorem isoCarrying_trefoilLeftSmoothed :
    IsoCarrying ((trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false) hopf
      trefoilLeftSmoothed.out hopfOrientationNeg.out :=
  ⟨by decide, Equiv.refl (Fin 2), fun _ => (0 : ZMod 4), by decide, by decide, by decide⟩

/-! ### The right-handed trefoil -/

/-- The directions induced on the smoothing of the first crossing of the right-handed trefoil. -/
def trefoilRightSmoothed : (trefoilRight.resolve (0 : Fin 3) false).Orientation :=
  ⟨fun x => trefoilRightOrientation.out (trefoilRight.resolveDart (0 : Fin 3) false x),
    by decide, by decide, fun _ => true⟩

/-- The skein triple at the first crossing of the right-handed trefoil. -/
theorem isSkeinTriple_trefoilRight :
    IsSkeinTriple ⟨trefoilRight, trefoilRightOrientation⟩
      ⟨trefoilRight.crossingChange (0 : Fin 3),
        trefoilRightOrientation.crossingChange (0 : Fin 3)⟩
      ⟨trefoilRight.resolve (0 : Fin 3) false, trefoilRightSmoothed⟩ :=
  isSkeinTriple_of_pos trefoilRight trefoilRightOrientation (0 : Fin 3) false (by decide)
    (by decide) trefoilRightSmoothed ⟨fun _ => rfl, fun i h => absurd h (Nat.not_lt_zero i),
      fun j h => absurd (show (0 : ℕ) + j < 0 from h) (Nat.not_lt_zero _)⟩

/-- Erasing the first two crossings of the right-handed trefoil diagram with its first crossing
changed leaves the positive kink. -/
theorem erasesVia_trefoilRightChanged :
    (trefoilRight.crossingChange (0 : Fin 3)).ErasesVia [(1 : Fin 3), (0 : Fin 3)] kink
      (fun _ => (2 : Fin 3)) (fun _ => (1 : ZMod 4)) :=
  ⟨by decide, fun x y _ => Subsingleton.elim (α := Fin 1) x y,
    by
      show ∀ b : Fin 3, b ∈ [(1 : Fin 3), 0] ↔ ∀ _ : Fin 1, (2 : Fin 3) ≠ b
      decide,
    by decide, by decide⟩

/-- The right-handed trefoil diagram with its first crossing changed is the positive kink with a
strand pushed over another. -/
theorem isOrientedMove_kink_trefoilRightChanged :
    IsOrientedMove (.inr (.inl (true, true))) ⟨kink, kinkOrientation⟩
      ⟨trefoilRight.crossingChange (0 : Fin 3),
        trefoilRightOrientation.crossingChange (0 : Fin 3)⟩ :=
  ⟨⟨((1 : Fin 3), (2 : ZMod 4)), ((0 : Fin 3), (0 : ZMod 4)), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, fun _ => (2 : Fin 3), fun _ => (1 : ZMod 4),
    erasesVia_trefoilRightChanged, by decide⟩, by decide⟩

/-- The smoothing in the skein triple of the right-handed trefoil is the positive Hopf link
diagram. -/
theorem isoCarrying_trefoilRightSmoothed :
    IsoCarrying (trefoilRight.resolve (0 : Fin 3) false) hopf trefoilRightSmoothed.out
      hopfOrientation.out :=
  ⟨by decide, Equiv.refl (Fin 2), fun c => if c.1 = 0 then (3 : ZMod 4) else 1, by decide,
    by decide, by decide⟩

/-- The smoothings in the skein triples of the two trefoils are planar. -/
theorem isPlanar_trefoilSmoothed :
    ((trefoilLeft.crossingChange (0 : Fin 3)).resolve (0 : Fin 3) false).IsPlanar ∧
      (trefoilRight.resolve (0 : Fin 3) false).IsPlanar := by
  decide

/-! ### The figure-eight knot -/

/-- The directions induced on the smoothing of the first crossing of the figure-eight knot. -/
def figureEightSmoothed : (figureEight.resolve (0 : Fin 4) false).Orientation :=
  ⟨fun x => figureEightOrientation.out (figureEight.resolveDart (0 : Fin 4) false x),
    by decide, by decide, fun _ => true⟩

/-- The skein triple at the first crossing of the figure-eight knot. -/
theorem isSkeinTriple_figureEight :
    IsSkeinTriple ⟨figureEight, figureEightOrientation⟩
      ⟨figureEight.crossingChange (0 : Fin 4),
        figureEightOrientation.crossingChange (0 : Fin 4)⟩
      ⟨figureEight.resolve (0 : Fin 4) false, figureEightSmoothed⟩ :=
  isSkeinTriple_of_pos figureEight figureEightOrientation (0 : Fin 4) false (by decide)
    (by decide) figureEightSmoothed ⟨fun _ => rfl, fun i h => absurd h (Nat.not_lt_zero i),
      fun j h => absurd (show (0 : ℕ) + j < 0 from h) (Nat.not_lt_zero _)⟩

/-- Erasing the first two crossings of the figure-eight diagram with its first crossing changed
leaves the diagram of the unknot with two crossings, its first crossing changed. -/
theorem erasesVia_figureEightChanged :
    (figureEight.crossingChange (0 : Fin 4)).ErasesVia [(0 : Fin 4), (1 : Fin 4)]
      (twoCrossingUnknot.crossingChange (0 : Fin 2))
      (fun x => if x.1 = 0 then (2 : Fin 4) else (3 : Fin 4))
      (fun x => if x.1 = 0 then (1 : ZMod 4) else (0 : ZMod 4)) :=
  ⟨by decide,
    by
      show Function.Injective (fun x : Fin 2 => if x.1 = 0 then (2 : Fin 4) else (3 : Fin 4))
      decide,
    by
      show ∀ b : Fin 4, b ∈ [(0 : Fin 4), 1] ↔
        ∀ x : Fin 2, (if x.1 = 0 then (2 : Fin 4) else (3 : Fin 4)) ≠ b
      decide,
    by decide, by decide⟩

/-- The figure-eight diagram with its first crossing changed is a diagram of the unknot with two
negative crossings, with a strand pushed over another. -/
theorem isOrientedMove_twoCrossingUnknotChanged_figureEightChanged :
    IsOrientedMove (.inr (.inl (false, false)))
      ⟨twoCrossingUnknot.crossingChange (0 : Fin 2),
        twoCrossingUnknotOrientation.crossingChange (0 : Fin 2)⟩
      ⟨figureEight.crossingChange (0 : Fin 4),
        figureEightOrientation.crossingChange (0 : Fin 4)⟩ :=
  ⟨⟨((0 : Fin 4), (2 : ZMod 4)), ((1 : Fin 4), (2 : ZMod 4)), by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, _, _, erasesVia_figureEightChanged, by decide⟩, by decide⟩

/-- Erasing the second crossing of the diagram of the unknot with two negative crossings leaves
the negative kink. -/
theorem erasesVia_twoCrossingUnknotChanged :
    (twoCrossingUnknot.crossingChange (0 : Fin 2)).ErasesVia [(1 : Fin 2)] kinkNeg
      (fun _ => (0 : Fin 2)) (fun _ => (0 : ZMod 4)) :=
  ⟨by decide, fun x y _ => Subsingleton.elim (α := Fin 1) x y,
    by
      show ∀ b : Fin 2, b ∈ [(1 : Fin 2)] ↔ ∀ _ : Fin 1, (0 : Fin 2) ≠ b
      decide,
    by decide, by decide⟩

/-- The diagram of the unknot with two negative crossings is the negative kink with a curl
added. -/
theorem isOrientedMove_kinkNeg_twoCrossingUnknotChanged :
    IsOrientedMove (.inl (true, true)) ⟨kinkNeg, kinkNegOrientation⟩
      ⟨twoCrossingUnknot.crossingChange (0 : Fin 2),
        twoCrossingUnknotOrientation.crossingChange (0 : Fin 2)⟩ :=
  ⟨((1 : Fin 2), (3 : ZMod 4)), by decide, by decide, by decide, _, _,
    erasesVia_twoCrossingUnknotChanged, by decide⟩

/-- Erasing the first crossing of the smoothing of the figure-eight diagram leaves the Hopf link
diagram. -/
theorem erasesVia_figureEightSmoothed :
    (figureEight.resolve (0 : Fin 4) false).ErasesVia [(0 : Fin 3)] hopf
      (fun x => if x.1 = 0 then (1 : Fin 3) else (2 : Fin 3)) (fun _ => (0 : ZMod 4)) :=
  ⟨by decide,
    by
      show Function.Injective (fun x : Fin 2 => if x.1 = 0 then (1 : Fin 3) else (2 : Fin 3))
      decide,
    by
      show ∀ b : Fin 3, b ∈ [(0 : Fin 3)] ↔
        ∀ x : Fin 2, (if x.1 = 0 then (1 : Fin 3) else (2 : Fin 3)) ≠ b
      decide,
    by decide, by decide⟩

/-- The smoothing of the first crossing of the figure-eight knot is the negative Hopf link
diagram with a curl added. -/
theorem isOrientedMove_hopf_figureEightSmoothed :
    IsOrientedMove (.inl (true, false)) ⟨hopf, hopfOrientationNeg⟩
      ⟨figureEight.resolve (0 : Fin 4) false, figureEightSmoothed⟩ :=
  ⟨((0 : Fin 3), (2 : ZMod 4)), by decide, by decide, by decide, _, _,
    erasesVia_figureEightSmoothed, by decide⟩

/-- The diagrams in the skein tree of the figure-eight knot are planar. -/
theorem isPlanar_figureEight :
    figureEight.IsPlanar ∧ (figureEight.crossingChange (0 : Fin 4)).IsPlanar ∧
      (figureEight.resolve (0 : Fin 4) false).IsPlanar ∧
      (twoCrossingUnknot.crossingChange (0 : Fin 2)).IsPlanar := by
  decide

end Example

end Diagram
