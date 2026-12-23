/-
Tests for a local picture beside a product.
-/
import Canon.ClarkMorrisonWalker.Insertion
import Canon.ClarkMorrisonWalker.LocalPicture
import Mathlib.Tactic

/-!
# Tests for insertion

A picture keeps its Euler characteristic, degree, dots and fringes beside a product.
-/

namespace ClarkMorrisonWalker.InsertionTest

open Sum

/-- A circle with a source and a sink whose fringes point into the same interval. -/
@[reducible]
def twoMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := Equiv.refl _

/-- A disc with a seam, a dot on the half of the fringe. -/
noncomputable def dottedHalves : DisorientedSurface twoMarks DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf p := Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · rfl
    · exact x.1.elim
  euler _ := 1
  dots b := if b then 1 else 0
  seam_ends z := by
    refine .inr ⟨inl (inr ()), inl (inl ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · exact iff_of_true rfl (.inr rfl)
    · exact iff_of_true rfl (.inl rfl)
    · exact m.elim
    · exact m.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    show (1 : ℤ) = 2 - 2 * ((0 : ℕ) : ℤ) - (Nat.card (Quot _) : ℤ)
    rw [Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩]
    · norm_num
    · induction q using Quot.ind with
      | mk p =>
        obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
        · exact c.elim
        · exact c.elim
        · obtain rfl : b = r := hp
          rfl

/-- Next to the cylinder on a circle the picture keeps dot, seam and fringe, and the cylinder stays
apart. -/
theorem insert_dottedHalves :
    (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).dots (inr true) = 1 ∧
      (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).regionOf
          (inr (inr (inr (), true))) = inr true ∧
      (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).regionOf
          (inl (inl ())) = inl (inl ()) ∧
      (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).regionOf
          (inr (inl ())) = inl (inl ()) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Euler characteristics and dots of the parts add. -/
theorem euler_insert (T : DisorientedSmoothing)
    (P : DisorientedSurface twoMarks DisorientedSmoothing.empty) :
    ∑ᶠ r, (P.insertPicture T).euler r =
      (∑ᶠ r, (DisorientedSurface.product T).euler r) + ∑ᶠ r, P.euler r := by
  have := Fintype.ofFinite (DisorientedSurface.product T).Region
  have := Fintype.ofFinite P.Region
  show ∑ᶠ r : (DisorientedSurface.product T).Region ⊕ P.Region,
    Sum.elim (DisorientedSurface.product T).euler P.euler r = _
  simp [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]

/-- The rest carries no dots and the picture keeps each of its own. -/
theorem dots_insert :
    (∀ r, (dottedHalves.insertPicture twoMarks).dots (inl r) = 0) ∧
      (dottedHalves.insertPicture twoMarks).dots (inr true) = 1 ∧
      (dottedHalves.insertPicture twoMarks).dots (inr false) = 0 :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- Beside a rest with seams these run straight up, apart from each other and from the seam of the
picture, with the fringes on their own side. -/
theorem seams_insert :
    let Y := dottedHalves.insertPicture twoMarks
    Y.seamOf (inl (inl (inl ()))) = Y.seamOf (inr (inl ())) ∧
      Y.seamOf (inl (inr (inl ()))) = Y.seamOf (inr (inr ())) ∧
      Y.seamOf (inr (inl ())) ≠ Y.seamOf (inr (inr ())) ∧
      Y.seamOf (inl (inl (inr ()))) = Y.seamOf (inl (inr (inr ()))) ∧
      Y.seamOf (inl (inl (inr ()))) ≠ Y.seamOf (inr (inl ())) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl (inl ()))) true) =
        Y.regionOf (sidePiece Y.seamOf (inr (inr ())) true) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl (inl ()))) true) ≠
        Y.regionOf (sidePiece Y.seamOf (inl (inl (inr ()))) true) :=
  ⟨rfl, rfl, fun h => Sum.inl_ne_inr (Sum.inl.inj h), rfl, fun h => Sum.inr_ne_inl h, rfl,
    fun h => Sum.inl_ne_inr h⟩

/-- A small seam in the picture keeps its fringe: beside any cylinder the small disc is on the
side of the fringe when it points inward. -/
theorem fringe_insert_seamDisc (T : DisorientedSmoothing) :
    ((LocalPicture.seamDisc true).insertPicture T).regionOf (inr (inr (inr (), true))) = inr true ∧
      ((LocalPicture.seamDisc true).insertPicture T).regionOf (inl (inr ())) = inr false :=
  ⟨rfl, rfl⟩

/-- The picture keeps its genus: a disc with a seam beside a cylinder has the Euler characteristic
of the cylinder's pieces and of two discs. -/
theorem euler_insert_halves :
    (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).euler (inr true) = 1 ∧
      (dottedHalves.insertPicture (DisorientedSmoothing.ofCircles Unit)).euler (inl (inl ())) = 0 :=
  ⟨rfl, rfl⟩

end ClarkMorrisonWalker.InsertionTest
