/-
Two seamed discs glued along a circle with two marks.
-/
import Canon.ClarkMorrisonWalker.Composition
import Mathlib.Tactic.NormNum

/-!
# Seamed hemispheres

A disc below and a disc above one circle with two marks, each cut by a seam arc, glue to a sphere
cut by one closed seam whose fringe points to the same side as those of the arcs.

## Main results

* `ClarkMorrisonWalker.Halves.isHomeomorphic_comp`: the glued surface.
-/

namespace ClarkMorrisonWalker.Halves

open Sum

/-- One circle with a source and a sink. -/
@[reducible]
def marks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := Equiv.refl _

/-- The region of a side of the seam of a half. -/
def halfPiece {S T : DisorientedSmoothing} [IsEmpty S.Circle] [IsEmpty T.Circle] :
    BoundaryPiece S T Unit → Bool :=
  Sum.elim isEmptyElim (Sum.elim isEmptyElim Prod.snd)

instance : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)

theorem natCard_curve {S T : DisorientedSmoothing} [IsEmpty S.Circle] [IsEmpty T.Circle]
    (seamOf : EndMark S T → Unit) (r : Bool) :
    Nat.card (BoundaryCurveOf seamOf halfPiece r) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
    · exact isEmptyElim c
    · exact isEmptyElim c
    · obtain rfl : b = r := hp
      rfl

/-- The lower disc, the half `true` being that of the fringe. -/
@[reducible]
def lower (d : Bool → ℕ) : DisorientedSurface DisorientedSmoothing.empty marks where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf := halfPiece
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
    · exact isEmptyElim x.1
    · rfl
  euler _ := 1
  dots := d
  seam_ends _ := by
    refine .inr ⟨inr (inl ()), inr (inr ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    exacts [isEmptyElim m, isEmptyElim m, iff_of_true rfl (.inl rfl), iff_of_true rfl (.inr rfl)]
  exists_genus r := ⟨0, by rw [natCard_curve]; norm_num⟩

/-- The upper disc, the half `true` being that of the fringe. -/
@[reducible]
def upper : DisorientedSurface marks DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf := halfPiece
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · rfl
    · exact isEmptyElim x.1
  euler _ := 1
  dots _ := 0
  seam_ends _ := by
    refine .inr ⟨inl (inr ()), inl (inl ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    exacts [iff_of_true rfl (.inr rfl), iff_of_true rfl (.inl rfl), isEmptyElim m, isEmptyElim m]
  exists_genus r := ⟨0, by rw [natCard_curve]; norm_num⟩

/-- A sphere with one closed seam, the hemisphere `true` being that of the fringe. -/
def seamedSphere (d : Bool → ℕ) :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf := halfPiece
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact isEmptyElim x.1
  euler _ := 1
  dots := d
  seam_ends _ := .inl fun m => by rcases m with (m | m) | (m | m) <;> exact isEmptyElim m
  exists_genus r := ⟨0, by rw [natCard_curve]; norm_num⟩

/-- Gluing the halves gives the seamed sphere, the dots staying on their sides of the fringe. -/
theorem isHomeomorphic_comp (d : Bool → ℕ) :
    ((lower d).comp upper).IsHomeomorphic (seamedSphere d) := by
  classical
  have hz : ∀ z : Quot ((lower d).SeamJoined upper), z = Quot.mk _ (inl ()) := by
    rintro ⟨z | z⟩
    · rfl
    · exact (Quot.sound ⟨inl (), rfl, rfl⟩).symm
  let side : Bool ⊕ Bool → Bool := Sum.elim id id
  let eR : Quot ((lower d).RegionJoined upper) ≃ Bool :=
    { toFun := Quot.lift side (by
        rintro _ _ (⟨c, -, -⟩ | ⟨m, i, rfl, rfl⟩)
        exacts [isEmptyElim c, rfl])
      invFun := fun b => Quot.mk _ (inl b)
      left_inv := by
        rintro ⟨b | b⟩
        · rfl
        · exact Quot.sound (.inr ⟨inl (), b, rfl, rfl⟩)
      right_inv := fun _ => rfl }
  have hq : ∀ (C : Quot ((lower d).RegionJoined upper)) (x : Bool ⊕ Bool),
      Quot.mk ((lower d).RegionJoined upper) x = C ↔ side x = eR C :=
    fun C x => eR.injective.eq_iff.symm
  have heuler : ∀ C : Quot ((lower d).RegionJoined upper), (1 : ℤ) =
      fiberSum (Sum.elim (lower d).euler upper.euler) (Quot.mk _) C -
        fiberSum (fun _ => (1 : ℤ)) ((lower d).middleRegion upper) C := fun C => by
    simp only [fiberSum, finsum_eq_sum_of_fintype, DisorientedSurface.middleRegion]
    rw [Fintype.sum_sum_type]
    simp only [hq]
    cases eR C <;> simp [side, halfPiece, sidePiece, Fintype.sum_prod_type]
  have hdots : ∀ C : Quot ((lower d).RegionJoined upper), d (eR C) =
      fiberSum (Sum.elim (lower d).dots upper.dots) (Quot.mk _) C := fun C => by
    simp only [fiberSum, finsum_eq_sum_of_fintype]
    rw [Fintype.sum_sum_type]
    simp only [hq]
    cases eR C <;> simp [side]
  refine ⟨⟨fun _ => (), fun _ => Quot.mk _ (inl ()), fun z => (hz z).symm, fun _ => rfl⟩, eR,
    fun _ => rfl, ?_, heuler, hdots⟩
  rintro (c | c | ⟨z, b⟩)
  · exact isEmptyElim c
  · exact isEmptyElim c
  · induction z using Quot.ind with
    | mk z => rcases z with z | z <;> rfl

/-- With a dot on one hemisphere the fringe of the seam matters. -/
theorem not_isHomeomorphic_flip :
    ¬ (seamedSphere fun b => if b then 1 else 0).IsHomeomorphic
      (seamedSphere fun b => if b then 0 else 1) := by
  rintro ⟨eZ, eR, -, hp, -, hd⟩
  have h : eR true = true := hp (inr (inr ((), true)))
  have h' := hd true
  rw [h] at h'
  exact absurd h' (by simp [seamedSphere])

end ClarkMorrisonWalker.Halves
