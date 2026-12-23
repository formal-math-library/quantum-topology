/-
Tests for the gluing of disoriented surfaces.
-/
import Canon.ClarkMorrisonWalker.Composition
import Canon.ClarkMorrisonWalker.Composition.Witnesses.EndPoints
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EvenComponents
import Mathlib.Tactic

/-!
# Tests for gluing

Gluing adds Euler characteristics and degrees, and connected surfaces of genus `g` and `h` glued
along `k` circles have genus `g + h + k - 1`.  Two discs cut by a seam glue to a sphere with a
closed seam and two regions.  Surfaces with strips over fixed end points, stacked in the cylinder
over a disc and around it, are glued surfaces.  Modulo the local relations glued surfaces are as in
Lemma 2.1 of Clark, Morrison and Walker.
-/

namespace ClarkMorrisonWalker.CompositionTest

open Sum DisorientedSurface

variable {S T U : DisorientedSmoothing}

/-- Gluing along closed curves adds Euler characteristics. -/
theorem eulerChar_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (f.comp g).eulerChar = f.eulerChar + g.eulerChar :=
  f.eulerChar_comp g

/-- Gluing adds dots. -/
theorem finsum_dots_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    ∑ᶠ C, (f.comp g).dots C = ∑ᶠ r, f.dots r + ∑ᶠ r, g.dots r := by
  have := Fintype.ofFinite f.Region
  have := Fintype.ofFinite g.Region
  refine (finsum_fiberSum _ _).trans ?_
  simp [finsum_eq_sum_of_fintype]

/-- So degrees add. -/
theorem degree_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    (f.comp g).degree = f.degree + g.degree := by
  have h {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
      Y.degree = Y.eulerChar - 2 * (∑ᶠ r, Y.dots r : ℕ) := by
    have := Fintype.ofFinite Y.Region
    simp [degree, finsum_eq_sum_of_fintype]
  rw [h, h, h, eulerChar_comp, finsum_dots_comp]
  push_cast
  ring

/-- There are no marks on circles without marks. -/
abbrev noMark : (PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty) → PEmpty :=
  Sum.elim (Sum.elim id id) (Sum.elim id id)

/-- A connected surface without seams has the circles at its ends as boundary curves. -/
theorem natCard_curve (C D : Type) [Finite C] [Finite D] (r : Unit) :
    Nat.card (BoundaryCurveOf (S := .ofCircles C) (T := .ofCircles D) noMark (fun _ => ()) r) =
      Nat.card C + Nat.card D := by
  rw [← Nat.card_sum]
  refine (Nat.card_eq_of_bijective (fun c => Quot.mk _ ⟨Sum.map id inl c, rfl⟩) ⟨?_, ?_⟩).symm
  · rintro (c | c) (c' | c') h <;>
      exact congrArg (Quot.lift (fun p => Sum.map id (Sum.elim id fun z => z.1.elim) p.1)
        fun p q hpq => by rcases hpq with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim) h
  · rintro ⟨⟨c | c | ⟨z, b⟩, hp⟩⟩
    exacts [⟨inl c, rfl⟩, ⟨inr c, rfl⟩, z.elim]

/-- The connected surface of genus `g` with `d` dots and without seams, from the circles `C` to the
circles `D`. -/
noncomputable def connected (C D : Type) [Finite C] [Finite D] (g d : ℕ) :
    DisorientedSurface (.ofCircles C) (.ofCircles D) where
  Seam := PEmpty
  Region := Unit
  seamOf := noMark
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 2 - 2 * g - (Nat.card C + Nat.card D : ℕ)
  dots _ := d
  seam_ends z := z.elim
  exists_genus r := ⟨g, by rw [natCard_curve]⟩

/-- Two points over the only point. -/
theorem fiberSum_two {β M : Type*} [AddCommMonoid M] [Subsingleton β] (a b : M)
    (φ : Unit ⊕ Unit → β) (c : β) :
    fiberSum (Sum.elim (fun _ => a) fun _ => b) φ c = a + b := by
  refine (finsum_congr fun _ => if_pos (Subsingleton.elim _ _)).trans ?_
  simp [finsum_eq_sum_of_fintype]

/-- **Genera**: connected surfaces of genus `g` and `h` with `d` and `e` dots, glued along `k`
circles, make a connected surface of genus `g + h + k - 1` with `d + e` dots.  So two discs make a
sphere, and two annuli with the same ends a torus. -/
theorem connected_comp (C D E : Type) [Finite C] [Finite D] [Finite E] [Nonempty D] (g h d e : ℕ) :
    ((connected C D g d).comp (connected D E h e)).IsHomeomorphic
      (connected C E (g + h + (Nat.card D - 1)) (d + e)) := by
  let f := connected C D g d
  let f' := connected D E h e
  have one : ∀ r : Quot (f.RegionJoined f'), r = Quot.mk _ (inl ()) := fun r => by
    induction r using Quot.ind with
    | mk r =>
      rcases r with r | r
      · rfl
      · exact (Quot.sound (.inl ⟨Classical.arbitrary D, rfl, rfl⟩)).symm
  have : Subsingleton (Quot (f.RegionJoined f')) := ⟨fun r r' => (one r).trans (one r').symm⟩
  have : IsEmpty (Quot (f.SeamJoined f')) :=
    ⟨fun z => Quot.inductionOn z fun z => z.elim PEmpty.elim PEmpty.elim⟩
  have : IsEmpty ((DisorientedSmoothing.ofCircles D).Source × Bool) := ⟨fun x => x.1.elim⟩
  refine ⟨Equiv.equivOfIsEmpty (Quot (f.SeamJoined f')) PEmpty,
    ⟨fun _ => (), fun _ => Quot.mk _ (inl ()), fun r => (one r).symm, fun _ => rfl⟩,
    fun m => (noMark m).elim, fun _ => rfl, fun r => ?_,
    fun r => (fiberSum_two (β := Quot _) d e _ r).symm⟩
  refine Eq.trans ?_ (congrArg₂ (· - ·) (fiberSum_two (β := Quot _)
    (2 - 2 * g - (Nat.card C + Nat.card D : ℕ) : ℤ) (2 - 2 * h - (Nat.card D + Nat.card E : ℕ)) _ r)
      (finsum_of_isEmpty _)).symm
  have := Nat.card_pos (α := D)
  show 2 - 2 * ((g + h + (Nat.card D - 1) : ℕ) : ℤ) - (Nat.card C + Nat.card E : ℕ) = _
  push_cast [Nat.cast_sub this]
  ring

/-- A circle with a source and a sink whose fringes point into the same interval. -/
@[reducible]
def twoMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := Equiv.refl _

/-- The side of the seam. -/
abbrev half {S T : DisorientedSmoothing} (hS : S.Circle → PEmpty) (hT : T.Circle → PEmpty) :
    BoundaryPiece S T Unit → Bool :=
  Sum.elim (fun c => (hS c).elim) (Sum.elim (fun c => (hT c).elim) Prod.snd)

/-- Each half of a disc below a circle with two marks has one boundary curve. -/
theorem natCard_curve_lower (r : Bool) :
    Nat.card (BoundaryCurveOf (S := .empty) (T := twoMarks) (fun _ => ()) (half id id) r) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
    · exact c.elim
    · exact c.elim
    · obtain rfl : b = r := hp
      rfl

/-- Each half of a disc above a circle with two marks has one boundary curve. -/
theorem natCard_curve_upper (r : Bool) :
    Nat.card (BoundaryCurveOf (S := twoMarks) (T := .empty) (fun _ => ()) (half id id) r) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
    · exact c.elim
    · exact c.elim
    · obtain rfl : b = r := hp
      rfl

/-- A disc below the circle with two marks, cut by a seam, with a dot on the half of the fringe. -/
@[reducible]
def lowerHalves : DisorientedSurface .empty twoMarks where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf := half id id
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
    · exact x.1.elim
    · rfl
  euler _ := 1
  dots b := if b then 1 else 0
  seam_ends z := by
    refine .inr ⟨inr (inl ()), inr (inr ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · exact m.elim
    · exact m.elim
    · exact iff_of_true rfl (.inl rfl)
    · exact iff_of_true rfl (.inr rfl)
  exists_genus r := ⟨0, by rw [natCard_curve_lower]; norm_num⟩

/-- A disc above the circle with two marks, cut by a seam. -/
@[reducible]
def upperHalves : DisorientedSurface twoMarks .empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf := half id id
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · rfl
    · exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends z := by
    refine .inr ⟨inl (inr ()), inl (inl ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · exact iff_of_true rfl (.inr rfl)
    · exact iff_of_true rfl (.inl rfl)
    · exact m.elim
    · exact m.elim
  exists_genus r := ⟨0, by rw [natCard_curve_upper]; norm_num⟩

/-- The glued sphere has one closed seam and two regions, one on each side of it, the dot staying
on the side of the fringe. -/
theorem comp_halves :
    Nat.card (lowerHalves.comp upperHalves).Seam = 1 ∧
      (lowerHalves.comp upperHalves).eulerChar = 2 ∧
      (lowerHalves.comp upperHalves).regionOf (inr (inr (Quot.mk _ (inl ()), true))) ≠
        (lowerHalves.comp upperHalves).regionOf (inr (inr (Quot.mk _ (inl ()), false))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ (inl ()), fun q => ?_⟩
    induction q using Quot.ind with
    | mk z =>
      rcases z with z | z
      · rfl
      · exact (Quot.sound ⟨inl (), rfl, rfl⟩).symm
  · rw [eulerChar_comp]
    simp only [eulerChar, natCard_entry]
    simp [finsum_eq_sum_of_fintype, DisorientedSmoothing.empty,
      DisorientedSmoothing.ofCircles]
  · intro h
    have key : ∀ a b, lowerHalves.RegionJoined upperHalves a b →
        Sum.elim id id a = Sum.elim (α := Bool) (β := Bool) id id b := by
      rintro a b (⟨c, -, -⟩ | ⟨m, i, rfl, rfl⟩)
      · exact c.elim
      · rfl
    exact Bool.noConfusion (congrArg (Quot.lift (Sum.elim id id) key) h)

/-- Each glued region of the sphere has its two hemispheres: Euler characteristic one. -/
theorem euler_comp_halves :
    (lowerHalves.comp upperHalves).euler (Quot.mk _ (inl true)) = 1 ∧
      (lowerHalves.comp upperHalves).dots (Quot.mk _ (inl true)) = 1 := by
  classical
  have hq : ∀ x : Bool ⊕ Bool, (Quot.mk (lowerHalves.RegionJoined upperHalves) x =
      Quot.mk _ (inl true)) ↔ Sum.elim id id x = true := by
    have key : ∀ a b, lowerHalves.RegionJoined upperHalves a b →
        Sum.elim id id a = Sum.elim (α := Bool) (β := Bool) id id b := by
      rintro a b (⟨c, -, -⟩ | ⟨m, i, rfl, rfl⟩)
      · exact c.elim
      · rfl
    intro x
    refine ⟨fun h => congrArg (Quot.lift (Sum.elim id id) key) h, fun h => ?_⟩
    rcases x with b | b
    · obtain rfl : b = true := h
      rfl
    · obtain rfl : b = true := h
      exact (Quot.sound (.inr ⟨inl (), true, rfl, rfl⟩)).symm
  constructor
  · show fiberSum (Sum.elim lowerHalves.euler upperHalves.euler) _ _ - fiberSum _ _ _ = 1
    simp only [fiberSum, finsum_eq_sum_of_fintype, middleRegion]
    rw [Fintype.sum_sum_type]
    simp only [hq]
    simp [Fintype.sum_prod_type, sidePiece]
  · show fiberSum (Sum.elim lowerHalves.dots upperHalves.dots) _ _ = 1
    simp only [fiberSum, finsum_eq_sum_of_fintype]
    rw [Fintype.sum_sum_type]
    simp only [hq]
    simp

/-- On the glued sphere the dot lies on the side of the fringe of the closed seam. -/
theorem fringe_side_halves :
    (lowerHalves.comp upperHalves).regionOf (inr (inr (Quot.mk _ (inl ()), true))) =
      Quot.mk _ (inl true) :=
  rfl

/-- Two cylinders on a circle with two marks: each seam runs through the middle from a mark at the
bottom to the same mark at the top, the two seams stay apart, and so do the two sides. -/
theorem comp_products :
    let Y := (DisorientedSurface.product twoMarks).comp (DisorientedSurface.product twoMarks)
    Y.seamOf (inl (inl ())) = Y.seamOf (inr (inl ())) ∧
      Y.seamOf (inl (inr ())) = Y.seamOf (inr (inr ())) ∧
      Y.seamOf (inl (inl ())) ≠ Y.seamOf (inl (inr ())) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl ())) true) =
        Y.regionOf (sidePiece Y.seamOf (inr (inl ())) true) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl ())) true) =
        Y.regionOf (sidePiece Y.seamOf (inl (inr ())) true) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl ())) true) ≠
        Y.regionOf (sidePiece Y.seamOf (inr (inl ())) false) := by
  refine ⟨Quot.sound ⟨inl (), rfl, rfl⟩, Quot.sound ⟨inr (), rfl, rfl⟩, ?_,
    Quot.sound (.inr ⟨inl (), true, rfl, rfl⟩), rfl, ?_⟩
  · intro h
    have key : ∀ a b, (DisorientedSurface.product twoMarks).SeamJoined
        (DisorientedSurface.product twoMarks) a b → Sum.elim id id a = Sum.elim id id b :=
      fun _ _ ⟨m, ha, hb⟩ => by rw [ha, hb]; rfl
    exact Sum.inl_ne_inr (congrArg (Quot.lift (Sum.elim id id) key) h :
      (inl () : Unit ⊕ Unit) = inr ())
  · intro h
    let side : (DisorientedSurface.product twoMarks).Region → Bool :=
      Sum.elim PEmpty.elim Prod.snd
    have key : ∀ a b, (DisorientedSurface.product twoMarks).RegionJoined
        (DisorientedSurface.product twoMarks) a b →
          Sum.elim side side a = Sum.elim side side b := by
      rintro a b (⟨c, -, -⟩ | ⟨m | m, i, rfl, rfl⟩)
      · exact c.elim
      · rfl
      · rfl
    exact Bool.noConfusion (congrArg (Quot.lift (Sum.elim side side) key) h : true = false)

/-- Two caps set one above the other keep their outer seams: one joins the bottom marks, another
the top marks, and the dot stays on the fringe side at the top. -/
theorem comp_caps :
    let Y := upperHalves.comp lowerHalves
    Y.seamOf (inl (inl ())) = Y.seamOf (inl (inr ())) ∧
      Y.seamOf (inl (inl ())) ≠ Y.seamOf (inr (inl ())) ∧
      Y.regionOf (sidePiece Y.seamOf (inr (inl ())) true) = Quot.mk _ (inr true) ∧
      Y.regionOf (sidePiece Y.seamOf (inl (inl ())) true) = Quot.mk _ (inl true) := by
  refine ⟨rfl, fun h => ?_, rfl, rfl⟩
  have key : ∀ a b, upperHalves.SeamJoined lowerHalves a b → a.isLeft = b.isLeft :=
    fun _ _ ⟨m, _, _⟩ => m.elim PEmpty.elim PEmpty.elim
  exact Bool.noConfusion (congrArg (Quot.lift Sum.isLeft key) h)

/-- The product is a left and a right unit up to homeomorphism. -/
theorem product_unit (f : DisorientedSurface S T) :
    ((DisorientedSurface.product S).comp f).IsHomeomorphic f ∧
      (f.comp (DisorientedSurface.product T)).IsHomeomorphic f :=
  ⟨isHomeomorphic_product_comp f, isHomeomorphic_comp_product f⟩

/-- Gluing three surfaces does not depend on the order. -/
theorem comp_assoc {V : DisorientedSmoothing} (f : DisorientedSurface S T)
    (g : DisorientedSurface T U) (h : DisorientedSurface U V) :
    ((f.comp g).comp h).IsHomeomorphic (f.comp (g.comp h)) :=
  isHomeomorphic_comp_assoc f g h

/-- A glued surface is orientable, that is its regions have colours that change across every seam,
just if its pieces have such colours that agree along the middle. -/
theorem nonempty_colouring_comp_iff (f : DisorientedSurface S T) (g : DisorientedSurface T U) :
    Nonempty (f.comp g).Colouring ↔ ∃ (col : f.Colouring) (col' : g.Colouring),
      (∀ c, col.1 (f.regionOf (inr (inl c))) = col'.1 (g.regionOf (inl c))) ∧
        ∀ m i, col.1 (f.regionOf (sidePiece f.seamOf (inr m) i)) =
          col'.1 (g.regionOf (sidePiece g.seamOf (inl m) i)) := by
  constructor
  · rintro ⟨col⟩
    exact ⟨⟨fun r => col.1 (Quot.mk _ (inl r)), fun z => col.2 (Quot.mk _ (inl z))⟩,
      ⟨fun r => col.1 (Quot.mk _ (inr r)), fun z => col.2 (Quot.mk _ (inr z))⟩,
      fun c => congrArg col.1 (Quot.sound (.inl ⟨c, rfl, rfl⟩)),
      fun m i => congrArg col.1 (Quot.sound (.inr ⟨m, i, rfl, rfl⟩))⟩
  · rintro ⟨col, col', hc, hm⟩
    refine ⟨Quot.lift (Sum.elim col.1 col'.1) ?_, Quot.ind ?_⟩
    · rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      exacts [hc c, hm m i]
    · rintro (z | z)
      exacts [col.2 z, col'.2 z]

/-! ### End points: disoriented one-manifolds in a disc and the strips over their ends -/

section endPoints

open EndPoints

/-- **Stacking is gluing**: surfaces with strips over fixed end points, stacked in the cylinder over
a disc and in that around it, become glued surfaces once they are glued along the strips. -/
theorem stack_beside_stack {In Out : Type} [Finite In] [Finite Out]
    {A B C A' B' C' : Smoothing In Out} (Y : Surface A B) (Z : Surface B C) (Y' : Surface A' B')
    (Z' : Surface B' C') :
    ((Y.stack Z).beside (Y'.stack Z')).IsHomeomorphic ((Y.beside Y').comp (Z.beside Z')) :=
  stack_beside Y Z Y' Z'

/-- Cylinders over the two parts of a closed smoothing, glued along the strips, are the cylinder. -/
theorem product_beside_product {In Out : Type} [Finite In] [Finite Out] (A R : Smoothing In Out) :
    (DisorientedSurface.product (A.close R)).IsHomeomorphic
      ((Surface.product A).beside (Surface.product R)) :=
  product_beside A R

/-- Two arcs in a disc with four end points of alternating sign, joined in one of the two ways. -/
def arcs (σ : Equiv.Perm Bool) : Smoothing Bool Bool where
  Circle := PEmpty
  Source := PEmpty
  Sink := PEmpty
  interval := (Equiv.refl (PEmpty × Bool)).sumCongr σ

/-- There are no marks on the arcs. -/
abbrev arcMark (σ τ : Equiv.Perm Bool) : (arcs σ).Mark ⊕ (arcs τ).Mark → PEmpty :=
  Sum.elim (Sum.elim id id) (Sum.elim id id)

/-- The end points and the arcs of both ways lie on one curve. -/
theorem natCard_curve_saddle {σ τ : Equiv.Perm Bool} (h : σ ≠ τ) (r : Unit) :
    Nat.card (Quot fun p q : {_p : EndPoints.Piece (arcs σ) (arcs τ) PEmpty // () = r} =>
      Step (arcMark σ τ) p.1 q.1) = 1 := by
  have key : ∀ b c, σ b = c ∨ τ b = c := by revert h; revert σ τ; decide
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr (inr (inl true))), rfl⟩, fun q => ?_⟩
  have out : ∀ b c, (Quot.mk (fun p q : {_p : EndPoints.Piece (arcs σ) (arcs τ) PEmpty // () = r} =>
      Step (arcMark σ τ) p.1 q.1) ⟨inr (inr (inr (inl b))), rfl⟩) =
        Quot.mk _ ⟨inr (inr (inr (inr c))), rfl⟩ := fun b c => by
    rcases key b c with rfl | rfl
    exacts [Quot.sound (.inl ⟨inr b, rfl, rfl⟩), Quot.sound (.inr ⟨inr b, rfl, rfl⟩)]
  induction q using Quot.ind with
  | mk p =>
    obtain ⟨c | c | ⟨z, i⟩ | b | c, -⟩ := p
    exacts [c.elim, c.elim, z.elim, (out b true).trans (out true true).symm, (out true c).symm]

/-- The saddle from one way to the other: a disc, whose boundary runs over the four end points. -/
def saddle {σ τ : Equiv.Perm Bool} (h : σ ≠ τ) : Surface (arcs σ) (arcs τ) where
  Seam := PEmpty
  Region := Unit
  seamOf := arcMark σ τ
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := ⟨0, by rw [natCard_curve_saddle h]; norm_num⟩

/-- The saddle and the saddle back make a neck: one region of Euler characteristic zero with two
boundary curves. -/
theorem saddle_stack_saddle {σ τ : Equiv.Perm Bool} (h : σ ≠ τ)
    (r : ((saddle h).stack (saddle h.symm)).Region) :
    ((saddle h).stack (saddle h.symm)).euler r = 0 ∧
      Nat.card (Quot fun p q : {p // ((saddle h).stack (saddle h.symm)).regionOf p = r} =>
        Step ((saddle h).stack (saddle h.symm)).seamOf p.1 q.1) = 2 := by
  have all : ∀ r : Quot (RegionMeet (saddle h) (saddle h.symm)), r = Quot.mk _ (inl ()) :=
    fun r => by
      induction r using Quot.ind with
      | mk r =>
        rcases r with r | r
        exacts [rfl, (Quot.sound (.inr ⟨inr (inl true), rfl, rfl⟩)).symm]
  have : Subsingleton (Quot (RegionMeet (saddle h) (saddle h.symm))) :=
    ⟨fun r r' => (all r).trans (all r').symm⟩
  constructor
  · refine (congrArg₂ (· - ·) (fiberSum_two (β := Quot _) (1 : ℤ) 1 _ r) (?_ : _ = (2 : ℤ))).trans
      (by norm_num)
    refine (finsum_congr fun _ => if_pos (Subsingleton.elim _ _)).trans ?_
    show ∑ᶠ _ : (PEmpty × Bool) ⊕ Bool, (1 : ℤ) = 2
    simp [finsum_eq_sum_of_fintype]
  · rw [← show Nat.card Bool = 2 by simp]
    refine (Nat.card_eq_of_bijective (fun b => Quot.mk _ ⟨inr (inr (inr (inl b))), (all _).trans
      (all r).symm⟩) ⟨fun b b' h => ?_, fun q => ?_⟩).symm
    · refine congrArg (Quot.lift (fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim
        (Sum.elim (fun _ => true) (Sum.elim id σ.symm))) p.1) ?_) h
      rintro ⟨p, hp⟩ ⟨q, hq⟩ (⟨x | b, rfl, rfl⟩ | ⟨x | b, rfl, rfl⟩)
      exacts [x.1.elim, (σ.symm_apply_apply b).symm, x.1.elim, (σ.symm_apply_apply b).symm]
    · induction q using Quot.ind with
      | mk p =>
        obtain ⟨c | c | ⟨z, i⟩ | b | c, hp⟩ := p
        · exact c.elim
        · exact c.elim
        · exact (Quot.lift (β := PEmpty) (Sum.elim id id)
            (fun a => a.elim PEmpty.elim PEmpty.elim) z).elim
        · exact ⟨b, rfl⟩
        · refine ⟨σ.symm c, Quot.sound (.inl ⟨inr (σ.symm c), rfl, ?_⟩)⟩
          exact congrArg (fun c => inr (inr (inr (inr c)))) (σ.apply_symm_apply c).symm

/-- **A neck in a disc with four end points**: whatever lies around the disc, the saddle and the
saddle back are glued to one region of Euler characteristic zero with two boundary curves. -/
theorem saddle_comp_saddle {σ τ : Equiv.Perm Bool} (h : σ ≠ τ) {A B C : Smoothing Bool Bool}
    (Y : Surface A B) (Z : Surface B C) :
    let W := ((saddle h).beside Y).comp ((saddle h.symm).beside Z)
    W.euler (Quot.mk _ (inl (inl ()))) = 0 ∧
      Nat.card (W.BoundaryCurve (Quot.mk _ (inl (inl ())))) = 2 :=
  ⟨(stackEuler_apply (saddle h) (saddle h.symm) Y Z (inl (Quot.mk _ (inl ())))).trans
      (saddle_stack_saddle h _).1,
    (natCard_boundaryCurve_congr (stackSeam (saddle h) (saddle h.symm) Y Z)
      (stackRegion (saddle h) (saddle h.symm) Y Z) (stackSeam_apply _ _ _ _)
      (stackRegion_apply _ _ _ _) (inl (Quot.mk _ (inl ())))).trans
        ((natCard_inside _ _ _ _ _).trans (saddle_stack_saddle h _).2)⟩

end endPoints

/-! ### Glued surfaces modulo the local relations -/

section relations

open CategoryTheory FurtherTheory.UnevaluatedGenusThree

/-- **Lemma 2.1 (1)** for glued surfaces, whatever seams run through the middle: no multiple but zero
of a connected one with a boundary circle vanishes before genus three is evaluated. -/
theorem smul_comp_mem_iff {S U : DisorientedSmoothing} [IsEmpty S.Source] [IsEmpty S.Sink]
    [IsEmpty U.Source] [IsEmpty U.Sink] (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    [Subsingleton (f.comp g).Component] [Nonempty (f.comp g).Component]
    [Nonempty (S.Circle ⊕ U.Circle)] (col : (f.comp g).Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk (f.comp g)) 1 :
        Free.of GaussianInt S ⟶ Free.of GaussianInt U) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔ c = 0 :=
  smul_single_mem_iff (f.comp g) col c

/-- **Lemma 2.1 (2), (3)** for glued surfaces, whatever seams run through the middle: a connected
closed one vanishes before genus three is evaluated unless the degrees of its pieces add to a
multiple of four, as for odd genus; then no multiple of it but zero vanishes. -/
theorem smul_comp_closed_mem_iff (f : DisorientedSurface .empty T) (g : DisorientedSurface T .empty)
    [Subsingleton (f.comp g).Component] [Nonempty (f.comp g).Component]
    (col : (f.comp g).Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk (f.comp g)) 1 :
        Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔
        c = 0 ∨ ¬(4 : ℤ) ∣ f.degree + g.degree := by
  rw [← degree_comp]
  exact smul_single_closed_mem_iff_or col c

/-- **Lemma 2.1 (2)**, two disorientations: connected closed surfaces glued from pieces with seams
across the middle, or from others with the same Euler characteristics and dots in sum, are equal up
to a power of `i`. -/
theorem comp_eq_pow_smul_comp {T' : DisorientedSmoothing} (f : DisorientedSurface .empty T)
    (g : DisorientedSurface T .empty) (f' : DisorientedSurface .empty T')
    (g' : DisorientedSurface T' .empty) [Subsingleton (f.comp g).Component]
    [Nonempty (f.comp g).Component] [Subsingleton (f'.comp g').Component]
    [Nonempty (f'.comp g').Component] (col : (f.comp g).Colouring) (col' : (f'.comp g').Colouring)
    (hχ : f.eulerChar + g.eulerChar = f'.eulerChar + g'.eulerChar)
    (hd : ∑ᶠ r, f.dots r + ∑ᶠ r, g.dots r = ∑ᶠ r, f'.dots r + ∑ᶠ r, g'.dots r) :
    ∃ k : ℕ, (DisCob.ofSurface (f.comp g) :
        (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
      (gaussianI : GaussianInt) ^ k • DisCob.ofSurface (f'.comp g') :=
  DisCob.exists_ofSurface_eq_pow_smul _ _ col col'
    ((eulerChar_comp f g).trans (hχ.trans (eulerChar_comp f' g').symm))
    ((finsum_dots_comp f g).trans (hd.trans (finsum_dots_comp f' g').symm))

/-- There is one component. -/
theorem subsingleton_component (C E : Type) [Finite C] [Finite E] (n d : ℕ) :
    Subsingleton (connected C E n d).Component ∧ Nonempty (connected C E n d).Component :=
  ⟨⟨fun a b => Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => rfl⟩, ⟨Quot.mk _ ()⟩⟩

/-- For example closed surfaces glued from two without seams vanish if their genus is even, and no
multiple but zero of one does if its genus is odd. -/
theorem smul_comp_closed_iff (D : Type) [Finite D] [Nonempty D] (g h : ℕ) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk ((connected PEmpty D g 0).comp
        (connected D PEmpty h 0))) 1 :
        Free.of GaussianInt DisorientedSmoothing.empty ⟶
          Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (relations GaussianInt gaussianI) _ _ ↔
        c = 0 ∨ Even (g + h + (Nat.card D - 1)) := by
  let n := g + h + (Nat.card D - 1)
  let Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
    connected PEmpty PEmpty n 0
  have hs := HalvedHandles.single_congr (R := GaussianInt) (connected_comp PEmpty D PEmpty g h 0 0)
  refine (iff_of_eq (congrArg (fun z => c • z ∈ relationSpan _ _ _) hs)).trans ?_
  have : Subsingleton Y.Component := (subsingleton_component _ _ _ _).1
  have : Nonempty Y.Component := (subsingleton_component _ _ _ _).2
  have : IsEmpty {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
    m.isEntry = true} := ⟨fun m => (noMark m.1).elim⟩
  have hdeg : Y.degree = 2 - 2 * n := by
    simp [Y, connected, degree, eulerChar, finsum_eq_sum_of_fintype]
  refine (smul_single_closed_mem_iff_or (Y := Y) ⟨fun _ => true, fun z => z.elim⟩ c).trans
    (or_congr_right ?_)
  rw [hdeg, Nat.even_iff]
  omega

/-- For example the sphere with one dot glued from two discs cut by a seam is a power of `i` times the
sphere without seams. -/
theorem seamed_sphere_eq_pow :
    ∃ k : ℕ, (DisCob.ofSurface (lowerHalves.comp upperHalves) :
        (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
      (gaussianI : GaussianInt) ^ k • DisCob.ofSurface (connected PEmpty PEmpty 0 1) := by
  let Y := lowerHalves.comp upperHalves
  have key : ∀ a b, lowerHalves.RegionJoined upperHalves a b →
      Sum.elim id id a = Sum.elim (α := Bool) (β := Bool) id id b := by
    rintro a b (⟨c, -, -⟩ | ⟨m, i, rfl, rfl⟩)
    exacts [c.elim, rfl]
  have side : ∀ r : Y.Region, Y.compOf r = Y.compOf (Quot.mk _ (inl true)) := fun r => by
    have hs := (Y.compOf_side (Quot.mk _ (inl ())) false).trans
      (Y.compOf_side (Quot.mk _ (inl ())) true).symm
    induction r using Quot.ind with
    | mk r =>
      rcases r with (_ | _) | (_ | _)
      · exact hs
      · rfl
      · exact (congrArg Y.compOf (Quot.sound (.inr ⟨inl (), false, rfl, rfl⟩)).symm).trans hs
      · exact congrArg Y.compOf (Quot.sound (.inr ⟨inl (), true, rfl, rfl⟩)).symm
  have : Subsingleton Y.Component := ⟨fun a b => Quot.inductionOn a fun r =>
    Quot.inductionOn b fun r' => (side r).trans (side r').symm⟩
  have : Nonempty Y.Component := ⟨Y.compOf (Quot.mk _ (inl true))⟩
  let Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
    connected PEmpty PEmpty 0 1
  have : Subsingleton Y'.Component := (subsingleton_component _ _ _ _).1
  have : Nonempty Y'.Component := (subsingleton_component _ _ _ _).2
  refine DisCob.exists_ofSurface_eq_pow_smul Y Y'
    ⟨Quot.lift (Sum.elim id id) key, fun z => ?_⟩ ⟨fun _ => true, fun z => z.elim⟩ ?_ ?_
  · exact Quot.inductionOn z fun z => by rcases z with z | z <;> rfl
  · refine (eulerChar_comp _ _).trans ?_
    simp only [eulerChar, natCard_entry]
    simp [finsum_eq_sum_of_fintype, Y', connected, DisorientedSmoothing.empty,
      DisorientedSmoothing.ofCircles]
  · refine (finsum_fiberSum _ _).trans ?_
    simp [finsum_eq_sum_of_fintype, Y', connected]

end relations

end ClarkMorrisonWalker.CompositionTest
