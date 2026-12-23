/-
Tests for abstract disoriented surfaces.
-/
import Canon.ClarkMorrisonWalker.Surface
import Canon.ClarkMorrisonWalker.Insertion
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Boundary
import Canon.ClarkMorrisonWalker.Surface.Witnesses.KleinBottle
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Orientable
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Realisation
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Ring
import Canon.Lemmas.ClarkMorrisonWalker.DisorientationChange
import Canon.Lemmas.ClarkMorrisonWalker.Discs
import Canon.Lemmas.ClarkMorrisonWalker.Handle
import Canon.Lemmas.ClarkMorrisonWalker.IntervalNeighbours
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGenus
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EvenComponents
import Mathlib.Tactic

/-!
# Tests for disoriented surfaces

A disc with one seam, closed surfaces of every genus, products, degrees with dots, and surfaces
that are not homeomorphic relative to the boundary: they differ in dots, genus or the marks that
their seams join.  The boundary of every region is directed coherently: a side of a seam arc has
one successor, at an exit, and one predecessor, at an entry.  A Möbius band cut open by one arc is
a disoriented surface.  Three annuli in a ring form a closed disoriented surface
that is not orientable.  Degrees add under gluing and beside products, with the values of caps,
saddles and dots, and products are units for gluing.

Forgetting seams gives back the underlying surfaces: homeomorphic disoriented surfaces have the
same one, for surfaces without seams the two relations agree, and a coloured surface between
oriented circles has the underlying surface of exactly one oriented surface.  Colours of the two
sides of the seams single out the orientable surfaces, on which there is no closed non-orientable
one; at `ω = i` the others between circles are zero.
-/

namespace ClarkMorrisonWalker.SurfaceTest

open Sum

/-- A circle with a source and a sink whose fringes point into the same interval. -/
@[reducible]
def twoMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := Equiv.refl _

/-- A disc bounded by the circle with two marks, cut by a seam into two halves: the half `true` is
that of the fringe.  Each half may carry dots. -/
def halfDiscs (d : Bool → ℕ) : DisorientedSurface twoMarks DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf p := Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
    · rfl
    · exact x.1.elim
  euler _ := 1
  dots := d
  seam_ends z := by
    refine .inr ⟨inl (inr ()), inl (inl ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · exact iff_of_true rfl (.inr rfl)
    · exact iff_of_true rfl (.inl rfl)
    · exact m.elim
    · exact m.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    suffices h : Nat.card (BoundaryCurveOf
        (fun _ : EndMark twoMarks DisorientedSmoothing.empty => ())
        (fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p) r) = 1 by
      rw [h]
      norm_num
    refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
      · exact c.elim
      · exact c.elim
      · obtain rfl : b = r := hp
        rfl

/-- A disc cut by a seam has Euler characteristic one: two half discs less one seam. -/
theorem eulerChar_halfDiscs (d : Bool → ℕ) : (halfDiscs d).eulerChar = 1 := by
  have h : Nat.card {m : EndMark twoMarks DisorientedSmoothing.empty // m.isEntry = true} = 1 := by
    refine Nat.card_eq_one_iff_exists.2 ⟨⟨inl (inr ()), rfl⟩, ?_⟩
    rintro ⟨(m | m) | (m | m), h⟩
    · cases h
    · rfl
    · exact m.elim
    · exact m.elim
  rw [DisorientedSurface.eulerChar, h]
  simp [halfDiscs, finsum_eq_sum_of_fintype]

/-- A dot lowers the degree by two. -/
theorem degree_halfDiscs :
    (halfDiscs fun _ => 0).degree = 1 ∧
      (halfDiscs fun b => if b then 1 else 0).degree = -1 := by
  constructor <;> rw [DisorientedSurface.degree, eulerChar_halfDiscs] <;>
    simp [halfDiscs, finsum_eq_sum_of_fintype]

/-- The boundary is fixed: the half of the fringe cannot be exchanged with the other half. -/
theorem not_isHomeomorphic_dot :
    ¬ (halfDiscs fun b => if b then 1 else 0).IsHomeomorphic
      (halfDiscs fun b => if b then 0 else 1) := by
  rintro ⟨eZ, eR, -, hp, -, hd⟩
  have h : eR true = true := hp (inr (inr ((), true)))
  have h' := hd true
  rw [h] at h'
  exact absurd h' (by simp [halfDiscs])

/-- Surfaces with different numbers of dots differ. -/
theorem not_isHomeomorphic_dotted :
    ¬ (halfDiscs fun _ => 0).IsHomeomorphic (halfDiscs fun _ => 1) := by
  intro h
  have := h.degree_eq
  rw [DisorientedSurface.degree, DisorientedSurface.degree, eulerChar_halfDiscs,
    eulerChar_halfDiscs] at this
  simp [halfDiscs, finsum_eq_sum_of_fintype] at this

/-- A seam that ends at a source ends at the sink as well. -/
theorem seamOf_source_eq_sink (Y : DisorientedSurface twoMarks DisorientedSmoothing.empty) :
    Y.seamOf (inl (inl ())) = Y.seamOf (inl (inr ())) := by
  rcases Y.seam_ends (Y.seamOf (inl (inl ()))) with h | ⟨a, b, ha, -, h⟩
  · exact absurd rfl (h _)
  · rcases a with (a | a) | (a | a)
    · cases ha
    · exact ((h _).2 (.inl rfl)).symm
    · exact a.elim
    · exact a.elim

/-- A closed connected surface of genus `g` without seams. -/
noncomputable def closedSurface (g : ℕ) :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := PEmpty
  Region := Unit
  seamOf m :=
    m.elim (fun m => m.elim PEmpty.elim PEmpty.elim) fun m => m.elim PEmpty.elim PEmpty.elim
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 2 - 2 * g
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨g, ?_⟩
    have : IsEmpty (BoundaryPiece DisorientedSmoothing.empty DisorientedSmoothing.empty PEmpty) :=
      ⟨fun p => p.elim PEmpty.elim fun p => p.elim PEmpty.elim fun z => z.1.elim⟩
    show (2 - 2 * g : ℤ) = 2 - 2 * g - (Nat.card (Quot _) : ℤ)
    rw [Nat.card_eq_zero.2 (.inl ⟨fun q => Quot.inductionOn q fun p => isEmptyElim p.1⟩)]
    simp

/-- The sphere and the torus. -/
theorem eulerChar_closedSurface :
    (closedSurface 0).eulerChar = 2 ∧ (closedSurface 1).eulerChar = 0 := by
  have h : Nat.card {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
      m.isEntry = true} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun m => m.1.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
      fun m => m.elim PEmpty.elim PEmpty.elim⟩)
  constructor <;> rw [DisorientedSurface.eulerChar, h] <;>
    simp [closedSurface, finsum_eq_sum_of_fintype]

/-- Regions are orientable: a closed one has even Euler characteristic. -/
theorem even_euler_closed
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (r : Y.Region) (hr : ∀ p, Y.regionOf p ≠ r) : Even (Y.euler r) := by
  obtain ⟨g, hg⟩ := Y.exists_genus r
  have h : Nat.card (Y.BoundaryCurve r) = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun q => Quot.ind (β := fun _ => False) (fun p => hr _ p.2) q⟩)
  rw [hg, h]
  exact ⟨1 - g, by push_cast; ring⟩

/-- A region has Euler characteristic at most two: its genus is not negative. -/
theorem euler_le_two {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) (r : Y.Region) :
    Y.euler r ≤ 2 := by
  obtain ⟨g, hg⟩ := Y.exists_genus r
  omega

/-- A sphere cut by a closed seam along its equator. -/
noncomputable def seamedSphere :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty where
  Seam := Unit
  Region := Bool
  seamOf _ := ()
  regionOf p := Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 1
  dots _ := 0
  seam_ends z := .inl fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
    fun m => m.elim PEmpty.elim PEmpty.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    suffices h : Nat.card (BoundaryCurveOf
        (fun _ : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty => ())
        (fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p) r) = 1 by
      rw [h]
      norm_num
    refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), r)), rfl⟩, fun q => ?_⟩
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
      · exact c.elim
      · exact c.elim
      · obtain rfl : b = r := hp
        rfl

/-- A closed seam takes nothing from the Euler characteristic. -/
theorem eulerChar_seamedSphere : seamedSphere.eulerChar = 2 := by
  have h : Nat.card {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
      m.isEntry = true} = 0 :=
    Nat.card_eq_zero.2 (.inl ⟨fun m => m.1.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
      fun m => m.elim PEmpty.elim PEmpty.elim⟩)
  rw [DisorientedSurface.eulerChar, h]
  simp [seamedSphere, finsum_eq_sum_of_fintype]

/-- The seams are part of the type: a sphere with a seam is not a sphere without. -/
theorem not_isHomeomorphic_seam : ¬ seamedSphere.IsHomeomorphic (closedSurface 0) := by
  rintro ⟨eZ, -, -⟩
  exact (eZ ()).elim

/-- The seamed sphere with a handle on one side of its seam. -/
noncomputable def handleSide (side : Bool) :
    DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty :=
  { seamedSphere with
    euler := fun r : Bool => if r = side then -1 else 1
    exists_genus := fun r : Bool => by
      refine ⟨if r = side then 1 else 0, ?_⟩
      obtain ⟨g, hg⟩ := seamedSphere.exists_genus r
      have h2 : (1 : ℤ) = 2 - 2 * g -
          Nat.card (BoundaryCurveOf seamedSphere.seamOf seamedSphere.regionOf r) := hg
      split_ifs <;> push_cast <;> omega }

/-- The genus of each region is part of the type: a handle on the side of the fringe is not a
handle on the other side, though the two surfaces have one Euler characteristic. -/
theorem not_isHomeomorphic_handle_side :
    (handleSide true).eulerChar = (handleSide false).eulerChar ∧
      ¬ (handleSide true).IsHomeomorphic (handleSide false) := by
  refine ⟨?_, ?_⟩
  · rw [DisorientedSurface.eulerChar, DisorientedSurface.eulerChar]
    refine congrArg (· - _) ?_
    show ∑ᶠ r : Bool, (if r = true then (-1 : ℤ) else 1) =
      ∑ᶠ r : Bool, (if r = false then (-1 : ℤ) else 1)
    simp [finsum_eq_sum_of_fintype]
  · rintro ⟨eZ, eR, -, hp, he, -⟩
    have hr : eR true = true := hp (inr (inr ((), true)))
    have h := he true
    rw [hr] at h
    exact absurd (show (1 : ℤ) = -1 from h) (by decide)

/-- The seam arcs end at the sinks of the source and at the sources of the target. -/
theorem natCard_entry (S T : DisorientedSmoothing) :
    Nat.card {m : EndMark S T // m.isEntry = true} = Nat.card S.Sink + Nat.card T.Source := by
  rw [← Nat.card_sum]
  refine Nat.card_congr
    ⟨fun m => match m with
      | ⟨inl (inl _), h⟩ => Bool.noConfusion h
      | ⟨inl (inr t), _⟩ => inl t
      | ⟨inr (inl s), _⟩ => inr s
      | ⟨inr (inr _), h⟩ => Bool.noConfusion h,
    fun x => x.elim (fun t => ⟨inl (inr t), rfl⟩) fun s => ⟨inr (inl s), rfl⟩, ?_, ?_⟩
  · rintro ⟨(m | m) | (m | m), h⟩
    · cases h
    · rfl
    · rfl
    · cases h
  · rintro (t | s) <;> rfl

/-- Products are cylinders: Euler characteristic zero, degree zero. -/
theorem degree_product (S : DisorientedSmoothing) :
    (DisorientedSurface.product S).eulerChar = 0 ∧ (DisorientedSurface.product S).degree = 0 := by
  have h : (DisorientedSurface.product S).eulerChar = 0 := by
    have := Fintype.ofFinite S.Circle
    have := Fintype.ofFinite (S.Source × Bool)
    rw [DisorientedSurface.eulerChar, natCard_entry, ← S.natCard_source]
    show (∑ᶠ r : S.Circle ⊕ S.Source × Bool, Sum.elim (fun _ => (0 : ℤ)) (fun _ => 1) r) - _ = 0
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_zero, mul_one, zero_add, ← Nat.card_eq_fintype_card, Nat.card_prod]
    have hb : Nat.card Bool = 2 := by simp
    rw [hb]
    push_cast
    ring
  refine ⟨h, ?_⟩
  rw [DisorientedSurface.degree, h]
  simp [DisorientedSurface.product]

/-- In a product the seam at the bottom of a mark is the one at its top, and each strip lies over
one interval. -/
theorem product_boundary :
    (DisorientedSurface.product twoMarks).seamOf (inl (inl ())) =
        (DisorientedSurface.product twoMarks).seamOf (inr (inl ())) ∧
      (DisorientedSurface.product twoMarks).regionOf (inr (inr (inr (), true))) =
        (DisorientedSurface.product twoMarks).regionOf (inr (inr (inl (), true))) ∧
      (DisorientedSurface.product twoMarks).regionOf (inr (inr (inr (), true))) ≠
        (DisorientedSurface.product twoMarks).regionOf (inr (inr (inl (), false))) :=
  ⟨rfl, rfl, fun h => Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj h))⟩

/-- Renaming the seams of a surface gives a homeomorphic one. -/
theorem isHomeomorphic_rename :
    (halfDiscs fun _ => 0).IsHomeomorphic
      { Seam := PUnit, Region := Bool, seamOf := fun _ => PUnit.unit
        regionOf := fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p
        regionOf_step := fun p q h => by
          rcases h with ⟨x, rfl, rfl⟩ | ⟨x, -, -⟩
          · rfl
          · exact x.1.elim
        euler := fun _ => 1, dots := fun _ => 0
        seam_ends := (halfDiscs fun _ => 0).seam_ends
        exists_genus := (halfDiscs fun _ => 0).exists_genus } := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => rfl, fun p => ?_, fun _ => rfl, fun _ => rfl⟩
  rcases p with c | c | ⟨z, b⟩
  · exact c.elim
  · exact c.elim
  · rfl

/-- The genus is part of the type: a sphere is no torus. -/
theorem not_isHomeomorphic_genus : ¬ (closedSurface 0).IsHomeomorphic (closedSurface 1) := by
  intro h
  have h' := h.eulerChar_eq
  rw [eulerChar_closedSurface.1, eulerChar_closedSurface.2] at h'
  norm_num at h'

/-- Two circles, each with a source and a sink. -/
@[reducible]
def twoCircles : DisorientedSmoothing where
  Circle := PEmpty
  Source := Bool
  Sink := Bool
  interval := Equiv.refl _

/-- The seams of two arcs, from each circle to itself or, with `swap`, to the other one. -/
def arcSeam (swap : Bool) : EndMark twoCircles DisorientedSmoothing.empty → Bool :=
  Sum.elim (Sum.elim id fun t => bif swap then !t else t) fun m => m.elim PEmpty.elim PEmpty.elim

theorem natCard_arcCurve (swap : Bool) :
    Nat.card (BoundaryCurveOf (arcSeam swap) (fun _ => ()) ()) = bif swap then 2 else 4 := by
  cases swap
  · let e : Bool × Bool ≃ BoundaryCurveOf (arcSeam false) (fun _ => ()) () :=
      ⟨fun x => Quot.mk _ ⟨inr (inr x), rfl⟩,
        Quot.lift (fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim id) p.1) fun p q h => by
          rcases h with ⟨x, hp, hq⟩ | ⟨x, -, -⟩
          · rw [hp, hq]; rfl
          · exact x.1.elim,
        fun _ => rfl, fun q => Quot.inductionOn q fun p => by
          obtain ⟨c | c | x, -⟩ := p
          exacts [c.elim, c.elim, rfl]⟩
    rw [← Nat.card_congr e]
    simp
  · let e : Bool ≃ BoundaryCurveOf (arcSeam true) (fun _ => ()) () :=
      ⟨fun b => Quot.mk _ ⟨inr (inr (true, b)), rfl⟩,
        Quot.lift (fun p => Sum.elim PEmpty.elim (Sum.elim PEmpty.elim Prod.snd) p.1)
          fun p q h => by
          rcases h with ⟨x, hp, hq⟩ | ⟨x, -, -⟩
          · rw [hp, hq]; rfl
          · exact x.1.elim,
        fun _ => rfl, fun q => Quot.inductionOn q fun p => by
          obtain ⟨c | c | ⟨z, b⟩, -⟩ := p
          · exact c.elim
          · exact c.elim
          · cases z
            · exact Quot.sound (.inl ⟨(true, b), rfl, rfl⟩)
            · rfl⟩
    rw [← Nat.card_congr e]
    simp

/-- One region along both sides of both arcs, of genus zero or, with `swap`, one. -/
noncomputable def arcs (swap : Bool) :
    DisorientedSurface twoCircles DisorientedSmoothing.empty where
  Seam := Bool
  Region := Unit
  seamOf := arcSeam swap
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := -2
  dots _ := 0
  seam_ends z := by
    refine .inr ⟨inl (inr (bif swap then !z else z)), inl (inl z), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · cases swap <;> cases m <;> cases z <;> simp [arcSeam]
    · cases swap <;> cases m <;> cases z <;> simp [arcSeam]
    · exact m.elim
    · exact m.elim
  exists_genus r := by
    refine ⟨bif swap then 1 else 0, ?_⟩
    rw [natCard_arcCurve]
    cases swap <;> norm_num

/-- A homeomorphism keeps the marks that a seam joins. -/
theorem not_isHomeomorphic_joined : ¬ (arcs false).IsHomeomorphic (arcs true) := by
  rintro ⟨eZ, -, hz, -⟩
  have h : eZ true = true := hz (inl (inl true))
  have h' : eZ true = false := hz (inl (inr true))
  exact Bool.noConfusion (h.symm.trans h')

/-- The seam sides at the two ends of an interval bound one region. -/
theorem regionOf_interval (Y : DisorientedSurface twoCircles DisorientedSmoothing.empty)
    (b : Bool) :
    Y.regionOf (inr (inr (Y.seamOf (inl (inl true)), b))) =
      Y.regionOf (inr (inr (Y.seamOf (inl (inr true)), b))) :=
  Y.regionOf_step _ _ (.inl ⟨(true, b), rfl, rfl⟩)

/-- The same holds at the target: an interval of the upper end lies in one region. -/
theorem regionOf_interval_target (Y : DisorientedSurface DisorientedSmoothing.empty twoCircles)
    (b : Bool) :
    Y.regionOf (inr (inr (Y.seamOf (inr (inl true)), b))) =
      Y.regionOf (inr (inr (Y.seamOf (inr (inr true)), b))) :=
  Y.regionOf_step _ _ (.inr ⟨(true, b), rfl, rfl⟩)

variable {S T U : DisorientedSmoothing}

/-- The orientations along the boundary agree: every interval of either end joins an end at which
seams enter to one at which they leave. -/
theorem interval_coherent (x : S.Source × Bool) (y : T.Source × Bool) :
    EndMark.isEntry (inl (inl x.1) : EndMark S T) =
        !EndMark.isEntry (inl (inr (S.interval x).1) : EndMark S T) ∧
      EndMark.isEntry (inr (inl y.1) : EndMark S T) =
        !EndMark.isEntry (inr (inr (T.interval y).1) : EndMark S T) :=
  ⟨rfl, rfl⟩

/-- Source and target are oriented against each other: a seam arc that runs up from a mark ends
at a mark of the same kind, and one that turns back at a mark of the other kind. -/
theorem seam_mate (Y : DisorientedSurface S T) (m : EndMark S T) :
    ∃! m', Y.seamOf m' = Y.seamOf m ∧ m'.isEntry = !m.isEntry := by
  obtain ⟨m', h, h'⟩ := Y.exists_mark (m := m) (!m.isEntry)
  exact ⟨m', ⟨h, h'⟩, fun n hn => Y.eq_of_seamOf_eq (hn.1.trans h.symm) (hn.2.trans h'.symm)⟩

/-- The fringe of a small seam circle is part of the type: into the disc is not out of it. -/
theorem not_isHomeomorphic_fringe :
    ¬ (LocalPicture.seamDisc true).IsHomeomorphic (LocalPicture.seamDisc false) := by
  rintro ⟨eZ, eR, -, hp, he, -⟩
  have h₁ := hp (inr (inr ((), true)))
  have h₂ := he true
  change eR true = false at h₁
  rw [h₁] at h₂
  exact zero_ne_one (α := ℤ) h₂

/-- The two annuli from two circles to two circles that exchange them. -/
noncomputable def exchangeCircles : DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
    (DisorientedSmoothing.ofCircles Bool) where
  Seam := PEmpty
  Region := Bool
  seamOf m :=
    m.elim (fun m => m.elim PEmpty.elim PEmpty.elim) fun m => m.elim PEmpty.elim PEmpty.elim
  regionOf p := Sum.elim id (Sum.elim (fun c => !c) fun z => z.1.elim) p
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 0
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    have h : Nat.card (BoundaryCurveOf (S := DisorientedSmoothing.ofCircles Bool)
        (T := DisorientedSmoothing.ofCircles Bool) (Z := PEmpty)
        (fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
          fun m => m.elim PEmpty.elim PEmpty.elim)
        (fun p => Sum.elim id (Sum.elim (fun c => !c) fun z => z.1.elim) p) r) = 2 := by
      refine ((Nat.card_congr (Equiv.ofBijective
        (fun b : Bool => bif b then Quot.mk _ ⟨inl r, rfl⟩
          else Quot.mk _ ⟨inr (inl (!r)), Bool.not_not r⟩) ⟨?_, ?_⟩)).symm).trans (by simp)
      · intro b b' h
        have h' := congrArg (Quot.lift (fun p => p.1.isLeft) fun p q hpq => by
          rcases hpq with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim) h
        cases b <;> cases b' <;> first | rfl | exact Bool.noConfusion h'
      · refine Quot.ind ?_
        rintro ⟨c | c | ⟨z, _⟩, h⟩
        · obtain rfl : c = r := h
          exact ⟨true, rfl⟩
        · exact ⟨false, congrArg (Quot.mk _) (Subtype.ext
            (congrArg (fun x => inr (inl x))
              ((congrArg (fun x => !x) h.symm).trans (Bool.not_not c))))⟩
        · exact z.elim
    rw [h]
    norm_num

/-- The boundary circles of both ends are fixed: annuli that exchange two circles are not the
product. -/
theorem not_isHomeomorphic_exchange :
    ¬ (DisorientedSurface.product (DisorientedSmoothing.ofCircles Bool)).IsHomeomorphic
      exchangeCircles := by
  rintro ⟨eZ, eR, -, hp, -, -⟩
  exact (Bool.eq_not_self true).1 ((hp (inl true)).symm.trans (hp (inr (inl true))))

/-- On a seamed sphere a dot on the fringe side and one on the other side are different. -/
theorem not_isHomeomorphic_hemisphere :
    ¬ (seamedSphere.withDots fun b : Bool => if b then 1 else 0).IsHomeomorphic
      (seamedSphere.withDots fun b : Bool => if b then 0 else 1) := by
  rintro ⟨eZ, eR, -, hp, -, hd⟩
  have h : eR true = true := hp (inr (inr ((), true)))
  have h' := hd true
  rw [h] at h'
  exact absurd h' (by simp [DisorientedSurface.withDots, seamedSphere])

/-- In a product the side of a sink is on the strip of the side of a source exactly when the
interval from the one leads to the other. -/
theorem product_strip (S : DisorientedSmoothing) (s : S.Source) (t : S.Sink) (b b' : Bool) :
    (DisorientedSurface.product S).regionOf (inr (inr (inl s, b))) =
        (DisorientedSurface.product S).regionOf (inr (inr (inr t, b'))) ↔
      S.interval (s, b) = (t, b') := by
  show (inr (s, b) : S.Circle ⊕ S.Source × Bool) = inr (S.interval.symm (t, b')) ↔ _
  rw [Sum.inr.injEq, Equiv.eq_symm_apply]

/-- Over two sources the strips are four, two at each, and different circles have different
annuli. -/
theorem product_regions (S : DisorientedSmoothing) (x y : S.Source × Bool) (c d : S.Circle) :
    ((DisorientedSurface.product S).regionOf (inr (inr (inl x.1, x.2))) =
        (DisorientedSurface.product S).regionOf (inr (inr (inl y.1, y.2))) ↔ x = y) ∧
      ((DisorientedSurface.product S).regionOf (inl c) =
        (DisorientedSurface.product S).regionOf (inr (inl d)) ↔ c = d) :=
  ⟨⟨fun h => Sum.inr.inj h, fun h => h ▸ rfl⟩, ⟨fun h => Sum.inl.inj h, fun h => h ▸ rfl⟩⟩

/-- Products are units for gluing. -/
theorem product_unit (Y : DisorientedSurface S T) :
    ((DisorientedSurface.product S).comp Y).IsHomeomorphic Y ∧
      (Y.comp (DisorientedSurface.product T)).IsHomeomorphic Y :=
  ⟨DisorientedSurface.isHomeomorphic_product_comp Y,
    DisorientedSurface.isHomeomorphic_comp_product Y⟩

/-- Degrees add under vertical gluing. -/
theorem degree_comp (Y : DisorientedSurface S T) (Z : DisorientedSurface T U) :
    (Y.comp Z).degree = Y.degree + Z.degree :=
  Discs.degree_comp (DisorientedCobordism.mk Y) (DisorientedCobordism.mk Z)

/-- Degrees add side by side: a picture beside a product has its own degree. -/
theorem degree_insertPicture {M : DisorientedSmoothing}
    (P : DisorientedSurface M DisorientedSmoothing.empty) :
    (P.insertPicture T).degree = P.degree := by
  classical
  have hp := (degree_product T).1
  have := Fintype.ofFinite (DisorientedSurface.product T).Region
  have := Fintype.ofFinite P.Region
  let : Fintype (P.insertPicture T).Region :=
    (inferInstance : Fintype ((DisorientedSurface.product T).Region ⊕ P.Region))
  have he : (P.insertPicture T).eulerChar =
      (DisorientedSurface.product T).eulerChar + P.eulerChar := by
    simp only [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype, natCard_entry]
    show (∑ r : (DisorientedSurface.product T).Region ⊕ P.Region, Sum.elim _ _ r) -
      ((Nat.card (T.Sink ⊕ M.Sink) + Nat.card T.Source : ℕ) : ℤ) = _
    rw [Fintype.sum_sum_type, Nat.card_sum]
    simp only [Sum.elim_inl, Sum.elim_inr,
      show Nat.card DisorientedSmoothing.empty.Source = 0 from Nat.card_of_isEmpty (α := PEmpty)]
    push_cast
    ring
  have hd : ∑ᶠ r, ((P.insertPicture T).dots r : ℤ) = ∑ᶠ r, (P.dots r : ℤ) := by
    simp only [finsum_eq_sum_of_fintype]
    show ∑ r : (DisorientedSurface.product T).Region ⊕ P.Region, ((Sum.elim _ _ r : ℕ) : ℤ) = _
    rw [Fintype.sum_sum_type]
    simp [DisorientedSurface.product]
  rw [DisorientedSurface.degree, DisorientedSurface.degree, he, hp, zero_add, hd]

local instance (C D : Type) [Finite C] [Finite D] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) (DisorientedSmoothing.ofCircles D)) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

local instance (C : Type) [Finite C] :
    IsEmpty (EndMark (DisorientedSmoothing.ofCircles C) DisorientedSmoothing.empty) :=
  inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))

/-- A cap has degree one, a saddle minus one, and each dot takes two away. -/
theorem degree_values (d : ℕ) :
    (Handle.connected (DisorientedSmoothing.ofCircles Unit) DisorientedSmoothing.empty 0 d).degree =
        1 - 2 * (d : ℤ) ∧
      (Handle.connected (DisorientedSmoothing.ofCircles Bool)
        (DisorientedSmoothing.ofCircles Unit) 0 d).degree = -1 - 2 * (d : ℤ) := by
  constructor <;>
    rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, Nat.card_of_isEmpty] <;>
    simp [Handle.connected, DisorientedSmoothing.ofCircles, DisorientedSmoothing.empty,
      finsum_unique]

/-- A circle with a source and a sink whose fringes point into different intervals, so that the
signed number of fringes around it is not zero. -/
@[reducible]
def crossedMarks : DisorientedSmoothing where
  Circle := PEmpty
  Source := Unit
  Sink := Unit
  interval := ⟨fun x => (x.1, !x.2), fun x => (x.1, !x.2), fun x => by simp, fun x => by simp⟩

/-- Fringes at the ends of a seam agree with that of the seam: on the crossed circle every surface
has one region along both sides of the seam at the marks, so that none of them is a disc cut by
the seam. -/
theorem regionOf_crossed (Y : DisorientedSurface crossedMarks DisorientedSmoothing.empty) :
    Y.regionOf (inr (inr (Y.seamOf (inl (inl ())), true))) =
      Y.regionOf (inr (inr (Y.seamOf (inl (inl ())), false))) := by
  have h := Y.regionOf_step _ _ (.inl ⟨((), true), rfl, rfl⟩)
  have hz : Y.seamOf (inl (inr ())) = Y.seamOf (inl (inl ())) := by
    rcases Y.seam_ends (Y.seamOf (inl (inl ()))) with h | ⟨a, b, ha, -, h⟩
    · exact absurd rfl (h _)
    · rcases a with (a | a) | (a | a)
      · cases ha
      · exact (h _).2 (.inl rfl)
      · exact a.elim
      · exact a.elim
  exact h.trans (congrArg (fun z => Y.regionOf (inr (inr (z, false)))) hz)

/-- **A winding circle bounds no disc**: a connected surface on the crossed circle, all of whose
regions lie along the seam at the marks, has Euler characteristic at most zero. -/
theorem eulerChar_crossed_le (Y : DisorientedSurface crossedMarks DisorientedSmoothing.empty)
    (hY : ∀ r, ∃ b, Y.regionOf (inr (inr (Y.seamOf (inl (inl ())), b))) = r) :
    Y.eulerChar ≤ 0 := by
  set p := (inr (inr (Y.seamOf (inl (inl ())), true)) :
    BoundaryPiece crossedMarks DisorientedSmoothing.empty Y.Seam)
  have h1 : ∀ r, r = Y.regionOf p := fun r => by
    obtain ⟨b, rfl⟩ := hY r
    cases b
    · exact (regionOf_crossed Y).symm
    · rfl
  obtain ⟨g, hg⟩ := Y.exists_genus (Y.regionOf p)
  have hc : 0 < Nat.card (Y.BoundaryCurve (Y.regionOf p)) :=
    Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨p, rfl⟩⟩, Finite.of_surjective _ Quot.mk_surjective⟩
  rw [DisorientedSurface.eulerChar, natCard_entry,
    finsum_eq_single Y.euler (Y.regionOf p) fun r hr => absurd (h1 r) hr]
  simp only [DisorientedSurface.BoundaryCurve] at hc
  have h2 : Nat.card crossedMarks.Sink + Nat.card DisorientedSmoothing.empty.Source = 1 := by
    show Nat.card Unit + Nat.card PEmpty = 1
    simp
  rw [h2]
  omega

/-- The same at the upper end: a winding circle in the target bounds no disc either. -/
theorem eulerChar_crossed_target_le
    (Y : DisorientedSurface DisorientedSmoothing.empty crossedMarks)
    (hY : ∀ r, ∃ b, Y.regionOf (inr (inr (Y.seamOf (inr (inl ())), b))) = r) :
    Y.eulerChar ≤ 0 := by
  set p := (inr (inr (Y.seamOf (inr (inl ())), true)) :
    BoundaryPiece DisorientedSmoothing.empty crossedMarks Y.Seam)
  have hz : Y.seamOf (inr (inr ())) = Y.seamOf (inr (inl ())) := by
    rcases Y.seam_ends (Y.seamOf (inr (inl ()))) with h | ⟨a, b, -, hb, h⟩
    · exact absurd rfl (h _)
    · rcases b with (b | b) | (b | b)
      · exact b.elim
      · exact b.elim
      · cases hb
      · exact (h _).2 (.inr rfl)
  have hside := (Y.regionOf_step _ _ (.inr ⟨((), true), rfl, rfl⟩)).trans
    (congrArg (fun z => Y.regionOf (inr (inr (z, false)))) hz)
  have h1 : ∀ r, r = Y.regionOf p := fun r => by
    obtain ⟨b, rfl⟩ := hY r
    cases b
    · exact hside.symm
    · rfl
  obtain ⟨g, hg⟩ := Y.exists_genus (Y.regionOf p)
  have hc : 0 < Nat.card (Y.BoundaryCurve (Y.regionOf p)) :=
    Nat.card_pos_iff.2 ⟨⟨Quot.mk _ ⟨p, rfl⟩⟩, Finite.of_surjective _ Quot.mk_surjective⟩
  rw [DisorientedSurface.eulerChar, natCard_entry,
    finsum_eq_single Y.euler (Y.regionOf p) fun r hr => absurd (h1 r) hr]
  simp only [DisorientedSurface.BoundaryCurve] at hc
  have h2 : Nat.card DisorientedSmoothing.empty.Sink + Nat.card crossedMarks.Source = 1 := by
    show Nat.card PEmpty + Nat.card Unit = 1
    simp
  rw [h2]
  omega

/-- **No seam runs between two sources of one end**: the regions along it are oriented against
each other, so it runs from a source to a sink, or up from a mark to one of the same kind. -/
theorem seamOf_sources_ne (Y : DisorientedSurface twoCircles DisorientedSmoothing.empty) :
    Y.seamOf (inl (inl true)) ≠ Y.seamOf (inl (inl false)) := fun h => by
  have := Y.eq_of_seamOf_eq h rfl
  exact Bool.noConfusion (Sum.inl.inj (Sum.inl.inj this))

/-- Closed surfaces have even Euler characteristic, seams or not: every seam has two sides.  So
there is no disoriented projective plane. -/
theorem even_eulerChar_closed
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    Even Y.eulerChar := by
  classical
  have := Fintype.ofFinite Y.Region
  have := Fintype.ofFinite Y.Seam
  have hcard : ∑ r, Nat.card (Y.BoundaryCurve r) = 2 * Nat.card Y.Seam := by
    simp only [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv Y.regionOf), Nat.card_sum,
      Nat.card_sum, Nat.card_prod]
    simp [DisorientedSmoothing.empty, DisorientedSmoothing.ofCircles, mul_comm]
  choose g hg using Y.exists_genus
  refine ⟨(Fintype.card Y.Region : ℤ) - ∑ r, (g r : ℤ) - Nat.card Y.Seam, ?_⟩
  rw [DisorientedSurface.eulerChar, Nat.card_of_isEmpty, finsum_eq_sum_of_fintype]
  simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Nat.cast_sum]
  rw [hcard]
  push_cast
  ring

/-- A closed disoriented surface is no projective plane. -/
theorem not_projectivePlane :
    ¬ ∃ Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty,
      Y.eulerChar = 1 := fun ⟨Y, h⟩ =>
  absurd (h ▸ even_eulerChar_closed Y) (by decide)

/-- **The boundary of every region is directed coherently**, so that it is that of an oriented
surface: a side of a seam arc has exactly one successor over an interval of an end, at an exit, and
exactly one predecessor, at an entry. -/
theorem exists_successor_predecessor (Y : DisorientedSurface S T) {z : Y.Seam}
    (hz : ∃ m, Y.seamOf m = z) (i : Bool) :
    ∃ (next : EndMark S T) (b : Bool) (prev : EndMark S T) (c : Bool),
      next.isEntry = false ∧ prev.isEntry = true ∧ ∀ q,
        (IntervalStep Y.seamOf (inr (inr (z, i))) q ∨
          IntervalStep Y.seamOf q (inr (inr (z, i)))) ↔
          q = sidePiece Y.seamOf next b ∨ q = sidePiece Y.seamOf prev c :=
  Y.exists_successor_predecessor hz i

/-- **The ends orient the regions, against each other along every seam arc**: circles, intervals and
seams run from mark to mark, and if every region induces the orientation of the target and the
reverse of that of the source, its boundary is a cycle just if the regions on the two sides of each
arc induce one direction on it. -/
theorem region_orientations (Y : DisorientedSurface S T) :
    (∀ e, ∑ᶠ m, edgeBoundary Y e m = 0) ∧ ∀ o : Y.Seam × Bool → ℤˣ,
      (∀ r m, ∑ᶠ e, regionBoundary Y o r e * edgeBoundary Y e m = 0) ↔
        ∀ m b, o (Y.seamOf m, b) = 1 :=
  ⟨finsum_edgeBoundary Y, regionBoundary_cycle_iff Y⟩

/-- A Möbius band on the crossed circle: one disc, glued to itself along one seam arc.  Its disc is
oriented; as no Möbius band is properly embedded in a ball, it is one of the abstract surfaces
only. -/
noncomputable def moebiusBand : DisorientedSurface crossedMarks DisorientedSmoothing.empty where
  Seam := Unit
  Region := Unit
  seamOf _ := ()
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := 0
  seam_ends z := by
    refine .inr ⟨inl (inr ()), inl (inl ()), rfl, rfl, ?_⟩
    rintro ((m | m) | (m | m))
    · exact iff_of_true rfl (.inr rfl)
    · exact iff_of_true rfl (.inl rfl)
    · exact m.elim
    · exact m.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    suffices h : Nat.card (BoundaryCurveOf
        (fun _ : EndMark crossedMarks DisorientedSmoothing.empty => ()) (fun _ => ()) r) = 1 by
      rw [h]
      norm_num
    refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨inr (inr ((), false)), rfl⟩, fun q => ?_⟩
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨c | c | ⟨z, b⟩, hp⟩ := p
      · exact c.elim
      · exact c.elim
      · cases b
        · rfl
        · exact Quot.sound (.inl ⟨((), true), rfl, rfl⟩)

/-- The Möbius band has Euler characteristic zero and the same region on both sides of its
seam: nothing asks the underlying surface to be orientable. -/
theorem moebiusBand_spec :
    moebiusBand.eulerChar = 0 ∧
      moebiusBand.regionOf (inr (inr ((), true))) =
        moebiusBand.regionOf (inr (inr ((), false))) := by
  refine ⟨?_, rfl⟩
  rw [DisorientedSurface.eulerChar, natCard_entry]
  show (∑ᶠ _r : Unit, (1 : ℤ)) - ((Nat.card Unit + Nat.card PEmpty.{1} : ℕ) : ℤ) = 0
  simp [finsum_unique]

/-- A tube from nothing to two circles with a seam along its middle, cutting it into two annuli. -/
noncomputable def seamedTube :
    DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles Bool) where
  Seam := Unit
  Region := Bool
  seamOf := fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
    fun m => m.elim PEmpty.elim PEmpty.elim
  regionOf p := Sum.elim PEmpty.elim (Sum.elim id Prod.snd) p
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩ <;> exact x.1.elim
  euler _ := 0
  dots _ := 0
  seam_ends z := .inl fun m => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
    fun m => m.elim PEmpty.elim PEmpty.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    have : IsEmpty (EndMark DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles Bool)) :=
      inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
    let e : Bool ≃ {p : BoundaryPiece DisorientedSmoothing.empty
        (DisorientedSmoothing.ofCircles Bool) Unit // Sum.elim PEmpty.elim
          (Sum.elim id Prod.snd) p = r} :=
      ⟨fun b => bif b then ⟨inr (inl r), rfl⟩ else ⟨inr (inr ((), r)), rfl⟩,
        fun p => Sum.elim PEmpty.elim (Sum.elim (fun _ => true) fun _ => false) p.1,
        fun b => by cases b <;> rfl, by
          rintro ⟨c | c | ⟨z, b⟩, h⟩
          exacts [c.elim, Subtype.ext (congrArg (fun x => inr (inl x)) h.symm),
            Subtype.ext (congrArg (fun x => inr (inr (z, x))) h.symm)]⟩
    have hc : Nat.card (BoundaryCurveOf (S := DisorientedSmoothing.empty)
        (T := DisorientedSmoothing.ofCircles Bool) (fun m : EndMark DisorientedSmoothing.empty
          (DisorientedSmoothing.ofCircles Bool) => m.elim (fun m => m.elim PEmpty.elim PEmpty.elim)
            fun m => m.elim PEmpty.elim PEmpty.elim : _ → Unit)
        (fun p => Sum.elim PEmpty.elim (Sum.elim id Prod.snd) p) r) = 2 :=
      ((DisorientedSurface.natCard_boundaryCurve_of_isEmpty _ _ r).trans
        (Nat.card_congr e).symm).trans (by simp)
    refine Eq.trans (b := (2 - 2 * (0 : ℕ) - (2 : ℕ) : ℤ)) (by norm_num) ?_
    exact congrArg (fun n : ℕ => (2 - 2 * (0 : ℕ) - n : ℤ)) hc.symm

/-- The two regions along the seam of the tube differ, and so do their fringe sides. -/
theorem seamedTube_sides :
    seamedTube.regionOf (inr (inr ((), true))) ≠ seamedTube.regionOf (inr (inr ((), false))) :=
  fun h => Bool.noConfusion (h : (true = false))

/-- Gluing abstract surfaces can turn a surface round: a seamed tube and a tube without seam, on
each of which the regions along any seam differ, glue to a closed surface with one seam and the
same region on both sides, a disoriented Klein bottle. -/
theorem comp_tube_sides :
    (seamedTube.comp LocalPicture.tube).eulerChar = 0 ∧
      ∀ z, (seamedTube.comp LocalPicture.tube).regionOf (inr (inr (z, true))) =
        (seamedTube.comp LocalPicture.tube).regionOf (inr (inr (z, false))) := by
  refine ⟨?_, Quot.ind ?_⟩
  · have h := degree_comp seamedTube LocalPicture.tube
    have hd : ∀ r, ((seamedTube.comp LocalPicture.tube).dots r : ℤ) = 0 := fun r => by
      exact_mod_cast (finsum_eq_zero_of_forall_eq_zero fun a => by
        split_ifs
        · rcases a with a | a <;> rfl
        · rfl :
          fiberSum (Sum.elim seamedTube.dots LocalPicture.tube.dots) _ r = 0)
    have h₁ : seamedTube.degree = 0 := by
      have : IsEmpty (EndMark DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles Bool)) :=
        inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, seamedTube]
    have h₂ : LocalPicture.tube.degree = 0 := by
      simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, LocalPicture.tube]
    rw [h₁, h₂, DisorientedSurface.degree, finsum_eq_zero_of_forall_eq_zero hd] at h
    simpa using h
  · rintro (z | z)
    · show Quot.mk (seamedTube.RegionJoined LocalPicture.tube) (inl true) = Quot.mk _ (inl false)
      exact (Quot.sound (.inl ⟨true, rfl, rfl⟩)).trans (Quot.sound (.inl ⟨false, rfl, rfl⟩)).symm
    · exact z.elim

section smooth

open scoped Manifold ContDiff

/-- **Every type of closed disoriented surfaces occurs**: it is that of a closed smooth surface cut
by seams with fringes into oriented regions, each oriented against the next. -/
theorem exists_smooth_disorientation
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    (hY : ∀ r, Y.dots r = 0) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) ∞ M), T2Space M ∧ CompactSpace M ∧
        ∃ d : Khovanov.DisorientedManifold (𝓡 2) M, SmoothSurface.HasType d Y :=
  SmoothSurface.exists_hasType Y hY

section unique

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {d : Khovanov.DisorientedManifold I M}
  {Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty}

/-- **A smooth disoriented surface has one type**, up to homeomorphism. -/
theorem isHomeomorphic_of_hasType (h : SmoothSurface.HasType d Y)
    (h' : SmoothSurface.HasType d Y') : Y.IsHomeomorphic Y' :=
  h.isHomeomorphic (fun _ => BoundarylessManifold.isInteriorPoint) h'

/-- **Signs of the regions come from an orientation of the whole surface**: those regions are
positive on which the disorientation agrees with it.  So without such signs the surface is not
orientable, though each of its regions is oriented. -/
theorem exists_sign_of_isOrientable (h : SmoothSurface.HasType d Y)
    (ho : Manifold.IsOrientableB I M) : ∃ sign : Y.Region → Bool, ∀ z,
      sign (Y.regionOf (inr (inr (z, false)))) = !sign (Y.regionOf (inr (inr (z, true)))) :=
  h.exists_sign (fun _ => BoundarylessManifold.isInteriorPoint) ho

end unique

/-- **The Klein bottle is a closed disoriented surface**: this closed smooth surface has no
orientation, but it has a disorientation of the type `kleinBottle`, whose regions are oriented, each
against the next.  So the fourth part of the source's Lemma 2.1, as we formalise it in Lean, fails. -/
theorem exists_closed_nonorientable_disorientation :
    CompactSpace Manifold.KleinBottle ∧ (𝓡∂ 2).boundary Manifold.KleinBottle = ∅ ∧
      ¬ Manifold.IsOrientableB (𝓡∂ 2) Manifold.KleinBottle ∧
      ∃ d : Khovanov.DisorientedManifold (𝓡∂ 2) Manifold.KleinBottle,
        SmoothSurface.HasType d kleinBottle := by
  refine ⟨inferInstance, Manifold.KleinBottle.boundary_eq_empty,
    Manifold.KleinBottle.not_isOrientable, SmoothSurface.exists_hasType_kleinBottle (k := 3)
      (by decide) kleinBottle (Equiv.neg (ZMod 3)) (Equiv.neg (ZMod 3)) ?_ (fun _ => rfl)
      fun _ => rfl⟩
  intro (j : Fin 3) b
  show (bif b then -j else -j + 1) = -(bif b then j else j - 1)
  revert j b
  decide

end smooth

/-- One sphere, two disorientations: equal Euler characteristics and no dots, but they are not
homeomorphic as disoriented surfaces. -/
theorem two_disorientations_of_sphere :
    seamedSphere.eulerChar = (closedSurface 0).eulerChar ∧
      (∀ r, seamedSphere.dots r = 0) ∧ (∀ r, (closedSurface 0).dots r = 0) ∧
        ¬ seamedSphere.IsHomeomorphic (closedSurface 0) :=
  ⟨eulerChar_seamedSphere.trans eulerChar_closedSurface.1.symm, fun _ => rfl, fun _ => rfl,
    not_isHomeomorphic_seam⟩

section underlying

open DisorientedSurface

variable {S T U : DisorientedSmoothing}

/-- The points on the ends: the circles without marks and the sides of the marks. -/
abbrev EndPoint (S T : DisorientedSmoothing) : Type :=
  (S.Circle ⊕ T.Circle) ⊕ EndMark S T × Bool

/-- The piece of boundary at a point of an end. -/
def pieceAt {Z : Type} (seamOf : EndMark S T → Z) : EndPoint S T → BoundaryPiece S T Z :=
  Sum.elim (Sum.elim inl fun c => inr (inl c)) fun x => sidePiece seamOf x.1 x.2

/-- The component at a point of an end. -/
def compAt (Y : DisorientedSurface S T) (x : EndPoint S T) : Y.Component :=
  Y.compOf (Y.regionOf (pieceAt Y.seamOf x))

/-- The Euler characteristic of a component of the underlying surface. -/
noncomputable def underlyingEuler (Y : DisorientedSurface S T) (k : Y.Component) : ℤ :=
  fiberSum Y.euler Y.compOf k -
    Nat.card {m : EndMark S T // m.isEntry = true ∧ Y.seamComp (Y.seamOf m) = k}

/-- One orientation of a component takes the signs `a` at its points on the ends: `true` where it
agrees with the orientation of the end. -/
def OrientsAs (Y : DisorientedSurface S T) (k : Y.Component) (a : EndPoint S T → Bool) : Prop :=
  ∃ col : Y.Region → Bool,
    (∀ z, Y.seamComp z = k → col (Y.regionOf (inr (inr (z, false)))) =
      !col (Y.regionOf (inr (inr (z, true))))) ∧
    ∀ x, compAt Y x = k → col (Y.regionOf (pieceAt Y.seamOf x)) = a x

/-- **The underlying dotted surfaces are homeomorphic relative to the boundary**: by the
classification of surfaces, their components correspond with the same boundary, Euler
characteristics and dots and the same orientations, if any, induced on the boundary. -/
def SameUnderlying (Y Y' : DisorientedSurface S T) : Prop :=
  ∃ e : Y.Component ≃ Y'.Component, (∀ x, e (compAt Y x) = compAt Y' x) ∧
    (∀ k, underlyingEuler Y' (e k) = underlyingEuler Y k) ∧
    (∀ k, Y'.dotsOn (e k) = Y.dotsOn k) ∧ ∀ k a, OrientsAs Y k a ↔ OrientsAs Y' (e k) a

theorem SameUnderlying.symm {Y Y' : DisorientedSurface S T} (h : SameUnderlying Y Y') :
    SameUnderlying Y' Y := by
  obtain ⟨e, hc, he, hd, ho⟩ := h
  refine ⟨e.symm, fun x => by rw [← hc, e.symm_apply_apply], fun k => ?_, fun k => ?_,
    fun k a => ?_⟩
  · rw [← he, e.apply_symm_apply]
  · rw [← hd, e.apply_symm_apply]
  · rw [ho, e.apply_symm_apply]

theorem SameUnderlying.trans {Y Y' Y'' : DisorientedSurface S T} (h : SameUnderlying Y Y')
    (h' : SameUnderlying Y' Y'') : SameUnderlying Y Y'' := by
  obtain ⟨e, hc, he, hd, ho⟩ := h
  obtain ⟨e', hc', he', hd', ho'⟩ := h'
  exact ⟨e.trans e', fun x => by simp [hc, hc'], fun k => by simp [he, he'],
    fun k => by simp [hd, hd'], fun k a => (ho k a).trans (ho' (e k) a)⟩

/-- **Homeomorphic disoriented surfaces have homeomorphic underlying surfaces.** -/
theorem sameUnderlying_of_isHomeomorphic {Y Y' : DisorientedSurface S T}
    (h : Y.IsHomeomorphic Y') : SameUnderlying Y Y' := by
  obtain ⟨eZ, eR, hz, hp, he, hd⟩ := h
  have hside : ∀ z i, eR (Y.regionOf (inr (inr (z, i)))) = Y'.regionOf (inr (inr (eZ z, i))) :=
    fun z i => hp _
  let e : Y.Component ≃ Y'.Component := Quot.congr eR fun r r' => by
    constructor
    · rintro ⟨z, rfl, rfl⟩
      exact ⟨eZ z, hside _ _, hside _ _⟩
    · rintro ⟨z, hr, hr'⟩
      refine ⟨eZ.symm z, eR.injective ?_, eR.injective ?_⟩
      · rw [hr, hside, eZ.apply_symm_apply]
      · rw [hr', hside, eZ.apply_symm_apply]
  have hseam : ∀ z, e (Y.seamComp z) = Y'.seamComp (eZ z) := fun z =>
    congrArg Y'.compOf (hside z true)
  have hat : ∀ x, eR (Y.regionOf (pieceAt Y.seamOf x)) = Y'.regionOf (pieceAt Y'.seamOf x) := by
    rintro ((c | c) | ⟨m, i⟩)
    · exact hp _
    · exact hp _
    · show eR (Y.regionOf (inr (inr (Y.seamOf m, i)))) = _
      rw [hside, hz]
      rfl
  have hcomp : ∀ x, e (compAt Y x) = compAt Y' x := fun x => congrArg Y'.compOf (hat x)
  refine ⟨e, hcomp, fun k => ?_, fun k => ?_, fun k a => ?_⟩
  · rw [underlyingEuler, underlyingEuler,
      ← fiberSum_equiv eR e Y'.euler Y'.compOf Y.compOf (fun _ => rfl) k]
    refine congrArg₂ (· - ·) (congrArg (fun d => fiberSum d _ k) (funext he))
      (congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun m => ?_)))
    rw [← hz, ← hseam, e.apply_eq_iff_eq]
  · rw [dotsOn, dotsOn, ← fiberSum_equiv eR e Y'.dots Y'.compOf Y.compOf (fun _ => rfl) k]
    exact congrArg (fun d => fiberSum d _ k) (funext hd)
  · constructor
    · rintro ⟨col, h1, h2⟩
      refine ⟨fun r => col (eR.symm r), fun z hk => ?_, fun x hk => ?_⟩
      · obtain ⟨z, rfl⟩ := eZ.surjective z
        rw [← hseam, e.apply_eq_iff_eq] at hk
        simpa only [← hside, eR.symm_apply_apply] using h1 z hk
      · rw [← hcomp, e.apply_eq_iff_eq] at hk
        simpa only [← hat, eR.symm_apply_apply] using h2 x hk
    · rintro ⟨col, h1, h2⟩
      refine ⟨fun r => col (eR r), fun z hk => ?_, fun x hk => ?_⟩
      · simpa only [hside] using h1 (eZ z) (by rw [← hseam, hk])
      · simpa only [hat] using h2 x (by rw [← hcomp, hk])

/-- Without seams every component is one region. -/
theorem compOf_bijective (Y : DisorientedSurface S T) [IsEmpty Y.Seam] :
    Function.Bijective Y.compOf :=
  ⟨fun _ _ h => congrArg (Quot.lift id fun _ _ ⟨z, _⟩ => isEmptyElim z) h, Quot.mk_surjective⟩

/-- Without seams a component has the Euler characteristic and the dots of its region. -/
theorem underlying_of_seamless (Y : DisorientedSurface S T) [IsEmpty Y.Seam] (r : Y.Region) :
    underlyingEuler Y (Y.compOf r) = Y.euler r ∧ Y.dotsOn (Y.compOf r) = Y.dots r := by
  classical
  have := Fintype.ofFinite Y.Region
  have : IsEmpty (EndMark S T) := ⟨fun m => isEmptyElim (Y.seamOf m)⟩
  constructor <;>
    simp [underlyingEuler, dotsOn, fiberSum, finsum_eq_sum_of_fintype,
      (compOf_bijective Y).1.eq_iff]

/-- **For oriented surfaces, those without seams, homeomorphism of disoriented surfaces is
homeomorphism of the underlying surfaces.** -/
theorem isHomeomorphic_iff_sameUnderlying {Y Y' : DisorientedSurface S T} [IsEmpty Y.Seam]
    [IsEmpty Y'.Seam] : Y.IsHomeomorphic Y' ↔ SameUnderlying Y Y' := by
  refine ⟨sameUnderlying_of_isHomeomorphic, ?_⟩
  rintro ⟨e, hc, he, hd, -⟩
  let eR : Y.Region ≃ Y'.Region := (Equiv.ofBijective _ (compOf_bijective Y)).trans
    (e.trans (Equiv.ofBijective _ (compOf_bijective Y')).symm)
  have hR : ∀ r, Y'.compOf (eR r) = e (Y.compOf r) := fun r =>
    (Equiv.ofBijective _ (compOf_bijective Y')).apply_symm_apply _
  refine ⟨Equiv.equivOfIsEmpty _ _, eR, fun m => isEmptyElim (Y.seamOf m), fun p => ?_,
    fun r => ?_, fun r => ?_⟩
  · apply (compOf_bijective Y').1
    rcases p with c | c | ⟨z, -⟩
    · exact (hR _).trans (hc (inl (inl c)))
    · exact (hR _).trans (hc (inl (inr c)))
    · exact isEmptyElim z
  · rw [← (underlying_of_seamless Y r).1, ← (underlying_of_seamless Y' (eR r)).1, hR, he]
  · rw [← (underlying_of_seamless Y r).2, ← (underlying_of_seamless Y' (eR r)).2, hR, hd]

/-- The oriented surface of a surface between circles without marks: its components, each one
region with the genus that it has when the seams are forgotten. -/
noncomputable def forgetSeams (Y : DisorientedSurface S T) [IsEmpty (EndMark S T)] :
    DisorientedSurface S T where
  Seam := PEmpty
  Region := Y.Component
  seamOf := isEmptyElim
  regionOf := Sum.elim (fun c => compAt Y (inl (inl c)))
    (Sum.elim (fun c => compAt Y (inl (inr c))) fun z => z.1.elim)
  regionOf_step p q h := by
    rcases h with ⟨x, -, -⟩ | ⟨x, -, -⟩
    · exact isEmptyElim (α := EndMark S T) (inl (inl x.1))
    · exact isEmptyElim (α := EndMark S T) (inr (inl x.1))
  euler k := fiberSum Y.euler Y.compOf k
  dots k := Y.dotsOn k
  seam_ends z := z.elim
  exists_genus k := by
    obtain ⟨g, hg⟩ := FurtherTheory.ClarkMorrisonWalker.exists_component_genus Y k
    refine ⟨g, ?_⟩
    rw [natCard_boundaryCurve_of_isEmpty, hg]
    refine congrArg (fun n : ℕ => (2 - 2 * (g : ℤ) - n : ℤ)) (Nat.card_congr ?_)
    exact
      { toFun := fun c => match c with
          | ⟨inl c, h⟩ => ⟨inl c, h⟩
          | ⟨inr c, h⟩ => ⟨inr (inl c), h⟩
        invFun := fun p => match p with
          | ⟨inl c, h⟩ => ⟨inl c, h⟩
          | ⟨inr (inl c), h⟩ => ⟨inr c, h⟩
          | ⟨inr (inr z), _⟩ => z.1.elim
        left_inv := by rintro ⟨c | c, h⟩ <;> rfl
        right_inv := by
          rintro ⟨c | c | ⟨z, -⟩, h⟩
          exacts [rfl, rfl, z.elim] }

/-- **Every surface coloured by its boundary has a homeomorphic oriented surface, and only one**:
if all seams are closed and one orientation of the surface agrees with those of all boundary
circles, just one surface without seams has, up to homeomorphism, the same underlying surface. -/
theorem existsUnique_oriented (Y : DisorientedSurface S T) [IsEmpty (EndMark S T)]
    (col : Y.Colouring) (hlow : ∀ c, col.1 (Y.regionOf (inl c)) = true)
    (hup : ∀ c, col.1 (Y.regionOf (inr (inl c))) = true) :
    SameUnderlying Y (forgetSeams Y) ∧ IsEmpty (forgetSeams Y).Seam ∧
      ∀ O : DisorientedSurface S T, IsEmpty O.Seam → SameUnderlying Y O →
        O.IsHomeomorphic (forgetSeams Y) := by
  have : IsEmpty (forgetSeams Y).Seam := inferInstanceAs (IsEmpty PEmpty)
  have hcol : ∀ x, col.1 (Y.regionOf (pieceAt Y.seamOf x)) = true := by
    rintro ((c | c) | ⟨m, -⟩)
    exacts [hlow c, hup c, isEmptyElim m]
  have key : SameUnderlying Y (forgetSeams Y) := by
    let e : Y.Component ≃ (forgetSeams Y).Component :=
      Equiv.ofBijective _ (compOf_bijective (forgetSeams Y))
    refine ⟨e, ?_, fun k => ?_, fun k => (underlying_of_seamless (forgetSeams Y) k).2,
      fun k a => ?_⟩
    · rintro ((c | c) | ⟨m, -⟩)
      exacts [rfl, rfl, isEmptyElim m]
    · refine (underlying_of_seamless (forgetSeams Y) k).1.trans ?_
      simp [underlyingEuler, forgetSeams]
    · constructor
      · rintro ⟨c, h1, h2⟩
        classical
        let F : Y.Component → Bool := Quot.lift
          (fun r => if Y.compOf r = k then c r == col.1 r else false) (by
            rintro _ _ ⟨z, rfl, rfl⟩
            simp only [Y.compOf_side]
            split_ifs with hk
            · rw [h1 z hk, col.2 z]
              cases c (Y.regionOf (inr (inr (z, true)))) <;>
                cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> rfl
            · rfl)
        refine ⟨fun _ => F k, fun z => isEmptyElim z, fun x hx => ?_⟩
        have hxk : compAt Y x = k := by
          apply e.injective
          rw [← hx]
          rcases x with (u | u) | ⟨m, -⟩
          exacts [rfl, rfl, isEmptyElim m]
        have h3 : F k = (c (Y.regionOf (pieceAt Y.seamOf x)) ==
            col.1 (Y.regionOf (pieceAt Y.seamOf x))) := by
          exact (congrArg F hxk).symm.trans (if_pos hxk)
        show F k = a x
        rw [h3, h2 x hxk, hcol]
        cases a x <;> rfl
      · rintro ⟨c, -, h2⟩
        refine ⟨fun r => col.1 r == c k, fun z _ => ?_, fun x hx => ?_⟩
        · show (col.1 _ == c k) = !(col.1 _ == c k)
          rw [col.2 z]
          cases col.1 (Y.regionOf (inr (inr (z, true)))) <;> cases c k <;> rfl
        · have hreg : (forgetSeams Y).regionOf (pieceAt (forgetSeams Y).seamOf x) = k := by
            rcases x with (u | u) | ⟨m, -⟩
            exacts [hx, hx, isEmptyElim m]
          have := h2 x (congrArg (forgetSeams Y).compOf hreg)
          rw [hreg] at this
          show (col.1 (Y.regionOf (pieceAt Y.seamOf x)) == c k) = a x
          rw [hcol, this]
          cases a x <;> rfl
  exact ⟨key, inferInstance, fun O _ hO =>
    isHomeomorphic_iff_sameUnderlying.2 (hO.symm.trans key)⟩

/-- **A coloured surface is a multiple of its oriented surface**: at `ω = i` a connected surface
between oriented circles whose colours are those of the circles is a power of `i` times the surface
that forgetting the seams leaves. -/
theorem ofSurface_eq_pow_smul_forgetSeams [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
    [IsEmpty T.Sink] (Y : DisorientedSurface S T)
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring)
    (hlow : ∀ c, col.1 (Y.regionOf (inl c)) = true)
    (hup : ∀ c, col.1 (Y.regionOf (inr (inl c))) = true) :
    ∃ k : ℕ, (DisCob.ofSurface Y : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) =
      (gaussianI : GaussianInt) ^ k • DisCob.ofSurface (forgetSeams Y) := by
  obtain ⟨⟨e, -, -, -, -⟩, -⟩ := existsUnique_oriented Y col hlow hup
  have := e.symm.subsingleton
  have : Nonempty (forgetSeams Y).Component := ‹Nonempty Y.Component›.map e
  refine DisCob.exists_ofSurface_eq_pow_smul_of_boundary Y (forgetSeams Y) col
    ⟨fun _ => true, fun z => z.elim⟩ hlow hup ?_ ?_
  · rw [DisorientedSurface.eulerChar, DisorientedSurface.eulerChar, natCard_entry,
      ← finsum_fiberSum Y.euler Y.compOf]
    rfl
  · rw [← finsum_fiberSum Y.dots Y.compOf]
    rfl

/-- The underlying surface is orientable just if the regions can be coloured by two signs opposite
across every seam. -/
theorem nonempty_colouring_iff (Y : DisorientedSurface S T) :
    Nonempty Y.Colouring ↔ ∀ k, ∃ a, OrientsAs Y k a := by
  constructor
  · rintro ⟨col⟩ k
    exact ⟨fun x => col.1 (Y.regionOf (pieceAt Y.seamOf x)), col.1, fun z _ => col.2 z,
      fun _ _ => rfl⟩
  · intro h
    choose a col h1 _ using h
    refine ⟨⟨fun r => col (Y.compOf r) r, fun z => ?_⟩⟩
    show col (Y.compOf _) _ = !col (Y.compOf _) _
    rw [Y.compOf_side, Y.compOf_side]
    exact h1 _ z rfl

/-- Orientability belongs to the underlying surface. -/
theorem SameUnderlying.orientable_iff {Y Y' : DisorientedSurface S T}
    (h : SameUnderlying Y Y') : Nonempty Y.Colouring ↔ Nonempty Y'.Colouring := by
  obtain ⟨e, -, -, -, ho⟩ := h
  rw [nonempty_colouring_iff, nonempty_colouring_iff]
  refine ⟨fun H k => ?_, fun H k => (H (e k)).imp fun a => (ho k a).2⟩
  obtain ⟨a, ha⟩ := H (e.symm k)
  exact ⟨a, by simpa using (ho _ a).1 ha⟩

/-- **Closed orientable disoriented surfaces are the disorientations of closed oriented surfaces**:
the regions can be coloured just if some surface without seams has the same underlying surface. -/
theorem nonempty_colouring_iff_oriented
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    Nonempty Y.Colouring ↔ ∃ O : DisorientedSurface DisorientedSmoothing.empty
      DisorientedSmoothing.empty, IsEmpty O.Seam ∧ SameUnderlying Y O := by
  constructor
  · rintro ⟨col⟩
    exact ⟨forgetSeams Y, inferInstanceAs (IsEmpty PEmpty),
      (existsUnique_oriented Y col (fun c => c.elim) fun c => c.elim).1⟩
  · rintro ⟨O, hO, h⟩
    exact h.orientable_iff.2 ⟨⟨fun _ => true, fun z => isEmptyElim z⟩⟩

/-- A closed connected orientable disoriented surface without dots has the underlying surface of
just one of the oriented surfaces of genus `g`. -/
theorem sameUnderlying_closedSurface
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring)
    (hd : ∀ r, Y.dots r = 0) :
    ∃ g : ℕ, Y.eulerChar = 2 - 2 * g ∧ SameUnderlying Y (closedSurface g) := by
  obtain ⟨k₀⟩ := ‹Nonempty Y.Component›
  let _ : Unique Y.Component := uniqueOfSubsingleton k₀
  obtain ⟨g, hg⟩ := FurtherTheory.ClarkMorrisonWalker.exists_component_genus Y k₀
  have : IsEmpty (DisorientedSmoothing.empty.Circle) := inferInstanceAs (IsEmpty PEmpty)
  rw [Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hg
  refine ⟨g, ?_, (existsUnique_oriented Y col (fun c => c.elim) fun c => c.elim).1.trans
    (sameUnderlying_of_isHomeomorphic ?_)⟩
  · rw [DisorientedSurface.eulerChar, natCard_entry, ← finsum_fiberSum Y.euler Y.compOf,
      finsum_unique, Subsingleton.elim default k₀, hg]
    simp [DisorientedSmoothing.empty, DisorientedSmoothing.ofCircles]
  · refine ⟨Equiv.refl _, Equiv.ofUnique Y.Component Unit, fun m => isEmptyElim m,
      fun _ => rfl, fun k => ?_, fun k => ?_⟩
    · exact (hg.symm.trans (congrArg (fiberSum Y.euler Y.compOf)
        (Subsingleton.elim (α := Y.Component) k₀ k)))
    · show 0 = fiberSum Y.dots Y.compOf k
      simp [funext hd, fiberSum]

/-- The seamed sphere is connected. -/
theorem subsingleton_component_seamedSphere : Subsingleton seamedSphere.Component := by
  refine ⟨fun p q => ?_⟩
  have h : ∀ r, seamedSphere.compOf r = seamedSphere.compOf true := fun r : Bool => by
    cases r
    · exact (Quot.sound ⟨(), rfl, rfl⟩).symm
    · rfl
  induction p using Quot.ind with | _ r => ?_
  induction q using Quot.ind with | _ r' => exact (h r).trans (h r').symm

/-- **Disorientations of one surface**: the seamed sphere and the sphere without seam have one
underlying surface, without being homeomorphic as disoriented surfaces. -/
theorem seamedSphere_sameUnderlying :
    SameUnderlying seamedSphere (closedSurface 0) ∧
      ¬ seamedSphere.IsHomeomorphic (closedSurface 0) := by
  have := subsingleton_component_seamedSphere
  have : Nonempty seamedSphere.Component := ⟨seamedSphere.compOf true⟩
  obtain ⟨g, hg, h⟩ := sameUnderlying_closedSurface seamedSphere
    ⟨fun r : Bool => r, fun _ => rfl⟩ fun _ => rfl
  rw [eulerChar_seamedSphere] at hg
  obtain rfl : g = 0 := by omega
  exact ⟨h, not_isHomeomorphic_seam⟩

/-- A handle on either side of the seam gives one underlying torus. -/
theorem handleSide_sameUnderlying (side : Bool) :
    SameUnderlying (handleSide side) (closedSurface 1) := by
  have : Subsingleton (handleSide side).Component := subsingleton_component_seamedSphere
  have : Nonempty (handleSide side).Component := ⟨(handleSide side).compOf true⟩
  obtain ⟨g, hg, h⟩ := sameUnderlying_closedSurface (handleSide side)
    ⟨fun r : Bool => r, fun _ => rfl⟩ fun _ => rfl
  rw [DisorientedSurface.eulerChar, natCard_entry] at hg
  have : ∑ᶠ r : Bool, (if r = side then (-1 : ℤ) else 1) = 0 := by
    cases side <;> simp [finsum_eq_sum_of_fintype]
  replace hg : (∑ᶠ r : Bool, (if r = side then (-1 : ℤ) else 1)) -
      ((Nat.card PEmpty.{1} + Nat.card PEmpty.{1} : ℕ) : ℤ) = 2 - 2 * g := hg
  rw [this] at hg
  simp at hg
  obtain rfl : g = 1 := by omega
  exact h

/-- The two disorientations of one torus differ as disoriented surfaces only. -/
theorem handleSide_pair :
    SameUnderlying (handleSide true) (handleSide false) ∧
      ¬ (handleSide true).IsHomeomorphic (handleSide false) :=
  ⟨(handleSide_sameUnderlying true).trans (handleSide_sameUnderlying false).symm,
    not_isHomeomorphic_handle_side.2⟩

/-- **A Klein bottle is no orientable surface**: none with the same underlying surface can be
coloured, so it is no disorientation of the torus, though the Euler characteristics agree. -/
theorem kleinBottle_not_sameUnderlying :
    IsEmpty kleinBottle.Colouring ∧ kleinBottle.eulerChar = (closedSurface 1).eulerChar ∧
      ∀ Y, Nonempty Y.Colouring → ¬ SameUnderlying kleinBottle Y := by
  have h : IsEmpty kleinBottle.Colouring := ⟨fun col => kleinBottle_spec.2.2 ⟨col.1, col.2⟩⟩
  exact ⟨h, kleinBottle_spec.1.trans eulerChar_closedSurface.2.symm,
    fun Y hY hk => not_isEmpty_of_nonempty kleinBottle.Colouring
      (h := hk.orientable_iff.2 hY) h⟩

/-- A Möbius band is no orientable surface: one region is on both sides of its seam. -/
theorem isEmpty_colouring_moebiusBand : IsEmpty moebiusBand.Colouring :=
  ⟨fun col => by
    have h : col.1 () = !col.1 () := col.2 ()
    cases hc : col.1 () <;> simp [hc] at h⟩

/-- The tube without seam from nothing to two circles. -/
noncomputable def tubeUp :
    DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles Bool) :=
  have : IsEmpty (EndMark DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles Bool)) :=
    inferInstanceAs (IsEmpty ((PEmpty ⊕ PEmpty) ⊕ (PEmpty ⊕ PEmpty)))
  Handle.connected _ _ 0 0

/-- **The boundary is fixed on the underlying surface**: the tube with a seam and the one without
are connected annuli that induce different pairs of directions on their two circles. -/
theorem seamedTube_not_sameUnderlying :
    Nonempty seamedTube.Colouring ∧ ¬ SameUnderlying seamedTube tubeUp := by
  refine ⟨⟨⟨fun r : Bool => r, fun _ => rfl⟩⟩, ?_⟩
  rintro ⟨e, -, -, -, ho⟩
  obtain ⟨col, h1, h2⟩ :=
    (ho (seamedTube.compOf true) fun _ => true).2 ⟨fun _ => true, fun z => z.elim, fun _ _ => rfl⟩
  have hs : col false = !col true := h1 () rfl
  have hc : ∀ b : Bool, col b = true := fun b => h2 (inl (inr b)) (by
    cases b
    · exact (Quot.sound ⟨(), rfl, rfl⟩).symm
    · rfl)
  rw [hc, hc] at hs
  exact Bool.noConfusion hs

/-- **Surfaces coloured alike where they meet glue to orientable ones**: in particular no closed
surface glued from them is non-orientable, and each has even Euler characteristic. -/
theorem nonempty_colouring_comp (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    {a : S.Circle ⊕ S.Mark × Bool → Bool} {b : T.Circle ⊕ T.Mark × Bool → Bool}
    {c : U.Circle ⊕ U.Mark × Bool → Bool} (hf : f.IsColouredBy a b) (hg : g.IsColouredBy b c) :
    Nonempty (f.comp g).Colouring :=
  ⟨(hf.comp hg).choose⟩

/-- The seamed tube and the tube without seam are orientable, but no colours of the circles
between them fit both: only so can they glue to a Klein bottle. -/
theorem tubes_not_coloured_alike :
    ¬ ∃ a b c, seamedTube.IsColouredBy a b ∧ LocalPicture.tube.IsColouredBy b c := by
  rintro ⟨a, b, c, ⟨col, -, hb, -⟩, col', ⟨hb', -⟩, -⟩
  have hs : col.1 (false : Bool) = !col.1 (true : Bool) := col.2 ()
  have h : ∀ i : Bool, col.1 i = col'.1 () := fun i => (hb i).trans (hb' i).symm
  rw [h, h] at hs
  cases hc : col'.1 () <;> simp [hc] at hs

/-- The product of a smoothing is orientable by any colours that are opposite at each mark and
constant along each interval. -/
theorem product_isColouredBy (a : S.Circle ⊕ S.Mark × Bool → Bool)
    (hm : ∀ m, a (inr (m, false)) = !a (inr (m, true)))
    (hi : ∀ x : S.Source × Bool,
      a (inr (inl x.1, x.2)) = a (inr (inr (S.interval x).1, (S.interval x).2))) :
    (product S).IsColouredBy a a := by
  let col : S.Circle ⊕ S.Source × Bool → Bool :=
    Sum.elim (fun c => a (inl c)) fun x => a (inr (inl x.1, x.2))
  have key : ∀ m i, col (productRegionOf S (inr (inr (m, i)))) = a (inr (m, i)) := by
    rintro (s | t) i
    · rfl
    · show a (inr (inl (S.interval.symm (t, i)).1, (S.interval.symm (t, i)).2)) = _
      rw [hi, Equiv.apply_symm_apply]
  refine ⟨⟨col, fun z => ?_⟩, ⟨fun _ => rfl, ?_⟩, fun _ => rfl, ?_⟩
  · exact (key z false).trans ((hm z).trans (congrArg (!·) (key z true).symm))
  · intro m i
    exact key m i
  · intro m i
    exact key m i

/-- **Lemma 2.1 (1)**: no multiple but zero of a connected orientable surface with a boundary circle
vanishes before genus three is evaluated. -/
theorem smul_mem_relations_iff [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Source]
    [IsEmpty T.Sink] (Y : DisorientedSurface S T) [Subsingleton Y.Component] [Nonempty Y.Component]
    [Nonempty (S.Circle ⊕ T.Circle)] (col : Y.Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk Y) 1 :
        CategoryTheory.Free.of GaussianInt S ⟶ CategoryTheory.Free.of GaussianInt T) ∈
      relationSpan (FurtherTheory.UnevaluatedGenusThree.relations GaussianInt gaussianI) _ _ ↔
        c = 0 :=
  FurtherTheory.UnevaluatedGenusThree.smul_single_mem_iff Y col c

/-- **Lemma 2.1 (2), (3)**: a closed connected orientable surface vanishes before genus three is
evaluated if its degree is no multiple of four, as for even genus without dots; else, as for odd
genus, no multiple of it but zero does. -/
theorem smul_closed_mem_relations_iff
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring) (c : GaussianInt) :
    c • (Finsupp.single (DisorientedCobordism.mk Y) 1 :
        CategoryTheory.Free.of GaussianInt DisorientedSmoothing.empty ⟶
          CategoryTheory.Free.of GaussianInt DisorientedSmoothing.empty) ∈
      relationSpan (FurtherTheory.UnevaluatedGenusThree.relations GaussianInt gaussianI) _ _ ↔
        c = 0 ∨ ¬(4 : ℤ) ∣ Y.degree :=
  FurtherTheory.UnevaluatedGenusThree.smul_single_closed_mem_iff_or col c

/-- **What is true of Lemma 2.1 (4)**: at `ω = i` a surface between oriented circles that is not
orientable is zero in the disoriented cobordism category, in particular every closed one. -/
theorem ofSurface_eq_zero_of_not_orientable [IsEmpty S.Source] [IsEmpty S.Sink]
    [IsEmpty T.Source] [IsEmpty T.Sink] (Y : DisorientedSurface S T) [IsEmpty Y.Colouring] :
    (DisCob.ofSurface Y : (DisCob.of S : DisCob GaussianInt gaussianI) ⟶ DisCob.of T) = 0 :=
  DisCob.ofSurface_eq_zero_of_isEmpty_colouring_of_circles Y

/-- **Two disorientations of one closed connected orientable surface agree up to a power of `ω`**
at `ω = i`. -/
theorem ofSurface_eq_pow_smul_of_sameUnderlying
    (Y Y' : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    [Subsingleton Y.Component] [Nonempty Y.Component] (col : Y.Colouring)
    (h : SameUnderlying Y Y') :
    ∃ k : ℕ, (DisCob.ofSurface Y :
      (DisCob.of DisorientedSmoothing.empty : DisCob GaussianInt gaussianI) ⟶ _) =
        (gaussianI : GaussianInt) ^ k • DisCob.ofSurface Y' := by
  obtain ⟨col'⟩ := h.orientable_iff.1 ⟨col⟩
  obtain ⟨e, -, he, hd, -⟩ := h
  have := e.symm.subsingleton
  have : Nonempty Y'.Component := ‹Nonempty Y.Component›.map e
  refine DisCob.exists_ofSurface_eq_pow_smul Y Y' col col' ?_ ?_
  · rw [DisorientedSurface.eulerChar, DisorientedSurface.eulerChar, natCard_entry,
      ← finsum_fiberSum Y.euler Y.compOf, ← finsum_fiberSum Y'.euler Y'.compOf,
      ← finsum_comp_equiv e]
    exact congrArg (· - _) (finsum_congr fun k => by
      simpa [underlyingEuler] using (he k).symm)
  · rw [← finsum_fiberSum Y.dots Y.compOf, ← finsum_fiberSum Y'.dots Y'.compOf,
      ← finsum_comp_equiv e]
    exact finsum_congr fun k => (hd k).symm

end underlying

end ClarkMorrisonWalker.SurfaceTest
