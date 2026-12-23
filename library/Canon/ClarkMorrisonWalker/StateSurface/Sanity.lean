/-
Tests for the surfaces between disoriented smoothings at states.
-/
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.Lemmas.ClarkMorrisonWalker.SaddleComposite
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Diagram.Witnesses.Standard
import Canon.ClarkMorrisonWalker.StateSmoothing.Sanity
import Canon.BarNatan.OrientedTangle
import Canon.Lemmas.ClarkMorrisonWalker.DotSides
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActColour
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.CircleFlux
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ColouredNonzero
import Mathlib.Tactic

/-!
# Tests for the surfaces between states

The saddle between equal states is the product of the smoothing with the interval, for every
diagram and state.  At an edge of the cube it has Euler characteristic `-1`, vertical seams over
the crossings that stay disoriented and an arc at the changed one, and two saddles round a square
glue to one surface whichever comes first.  Both sides of every seam lie on differently coloured
regions, so the regions can be oriented against each other along all seams at once.  On the curl
and on its mirror image, whose saddle starts at the marks, the regions are computed, as are the
surfaces on the circles of the curl with no join and with all points joined.  For every oriented
diagram a seam across the band of each crossing, with no join, gives Seifert's surface of discs
and bands: one disc for each Seifert circle and Euler characteristic circles less crossings.

Every seam is an arc.  On the surfaces drawn in the source, those of the saddles, the Morse moves,
the first two Reidemeister moves inside any diagram and the relabellings, the two sides of every
seam are two regions oriented against each other.  The curl shows that joins which break this
give the zero morphism once composed to circles at `ω = i`, whereas its saddles are not zero, as
in Lemma 2.1, and that the circles at the ends have disorientation number zero, as after Lemma 4.4.
-/

namespace ClarkMorrisonWalker.StateSurfaceTest

open Function Sum Diagram Diagram.PD

variable (D : PD) (o : D.Orientation) (s : D.State)

/-- The smoothing at the state. -/
abbrev Sm : DisorientedSmoothing := D.disorientedSmoothing o s

/-- The seams of the saddle between equal states are named by their marks. -/
def seamEquiv : PairingSeam (Sm D o s) (Sm D o s) ≃ (Sm D o s).Mark where
  toFun z := Sum.elim id id z.1
  invFun
    | .inl c => ⟨.inr (.inl c), rfl⟩
    | .inr c => ⟨.inl (.inr c), rfl⟩
  left_inv := by
    rintro ⟨(c | c) | (c | c), h⟩ <;>
      first
        | rfl
        | exact absurd h Bool.false_ne_true
  right_inv := by rintro (c | c) <;> rfl

theorem stateMate_saddleMate_self (m : (Sm D o s).Mark) :
    stateMate (D.saddleMate o s s) (.inl m) = .inr m ∧
      stateMate (D.saddleMate o s s) (.inr m) = .inl m := by
  obtain ⟨⟨⟨c, hc⟩, t⟩, rfl⟩ := (D.markEquiv o s).surjective m
  simp [stateMate, saddleMate, hc]

theorem seamEquiv_seamOf (m : EndMark (Sm D o s) (Sm D o s)) :
    seamEquiv D o s ((D.isSeamPairing_saddleMate o s s).seamOf m) = Sum.elim id id m := by
  rcases m with (c | c) | (c | c)
  · exact (congrArg (Sum.elim id id) (stateMate_saddleMate_self D o s (.inl c)).1 :)
  · rfl
  · rfl
  · exact (congrArg (Sum.elim id id) (stateMate_saddleMate_self D o s (.inr c)).2 :)

/-- The pieces of the boundary of the regions of the saddle and of the product. -/
def pieceEquiv :
    BoundaryPiece (Sm D o s) (Sm D o s) (PairingSeam (Sm D o s) (Sm D o s)) ≃
      BoundaryPiece (Sm D o s) (Sm D o s) (Sm D o s).Mark :=
  (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr ((seamEquiv D o s).prodCongr (Equiv.refl _)))

theorem pieceEquiv_sidePiece (m : EndMark (Sm D o s) (Sm D o s)) (b : Bool) :
    pieceEquiv D o s (sidePiece (D.isSeamPairing_saddleMate o s s).seamOf m b) =
      sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b := by
  simp [pieceEquiv, sidePiece, seamEquiv_seamOf, DisorientedSurface.product]

theorem intervalStep_iff
    (p q : BoundaryPiece (Sm D o s) (Sm D o s) (PairingSeam (Sm D o s) (Sm D o s))) :
    IntervalStep (D.isSeamPairing_saddleMate o s s).seamOf p q ↔
      IntervalStep (DisorientedSurface.product (Sm D o s)).seamOf (pieceEquiv D o s p)
        (pieceEquiv D o s q) := by
  have e : ∀ p m b, p = sidePiece (D.isSeamPairing_saddleMate o s s).seamOf m b ↔
      pieceEquiv D o s p = sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b := fun p m b =>
    (pieceEquiv D o s).injective.eq_iff.symm.trans
      (Iff.of_eq (congrArg (pieceEquiv D o s p = ·) (pieceEquiv_sidePiece D o s m b)))
  unfold IntervalStep
  simp only [e]
  rfl

/-- The region of the product at a piece of the boundary of the saddle. -/
noncomputable def toProduct : (D.saddleSurface o s s).Region → Piece (Sm D o s) :=
  Quot.lift (fun p => productRegionOf (Sm D o s) (pieceEquiv D o s p)) (by
    rintro p q (h | ⟨a, b, ⟨u, v, ⟨x, rfl, rfl⟩, ha, hb⟩, rfl, rfl⟩)
    · exact (DisorientedSurface.product (Sm D o s)).regionOf_step _ _ ((intervalStep_iff D o s p q).1 h)
    · cases ha with
      | inl ha =>
        cases hb with
        | inr hb =>
          obtain rfl := liesOn_unique ha hb
          rename_i a
          rcases a with c | y
          · rfl
          · simp only [endPiece, pieceEquiv_sidePiece]
            rfl)

/-- Every piece at the target is on one region with the same piece at the source. -/
theorem mk_endPiece (a : Piece (Sm D o s)) :
    (Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inr a)) :
        (D.saddleSurface o s s).Region) =
      Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inl a)) := by
  obtain ⟨p, hp⟩ := exists_liesOn_piece a
  exact (Quot.sound (.inr ⟨_, _, ⟨_, _, ⟨p, rfl, rfl⟩,
    .inl hp, .inr hp⟩, rfl, rfl⟩)).symm

/-- The regions of the saddle between equal states are the pieces of the smoothing. -/
noncomputable def regionEquiv : (D.saddleSurface o s s).Region ≃ Piece (Sm D o s) where
  toFun := toProduct D o s
  invFun a := Quot.mk _ (endPiece (D.isSeamPairing_saddleMate o s s).seamOf (.inl a))
  left_inv := by
    refine Quot.ind ?_
    rintro (c | c | ⟨z, b⟩)
    · rfl
    · exact (mk_endPiece D o s (.inl c)).symm
    · obtain ⟨z, rfl⟩ : ∃ m, (D.isSeamPairing_saddleMate o s s).seamOf m = z :=
        ⟨z.1, ((D.isSeamPairing_saddleMate o s s).seamOf_eq_iff _ z).2 (.inl rfl)⟩
      show _ = (Quot.mk _ (sidePiece _ z b) : (D.saddleSurface o s s).Region)
      have hT : ∀ m, toProduct D o s (Quot.mk _ (sidePiece
          (D.isSeamPairing_saddleMate o s s).seamOf m b)) = productRegionOf (Sm D o s)
            (sidePiece (DisorientedSurface.product (Sm D o s)).seamOf m b) :=
        fun m => congrArg (productRegionOf (Sm D o s)) (pieceEquiv_sidePiece D o s m b)
      show Quot.mk _ (endPiece _ (.inl (toProduct D o s (Quot.mk _ (sidePiece _ z b))))) = _
      rw [hT]
      rcases z with (c | t) | (c | t)
      · rfl
      · exact Quot.sound (.inl (.inl ⟨(Sm D o s).interval.symm (t, b), rfl, by simp⟩))
      · exact (mk_endPiece D o s (.inr (c, b))).symm
      · exact ((mk_endPiece D o s (.inr ((Sm D o s).interval.symm (t, b)))).symm).trans
          (Quot.sound (.inl (.inr ⟨(Sm D o s).interval.symm (t, b), rfl, by simp⟩)))
  right_inv a := by
    rcases a with c | y
    · rfl
    · show productRegionOf (Sm D o s) (pieceEquiv D o s (sidePiece _ _ _)) = _
      rw [pieceEquiv_sidePiece]
      rfl

/-- The saddle between equal states is the product with the interval. -/
theorem saddleSurface_self :
    (D.saddleSurface o s s).IsHomeomorphic (DisorientedSurface.product (Sm D o s)) := by
  refine ⟨seamEquiv D o s, regionEquiv D o s, seamEquiv_seamOf D o s, fun p => ?_, fun r => ?_,
    fun _ => rfl⟩
  · rcases p with c | c | ⟨z, b⟩ <;> rfl
  · obtain ⟨g, hg⟩ := (DisorientedSurface.product (Sm D o s)).exists_genus
      (regionEquiv D o s r)
    have hcard : Nat.card ((D.saddleSurface o s s).BoundaryCurve r) =
        Nat.card ((DisorientedSurface.product (Sm D o s)).BoundaryCurve (regionEquiv D o s r)) := by
      refine Nat.card_congr (Quot.congr
        ((pieceEquiv D o s).subtypeEquiv fun p => ?_) fun p q => intervalStep_iff D o s p.1 q.1)
      refine ⟨fun h => h ▸ rfl, fun h => (regionEquiv D o s).injective ?_⟩
      exact h
    have hg0 : (g : ℤ) = 0 := by
      rcases h : regionEquiv D o s r with c | x
      · have := natCard_boundaryCurve_annulus (Sm D o s) c
        rw [h] at hg
        simp only [DisorientedSurface.product] at hg
        rw [this] at hg
        simp only [Sum.elim_inl] at hg
        omega
      · have := natCard_boundaryCurve_strip (Sm D o s) x
        rw [h] at hg
        simp only [DisorientedSurface.product] at hg
        rw [this] at hg
        simp only [Sum.elim_inr] at hg
        omega
    rw [hg0] at hg
    show (DisorientedSurface.product (Sm D o s)).euler _ =
      2 - (Nat.card ((D.saddleSurface o s s).BoundaryCurve r) : ℤ)
    rw [hcard]
    simp only [DisorientedSurface.product, mul_zero, sub_zero] at hg
    exact hg

open Diagram.StateSmoothingTest

/-- The oriented state of the curl. -/
abbrev curlA : curl.State := fun _ => false

/-- The state of the curl against the orientation. -/
abbrev curlB : curl.State := fun _ => true

/-- The saddle of the curl. -/
noncomputable abbrev curlSaddle :
    DisorientedSurface (curl.disorientedSmoothing curlOut curlA)
      (curl.disorientedSmoothing curlOut curlB) :=
  curl.saddleSurface curlOut curlA curlB

theorem not_disorientedA : ∀ c, ¬ curl.IsDisorientedAt curlOut curlA c := by decide +kernel

theorem disorientedB : ∀ c, curl.IsDisorientedAt curlOut curlB c := by decide +kernel

instance : IsEmpty (curl.UnmarkedCircle curlOut curlB) := by
  rw [← Fintype.card_eq_zero_iff]
  decide +kernel

instance : IsEmpty {c // curl.IsDisorientedAt curlOut curlA c} :=
  ⟨fun c => not_disorientedA c.1 c.2⟩

/-- The circle through a dart of the oriented state of the curl is told by whether the interval
through it is on the fringed side. -/
theorem curl_side (d : curl.Dart) (x : {c // curl.IsDisorientedAt curlOut curlB c} × Bool)
    (h : curl.LiesOnPiece curlOut curlB (.inl d) (.inr x)) :
    decide (curl.dartCircle curlA d = curl.dartCircle curlA ((0 : Fin 1), 1)) = x.2 := by
  have hb : ∀ (hc : curl.IsDisorientedAt curlOut curlB (0 : Fin 1)) (d : curl.Dart),
      ∃ b, decide (curl.dartCircle curlA d = curl.dartCircle curlA ((0 : Fin 1), 1)) = b ∧
        (d = (curl.markDart curlOut curlB ((⟨(0 : Fin 1), hc⟩, false), b)).1 ∨
          d = (curl.markDart curlOut curlB ((⟨(0 : Fin 1), hc⟩, true), b)).1) := by
    decide +kernel
  obtain ⟨b, hb, hd⟩ := hb (disorientedB 0) d
  have hlie : curl.LiesOnPiece curlOut curlB (.inl d) (.inr (⟨0, disorientedB 0⟩, b)) := by
    rcases hd with rfl | rfl
    · exact .refl _
    · have hf : ∀ (hc : curl.IsDisorientedAt curlOut curlB (0 : Fin 1)) (b : Bool),
          curl.farSide curlOut curlB ((⟨(0 : Fin 1), hc⟩, false), b) =
            ((⟨(0 : Fin 1), hc⟩, true), b) := by
        decide +kernel
      have := eqvGen_farSide (s := curlB) (o := curlOut) ((⟨0, disorientedB 0⟩, false), b)
      rwa [hf] at this
  rw [hb, Sum.inr.inj (liesOn_unique h hlie)]

/-- Which of the two regions of the saddle a piece of their boundary is on. -/
noncomputable def curlSide :
    BoundaryPiece (curl.disorientedSmoothing curlOut curlA)
      (curl.disorientedSmoothing curlOut curlB) curlSaddle.Seam → Bool
  | .inl C => decide (C.1 = curl.dartCircle curlA ((0 : Fin 1), 1))
  | .inr (.inl C) => isEmptyElim (α := curl.UnmarkedCircle curlOut curlB) C
  | .inr (.inr (_, b)) => b

theorem curlSide_intervalStep {p q} (h : IntervalStep curlSaddle.seamOf p q) :
    curlSide p = curlSide q := by
  rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
  · exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) x.1
  · have hi : ∀ (x : {c // curl.IsDisorientedAt curlOut curlB c} × Bool),
        (curl.stateInterval curlOut curlB x).2 = x.2 := by
      decide +kernel
    exact (hi x).symm

/-- The region of a piece of the boundary. -/
noncomputable def curlRegion : curlSaddle.Region → Bool :=
  Quot.lift curlSide (by
    rintro p q (h | ⟨a, b, ⟨u, v, ⟨x, rfl, rfl⟩, ha, hb⟩, rfl, rfl⟩)
    · exact curlSide_intervalStep h
    · cases ha with
      | inl ha =>
        cases hb with
        | inr hb =>
          rename_i a b
          rcases x with d | l
          · rcases a with C | y
            · rcases b with C' | y'
              · exact isEmptyElim (α := curl.UnmarkedCircle curlOut curlB) C'
              · show decide (C.1 = _) = y'.2
                rw [← (ha : curl.dartCircle curlA d = C.1)]
                exact curl_side d y' hb
            · exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) y.1
          · exact l.elim0)

/-- The saddle of the curl has two regions. -/
theorem curlRegion_bijective : Bijective curlRegion := by
  have hC : ∀ C : curl.UnmarkedCircle curlOut curlA,
      C.1 = curl.dartCircle curlA ((0 : Fin 1), 1) ∨
        C.1 = curl.dartCircle curlA ((0 : Fin 1), 2) := by
    decide +kernel
  have hne : curl.dartCircle curlA ((0 : Fin 1), 2) ≠ curl.dartCircle curlA ((0 : Fin 1), 1) := by
    decide +kernel
  have hd : ∀ (hc : curl.IsDisorientedAt curlOut curlB (0 : Fin 1)),
      (curl.markDart curlOut curlB ((⟨(0 : Fin 1), hc⟩, false), true)).1 = ((0 : Fin 1), 1) ∧
      (curl.markDart curlOut curlB ((⟨(0 : Fin 1), hc⟩, false), false)).1 =
        ((0 : Fin 1), 2) := by
    decide +kernel
  let side : Bool → curlSaddle.Region := fun b => Quot.mk _ (endPiece
    (curl.isSeamPairing_saddleMate curlOut curlA curlB).seamOf
      (.inr (.inr (⟨0, disorientedB 0⟩, b))))
  refine bijective_iff_has_inverse.2 ⟨side, Quot.ind ?_, fun b => rfl⟩
  rintro (C | C | ⟨z, b⟩)
  · refine (Quot.sound (.inr ⟨.inl (.inl C), .inr (.inr (⟨0, disorientedB 0⟩,
      decide (C.1 = curl.dartCircle curlA ((0 : Fin 1), 1)))), ?_, rfl, rfl⟩)).symm
    rcases hC C with h | h
    · refine ⟨_, _, ⟨.inl ((0 : Fin 1), 1), rfl, rfl⟩, .inl h.symm, .inr ?_⟩
      simp only [h, decide_true]
      show Relation.EqvGen _ _ _
      rw [(hd (disorientedB 0)).1]
      exact .refl _
    · refine ⟨_, _, ⟨.inl ((0 : Fin 1), 2), rfl, rfl⟩, .inl h.symm, .inr ?_⟩
      simp only [h, hne, decide_false]
      show Relation.EqvGen _ _ _
      rw [(hd (disorientedB 0)).2]
      exact .refl _
  · exact isEmptyElim (α := curl.UnmarkedCircle curlOut curlB) C
  · obtain ⟨(c | c) | (⟨c, hc⟩ | c), h⟩ := z
    all_goals first
      | exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) c
      | exact absurd h Bool.false_ne_true
      | (obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
         rfl)

/-- The saddle of the curl glues the circle through the dart `1` to the side of the seam into
which the fringe points, and the other circle to the other side. -/
theorem curl_saddle_side (C : curl.UnmarkedCircle curlOut curlA) (z : curlSaddle.Seam) :
    curlSaddle.regionOf (.inl C) = curlSaddle.regionOf
      (.inr (.inr (z, decide (C.1 = curl.dartCircle curlA ((0 : Fin 1), 1))))) :=
  curlRegion_bijective.1 rfl

/-- Each region of the saddle of the curl is an annulus. -/
theorem curl_euler (r : curlSaddle.Region) : curlSaddle.euler r = 0 := by
  show (2 : ℤ) - (Nat.card (curlSaddle.BoundaryCurve r) : ℤ) = 0
  suffices h : Nat.card (curlSaddle.BoundaryCurve r) = 2 by rw [h]; rfl
  let f : curlSaddle.BoundaryCurve r → Bool := Quot.lift (fun p => p.1.isLeft) fun p q h => by
    rcases h with ⟨x, -, -⟩ | ⟨x, hp, hq⟩
    · exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) x.1
    · simp [hp, hq, sidePiece]
  have hseam : ∀ z z' : curlSaddle.Seam, z = z' := by
    have : ∀ z : curlSaddle.Seam, z.1 = .inr (.inl ⟨(0 : Fin 1), disorientedB 0⟩) := by
      rintro ⟨(c | c) | (⟨c, hc⟩ | c), h⟩
      all_goals first
        | exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) c
        | exact absurd h Bool.false_ne_true
        | (obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
           rfl)
    exact fun z z' => Subtype.ext ((this z).trans (this z').symm)
  suffices hf : Bijective f by rw [Nat.card_eq_of_bijective f hf]; simp
  have hr : ∀ p, curlSaddle.regionOf p = r ↔ curlSide p = curlRegion r := fun p =>
    (curlRegion_bijective.1.eq_iff (a := curlSaddle.regionOf p) (b := r)).symm
  refine ⟨?_, fun b => ?_⟩
  · rintro ⟨⟨p, hp⟩⟩ ⟨⟨q, hq⟩⟩ h
    replace h : p.isLeft = q.isLeft := h
    have hs : curlSide p = curlSide q := ((hr p).1 hp).trans ((hr q).1 hq).symm
    refine congrArg (Quot.mk _) (Subtype.ext ?_)
    rcases p with C | C | ⟨z, i⟩
    · rcases q with C' | C' | ⟨z', i'⟩
      · have hC : ∀ C C' : curl.UnmarkedCircle curlOut curlA,
            decide (C.1 = curl.dartCircle curlA ((0 : Fin 1), 1)) =
              decide (C'.1 = curl.dartCircle curlA ((0 : Fin 1), 1)) → C = C' := by
          decide +kernel
        exact congrArg Sum.inl (hC C C' hs)
      · exact (IsEmpty.false (α := curl.UnmarkedCircle curlOut curlB) C').elim
      · exact absurd h.symm Bool.false_ne_true
    · exact (IsEmpty.false (α := curl.UnmarkedCircle curlOut curlB) C).elim
    · rcases q with C' | C' | ⟨z', i'⟩
      · exact absurd h Bool.false_ne_true
      · exact (IsEmpty.false (α := curl.UnmarkedCircle curlOut curlB) C').elim
      · obtain rfl := hseam z z'
        obtain rfl : i = i' := hs
        rfl
  · cases b
    · exact ⟨Quot.mk _ ⟨.inr (.inr (⟨.inr (.inl ⟨0, disorientedB 0⟩), rfl⟩,
        curlRegion r)),
        (hr _).2 rfl⟩, rfl⟩
    · have hC : ∀ b, ∃ C : curl.UnmarkedCircle curlOut curlA,
          decide (C.1 = curl.dartCircle curlA ((0 : Fin 1), 1)) = b := by
        decide +kernel
      obtain ⟨C, hC⟩ := hC (curlRegion r)
      exact ⟨Quot.mk _ ⟨.inl C, (hr _).2 hC⟩, rfl⟩

/-- The saddle of the curl, two annuli glued along an arc, has Euler characteristic `-1`. -/
theorem curl_eulerChar : curlSaddle.eulerChar = -1 := by
  have hentry : ∀ m : EndMark (curl.disorientedSmoothing curlOut curlA)
      (curl.disorientedSmoothing curlOut curlB), m.isEntry = true →
        m = .inr (.inl ⟨(0 : Fin 1), disorientedB 0⟩) := by
    rintro ((c | c) | (⟨c, hc⟩ | c)) h
    all_goals first
      | exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) c
      | exact absurd h Bool.false_ne_true
      | (obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
         rfl)
  have hcard : Nat.card {m : EndMark (curl.disorientedSmoothing curlOut curlA)
      (curl.disorientedSmoothing curlOut curlB) // m.isEntry = true} = 1 :=
    Nat.card_eq_one_iff_exists.2 ⟨⟨.inr (.inl ⟨0, disorientedB 0⟩), rfl⟩,
      fun m => Subtype.ext (hentry m.1 m.2)⟩
  rw [DisorientedSurface.eulerChar, finsum_eq_zero_of_forall_eq_zero curl_euler, hcard]
  rfl

/-- With the shifts of the two states the saddle of the curl has degree zero. -/
theorem curl_degree :
    curlSaddle.degree + (curl.stateShift curlOut curlB - curl.stateShift curlOut curlA) = 0 := by
  have h0 : ∀ r : curlSaddle.Region, (curlSaddle.dots r : ℤ) = 0 := fun _ => rfl
  have hs : curl.stateShift curlOut curlB - curl.stateShift curlOut curlA = 1 := by decide +kernel
  rw [DisorientedSurface.degree, curl_eulerChar, finsum_eq_zero_of_forall_eq_zero h0, hs]
  rfl

/-- Pieces through joined points lie on one region of the surface between two states. -/
theorem stateSurface_regionOf_eq_of_join {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate))
    (join : (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops) →
      (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops) → Prop)
    {p q : (D.Dart ⊕ Fin D.loops) ⊕ (D'.Dart ⊕ Fin D'.loops)}
    {a b : Piece (Sm D o s) ⊕ Piece (Sm D' o' s')} (hpq : join p q)
    (ha : Sum.LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') p a)
    (hb : Sum.LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s') q b) :
    (stateSurface h join).regionOf (endPiece h.seamOf a) =
      (stateSurface h join).regionOf (endPiece h.seamOf b) :=
  Quot.sound (.inr ⟨a, b, ⟨p, q, hpq, ha, hb⟩, rfl, rfl⟩)

/-- Without joins the surface between the oriented state of the curl and itself consists of four
discs, one on each circle. -/
theorem stateSurface_curl_discs :
    (stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlA)
      fun _ _ => False).eulerChar = 4 := by
  set Z := stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlA) fun _ _ => False
  have : IsEmpty Z.Seam := ⟨by
    rintro ⟨(c | c) | (c | c), -⟩ <;>
      exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) c⟩
  have hstep : ∀ p q, ¬ IntervalStep Z.seamOf p q := by
    rintro p q (⟨x, -, -⟩ | ⟨x, -, -⟩) <;>
      exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) x.1
  have hinj : Injective Z.regionOf := fun p q h =>
    congrArg (Quot.lift id fun p q h => absurd h (by
      rintro (h | ⟨_, _, ⟨_, _, h, -⟩, -⟩)
      · exact hstep p q h
      · exact h)) h
  have hdisc : ∀ r : Z.Region, Z.euler r = 1 := fun r => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep r
    show (2 : ℤ) - Nat.card (Z.BoundaryCurve (Z.regionOf p)) = 1
    have : Nat.card (Z.BoundaryCurve (Z.regionOf p)) = 1 := Nat.card_eq_one_iff_exists.2
      ⟨Quot.mk _ ⟨p, rfl⟩, Quot.ind fun q => congrArg (Quot.mk _) (Subtype.ext (hinj q.2))⟩
    rw [this]
    norm_num
  have hcard : Nat.card Z.Region = 4 := by
    rw [← Nat.card_eq_of_bijective Z.regionOf ⟨hinj, Quot.exists_rep⟩]
    have h2 : Nat.card (curl.UnmarkedCircle curlOut curlA) = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    rw [Nat.card_sum, Nat.card_sum]
    simp only [Nat.card_prod, Nat.card_of_isEmpty (α := Z.Seam), zero_mul, add_zero]
    rw [show Nat.card (Sm curl curlOut curlA).Circle = 2 from h2]
  have : Finite Z.Region := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype Z.Region := Fintype.ofFinite _
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype]
  simp [hdisc, ← Nat.card_eq_fintype_card, hcard]

/-- The saddle between two states takes one from the Euler characteristic for each crossing at
which they differ. -/
theorem eulerChar_saddleSurface (s u : D.State) :
    (D.saddleSurface o s u).eulerChar = -(Nat.card {c : D.Crossing // s c ≠ u c} : ℤ) := by
  classical
  let Y := D.saddleSurface o s u
  have := Fintype.ofFinite Y.Region
  have h2 : 2 * ∑ r, Y.euler r =
      Nat.card {d : D.Dart // D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1} := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => two_mul_euler_saddleSurface r,
      ← Nat.cast_sum]
    refine congrArg Nat.cast ?_
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun x => ⟨x.2.1, x.2.2.1⟩
        invFun := fun d => ⟨(D.saddleRegionEquiv o s u).symm (D.cutClass o _ (.inl d.1)),
          d.1, d.2, ((D.saddleRegionEquiv o s u).apply_symm_apply _).symm⟩
        left_inv := fun ⟨r, d, hd, e⟩ => Sigma.subtype_ext
          ((Equiv.symm_apply_eq _).2 e) rfl
        right_inv := fun _ => rfl }
  have h4 : Nat.card {d : D.Dart // D.IsDisorientedAt o s d.1 ∧ D.IsDisorientedAt o u d.1} =
      4 * Nat.card {c : D.Crossing // D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c} := by
    rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun c : D.Crossing => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o u c)),
      Nat.card_prod, show Nat.card (ZMod 4) = 4 from Nat.card_zmod 4, mul_comm]
  have key : ∀ a b x : Bool, ((if a ≠ x then 1 else 0) + if b ≠ x then 1 else 0 : ℤ) =
      2 * (if a ≠ x ∧ b ≠ x then 1 else 0) + if a ≠ b then 1 else 0 := by decide
  have hc := Finset.sum_congr rfl
    (fun c (_ : c ∈ Finset.univ) => key (s c) (u c) (D.orientedState o c))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at hc
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype, DisorientedSurface.natCard_entry]
  show ∑ r, Y.euler r - ((Nat.card {c // D.IsDisorientedAt o s c} +
    Nat.card {c // D.IsDisorientedAt o u c} : ℕ) : ℤ) = _
  rw [h4] at h2
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, IsDisorientedAt] at h2 ⊢
  push_cast at h2 ⊢
  linarith

/-- At every edge of the cube the saddle has Euler characteristic `-1`, be the changed crossing
positive or negative and whatever the other crossings are. -/
theorem eulerChar_saddleSurface_edge (c : D.Crossing) (hc : s c = false) :
    (D.saddleSurface o s (Function.update s c true)).eulerChar = -1 := by
  rw [eulerChar_saddleSurface, Nat.card_eq_one_iff_exists.2 ⟨⟨c, by simp [hc]⟩, fun d => ?_⟩]
  · norm_num
  · refine Subtype.ext (by_contra fun hne => ?_)
    exact d.2 (Function.update_of_ne hne _ _).symm

/-- The mark of a kind at a crossing that a state resolves in the disoriented way. -/
abbrev markAt {c : D.Crossing} (hc : D.IsDisorientedAt o s c) (k : Bool) : (Sm D o s).Mark :=
  D.markEquiv o s (⟨c, hc⟩, k)

/-- Over a crossing that both states resolve in the disoriented way each seam of the saddle is
vertical: it joins the mark of a kind at the source to the mark of that kind at the target. -/
theorem saddle_seamOf_vertical (t : D.State) {c : D.Crossing} (hs : D.IsDisorientedAt o s c)
    (ht : D.IsDisorientedAt o t c) (k : Bool) :
    (D.saddleSurface o s t).seamOf (.inl (markAt D o s hs k)) =
      (D.saddleSurface o s t).seamOf (.inr (markAt D o t ht k)) :=
  seamOf_vertical hs ht k

/-- Over a crossing that only one of the two states resolves in the disoriented way, be it the
source or the target, one arc joins the sink to the source of the crossing. -/
theorem saddle_seamOf_arc (t : D.State) (c : D.Crossing) :
    (∀ hs : D.IsDisorientedAt o s c, ¬ D.IsDisorientedAt o t c →
      (D.saddleSurface o s t).seamOf (.inl (markAt D o s hs true)) =
        (D.saddleSurface o s t).seamOf (.inl (markAt D o s hs false))) ∧
    ∀ ht : D.IsDisorientedAt o t c, ¬ D.IsDisorientedAt o s c →
      (D.saddleSurface o s t).seamOf (.inr (markAt D o t ht true)) =
        (D.saddleSurface o s t).seamOf (.inr (markAt D o t ht false)) :=
  ⟨fun hs ht => (seamOf_turn_left hs ht false).symm,
    fun ht hs => (seamOf_turn_right hs ht false).symm⟩

/-- Two saddles round a square glue to the same surface in either order, of Euler characteristic
`-2`. -/
theorem saddle_square (c d : D.Crossing) (hcd : c ≠ d) (hc : s c = false) (hd : s d = false) :
    let u := Function.update (Function.update s c true) d true
    (((D.saddleSurface o s (Function.update s c true)).comp
        (D.saddleSurface o (Function.update s c true) u)).IsHomeomorphic
      ((D.saddleSurface o s (Function.update s d true)).comp
        (D.saddleSurface o (Function.update s d true) u))) ∧
      ((D.saddleSurface o s (Function.update s c true)).comp
        (D.saddleSurface o (Function.update s c true) u)).eulerChar = -2 := by
  intro u
  have once : ∀ a b : D.Crossing, a ≠ b →
      u = Function.update (Function.update s a true) b true →
      D.ChangesOnce o s (Function.update s a true) u := by
    intro a b hab hu x
    rw [hu]
    unfold IsDisorientedAt
    by_cases hx : x = a
    · subst hx
      exact .inr (by rw [Function.update_of_ne hab])
    · exact .inl (by rw [Function.update_of_ne hx])
  refine ⟨(saddleSurface_comp_isHomeomorphic (once c d hcd rfl)).trans
    (saddleSurface_comp_isHomeomorphic
      (once d c hcd.symm (Function.update_comm hcd _ _ _))).symm, ?_⟩
  rw [DisorientedSurface.eulerChar_comp, eulerChar_saddleSurface_edge D o s c hc,
    eulerChar_saddleSurface_edge D o _ d (by rw [Function.update_of_ne hcd.symm, hd])]
  norm_num

/-- The regions of a saddle take two colours that differ on the two sides of every seam, so
orientations of the regions exist that are opposite along all seams at once and the surface
under the saddle is orientable: no region is on both sides of a seam. -/
theorem exists_colouring_saddleSurface (t : D.State) :
    ∃ f : (D.saddleSurface o s t).Region → Bool, ∀ z,
      f ((D.saddleSurface o s t).regionOf (.inr (.inr (z, true)))) ≠
        f ((D.saddleSurface o s t).regionOf (.inr (.inr (z, false)))) := by
  obtain ⟨χ, hface, hflip⟩ := D.isPlanar.exists_checkerboard
  have hrot : ∀ d, χ (D.rot d) = !χ d := fun d => by
    conv_lhs => rw [← D.edge_edge d]
    rw [hface, hflip]
  let g : D.Dart ⊕ Fin D.loops → Bool :=
    Sum.elim (fun d => xor (o.out d) (χ d)) fun _ => true
  have hpos : ∀ (c : D.Crossing) (k b : Bool), g (.inl (D.sideDart o c k b)) =
      xor (!b) (g (.inl (D.sideDart o c false true))) := by
    intro c
    have key : ∀ f x : ZMod 4 → Bool, (∀ i, f (i + 2) = !f i) → (∀ i, x (i + 1) = !x i) →
        ∀ i j, f j = true → f (j + 1) = true →
          xor (f i) (x i) = xor (!f (i + 1)) (xor (f j) (x j)) := by
      decide
    intro k b
    have h1 := D.out_sideDart o c k b
    have h2 := D.out_sideDart o c false true
    generalize D.sideDart o c k b = u, D.sideDart_fst o c k b = hu at h1 ⊢
    generalize D.sideDart o c false true = v, D.sideDart_fst o c false true = hv at h2 ⊢
    obtain ⟨cu, i⟩ := u
    obtain ⟨cv, j⟩ := v
    obtain rfl : cu = c := hu
    obtain rfl : cv = cu := hv
    have hk := key (fun i => o.out (cv, i)) (fun i => χ (cv, i)) (fun i => o.out_opp (cv, i))
      (fun i => hrot (cv, i)) i j h2.1 h2.2
    change o.out (cv, i) = _ ∧ o.out (cv, i + 1) = _ at h1
    rw [← h1.2]
    exact hk
  have hedge : ∀ d, g (.inl (D.edge d)) = g (.inl d) := fun d => by
    show xor (o.out (D.edge d)) (χ (D.edge d)) = xor (o.out d) (χ d)
    rw [o.out_edge, hflip]
    cases o.out d <;> cases χ d <;> rfl
  let colour : D.CutClass o (fun c => D.IsDisorientedAt o s c ∧ D.IsDisorientedAt o t c) → Bool :=
    fun C => g (surjInv cutClass_surjective C)
  have hcol : ∀ p, colour (D.cutClass o _ p) = g p := fun p => by
    refine apply_eq_of_cutClass_eq g hedge (fun c k b _ => ?_)
      (surjInv_eq cutClass_surjective _)
    rw [hpos c (!k) b, hpos c k b]
  refine ⟨fun r => colour (D.saddleRegionEquiv o s t r), fun z h => ?_⟩
  simp only [saddleRegionEquiv_regionOf] at h
  change colour (markClass z.1 true) = colour (markClass z.1 false) at h
  unfold markClass at h
  rw [hcol, hcol, hpos _ _ true, hpos _ _ false] at h
  revert h
  cases g (.inl (D.sideDart o (markKey z.1).1 false true)) <;> simp

/-- The boundary of a region is directed coherently: an interval of either end joins a mark at
which a seam enters to one at which a seam leaves, and every seam runs from an entry to an exit. -/
theorem boundary_coherent {S T : DisorientedSmoothing} {mate : EndMark S T → EndMark S T}
    (h : IsSeamPairing mate) (join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop) :
    (∀ x : S.Source × Bool, (EndMark.isEntry (T := T) (inl (inl x.1)) !=
        EndMark.isEntry (T := T) (inl (inr (S.interval x).1))) = true) ∧
    (∀ x : T.Source × Bool, (EndMark.isEntry (S := S) (inr (inl x.1)) !=
        EndMark.isEntry (S := S) (inr (inr (T.interval x).1))) = true) ∧
    ∀ m m' : EndMark S T, m ≠ m' →
      (DisorientedSurface.ofJoins h join).seamOf m = (DisorientedSurface.ofJoins h join).seamOf m' →
        (m.isEntry != m'.isEntry) = true := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun m m' hne hz => ?_⟩
  rcases (h.seamOf_eq_iff m _).1 rfl with e | e <;> rcases (h.seamOf_eq_iff m' _).1 rfl with e' | e'
  all_goals
    have hz' : (h.seamOf m).1 = (h.seamOf m').1 := congrArg Subtype.val hz
  · exact absurd (e.trans (hz'.trans e'.symm)) hne
  · rw [e', ← hz', ← e, h.2]
    cases m.isEntry <;> rfl
  · rw [e, hz', ← e', h.2]
    cases m'.isEntry <;> rfl
  · exact absurd (e.trans ((congrArg mate hz').trans e'.symm)) hne

/-- With all points joined the surface between the oriented state of the curl and itself is one
sphere with four holes. -/
theorem stateSurface_curl_sphere :
    (stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlA)
      fun _ _ => True).eulerChar = -2 := by
  set Z := stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlA) fun _ _ => True
  have : IsEmpty Z.Seam := ⟨by
    rintro ⟨(c | c) | (c | c), -⟩ <;>
      exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) c⟩
  have hstep : ∀ p q, ¬ IntervalStep Z.seamOf p q := by
    rintro p q (⟨x, -, -⟩ | ⟨x, -, -⟩) <;>
      exact isEmptyElim (α := {c // curl.IsDisorientedAt curlOut curlA c}) x.1
  have hend : ∀ p : BoundaryPiece (Sm curl curlOut curlA) (Sm curl curlOut curlA) Z.Seam,
      ∃ a, endPiece Z.seamOf a = p := by
    rintro (c | c | ⟨z, b⟩)
    · exact ⟨.inl (.inl c), rfl⟩
    · exact ⟨.inr (.inl c), rfl⟩
    · exact isEmptyElim z
  have hone : ∀ p q, Z.regionOf p = Z.regionOf q := fun p q => by
    obtain ⟨a, rfl⟩ := hend p
    obtain ⟨b, rfl⟩ := hend q
    obtain ⟨u, hu⟩ : ∃ u, Sum.LiftRel (curl.LiesOnPiece curlOut curlA)
        (curl.LiesOnPiece curlOut curlA) u a := by
      rcases a with a | a <;> obtain ⟨u, hu⟩ := exists_liesOn_piece a
      exacts [⟨_, .inl hu⟩, ⟨_, .inr hu⟩]
    obtain ⟨v, hv⟩ : ∃ v, Sum.LiftRel (curl.LiesOnPiece curlOut curlA)
        (curl.LiesOnPiece curlOut curlA) v b := by
      rcases b with b | b <;> obtain ⟨v, hv⟩ := exists_liesOn_piece b
      exacts [⟨_, .inl hv⟩, ⟨_, .inr hv⟩]
    exact stateSurface_regionOf_eq_of_join _ _ (p := u) (q := v) trivial hu hv
  let p₀ : BoundaryPiece (Sm curl curlOut curlA) (Sm curl curlOut curlA) Z.Seam :=
    .inl ⟨curl.dartCircle curlA ((0 : Fin 1), 1), fun d h => absurd h (not_disorientedA d.1)⟩
  let r₀ := Z.regionOf p₀
  have hall : ∀ r, r = r₀ := fun r => by
    obtain ⟨p, rfl⟩ := Quot.exists_rep r
    exact hone p p₀
  have hcard : Nat.card (Z.BoundaryCurve r₀) = 4 := by
    have hinj : Injective fun p : {p // Z.regionOf p = r₀} =>
        (Quot.mk _ p : Z.BoundaryCurve r₀) := fun p q h =>
      congrArg (Quot.lift id fun p q h => absurd h (hstep p.1 q.1)) h
    refine (Nat.card_eq_of_bijective _ ⟨hinj, Quot.exists_rep⟩).symm.trans ?_
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p => hall _), Nat.card_sum, Nat.card_sum]
    have h2 : Nat.card (curl.UnmarkedCircle curlOut curlA) = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    simp only [Nat.card_prod, Nat.card_of_isEmpty (α := Z.Seam), zero_mul, add_zero]
    rw [show Nat.card (Sm curl curlOut curlA).Circle = 2 from h2]
  have : Subsingleton Z.Region := ⟨fun a b => (hall a).trans (hall b).symm⟩
  have heuler : ∀ r : Z.Region, Z.euler r = -2 := fun r => by
    rw [hall r]
    show (2 : ℤ) - Nat.card (Z.BoundaryCurve r₀) = -2
    rw [hcard]
    norm_num
  have : Fintype Z.Region := Fintype.ofFinite _
  rw [DisorientedSurface.eulerChar, finsum_eq_sum_of_fintype,
    Fintype.sum_subsingleton _ r₀, heuler,
    show Nat.card {m : EndMark (Sm curl curlOut curlA) (Sm curl curlOut curlA) //
      m.isEntry = true} = 0 from Nat.card_of_isEmpty (α := Z.Seam)]
  norm_num

/-- The mirror image of the curl, whose crossing is negative. -/
abbrev negCurl : PD :=
  ⟨1, Example.kinkEdge, Example.kinkEdge_edge, Example.kinkEdge_ne, PD.overOfOdd fun _ => false,
    PD.overOfOdd_rot _, 0⟩

/-- The orientation of the mirror image. -/
abbrev negCurlOut : negCurl.Orientation :=
  ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩

/-- The saddle of the mirror image starts at the marked circle and ends at two circles without
marks: one arc joins the two marks of the source, and the surface has Euler characteristic `-1`
and degree zero with the shifts. -/
theorem negCurl_saddle :
    (∀ c, negCurl.IsDisorientedAt negCurlOut (fun _ => false) c) ∧
      IsEmpty (Sm negCurl negCurlOut fun _ => true).Mark ∧
      Nat.card (Sm negCurl negCurlOut fun _ => true).Circle = 2 ∧
      (negCurl.saddleSurface negCurlOut (fun _ => false) fun _ => true).eulerChar = -1 ∧
      (negCurl.saddleSurface negCurlOut (fun _ => false) fun _ => true).degree +
        (negCurl.stateShift negCurlOut (fun _ => true) -
          negCurl.stateShift negCurlOut (fun _ => false)) = 0 := by
  have h : (fun _ => true : negCurl.State) =
      Function.update (fun _ => false) (0 : Fin 1) true := by decide +kernel
  have hB : ∀ c, ¬ negCurl.IsDisorientedAt negCurlOut (fun _ => true) c := by decide +kernel
  have he : (negCurl.saddleSurface negCurlOut (fun _ => false) fun _ => true).eulerChar = -1 := by
    rw [h]
    exact eulerChar_saddleSurface_edge negCurl negCurlOut _ _ rfl
  refine ⟨by decide +kernel, ⟨fun m => m.elim (fun c => hB c.1 c.2) fun c => hB c.1 c.2⟩, ?_,
    he, ?_⟩
  · show Nat.card (negCurl.UnmarkedCircle negCurlOut fun _ => true) = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [DisorientedSurface.degree, he,
      show negCurl.stateShift negCurlOut (fun _ => true) -
        negCurl.stateShift negCurlOut (fun _ => false) = 1 by decide +kernel]
    simp [saddleSurface, stateSurface, DisorientedSurface.ofJoins]

/-- When the regions of a surface between two states can be coloured so that the colour changes
across every seam, read on the diagrams: the points of both must take two colours that are kept
along the edges, the arcs of oriented resolutions, the seams and the joins and that differ on the
two sides of every mark. -/
theorem exists_colouring_stateSurface_iff {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate))
    (join : TwoPoint D D' → TwoPoint D D' → Prop) :
    (∃ f : (stateSurface h join).Region → Bool, ∀ z,
        f ((stateSurface h join).regionOf (.inr (.inr (z, true)))) ≠
          f ((stateSurface h join).regionOf (.inr (.inr (z, false))))) ↔
      ∃ g : TwoPoint D D' → Bool, (∀ p, g (D.pointEdge D' p) = g p) ∧
        (∀ p, g (D.pointStop D' o o' s s' p) = g p) ∧ (∀ p, g (pointSeam mate p) = g p) ∧
        (∀ p q, join p q → g p = g q) ∧ ∀ m : D.StateMark o s ⊕ D'.StateMark o' s',
          g (markPoint m true) ≠ g (markPoint m false) := by
  let E := pieceClassEquiv h join _ fun _ _ => Iff.rfl
  constructor
  · rintro ⟨f, hf⟩
    let g : TwoPoint D D' → Bool := fun p => f (E.symm (Quot.mk _ p))
    have hg : ∀ p q, PointStep mate join p q → g q = g p := fun p q hpq =>
      congrArg (fun C => f (E.symm C)) (Quot.sound hpq).symm
    refine ⟨g, fun p => hg p _ (.inl rfl), fun p => hg p _ (.inr (.inl rfl)),
      fun p => hg p _ (.inr (.inr (.inl rfl))),
      fun p q hpq => (hg p q (.inr (.inr (.inr hpq)))).symm, fun m => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, endKey n = m :=
      ⟨Sum.map (D.markEquiv o s) (D'.markEquiv o' s') m, by simp [endKey, Sum.map_map]⟩
    have key : ∀ b, g (markPoint (endKey n) b) =
        f ((stateSurface h join).regionOf (.inr (.inr (h.seamOf n, b)))) := fun b => by
      refine congrArg f ((Equiv.symm_apply_eq E).2 ?_)
      exact (mk_piecePoint_sidePiece h join n b).symm
    rw [key, key]
    exact hf _
  · rintro ⟨g, he, hs, hz, hj, hm⟩
    let c : Quot (PointStep mate join) → Bool := Quot.lift g (by
      rintro p q (rfl | rfl | rfl | hpq)
      exacts [(he p).symm, (hs p).symm, (hz p).symm, hj p q hpq])
    exact ⟨fun r => c (E r), fun z => hm (endKey z.1)⟩

/-- Joins may join the two sides of a seam, and then no two colours fit; those of saddles fit, see
`exists_colouring_saddleSurface`. -/
theorem not_colouring_all_joined :
    ¬ ∃ f : (stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlB)
        fun _ _ => True).Region → Bool, ∀ z,
      f ((stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlB)
        fun _ _ => True).regionOf (.inr (.inr (z, true)))) ≠
      f ((stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlB)
        fun _ _ => True).regionOf (.inr (.inr (z, false)))) := by
  rw [exists_colouring_stateSurface_iff]
  rintro ⟨g, -, -, -, hj, hm⟩
  exact hm (.inr (⟨0, disorientedB 0⟩, true)) (hj _ _ trivial)

/-- The state that resolves every crossing against the orientation. -/
abbrev againstState : D.State := fun c => !D.orientedState o c

theorem isDisorientedAt_againstState (c : D.Crossing) :
    D.IsDisorientedAt o (againstState D o) c :=
  Bool.not_ne_self _

/-- The orientation of the empty diagram. -/
abbrev emptyOut : Example.empty.Orientation :=
  ⟨fun _ => true, fun d => d.1.elim0, fun d => d.1.elim0, fun l => l.elim0⟩

/-- The state of the empty diagram. -/
abbrev emptyState : Example.empty.State := fun c => c.elim0

instance instIsEmptyPointEmpty : IsEmpty (Example.empty.Dart ⊕ Fin Example.empty.loops) :=
  ⟨fun p => p.elim (fun d => d.1.elim0) fun l => l.elim0⟩

/-- A seam across the band at each crossing joins its two marks. -/
def bandMate : D.StateMark o (againstState D o) ⊕ Example.empty.StateMark emptyOut emptyState →
    D.StateMark o (againstState D o) ⊕ Example.empty.StateMark emptyOut emptyState :=
  Sum.map (fun m => (m.1, !m.2)) id

theorem isSeamPairing_bandMate : IsSeamPairing (stateMate (bandMate D o)) := by
  refine ⟨?_, ?_⟩
  · rintro ((c | c) | (c | c))
    all_goals first
      | exact c.1.elim0
      | rfl
  · rintro ((c | c) | (c | c))
    all_goals first
      | exact c.1.elim0
      | rfl

/-- The surface of discs on the Seifert circles and bands at the crossings, each band crossed by a
seam. -/
noncomputable abbrev seifertDiscsBands :
    DisorientedSurface (D.disorientedSmoothing o (againstState D o))
      (Example.empty.disorientedSmoothing emptyOut emptyState) :=
  stateSurface (isSeamPairing_bandMate D o) fun _ _ => False

/-- Across a band the seam leads along the oriented smoothing. -/
theorem pointSeam_bandMate (d : D.Dart) :
    pointSeam (bandMate D o) (.inl (.inl d)) = .inl (.inl (D.smooth (D.orientedState o) d)) := by
  set σ := D.orientedState o
  have hd := isDisorientedAt_againstState D o d.1
  have hd' := isDisorientedAt_againstState D o (D.smooth σ d).1
  have hout : o.out (D.smooth σ d) = !o.out d := by
    have h : ¬ D.IsDisorientedAt o σ d.1 := fun h => h rfl
    have := D.out_markStop o σ h
    rwa [markStop, if_neg h] at this
  have hrot : o.out (D.rot (D.smooth σ d)) = o.out (D.rot d) := by
    obtain ⟨c, i⟩ := d
    have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ i j : ZMod 4,
        (j = i + 1 ∨ j = i - 1) → f j = (!f i) → f (j + 1) = f (i + 1) := by
      decide
    obtain ⟨j, hj, he⟩ :
        ∃ j, (j = i + 1 ∨ j = i - 1) ∧ D.smooth σ (c, i) = (c, j) := by
      unfold smooth
      split_ifs
      · exact ⟨_, .inl rfl, rfl⟩
      · exact ⟨_, .inr rfl, rfl⟩
    rw [he] at hout ⊢
    exact key (fun k => o.out (c, k)) (fun k => o.out_opp (c, k)) i j hj hout
  have hm : D.markSide o _ ⟨D.smooth σ d, hd'⟩ =
      (((D.markSide o _ ⟨d, hd⟩).1.1, !(D.markSide o _ ⟨d, hd⟩).1.2),
        (D.markSide o _ ⟨d, hd⟩).2) := by
    simp [markSide, hout, hrot, smooth_fst]
  rw [pointSeam, dif_pos hd]
  simp only [bandMate, Sum.map_inl, markPoint, Sum.elim_inl]
  rw [← hm, markDart_markSide]

/-- The Seifert circle of a point. -/
noncomputable def seifertLabel :
    PointLabelling (bandMate D o) (fun _ _ => False) (D.Circle (D.orientedState o)) where
  label := Sum.elim (Sum.elim (D.dartCircle _) (D.loopCircle _)) isEmptyElim
  step := by
    rintro ((d | l) | p) q (rfl | rfl | rfl | hpq)
    all_goals first
      | exact hpq.elim
      | exact isEmptyElim p
      | rfl
      | skip
    · exact (D.dartCircle_edge _ d).symm
    · simp [pointStop, markStop, isDisorientedAt_againstState]
    · rw [pointSeam_bandMate]
      exact (D.dartCircle_smooth _ d).symm
  surjective C := by
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨.inl (.inl d), rfl⟩
    · exact ⟨.inl (.inr l), rfl⟩
  connected := by
    rintro ((d | l) | p) ((d' | l') | p') h
    all_goals first
      | exact isEmptyElim p
      | exact isEmptyElim p'
      | exact absurd h (D.dartCircle_ne_loopCircle _ _ _)
      | exact absurd h.symm (D.dartCircle_ne_loopCircle _ _ _)
      | skip
    · have h' := (D.dartCircle_eq_iff_circleSetoid _ d d').1 h
      clear h
      induction h' with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · exact .rel _ _ (.inl rfl)
        · exact .rel _ _ (.inr (.inr (.inl (pointSeam_bandMate D o u).symm)))
      | refl u => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    · obtain rfl := D.loopCircle_injective _ h
      exact .refl _

/-- Seifert's surface is recovered: its regions are the Seifert circles, each of them a disc, one
seam crosses each band and its Euler characteristic is the number of circles less that of the
crossings. -/
theorem seifertDiscsBands_eulerChar :
    Nonempty ((seifertDiscsBands D o).Region ≃ D.Circle (D.orientedState o)) ∧
      (∀ r, (seifertDiscsBands D o).euler r = 1) ∧
      (seifertDiscsBands D o).eulerChar = Fintype.card (D.Circle (D.orientedState o)) - D.numCrossings := by
  let e := regionLabelEquiv (isSeamPairing_bandMate D o) _ (seifertLabel D o)
  have h1 : ∀ r, (seifertDiscsBands D o).euler r = 1 := fun r => by
    rw [euler_stateSurface _ _ (seifertLabel D o) (seifertLabel D o) id (fun _ => rfl) r,
      show Nat.card {k // id k = e r} = 1 from
        Nat.card_eq_one_iff_exists.2 ⟨⟨_, rfl⟩, fun k => Subtype.ext k.2⟩]
    norm_num
  refine ⟨⟨e⟩, h1, ?_⟩
  have : Finite (seifertDiscsBands D o).Region := .of_equiv _ e.symm
  have : Fintype (seifertDiscsBands D o).Region := .ofFinite _
  have hn : Nat.card (D.disorientedSmoothing o (againstState D o)).Sink = D.numCrossings :=
    (Nat.card_congr (Equiv.subtypeUnivEquiv (isDisorientedAt_againstState D o))).trans
      (by simp [Diagram.PD.Crossing])
  have h0 : IsEmpty (Example.empty.disorientedSmoothing emptyOut emptyState).Source :=
    ⟨fun c => c.1.elim0⟩
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry, hn, Nat.card_of_isEmpty,
    finsum_eq_sum_of_fintype]
  simp [h1, Fintype.card_congr e]

/-- The curl bounds a disc: two Seifert circles and one band. -/
theorem seifertDiscsBands_curl : (seifertDiscsBands curl curlOut).eulerChar = 1 := by
  rw [(seifertDiscsBands_eulerChar curl curlOut).2.2]
  decide +kernel

/-- No seam of a surface between states is closed: it ends at some mark. -/
theorem exists_seamOf_eq {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State}
    {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate)) (join : TwoPoint D D' → TwoPoint D D' → Prop)
    (z : (stateSurface h join).Seam) : ∃ m, (stateSurface h join).seamOf m = z :=
  ⟨z.1, (h.seamOf_eq_iff _ z).2 (.inl rfl)⟩

/-- Between two states that follow the orientation there is no seam at all: the surface is an
oriented one, as Corollary 4.3 has it. -/
theorem isEmpty_seam_of_oriented {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}
    {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (stateMate mate)) (join : TwoPoint D D' → TwoPoint D D' → Prop)
    (hs : ∀ c, ¬ D.IsDisorientedAt o s c) (hs' : ∀ c, ¬ D'.IsDisorientedAt o' s' c) :
    IsEmpty (stateSurface h join).Seam :=
  ⟨fun z => by
    rcases z.1 with (⟨c, hc⟩ | ⟨c, hc⟩) | (⟨c, hc⟩ | ⟨c, hc⟩)
    exacts [hs c hc, hs c hc, hs' c hc, hs' c hc]⟩

section Drawn

open BarNatan BarNatan.OrientedTangleDiagram FurtherTheory

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {E : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : E.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (E.SeamLoop (withActive L T))) ≃ E.SeamLoop (withActive L T)}
  {hJ : E.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : E.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (E.SeamLoop (withActive L' T))) ≃ E.SeamLoop (withActive L' T)}
  {hJ' : E.IsRegionGluing (withActive L' T) J'}
  {a : Fin (E.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (E.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- A birth, a death, a saddle or the adding of a curl, in any diagram at any states: the regions
are oriented against each other along all seams, and across each seam lie two regions.  Dots do
not matter. -/
theorem regions_act_id
    (h : IsSeamPairing (stateMate (actMate E T J ν hJ J' ν' hJ' id (a := a) (a' := a')))) :
    Nonempty (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).Colouring ∧
      ∀ z, (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
          (inr (inr (z, true))) ≠
        (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
          (inr (inr (z, false))) := by
  have hc := nonempty_colouring_actSurface E T J ν hJ J' ν' hJ' id (fun _ _ _ _ _ _ => rfl) h
  exact ⟨hc, sides_ne_of_colouring hc⟩

/-- In every checkerboard the two crossings of a bigon have one sign. -/
theorem crossingColour_bigon (a c : Bool)
    (χ : ArcEnd (Fin (bigon a c).numCrossings) (fun _ => 4) [a, c, !c, !a].length → Bool)
    (hχ : Alternates (bigon a c).arcs χ) (i : Fin (bigon a c).numCrossings) :
    crossingColour (bigon a c) χ (Fin.rev i) = crossingColour (bigon a c) χ i := by
  let p : Fin 2 → Fin 4 → ArcEnd (Fin 2) (fun _ => 4) 4 := fun i j => inr ⟨i, j⟩
  let x : Fin 2 → Fin 4 → Bool := fun i j => χ (p i j)
  have hr : ∀ i j, x i (j + 1) = !x i j := fun i j => by
    have := hχ.2 (p i j)
    exact (congrArg χ (congrArg (p i) (finRotate_apply (n := 4) j))).symm.trans this
  have he : x 1 1 = !x 0 2 := by
    have := hχ.1 (p 0 2)
    exact (congrArg χ (show p 1 1 = TangleDiagram.bigon.arcs.pair (p 0 2) from
      (Equiv.eq_symm_apply (TangleDiagram.pointEquiv 4 2)).2 (by decide +kernel))).trans this
  have key : x 1 0 = x 0 0 := by
    have h1 : x 1 1 = !x 1 0 := hr 1 0
    have h2 : x 0 2 = !x 0 1 := hr 0 1
    have h3 : x 0 1 = !x 0 0 := hr 0 0
    rw [he, h2, h3] at h1
    revert h1
    cases x 1 0 <;> cases x 0 0 <;> simp
  have two : crossingColour (bigon a c) χ (1 : Fin 2) = crossingColour (bigon a c) χ (0 : Fin 2) := by
    show ((x 1 0 ^^ !c) ^^ !!a) = ((x 0 0 ^^ !a) ^^ !!c)
    rw [key]
    cases x 0 0 <;> cases a <;> cases c <;> rfl
  revert i
  show ∀ i : Fin 2, _
  intro i
  fin_cases i
  exacts [two, two.symm]

end Drawn

section Bigon

open BarNatan BarNatan.OrientedTangleDiagram FurtherTheory

/-- The adding of a bigon, in any diagram at any states: with a seam from each crossing to the
other the regions are oriented against each other along all seams, and two lie across each. -/
theorem regions_act_bigon {d : ℕ} {ss : Fin d → List Bool} {b c : Bool}
    {E : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [b, c, !c, !b] ss) []}
    {T : ∀ j, OrientedTangleDiagram (ss j)} {m J ν hJ m' J' ν' hJ'}
    {a : Fin (E.composite (withActive (parallel b c) T) (m := m) J ν hJ).numCrossings → Bool}
    {a' : Fin (E.composite (withActive (bigon b c) T) (m := m') J' ν' hJ').numCrossings → Bool}
    (h : IsSeamPairing (stateMate (actMate E T J ν hJ J' ν' hJ'
      (Sum.map id fun x => (Fin.rev x.1, !x.2)) (a := a) (a' := a')))) :
    Nonempty (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).Colouring ∧
      ∀ z, (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
          (inr (inr (z, true))) ≠
        (stateSurface h (ActJoin E T J ν hJ J' ν' hJ' fun _ _ => False)).regionOf
          (inr (inr (z, false))) := by
  have hc := nonempty_colouring_actSurface E T J ν hJ J' ν' hJ' _ (fun χ χ' _ hχ' _ u => by
    rcases u with u | u
    · rfl
    · exact crossingColour_bigon b c χ' hχ' u.1) h
  exact ⟨hc, sides_ne_of_colouring hc⟩

/-- A relabelling: the regions are oriented against each other along all seams, and two lie across
each. -/
theorem regions_relabel {X Y : OrientedTangleDiagram []}
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r : Fin X.numCrossings → Fin 4}
    {π : Fin X.arcs.loops ≃ Fin Y.arcs.loops} {a : Fin X.numCrossings → Bool}
    {a' : Fin Y.numCrossings → Bool} (hrel : X.IsRelabelling Y e r π)
    (h : IsSeamPairing (stateMate (relabelMate e (a := a) (a' := a')))) :
    Nonempty (stateSurface h (RelabelJoin e r π)).Colouring ∧
      ∀ z, (stateSurface h (RelabelJoin e r π)).regionOf (inr (inr (z, true))) ≠
        (stateSurface h (RelabelJoin e r π)).regionOf (inr (inr (z, false))) :=
  ⟨nonempty_colouring_relabelSurface hrel h,
    sides_ne_of_colouring (nonempty_colouring_relabelSurface hrel h)⟩

end Bigon

/-- A saddle between any two states: two regions lie across each seam. -/
theorem regions_saddle (t : D.State) (z : (D.saddleSurface o s t).Seam) :
    (D.saddleSurface o s t).regionOf (inr (inr (z, true))) ≠
      (D.saddleSurface o s t).regionOf (inr (inr (z, false))) := fun e => by
  obtain ⟨f, hf⟩ := exists_colouring_saddleSurface D o s t
  exact hf z (congrArg f e)

open CategoryTheory

/-- Joins across a seam lie outside the drawn surfaces and add no morphism between circles: at
`ω = i`, the surface of the curl with all points joined, followed by the saddle back, is zero. -/
theorem all_joined_comp_saddle_eq_zero :
    (DisCob.ofSurface (stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlB)
        fun _ _ => True) :
      (DisCob.of (Sm curl curlOut curlA) : DisCob GaussianInt gaussianI) ⟶
        DisCob.of (Sm curl curlOut curlB)) ≫
      DisCob.ofSurface (curl.saddleSurface curlOut curlB curlA) = 0 := by
  have : IsEmpty (Sm curl curlOut curlA).Source := ⟨fun c => not_disorientedA c.1 c.2⟩
  have : IsEmpty (Sm curl curlOut curlA).Sink := ⟨fun c => not_disorientedA c.1 c.2⟩
  set W := stateSurface (curl.isSeamPairing_saddleMate curlOut curlA curlB) fun _ _ => True
  have : IsEmpty (W.comp (curl.saddleSurface curlOut curlB curlA)).Colouring := ⟨fun col =>
    not_colouring_all_joined ⟨fun r => col.1 (Quot.mk _ (inl r)), fun z => by
      have := col.2 (Quot.mk _ (inl z))
      intro e
      exact (Bool.eq_not_self _).1 (e.trans this)⟩⟩
  rw [SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _)]
  exact DisCob.ofSurface_eq_zero_of_isEmpty_colouring_of_circles _

/-- **Lemma 2.1(1) at the curl**: at `ω = i` neither the saddle onto the marked circle nor the
saddle back is zero. -/
theorem curl_saddles_ne_zero :
    (DisCob.ofSurface (DotSides.curl.saddleSurface DotSides.out DotSides.apart DotSides.marked) :
      (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of _) ≠ 0 ∧
    (DisCob.ofSurface (DotSides.curl.saddleSurface DotSides.out DotSides.marked DotSides.apart) :
      (DisCob.of _ : DisCob GaussianInt gaussianI) ⟶ DisCob.of _) ≠ 0 := by
  have := DotSides.subsingleton_component_ontoAndBack
  obtain ⟨col⟩ := DotSides.nonempty_colouring_ontoAndBack
  have hC : Nonempty (DotSides.curl.disorientedSmoothing DotSides.out DotSides.apart).Circle :=
    ⟨⟨DotSides.curl.dartCircle DotSides.apart ((0 : Fin 1), 1),
      by decide +kernel⟩⟩
  have : Nonempty DotSides.ontoAndBack.Component :=
    ⟨DotSides.ontoAndBack.compOf (DotSides.ontoAndBack.regionOf (inl hC.some))⟩
  have hne := DisCob.ofSurface_ne_zero_of_colouring DotSides.ontoAndBack col
    DotSides.degree_ontoAndBack
  rw [DotSides.ontoAndBack,
    ← SplitSlide.ofSurface_comp (DisorientedSurface.IsHomeomorphic.rfl' _)] at hne
  exact ⟨fun h => hne (by rw [h, Limits.zero_comp]), fun h => hne (by rw [h, Limits.comp_zero])⟩

/-- **After Lemma 4.4**: at every state of every diagram each circle at an end has disorientation
number zero; read here where the smoothing is one circle. -/
theorem windingDifference_end (hS : DisorientationNumber.IsCircle (Sm D o s))
    {β : (Sm D o s).Mark × Bool → Bool} (hβ : DisorientationNumber.IsColouring β) :
    DisorientationNumber.windingDifference β = 0 :=
  FurtherTheory.windingDifference_disorientedSmoothing D o s hS hβ

end ClarkMorrisonWalker.StateSurfaceTest
