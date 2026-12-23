/-
Tests for the knot of Hayden and Sundberg and its pair of discs.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Knot.BallSurface.Sanity
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.PlanarTable
import Canon.Lemmas.KhovanovStudies.HaydenSundberg.BandUnlink
import Canon.Lemmas.KhovanovStudies.HaydenSundberg.KnotColouring
import Canon.Lemmas.KhovanovStudies.HaydenSundberg.StepCount
import Canon.Lemmas.FurtherNotions.HaydenSundberg.BandDisc
import Canon.Lemmas.FurtherNotions.HaydenSundberg.CycleState
import Canon.Lemmas.FurtherNotions.HaydenSundberg.DiscGroup
import Canon.Models.FurtherNotions.HaydenSundberg.DiscPair

/-!
# Tests for the knot of Hayden and Sundberg and its discs

* The diagram of `J` is a knot with 17 crossings and writhe `3`, with `1` and `6` circles in
  its extreme states, and it is no diagram of the unknot; each band move turns it into a diagram
  of the unlink of two components, with nine colourings modulo three, and the two results differ.
* The diagrams are drawn by frames, and the drawing of `J` gives a knot of the sphere.
* Both discs are built on one drawing of `J`.  Halfway between the sphere and the removed ball each
  of them is the unlink drawn by the diagram after its band move, and the two discs differ.
* The group of the complement of each disc is infinite cyclic, and the diagram has the cycles of the
  Khovanov complex that tell the two discs apart.
* A half turn about an axis in the page carries the diagram to itself with its direction reversed
  and exchanges the two band moves.
* A saddle caps nothing off, and the movie of a disc has one saddle and no birth.  Every disc of a
  band move is a slice disc: a compact connected smooth surface of genus zero, properly embedded in
  the ball with the knot as its boundary.
* A disc of a band move lies in the shell, the empty set is none and lies in no pair, and the two
  discs of a pair have the same boundary.
-/

noncomputable section

namespace Knot.HaydenSundberg

open scoped Manifold
open Metric Set Diagram

/-- The components of a code without free loops, counted on the numbers of its darts. -/
theorem numComponentsB_eq_leastCount (D : PD) (hD : D.loops = 0) (τ : ℕ → ℕ)
    (hτ : ∀ d, PD.dartNumber (D.opp (D.edge d)) = τ (PD.dartNumber d)) :
    D.numComponentsB = leastCount τ (4 * D.numCrossings) (4 * D.numCrossings) / 2 := by
  rw [PD.numComponentsB, hD, Nat.add_zero, PD.numCycles_eq_cyclesOf, PD.cyclesOf_eq_leastCount]
  exact hτ

/-- The diagram of `J` is that of a knot with 17 crossings. -/
theorem numComponentsB_knotCode :
    knotCode.1.numCrossings = 17 ∧ knotCode.1.numComponentsB = 1 :=
  ⟨rfl, (numComponentsB_eq_leastCount knotPD rfl (fun j => ([
      23, 39, 49, 33, 41, 53, 21, 57, 64, 27, 43, 28, 65, 31, 62, 66, 45, 29, 42, 56, 36, 2, 58,
      4, 55, 11, 50, 38, 44, 15, 9, 19, 60, 46, 59, 1, 25, 3, 22, 52, 16, 8, 54, 6, 35, 63, 30,
      18, 24, 67, 61, 0, 40, 26, 37, 7, 20, 32, 17, 5, 12, 47, 34, 48, 13, 51, 10,
      14] : List ℕ).getD j 0) (by decide +kernel)).trans (by decide +kernel)⟩

/-- Seven crossings are negative and ten positive: the writhe is `3`, and the mirror image has
writhe `-3`. -/
theorem writhe_knotCode : knotCode.1.writhe knotCode.2 = 3 := by decide +kernel

/-- The two extreme states of the diagram have `1` and `6` circles: all crossings `A`-smoothed,
and all `B`-smoothed. -/
theorem numCircles_knotCode :
    knotCode.1.numCircles (fun _ => false) = 1 ∧ knotCode.1.numCircles (fun _ => true) = 6 := by
  have key : ∀ (s : Bool) (τ : ℕ → ℕ),
      (∀ d, PD.dartNumber (knotPD.smooth (fun _ => s) (knotPD.edge d)) = τ (PD.dartNumber d)) →
      knotPD.numCircles (fun _ => s) = leastCount τ 68 68 / 2 := fun s τ h => by
    rw [PD.numCircles, PD.numCycles_eq_cyclesOf, PD.cyclesOf_eq_leastCount]
    · rfl
    · exact h
  exact ⟨(key false (fun j => ([
      20, 36, 50, 34, 42, 54, 22, 58, 67, 24, 40, 31, 66, 28, 61, 65, 46, 30, 41, 59, 39, 1, 57,
      7, 52, 8, 49, 37, 47, 12, 10, 16, 63, 45, 56, 2, 26, 0, 21, 55, 19, 11, 53, 5, 32, 60, 29,
      17, 27, 64, 62, 3, 43, 25, 38, 4, 23, 35, 18, 6, 15, 44, 33, 51, 14, 48, 9,
      13] : List ℕ).getD j 0) (by decide +kernel)).trans (by decide +kernel),
    (key true (fun j => ([
      22, 38, 48, 32, 40, 52, 20, 56, 65, 26, 42, 29, 64, 30, 63, 67, 44, 28, 43, 57, 37, 3, 59,
      5, 54, 10, 51, 39, 45, 14, 8, 18, 61, 47, 58, 0, 24, 2, 23, 53, 17, 9, 55, 7, 34, 62, 31,
      19, 25, 66, 60, 1, 41, 27, 36, 6, 21, 33, 16, 4, 13, 46, 35, 49, 12, 50, 11,
      15] : List ℕ).getD j 0) (by decide +kernel)).trans (by decide +kernel)⟩

/-- Each band move gives a diagram with two components. -/
theorem numComponentsB_bandCode (i : Fin 2) : (bandCode i).1.numComponentsB = 2 := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · exact (numComponentsB_eq_leastCount (bandPD 0) rfl (fun j => ([
      23, 39, 49, 33, 41, 53, 21, 57, 64, 27, 43, 28, 65, 63, 62, 66, 45, 29, 42, 56, 36, 2, 58,
      4, 55, 11, 50, 38, 44, 47, 9, 19, 60, 46, 59, 1, 25, 3, 22, 52, 16, 8, 54, 6, 35, 31, 30,
      18, 24, 67, 61, 0, 40, 26, 37, 7, 20, 32, 17, 5, 12, 15, 34, 48, 13, 51, 10,
      14] : List ℕ).getD j 0) (by decide +kernel)).trans (by decide +kernel)
  · exact (numComponentsB_eq_leastCount (bandPD 1) rfl (fun j => ([
      23, 39, 49, 33, 41, 53, 21, 57, 64, 27, 43, 28, 65, 31, 30, 66, 45, 29, 42, 56, 36, 2, 58,
      4, 55, 11, 50, 38, 12, 15, 9, 19, 60, 46, 59, 1, 25, 3, 22, 52, 16, 8, 54, 6, 35, 63, 62,
      18, 24, 67, 61, 0, 40, 26, 37, 7, 20, 32, 17, 5, 44, 47, 34, 48, 13, 51, 10,
      14] : List ℕ).getD j 0) (by decide +kernel)).trans (by decide +kernel)

/-- **Each band move gives the unlink of two components**: its diagram is carried by Reidemeister
moves to two circles without crossings. -/
theorem reidemeisterEquivalent_twoCircles_bandCode (i : Fin 2) :
    ∃ D : PD, D.numCrossings = 0 ∧ D.loops = 2 ∧ (bandCode i).1.ReidemeisterEquivalent D :=
  KhovanovStudies.HaydenSundberg.bandPD_reidemeisterEquivalent i

/-- Each diagram after a band move has the nine colourings modulo three of two circles. -/
theorem numFoxColourings_bandCode : ∀ i, (bandCode i).1.numFoxColourings 3 = 9 :=
  KhovanovStudies.HaydenSundberg.numFoxColourings_bandPD

/-- **`J` is knotted**: Reidemeister moves do not carry its diagram to a circle. -/
theorem not_reidemeisterEquivalent_circle_knotCode {D : PD} (hn : D.numCrossings = 0)
    (hl : D.loops = 1) : ¬ knotCode.1.ReidemeisterEquivalent D :=
  KhovanovStudies.HaydenSundberg.not_reidemeisterEquivalent_knotPD hn hl

/-- **The groups of the discs.**  The group of `J` with the meridians of the two arcs that a band
joins made equal, that is the group of the complement of its disc, is infinite cyclic. -/
theorem nonempty_discGroup_mulEquiv_int (i : Fin 2) :
    Nonempty (PresentedGroup {r : FreeGroup (Fin 17 × ZMod 4) |
      (∃ x : Fin 17 × ZMod 4, r = .of (knotCode.1.edge x) * .of x ∨
        r = .of ((bandCode i).1.edge x) * .of x) ∨
      ∃ c, r = .of (c, 3) * .of (c, 1) ∨
        r = .of (c, 2) * (.of (c, 1) * .of (c, 0) * (.of (c, 1))⁻¹)} ≃* Multiplicative ℤ) :=
  FurtherNotions.HaydenSundberg.nonempty_mulEquiv_int i

/-- **The cycle that tells the discs apart.**  A smoothing of the diagram of `J` with seven
`1`-smoothings has six circles, one labelled `1` (number `0`) and five labelled `x`.  Every
`0`-smoothing joins two different circles labelled `x`, so this is a cycle of the Khovanov complex;
so does one band, and the map of its disc vanishes there, while the other band cuts a circle. -/
theorem exists_cycle (i : Fin 2) : ∃ (s : knotCode.1.State) (l : knotCode.1.Dart → Fin 6),
    (Finset.univ.filter fun c => s c = true).card = 7 ∧ knotCode.1.numCircles s = 6 ∧
      Function.Surjective l ∧
      (∀ x, l (knotCode.1.edge x) = l x ∧ l (knotCode.1.smooth s x) = l x) ∧
      (∀ c, s c = false → l (c, 0) ≠ l (c, 2) ∧ l (c, 0) ≠ 0 ∧ l (c, 2) ≠ 0) ∧
      (l (bandDarts i 0) ≠ l (bandDarts i 2) ∧ l (bandDarts i 0) ≠ 0 ∧ l (bandDarts i 2) ≠ 0) ∧
      l (bandDarts (1 - i) 0) = l (bandDarts (1 - i) 2) :=
  FurtherNotions.HaydenSundberg.exists_cycleState i

/-- **Distinctness**: the two diagrams after the band moves join the darts differently, and each
differently from the diagram of `J`. -/
theorem edge_bandCode_ne : (fun x : Fin 17 × ZMod 4 => ((bandCode 0).1.edge x : Fin 17 × ZMod 4)) ≠
      (fun x => (bandCode 1).1.edge x) ∧
    ∀ i, (fun x : Fin 17 × ZMod 4 => ((bandCode i).1.edge x : Fin 17 × ZMod 4)) ≠
      fun x => knotCode.1.edge x := by
  show (fun x => bandArcs 0 x) ≠ (fun x => bandArcs 1 x) ∧
    ∀ i, (fun x => bandArcs i x) ≠ fun x => knotArcs x.1 x.2
  decide +kernel

/-- **The half turn exchanges the bands**: one permutation of the darts, a half turn at every
crossing, carries the diagram of `J` to itself and the diagram after `b` to that after `b'`,
keeping what is over with the heights reversed and reversing the direction. -/
theorem exists_halfTurn_bandCode :
    ∃ (σ : Fin 17 → Fin 17) (r : Fin 17 → ZMod 4),
      let f : Fin 17 × ZMod 4 → Fin 17 × ZMod 4 := fun x => (σ x.1, r x.1 - x.2)
      (∀ x, f (f x) = x) ∧ (∀ x, knotCode.1.edge (f x) = f (knotCode.1.edge x)) ∧
        (∀ x, (bandCode 1).1.edge (f x) = f ((bandCode 0).1.edge x)) ∧
        (∀ x, (bandCode 1).1.isOver (f x) = !(bandCode 0).1.isOver x) ∧
        ∀ x, (bandCode 1).2.out (f x) = !(bandCode 0).2.out x := by
  refine ⟨![10, 5, 12, 3, 8, 1, 6, 15, 4, 13, 0, 11, 2, 9, 14, 7, 16],
    ![3, 1, 1, 3, 1, 1, 3, 1, 1, 1, 3, 3, 1, 1, 3, 1, 3], ?_⟩
  intro f
  have key : (∀ x, f (f x) = x) ∧ (∀ x, knotArcs (f x).1 (f x).2 = f (knotArcs x.1 x.2)) ∧
      (∀ x, bandArcs 1 (f x) = f (bandArcs 0 x)) ∧
      (∀ x, PD.overOfOdd (fun _ => true) (f x) = !PD.overOfOdd (fun _ => true) x) ∧
      ∀ x, knotOut (f x).1 (f x).2 = !knotOut x.1 x.2 := by
    show (∀ x : Fin 17 × ZMod 4, _) ∧ _
    decide +kernel
  exact key

/-- A band move changes the arcs at four darts only, keeps the crossings and keeps the directions
of all darts. -/
theorem bandArcs_eq_knotArcs : ∀ i,
    (Finset.univ.filter fun x => bandArcs i x ≠ knotArcs x.1 x.2).card = 4 ∧
      ∀ x, (bandCode i).2.out x = knotOut x.1 x.2 := by
  refine fun i => ⟨?_, fun _ => rfl⟩
  revert i
  decide +kernel

/-- **Example.**  `J` can be drawn: there is a knot of the sphere, avoiding the pole, whose
diagram in a frame is that of `J`, and each diagram after a band move is drawn by a frame. -/
theorem exists_knot_frame_knotCode :
    (∃ (F : Frame knotCode) (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      K.carrier = stereoInv '' F.link.carrier) ∧ ∀ i, Nonempty (Frame (bandCode i)) := by
  have frame : ∀ X : Σ P : PD, P.Orientation, Nonempty (Frame X) := fun X => by
    obtain ⟨k, L, D, hP, -⟩ := X.1.exists_isDiagramOf X.2
    obtain ⟨F, -, -⟩ := exists_frame_of_presents X D hP
    exact ⟨F⟩
  refine ⟨?_, fun i => frame _⟩
  obtain ⟨⟨n, L, D, hD, comp, par, hm, lp⟩⟩ := frame knotCode
  obtain rfl : n = 1 := (Frame.numComponents_eq
    ⟨n, L, D, hD, comp, par, hm, lp⟩).symm.trans numComponentsB_knotCode.2
  exact ⟨⟨1, L, D, hD, comp, par, hm, lp⟩, L.toSphere, L.carrier_toSphere⟩

/-- The sphere of radius `3 / 4` meets a disc of a band move in its points at the time `1 / 2`. -/
theorem IsBandDisc.inter_sphere_half {i : Fin 2} {F : Frame knotCode}
    {D : Set (EuclideanSpace ℝ (Fin 4))} (h : IsBandDisc i F D) :
    D ∩ sphere 0 (3 / 4) = (fun x => (3 / 4 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) ''
      {x | slabToBall (x, 1 / 2) ∈ D} := by
  have hx : ∀ x : EuclideanSpace ℝ (Fin 3),
      (3 / 4 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4)) = slabToBall (x, 1 / 2) := fun x => by
    rw [slabToBall]
    norm_num
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    have hy' := hy
    obtain ⟨_, _, _, _, _, C, _, _, _, hC⟩ := h
    rw [hC] at hy'
    obtain ⟨⟨x, t⟩, ⟨-, -, h1⟩, rfl⟩ := hy'
    have ht : t = 1 / 2 := by
      rw [mem_sphere_zero_iff_norm, slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [show t ≤ 1 from h1])] at hn
      linarith
    subst ht
    exact ⟨x, hy, hx x⟩
  · rintro ⟨x, hxD, rfl⟩
    refine ⟨by simp only [hx]; exact hxD, ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere]
    norm_num

/-- **Example: the discs `D` and `D'`.**  On one drawing of `J` each band move describes a disc.
The sphere of radius `3 / 4` meets it in a link that the diagram after the band move draws, an
unlink of two components. -/
theorem exists_isBandDisc_inter_sphere : ∃ F : Frame knotCode, ∀ i,
    ∃ (D : Set (EuclideanSpace ℝ (Fin 4))) (G : Frame (bandCode i)), IsBandDisc i F D ∧
      D ∩ sphere 0 (3 / 4) =
        (fun x => (3 / 4 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' G.link.carrier ∧
      G.n = 2 ∧ G.link.IsotopicB (unlink G.n) := by
  obtain ⟨K, F, G, D, -, -, -, h⟩ := FurtherNotions.HaydenSundberg.exists_isDiscPair
  exact ⟨F, fun i => ⟨D i, G i, (h i).1, (h i).1.inter_sphere_half.trans
    (congrArg _ (Set.ext (h i).2)), FurtherNotions.HaydenSundberg.isotopicB_unlink_bandCode i (G i)⟩⟩

/-- **Example: the pair.**  The knot `J` with the discs `D` and `D'` exists, and the discs are
different.  The sphere of radius `3 / 4` meets `D` in a link drawn by the diagram after `b`, and
`D'` in one drawn by the diagram after `b'`. -/
theorem exists_isDiscPair_ne :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D D' : Set (EuclideanSpace ℝ (Fin 4))) (G : Frame (bandCode 0)) (G' : Frame (bandCode 1)),
      IsDiscPair K D D' ∧ D ≠ D' ∧
        D ∩ sphere 0 (3 / 4) =
          (fun x => (3 / 4 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' G.link.carrier ∧
        D' ∩ sphere 0 (3 / 4) =
          (fun x => (3 / 4 : ℝ) • (stereoInv x : EuclideanSpace ℝ (Fin 4))) '' G'.link.carrier := by
  obtain ⟨K, _, G, D, -, h, hne, hD⟩ := FurtherNotions.HaydenSundberg.exists_isDiscPair
  have key := fun i => (hD i).1.inter_sphere_half.trans (congrArg _ (Set.ext (hD i).2))
  exact ⟨K, D 0, D 1, G 0, G 1, h, hne, key 0, key 1⟩

/-- A saddle is no step of a capping movie, and a movie without steps is one. -/
theorem isCappingMovie_nil (i : Fin 2) :
    IsCappingMovie (Movie.nil knotCode) ∧
      ¬ IsCappingMovie ((Movie.nil knotCode).snoc (bandStep i)) := by
  refine ⟨by simp [IsCappingMovie, Movie.nil], fun h => ?_⟩
  unfold Movie.snoc at h
  rw [IsCappingMovie] at h
  rcases h.2 with h | h | h <;> cases h

open KhovanovStudies.HaydenSundberg (stepCount stepCount_nil stepCount_snoc stepCount_comp)

/-- A capping movie has neither saddle nor birth. -/
theorem stepCount_eq_zero_of_isCappingMovie {X Y : Σ P : PD, P.Orientation} :
    ∀ {m : Knot.Movie X Y}, IsCappingMovie m →
      stepCount .saddle m = 0 ∧ stepCount .birth m = 0
  | @Quiver.Path.nil _ movieQuiver _, _ => ⟨stepCount_nil _, stepCount_nil _⟩
  | @Quiver.Path.cons _ movieQuiver _ _ _ m s, h => by
    rw [IsCappingMovie] at h
    obtain ⟨hs, hb⟩ := stepCount_eq_zero_of_isCappingMovie h.1
    rw [stepCount_snoc, stepCount_snoc, hs, hb]
    rcases h.2 with hk | hk | hk <;> rw [hk] <;> exact ⟨rfl, rfl⟩

/-- **A ribbon disc with one band**: the movie of a band disc has one saddle and no birth,
whatever caps off the unlink. -/
theorem stepCount_bandMovie : ∀ (i : Fin 2) (m : Knot.Movie (bandCode i) emptyCode),
    IsCappingMovie m →
      KhovanovStudies.HaydenSundberg.stepCount .saddle (bandMovie i m) = 1 ∧
        KhovanovStudies.HaydenSundberg.stepCount .birth (bandMovie i m) = 0 := by
  intro i m h
  obtain ⟨hs, hb⟩ := stepCount_eq_zero_of_isCappingMovie h
  simp only [bandMovie, stepCount_comp, hs, hb, add_zero]
  rw [stepCount_snoc, stepCount_snoc, stepCount_nil, stepCount_nil]
  exact ⟨rfl, rfl⟩

/-- **The movie behind a disc**: each band disc is the part in the ball of a cobordism that a
movie with one saddle and no birth presents, starting at the drawing of `J`. -/
theorem IsBandDisc.exists_movie {i : Fin 2} {F : Frame knotCode}
    {D : Set (EuclideanSpace ℝ (Fin 4))} (h : IsBandDisc i F D) :
    ∃ (Z : Frame emptyCode) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
      (m : Knot.Movie knotCode emptyCode) (S : LinkCobordism F.link Z.link),
      stepCount .saddle m = 1 ∧ stepCount .birth m = 0 ∧ m.Represents F J Z S ∧
        D = slabToBall '' {p ∈ S.carrier | p.2 ∈ Icc 0 1} := by
  obtain ⟨Z, J, m, S, E, C, hm, hr, hC, rfl⟩ := h
  obtain ⟨h1, h2⟩ := stepCount_bandMovie i m hm
  exact ⟨Z, J, _, S, h1, h2, hr, by
    simp only [LinkCobordism.orientedBallSurface, hC]⟩

variable {i : Fin 2} {F : Frame knotCode} {D D' : Set (EuclideanSpace ℝ (Fin 4))}

/-- A disc of a band move meets the sphere in the knot of the frame. -/
theorem IsBandDisc.inter_sphere (h : IsBandDisc i F D) :
    D ∩ sphere 0 1 = Subtype.val '' (stereoInv '' F.link.carrier) := by
  obtain ⟨Z, J, m, S, E, C, -, -, -, rfl⟩ := h
  exact (ballSurface_inter_sphere (C := C)).trans (by rw [Link.carrier_toSphere])

/-- **A disc of a band move is a slice disc**: it is a compact connected smooth surface of genus
zero, properly embedded in the ball with the knot as its boundary. -/
theorem IsBandDisc.isProperBallSurface {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.carrier = stereoInv '' F.link.carrier) (h : IsBandDisc i F D) :
    IsProperBallSurface K D 0 :=
  FurtherNotions.HaydenSundberg.isProperBallSurface_of_isBandDisc hK h

/-- A disc of a band move lies in the shell of radii `1 / 2` and `1`. -/
theorem IsBandDisc.norm_mem (h : IsBandDisc i F D) {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ D) :
    1 / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
  obtain ⟨Z, J, m, S, E, C, -, -, -, rfl⟩ := h
  exact norm_mem_of_mem_ballSurface hp

/-- **Non-example.**  The empty set is no disc of a band move: the frame has a component. -/
theorem not_isBandDisc_empty : ¬ IsBandDisc i F ∅ := fun h => by
  have hx : F.link (F.comp ((0 : Fin 17), (0 : ZMod 4))) 0 ∈ F.link.carrier :=
    Link.mem_carrier.2 ⟨_, _, rfl⟩
  have := h.inter_sphere
  rw [empty_inter] at this
  exact notMem_empty _ (this.symm.subset (mem_image_of_mem _ (mem_image_of_mem _ hx)))

/-- **Non-example.**  The empty set is no first disc of a pair, whatever the knot. -/
theorem not_isDiscPair_empty : ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D : Set (EuclideanSpace ℝ (Fin 4))), ¬ IsDiscPair K ∅ D :=
  fun _ _ ⟨_, _, h, _⟩ => not_isBandDisc_empty h

/-- **Both discs of a pair are slice discs** of the knot. -/
theorem IsDiscPair.isProperBallSurface
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsDiscPair K D D') :
    IsProperBallSurface K D 0 ∧ IsProperBallSurface K D' 0 := by
  obtain ⟨F, hK, hD, hD'⟩ := h
  exact ⟨hD.isProperBallSurface hK, hD'.isProperBallSurface hK⟩

/-- The two discs of a pair have the same boundary, the knot. -/
theorem IsDiscPair.inter_sphere
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsDiscPair K D D') :
    D ∩ sphere 0 1 = Subtype.val '' K.carrier ∧ D' ∩ sphere 0 1 = Subtype.val '' K.carrier := by
  obtain ⟨F, hK, hD, hD'⟩ := h
  exact ⟨by rw [hK, hD.inter_sphere], by rw [hK, hD'.inter_sphere]⟩

end Knot.HaydenSundberg

end
