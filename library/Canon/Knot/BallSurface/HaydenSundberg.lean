/-
The knot of Hayden and Sundberg and the two slice discs given by its band moves.
-/
import Canon.Knot.BallSurface
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PlanarTable

/-!
# The knot `J` of Hayden and Sundberg and its discs `D` and `D'`

The knot `J = 17nh₇₄` and the band moves `b`, `b'` are drawn in figures.  They are recovered here
from what is printed in words and numbers: the Dowker–Thistlethwaite code of the three-component
link of their appendix, and the ribbon concordance from `J` to `J_m`.  Leaving out the two small
circles of that link gives a diagram of `J_0`; the band move of the concordance splits an unknot
off it, and the knot that remains has the diagram of 17 crossings below.  It has a half turn about
an axis in the page, which exchanges the two short bands below, and each of these turns it into
an unlink of two components.  Of the two mirror images the one of writhe `3` is taken: this choice
rests on a computation, not carried out here, of the maps of the two discs on Khovanov homology,
which tell the discs apart for the mirror image of the paper.

## Main definitions

* `Knot.HaydenSundberg.knotCode`: the diagram of `J`.
* `Knot.HaydenSundberg.bandCode`: the diagrams after the band moves `b` and `b'`.
* `Knot.HaydenSundberg.IsBandDisc`: the discs described by a band move.
* `Knot.HaydenSundberg.IsDiscPair`: the triples `J`, `D`, `D'`.
-/

noncomputable section

open scoped Manifold
open Metric Set

namespace Knot.HaydenSundberg

/-- The arcs of the diagram of `J`.  At each crossing the dart `0` leaves along the lower strand. -/
def knotArcs : Fin 17 → ZMod 4 → Fin 17 × ZMod 4 :=
  ![![(5, 1), (9, 1), (12, 3), (8, 3)], ![(10, 3), (13, 3), (5, 3), (14, 3)],
   ![(16, 2), (6, 1), (10, 1), (7, 2)], ![(16, 3), (7, 1), (15, 0), (16, 0)],
   ![(11, 3), (7, 3), (10, 0), (14, 2)], ![(9, 2), (0, 0), (14, 0), (1, 2)],
   ![(13, 1), (2, 1), (12, 0), (9, 0)], ![(11, 2), (3, 1), (2, 3), (4, 1)],
   ![(15, 2), (11, 0), (14, 1), (0, 3)], ![(6, 3), (0, 1), (5, 0), (13, 2)],
   ![(4, 2), (2, 2), (13, 0), (1, 0)], ![(8, 1), (15, 1), (7, 0), (4, 0)],
   ![(6, 2), (16, 1), (15, 3), (0, 2)], ![(10, 2), (6, 0), (9, 3), (1, 1)],
   ![(5, 2), (8, 2), (4, 3), (1, 3)], ![(3, 2), (11, 1), (8, 0), (12, 2)],
   ![(3, 3), (12, 1), (2, 0), (3, 0)]]

/-- Whether the knot leaves its crossing along a dart. -/
def knotOut : Fin 17 → ZMod 4 → Bool :=
  ![![true, true, false, false], ![true, false, false, true],
   ![true, false, false, true], ![true, true, false, false],
   ![true, false, false, true], ![true, false, false, true],
   ![true, true, false, false], ![true, false, false, true],
   ![true, false, false, true], ![true, false, false, true],
   ![true, true, false, false], ![true, true, false, false],
   ![true, false, false, true], ![true, false, false, true],
   ![true, true, false, false], ![true, false, false, true],
   ![true, true, false, false]]

/-- The four darts whose two arcs a band move cuts, in the order `a`, `b`, `c`, `d`: it cuts
`ab` and `cd` and joins `a` to `d` and `b` to `c`. -/
def bandDarts : Fin 2 → Fin 4 → Fin 17 × ZMod 4 :=
  ![![(3, 1), (7, 1), (11, 1), (15, 1)], ![(3, 2), (15, 0), (11, 2), (7, 0)]]

/-- The arcs after the band move number `i`. -/
def bandArcs (i : Fin 2) (x : Fin 17 × ZMod 4) : Fin 17 × ZMod 4 :=
  if x = bandDarts i 0 then bandDarts i 3
  else if x = bandDarts i 3 then bandDarts i 0
  else if x = bandDarts i 1 then bandDarts i 2
  else if x = bandDarts i 2 then bandDarts i 1
  else knotArcs x.1 x.2

/-- Both band moves keep the diagram in the plane. -/
theorem isPlanarPairing_bandArcs : ∀ i, Diagram.IsPlanarPairing (bandArcs i) :=
  Fin.forall_fin_two.2 ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        22, 38, 48, 32, 40, 52, 20, 56, 67, 26, 42, 31, 64, 62, 61, 65, 44, 28, 41, 59, 39, 1, 57,
        7, 54, 10, 49, 37, 47, 46, 8, 18, 63, 45, 58, 0, 24, 2, 21, 55, 19, 11, 53, 5, 34, 30, 29,
        17, 27, 66, 60, 3, 43, 25, 36, 6, 23, 35, 16, 4, 15, 14, 33, 51, 12, 50, 9, 13] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel)
      (![0, 5, 6, 16, 14, 0, 9, 11, 0, 0, 1, 8, 0, 9, 5, 12, 12] : Fin 17 → Fin 17)
      0 3 (by decide +kernel) (by decide +kernel) (by decide),
    Diagram.isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        22, 38, 48, 32, 40, 52, 20, 56, 67, 26, 42, 31, 64, 30, 29, 65, 44, 28, 41, 59, 39, 1, 57,
        7, 54, 10, 49, 37, 15, 14, 8, 18, 63, 45, 58, 0, 24, 2, 21, 55, 19, 11, 53, 5, 34, 62, 61,
        17, 27, 66, 60, 3, 43, 25, 36, 6, 23, 35, 16, 4, 47, 46, 33, 51, 12, 50, 9, 13] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel)
      (![8, 10, 7, 7, 4, 14, 2, 4, 11, 13, 4, 4, 15, 10, 4, 11, 3] : Fin 17 → Fin 17)
      4 3 (by decide +kernel) (by decide +kernel) (by decide)⟩

/-- Followed backwards an arc leads to its first dart. -/
theorem bandArcs_bandArcs : ∀ i x, bandArcs i (bandArcs i x) = x := by decide +kernel

/-- An arc has two different darts as ends. -/
theorem bandArcs_ne : ∀ i x, bandArcs i x ≠ x := by decide +kernel

/-- An arc runs out of one of its two ends. -/
theorem knotOut_bandArcs : ∀ i x,
    knotOut (bandArcs i x).1 (bandArcs i x).2 = !knotOut x.1 x.2 := by decide +kernel

/-- A strand runs out of a crossing opposite to where it comes in. -/
theorem knotOut_add_two : ∀ c k, knotOut c (k + 2) = !knotOut c k := by decide +kernel

/-- The diagram of `J` without its direction. -/
def knotPD : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun x : Fin 17 × ZMod 4 => knotArcs x.1 x.2) :=
    ⟨Diagram.isPlanarPairing_of_natTable (by decide +kernel)
      (fun j => ([
        22, 38, 48, 32, 40, 52, 20, 56, 67, 26, 42, 31, 64, 30, 61, 65, 44, 28, 41, 59, 39, 1, 57,
        7, 54, 10, 49, 37, 47, 14, 8, 18, 63, 45, 58, 0, 24, 2, 21, 55, 19, 11, 53, 5, 34, 62, 29,
        17, 27, 66, 60, 3, 43, 25, 36, 6, 23, 35, 16, 4, 15, 46, 33, 51, 12, 50, 9, 13] : List ℕ).getD j 0)
      (by decide +kernel) (by decide +kernel)
      (![0, 5, 6, 16, 14, 0, 9, 11, 0, 0, 1, 8, 0, 9, 5, 12, 12] : Fin 17 → Fin 17)
      0 3 (by decide +kernel) (by decide +kernel) (by decide)⟩
  ⟨17, fun x => knotArcs x.1 x.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

/-- The oriented diagram with 17 crossings of the knot `J = 17nh₇₄` of Hayden and Sundberg.

See more: hayden-sundberg-khovanov-homology-exotic p.5
See more: hayden-sundberg-khovanov-homology-exotic p.14
See more: hayden-sundberg-khovanov-homology-exotic p.25
Convention: `J` is only drawn and named; the diagram is recovered from the code of the link for `J_{m,n}` and the band of the ribbon concordance; of its two mirror images the one of writhe 3 is read as the source's, and the direction of the knot is a choice, as the discs are sets of points. -/
def knotCode : Σ P : Diagram.PD, P.Orientation :=
  ⟨knotPD,
    { out := fun x => knotOut x.1 x.2
      out_edge := by decide +kernel
      out_opp := by decide +kernel
      loopDir := Fin.elim0 }⟩

/-- The diagram after the band move number `i`, without its direction. -/
def bandPD (i : Fin 2) : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing (bandArcs i)) := ⟨isPlanarPairing_bandArcs i⟩
  ⟨17, bandArcs i, bandArcs_bandArcs i, bandArcs_ne i,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

/-- The oriented diagram after the band move `b` (for `i = 0`) or `b'` (for `i = 1`) on the
diagram of `J`: the band is short and untwisted and lies in a face next to two arcs that run
along it in opposite directions, so it only changes how four darts are joined.  The result is a
diagram of an unlink of two components.

See more: hayden-sundberg-khovanov-homology-exotic p.12
See more: hayden-sundberg-khovanov-homology-exotic p.15
Convention: the bands are only drawn; two short bands of the diagram of `J` that each give an unlink and are exchanged by the half turn of the diagram are read as `b` and `b'`; which of them is called `b` is a choice. -/
def bandCode (i : Fin 2) : Σ P : Diagram.PD, P.Orientation :=
  ⟨bandPD i,
    { out := fun x => knotOut x.1 x.2
      out_edge := knotOut_bandArcs i
      out_opp := fun x => knotOut_add_two x.1 x.2
      loopDir := Fin.elim0 }⟩

/-- The saddle along the band number `i`: every crossing with its darts persists. -/
def bandStep (i : Fin 2) : MovieStep knotCode (bandCode i) :=
  (MoveKind.saddle, fun x y => (x.1 : ℕ) = (y.1 : ℕ) ∧ x.2 = y.2, fun (j : Fin 0) _ => j.elim0,
    fun (j : Fin 0) _ => j.elim0, fun _ (j : Fin 0) => j.elim0)

/-- The diagram of the empty link. -/
def emptyCode : Σ P : Diagram.PD, P.Orientation :=
  ⟨⟨0, fun x => x.1.elim0, fun x => x.1.elim0, fun x => x.1.elim0,
      Diagram.PD.overOfOdd fun c => c.elim0, Diagram.PD.overOfOdd_rot _, 0⟩,
    { out := fun x => x.1.elim0
      out_edge := fun x => x.1.elim0
      out_opp := fun x => x.1.elim0
      loopDir := Fin.elim0 }⟩

/-- The movie has no birth and no saddle: its steps are planar isotopies, Reidemeister moves and
deaths. -/
def IsCappingMovie : {X Y : Σ P : Diagram.PD, P.Orientation} → Knot.Movie X Y → Prop
  | _, _, @Quiver.Path.nil _ movieQuiver _ => True
  | _, _, @Quiver.Path.cons _ movieQuiver _ _ _ m s =>
    IsCappingMovie m ∧
      (s.kind = MoveKind.isotopy ∨ s.kind = MoveKind.reidemeister ∨ s.kind = MoveKind.death)

/-- The movie that begins with the saddle along the band number `i` and goes on with `m`. -/
def bandMovie (i : Fin 2) (m : Knot.Movie (bandCode i) emptyCode) :
    Knot.Movie knotCode emptyCode :=
  @Quiver.Path.comp _ movieQuiver _ _ _ ((Movie.nil knotCode).snoc (bandStep i)) m

/-- The set `D` is a **disc described by the band move** number `i` on the frame `F` of the
diagram of `J`: in the ball, seen as `S³ × [0, 1]` with a small ball filled in, it is a cobordism
from the knot to the empty link that begins with the saddle along the band and goes on with a
movie of isotopies and deaths only, which caps off the unlink.

See more: hayden-sundberg-khovanov-homology-exotic p.12
Convention: the disc is a set of points in the shell of radii `1 / 2` and `1`, at heights read by `Knot.LinkCobordism.ballSurface`; every cobordism isotopic rel boundary to the one of such a movie counts; of the oriented surface only the points are kept. -/
def IsBandDisc (i : Fin 2) (F : Frame knotCode) (D : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ (Z : Frame emptyCode) (J : List (Σ Y : Σ P : Diagram.PD, P.Orientation, Frame Y))
    (m : Knot.Movie (bandCode i) emptyCode) (S : LinkCobordism F.link Z.link)
    (E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0)
    (C : LinkCobordism F.link E),
    IsCappingMovie m ∧ (bandMovie i m).Represents F J Z S ∧
      C.carrier = S.carrier ∧ D = C.orientedBallSurface.carrier

/-- The knot `K` of the 3-sphere and the subsets `D`, `D'` of the ball are **the knot `J` and the
slice discs `D`, `D'` of Hayden and Sundberg**: `K` is drawn by the diagram of `J`, and from this
one drawing the band moves `b` and `b'` describe `D` and `D'`.

See more: hayden-sundberg-khovanov-homology-exotic p.4
See more: hayden-sundberg-khovanov-homology-exotic p.12
Convention: `J` stands for every knot avoiding the pole whose projection has this diagram, and `D`, `D'` for the discs up to isotopy rel boundary in the shell; `K` is compared as a set of points, its parametrization being free. -/
def IsDiscPair (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (D D' : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ F : Frame knotCode, K.carrier = stereoInv '' F.link.carrier ∧
    IsBandDisc 0 F D ∧ IsBandDisc 1 F D'

end Knot.HaydenSundberg

end
