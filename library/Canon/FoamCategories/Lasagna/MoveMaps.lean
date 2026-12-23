/-
The chain maps of the elementary steps of movies of drawn diagrams.
-/
import Canon.FoamCategories.Lasagna.LinkHomology
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleFoams
import Mathlib.Analysis.Convex.Strict
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Chain maps of planar isotopies, Reidemeister moves and flat pieces

The chain maps between the foam complexes of two uncoloured drawn diagrams that the elementary
steps of a movie induce, with their signs fixed.

## Main definitions

* `FoamCat.GradedChainMap.component`: the part of a chain map between two resolutions.
* `FoamCat.AgreeOutside`: two diagrams are the same outside a disc.
* `FoamCat.IsLocalMapWith`: a chain map made of pieces of foam in a disc.
* `FoamCat.IsTangleEquivalence`: pieces that give equivalences whatever lies outside.
* `FoamCat.IsFirstMove`, `FoamCat.IsSecondMove`, `FoamCat.IsThirdMove`: the parts of two diagrams in
  a disc differ by a Reidemeister move.
* `FoamCat.CarriesDiagram`: an isotopy of the plane ends with one diagram carried onto another.
* `FoamCat.IsIsotopyMap`: the map of an isotopy of the plane with a renumbering of crossings.
* `FoamCat.IsReidemeisterMap`: the map of a Reidemeister move.
* `FoamCat.IsFlatMap`: the map of a flat piece without crossings, such as a birth, death or saddle.

## Maps of Reidemeister moves

The diagrams agree outside the disc and differ inside by a first, second or third move, made or
undone.  The map is a matrix of foams in the disc, its entries numbered by the choices at the
crossings there.  This matrix and one for the way back are inverse up to homotopy whatever lies
outside, and they have the entries of the move.  For first and second moves these are all entries.
Of a third move the source itself says that its maps are those which are the identity between the
resolutions without thick edges.  They form a line, with parameter `y` there, and it takes the one
at `y = 0`, which is filtered.

A positive move in a round disc has a map once its diagrams are redrawn:
`ComplementaryLemmas.MoveEvents.hasMoveMaps`.  For `2 ≤ N` any two maps of one move are homotopic: for
first and second moves this is `FurtherTheory.isHomotopic_of_isReidemeisterMap`, for all moves
between drawn links `FurtherTheory.isHomotopic_of_isTracedBy`.  Each move that the source draws has
exactly one map, the source's matrix: `FoamCat.isReidemeisterMap_iff_of_isSourceMatrix`.
-/

open GlFoam

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ}

open Classical in
/-- The part of a chain map from the resolution `r` to the resolution `r'`; it is zero unless the
two lie in one homological degree. -/
noncomputable def GradedChainMap.component (f : GradedChainMap N D D' d) (r : D.State)
    (r' : D'.State) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r') :=
  if h : D'.stateDegree r' = D.stateDegree r then
    (LinearMap.proj (⟨r', h⟩ : {s : D'.State // D'.stateDegree s = D.stateDegree r})).comp
      ((f.toFun (D.stateDegree r)).comp
        (LinearMap.single (SymPoly N ℤ)
          (fun s : {s : D.State // D.stateDegree s = D.stateDegree r} =>
            StateSpace N ℤ (D.resolution s.1)) ⟨r, rfl⟩))
  else 0

/-- The segment lies in the disc. -/
def InDisc (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e : Fin D.numEdges) : Prop :=
  D.tail e ∈ U ∧ D.head e ∈ U

/-- The ends of the crossing `c`. -/
def corners (D : DrawnDiagram) (c : Fin D.numCrossings) : Set (ℝ × ℝ) :=
  {D.tail (D.overEdge c), D.head (D.overEdge c), D.tail (D.underEdge c), D.head (D.underEdge c)}

/-- The diagram fits the disc `U`, with its crossings numbered below `m` outside: there are at
least `m`; a segment lies in the disc or misses its interior; the crossings numbered below `m`
have their quadrilaterals outside the interior and the others lie in the disc. -/
def FitsDisc (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  m ≤ D.numCrossings ∧
    (∀ e, InDisc D U e ∨ segment ℝ (D.tail e) (D.head e) ∩ interior U = ∅) ∧
    (∀ c : Fin D.numCrossings, (c : ℕ) < m → convexHull ℝ (corners D c) ∩ interior U = ∅) ∧
    ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
      InDisc D U (D.overEdge c) ∧ InDisc D U (D.underEdge c)

/-- Two uncoloured diagrams are the same outside the compact strictly convex disc `U` with interior
points, where both have the same `m` crossings with the same numbers, their other crossings being
inside: both fit the disc and have the same segments that are not in it.  Strict convexity keeps
the walls over the outside, however they are triangulated, out of the piece in the disc. -/
def AgreeOutside (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  StrictConvex ℝ U ∧ IsCompact U ∧ (interior U).Nonempty ∧ D.IsUncoloured ∧ D'.IsUncoloured ∧
    FitsDisc D U m ∧ FitsDisc D' U m ∧
    {x | ∃ e, ¬InDisc D U e ∧ x = (D.tail e, D.head e)} =
      {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} ∧
    ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
      D.tail (D.overEdge c) = D'.tail (D'.overEdge c') ∧
      D.head (D.overEdge c) = D'.head (D'.overEdge c') ∧
      D.tail (D.underEdge c) = D'.tail (D'.underEdge c') ∧
      D.head (D.underEdge c) = D'.head (D'.underEdge c')

/-- The choices of a state at the crossings numbered from `m` on. -/
def innerState (D : DrawnDiagram) (m : ℕ) (r : D.State) (i : ℕ) : ℕ :=
  if h : m + i < D.numCrossings then (r ⟨m + i, h⟩ : ℕ) else 0

/-- The two states make the same choices at the first `m` crossings. -/
def SameOuter (D D' : DrawnDiagram) (m : ℕ) (r : D.State) (r' : D'.State) : Prop :=
  ∀ (c : Fin D.numCrossings) (c' : Fin D'.numCrossings), (c : ℕ) = c' → (c : ℕ) < m →
    (r c : ℕ) = r' c'

/-- The chain map is made of the given pieces: it joins only resolutions that agree outside the
disc, and between two such it is the combination of the pieces for their choices inside, glued to
the walls over whatever lies outside. -/
def IsLocalMapWith (U : Set (ℝ × ℝ)) (m : ℕ) (terms : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N))
    (f : GradedChainMap N D D' d) : Prop :=
  ∀ (r : D.State) (r' : D'.State),
    (¬SameOuter D D' m r r' → f.component r r' = 0) ∧
    (SameOuter D D' m r r' →
      ∃ W : Fin (terms (innerState D m r) (innerState D' m r')).length →
          FoamBetween (D.resolution r) (D'.resolution r'),
        (∀ k, LocalTerm.IsRealizedBy
          ((terms (innerState D m r) (innerState D' m r')).get k) U (W k)) ∧
        f.component r r' = ∑ k, ((terms (innerState D m r) (innerState D' m r')).get k).coeff •
          StateSpace.foamMap N ℤ (W k))

/-- The diagrams `D` and `E` are the same inside the disc: they have the same segments there, and
as many crossings, those numbered from `m` and from `m'` on, the same in this order. -/
def SameInside (D E : DrawnDiagram) (U : Set (ℝ × ℝ)) (m m' : ℕ) : Prop :=
  {x | ∃ e, InDisc D U e ∧ x = (D.tail e, D.head e)} =
      {x | ∃ e, InDisc E U e ∧ x = (E.tail e, E.head e)} ∧
    D.numCrossings + m' = E.numCrossings + m ∧
    ∀ (c : Fin D.numCrossings) (c' : Fin E.numCrossings), m ≤ (c : ℕ) →
      (c : ℕ) + m' = c' + m →
      D.tail (D.overEdge c) = E.tail (E.overEdge c') ∧
      D.head (D.overEdge c) = E.head (E.overEdge c') ∧
      D.tail (D.underEdge c) = E.tail (E.underEdge c') ∧
      D.head (D.underEdge c) = E.head (E.underEdge c')

/-- The two families of pieces give maps inverse up to homotopy in every pair of diagrams that
agree outside the disc and are those two tangles inside: they are maps of the tangles in the
disc, natural in what lies outside. -/
def IsTangleEquivalence (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  ∀ (E E' : DrawnDiagram) (m' : ℕ), AgreeOutside E E' U m' → SameInside D E U m m' →
    SameInside D' E' U m m' →
    ∃ (f : GradedChainMap N E E' 0) (g : GradedChainMap N E' E 0),
      IsLocalMapWith U m' tf f ∧ IsLocalMapWith U m' tg g ∧ f.IsHomotopyInverse g

/-- The term is two disjoint discs without dots, with coefficient one: the sheet `A`, which goes
from height `0` to height `1`, and `B`, which has no point at height `h`.  So `B` is a cup if
`h = 0` and a cap if `h = 1`. -/
def IsSheetBeside (T : LocalTerm N) (h : ℝ) (A B : Set ((ℝ × ℝ) × ℝ)) : Prop :=
  T.coeff = 1 ∧ T.dots = [] ∧ T.support = A ∪ B ∧ Disjoint A B ∧
    Nonempty (A ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) ∧
    Nonempty (B ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) ∧
    (∃ p ∈ A, p.2 = 0) ∧ (∃ p ∈ A, p.2 = 1) ∧ ∀ p ∈ B, p.2 ≠ h

/-- The entry is a cup beside a sheet. -/
def IsCup (L : List (LocalTerm N)) : Prop :=
  ∃ T A B, IsSheetBeside T 0 A B ∧ L = [T]

/-- The entry is a cap beside a sheet. -/
def IsCap (L : List (LocalTerm N)) : Prop :=
  ∃ T A B, IsSheetBeside T 1 A B ∧ L = [T]

/-- The value of a sphere of thickness one with `n` dots. -/
noncomputable def sphereValue (N n : ℕ) : SymPoly N ℤ :=
  DecoratedFoam.polynomialValue
    { Witness.sphere 1 one_pos with
      decoration := fun _ => ⟨MvPolynomial.esymm _ ℤ 1 ^ n,
        pow_mem (MvPolynomial.esymm_isSymmetric _ _ 1) _⟩ } N ℤ

/-- The `c i k`, for `i + k < N`, are the coefficients of neck cutting: a tube of thickness one is
the sum of the `c i k` times two discs, one with `i` dots and one with `k` dots.  So closing the
second end of the tube by a disc with `j` dots leaves a disc with `j` dots. -/
def _root_.Supplements.IsNeckCutting (N : ℕ) (c : ℕ → ℕ → SymPoly N ℤ) : Prop :=
  ∀ i < N, ∀ j < N, ∑ k ∈ Finset.range (N - i), c i k * sphereValue N (k + j) =
    if i = j then 1 else 0

/-- The foam of `T` decorated with the sum of the `c i k` times `Y ^ i X ^ k`, for `i + k < N`,
where `X` is a dot at `x` and `Y` one at `y`. -/
def decorated (c : ℕ → ℕ → SymPoly N ℤ) (T : LocalTerm N) (x y : (ℝ × ℝ) × ℝ) :
    List (LocalTerm N) :=
  (List.range N).flatMap fun i => (List.range (N - i)).map fun k =>
    (c i k, T.pieces, List.replicate i (y, 1) ++ List.replicate k (x, 1))

/-- The entry is the decorated cup beside a sheet: the decoration is that of neck cutting, where `X`
is on the sheet and `Y` on the cup. -/
def IsDecoratedCup (L : List (LocalTerm N)) : Prop :=
  ∃ c T A B, Supplements.IsNeckCutting N c ∧ IsSheetBeside T 0 A B ∧
    ∃ x ∈ A, ∃ y ∈ B, L = decorated c T x y

/-- The entry is the decorated cap beside a sheet: the decoration is that of neck cutting, where `X`
is on the sheet and `Y` on the cap. -/
def IsDecoratedCap (L : List (LocalTerm N)) : Prop :=
  ∃ c T A B, Supplements.IsNeckCutting N c ∧ IsSheetBeside T 1 A B ∧
    ∃ x ∈ A, ∃ y ∈ B, L = decorated c T x y

/-- The entry is `ε` times a foam without dots whose part of thickness two is one disc. -/
def IsDigon (ε : ℤ) (L : List (LocalTerm N)) : Prop :=
  ∃ T : LocalTerm N, T.coeff = (ε : SymPoly N ℤ) ∧ T.dots = [] ∧
    Nonempty ((⋃ p ∈ {p ∈ T.pieces | p.2 = 2}, convexHull ℝ (Set.range p.1) :
      Set ((ℝ × ℝ) × ℝ)) ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) ∧ L = [T]

/-- The entry is the identity foam of the strands: discs, each going from height `0` to height `1`,
with coefficient one and no dots. -/
def IsIdentity (L : List (LocalTerm N)) : Prop :=
  ∃ T : LocalTerm N, T.IsDiscs True ∧ L = [T]

/-- The segments `e` and `e'` follow each other inside the disc, in either order. -/
def DiscNeighbours (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e e' : Fin D.numEdges) : Prop :=
  InDisc D U e ∧ InDisc D U e' ∧ (D.tail e' = D.head e ∨ D.tail e = D.head e')

/-- The segments `e` and `e'` lie on one arc of the diagram in the disc. -/
def SameArc (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e e' : Fin D.numEdges) : Prop :=
  Relation.ReflTransGen (DiscNeighbours D U) e e'

/-- The part in the disc consists of `a` arcs, each entering it, none closed, with exactly `k`
crossings; if there are several arcs no arc crosses itself, and with three no two crossings are
of the same two arcs. -/
def IsMoveShape (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (m a k : ℕ) : Prop :=
  let entries := {e | InDisc D U e ∧ ∀ e', D.head e' = D.tail e → ¬InDisc D U e'}
  D.numCrossings = m + k ∧ entries.ncard = a ∧
    (∀ e, InDisc D U e → ∃ x ∈ entries, SameArc D U x e) ∧
    (2 ≤ a → ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
      ¬SameArc D U (D.overEdge c) (D.underEdge c)) ∧
    (a = 3 → ∀ c c' : Fin D.numCrossings, m ≤ (c : ℕ) → m ≤ (c' : ℕ) →
      (SameArc D U (D.overEdge c) (D.overEdge c') ∧ SameArc D U (D.underEdge c) (D.underEdge c') ∨
        SameArc D U (D.overEdge c) (D.underEdge c') ∧ SameArc D U (D.underEdge c) (D.overEdge c')) →
      c = c')

/-- The strands in the disc lie in layers: the height `h` is constant along each of them, and at a
crossing the over strand is the higher one. -/
def LiesInLayers (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℤ) : Prop :=
  (∀ e, InDisc D U e → h (D.head e) = h (D.tail e)) ∧
    ∀ c, InDisc D U (D.overEdge c) → h (D.tail (D.underEdge c)) < h (D.tail (D.overEdge c))

/-- The strands of both diagrams lie in the same layers. -/
def LieInSameLayers (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ h h', LiesInLayers D U h ∧ LiesInLayers D' U h' ∧ Set.EqOn h h' (interior U)ᶜ

/-- Inside the disc the diagram leads from the segment `e` on to the segment `e'`. -/
def LeadsOn (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e e' : Fin D.numEdges) : Prop :=
  Relation.TransGen (fun e e' => InDisc D U e ∧ InDisc D U e' ∧ D.tail e' = D.head e) e e'

/-- The crossing `c` in the disc is passed by one strand, the moving one: at the other crossings
there this strand runs from the lower left to the upper right, above at all of them or below. -/
def IsInternalCrossing (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (c : Fin D.numCrossings) : Prop :=
  InDisc D U (D.overEdge c) ∧ ∀ b b', InDisc D U (D.overEdge b) → InDisc D U (D.overEdge b') →
    b ≠ c → b' ≠ c →
      SameArc D U (D.leftStrand b) (D.leftStrand b') ∧ (D.IsPositive b ↔ D.IsPositive b')

/-- The over strand of the crossing `c` meets another strand after `c` inside the disc. -/
def MeetsLater (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (c : Fin D.numCrossings) : Prop :=
  ∃ b, LeadsOn D U (D.overEdge c) (D.overEdge b) ∨ LeadsOn D U (D.overEdge c) (D.underEdge b)

/-- **First move**: in the disc `D` has one strand without crossings, and `D'` has one with a
crossing, a curl. -/
def IsFirstMove (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  IsMoveShape D U m 1 0 ∧ IsMoveShape D' U m 1 1

/-- **Second move**: in the disc `D` has two strands without crossings, and in `D'` one of them
crosses over the other twice.  Like the other moves this says nothing of the segments outside the
disc: that they are the same is `AgreeOutside`, which `IsReidemeisterMap` asks for as well. -/
def IsSecondMove (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) : Prop :=
  IsMoveShape D U m 2 0 ∧ IsMoveShape D' U m 2 2 ∧ LieInSameLayers D D' U

/-- **Third move**: three strands in layers cross pairwise in the disc, and the moving one passes
the crossing of the two others, `c` in `D` and `c'` in `D'`: it meets the upper of them before this
crossing on one side of the move and after it on the other. -/
def IsThirdMove (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ) (c : Fin D.numCrossings)
    (c' : Fin D'.numCrossings) : Prop :=
  IsMoveShape D U m 3 3 ∧ IsMoveShape D' U m 3 3 ∧ LieInSameLayers D D' U ∧
    IsInternalCrossing D U c ∧ IsInternalCrossing D' U c' ∧ (MeetsLater D U c ↔ ¬MeetsLater D' U c')

/-- **Entries of a first move.**  A positive curl has the cup and, back, the decorated cap; a
negative one has the decorated cup and, back, the cap.  These are the entries between the strand and
the curl without a thick edge, and there are no others. -/
def HasFirstEntries (D' : DrawnDiagram) (m : ℕ)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  (∀ c : Fin D'.numCrossings, (c : ℕ) = m →
    (D'.IsPositive c → IsCup (tf 0 0) ∧ IsDecoratedCap (tg 0 0)) ∧
    (¬D'.IsPositive c → IsDecoratedCup (tf 0 0) ∧ IsCap (tg 0 0))) ∧
  ∀ s, s 0 ≠ 0 → tf 0 s = [] ∧ tg s 0 = []

/-- Two strands in the disc run the same way: both meet two of its crossings in one order. -/
def RunsParallel (D : DrawnDiagram) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ c c', LeadsOn D U (D.overEdge c) (D.overEdge c') ∧ LeadsOn D U (D.underEdge c) (D.underEdge c')

/-- The choices of the thick edge at two crossings. -/
def bothThick (i : ℕ) : ℕ :=
  if i < 2 then 1 else 0

/-- **Entries of a second move.**  Between the resolutions without thick edges they are identities
if the strands run the same way, and otherwise a saddle beside a cup and, back, a saddle beside a
cap.  To the resolution with two thick edges there is minus the sign of the first crossing times the
foam whose part of thickness two is a disc, for strands that run the same way a zip after which a
digon is opened, and back this sign times the reverse.  There are no others. -/
def HasSecondEntries (D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  (RunsParallel D' U → IsIdentity (tf 0 0) ∧ IsIdentity (tg 0 0)) ∧
  (¬RunsParallel D' U → IsCup (tf 0 0) ∧ IsCap (tg 0 0)) ∧
  (∀ c : Fin D'.numCrossings, (c : ℕ) = m →
    IsDigon (-D'.crossingSign c) (tf 0 bothThick) ∧
      IsDigon (D'.crossingSign c) (tg bothThick 0)) ∧
  ∀ s, s 0 ≠ s 1 → tf 0 s = [] ∧ tg s 0 = []

/-- The entries that change the internal homological degree all change it in one direction.  It is
minus the sign of the crossing `c`, and of `c'`, times the choice there. -/
def IsFilteredAt (m : ℕ) (c : Fin D.numCrossings) (c' : Fin D'.numCrossings)
    (t : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  (∀ x y, D.crossingSign c * x ((c : ℕ) - m) < D'.crossingSign c' * y ((c' : ℕ) - m) → t x y = []) ∨
    ∀ x y, D'.crossingSign c' * y ((c' : ℕ) - m) < D.crossingSign c * x ((c : ℕ) - m) → t x y = []

/-- **Entries of a third move** that passes the crossing `c`, and `c'` after it.  Between the
resolutions without thick edges they are identities, and the maps are filtered by the internal
homological degree, that of the crossing passed. -/
def HasThirdEntries (m : ℕ) (c : Fin D.numCrossings) (c' : Fin D'.numCrossings)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  IsIdentity (tf 0 0) ∧ IsIdentity (tg 0 0) ∧ IsFilteredAt m c c' tf ∧ IsFilteredAt m c' c tg

/-- The diagrams differ by a Reidemeister move in the disc, made or undone, and the foams `tf` from
`D` to `D'` and `tg` back are the entries of its maps. -/
def IsMoveMatrix (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (m : ℕ)
    (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)) : Prop :=
  IsFirstMove D D' U m ∧ HasFirstEntries D' m tf tg ∨
    IsFirstMove D' D U m ∧ HasFirstEntries D m tg tf ∨
    IsSecondMove D D' U m ∧ HasSecondEntries D' U m tf tg ∨
    IsSecondMove D' D U m ∧ HasSecondEntries D U m tg tf ∨
    ∃ c c', IsThirdMove D D' U m c c' ∧ HasThirdEntries m c c' tf tg

/-- The chain map of a Reidemeister move in the disc `U`.  For `2 ≤ N` it is the source's: the
first, second and third moves that the source draws have the maps with its matrices, for third moves
the one at `y = 0`, and no others, whatever lies outside the disc:
`FoamCat.isReidemeisterMap_iff_of_isSourceMatrix`.  At `xⱼ = 0` the polynomial on its decorated cups
and caps is minus the sum of the `X ^ a Y ^ b` with `a + b = N - 1`
(`Supplements.IsNeckCutting.constantCoeff_eq`).  The map is a homotopy equivalence, and the map of
the move backwards is an inverse up to homotopy (`FoamCat.IsReidemeisterMap.exists_inverse`).

Convention: the source's equivariant version: neck cutting has lower terms, which vanish with the variables; a sphere with N-1 dots is -1 (Robert–Wagner; source: 1), so decorated discs carry a minus; third moves: identity between parallel resolutions (the line in y) and filtered by internal degree (only y=0 is); in full: decorated cups and caps carry the polynomial that cuts a tube: minus the sum of the X^a Y^b in Robert–Wagner's evaluation; equivariant evaluation (source: xⱼ = 0); third moves: filtered maps, the source's at y=0, entries with thick edges up to homotopy; third moves are filtered by internal degree in either direction (the source's lemma reverses it), their entries with thick edges those of any equivalence natural outside (all homotopic); they are of the source's four types and their inverses, the cyclic and other ones being composites; antiparallel second moves too; symmetric coefficients; +1 on plain discs (no -f); q as Khovanov–Rozansky's, which first moves keep; outside crossings first.

See more: mww-invariants-4-manifolds p.14
See more: mww-invariants-4-manifolds p.16
See more: mww-invariants-4-manifolds p.17
See more: mww-invariants-4-manifolds p.12
See more: robert-wagner-closed-formula-evaluation p.42 -/
def IsReidemeisterMap (U : Set (ℝ × ℝ)) (f : GradedChainMap N D D' 0) : Prop :=
  ∃ (m : ℕ) (tf tg : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)), AgreeOutside D D' U m ∧
    IsLocalMapWith U m tf f ∧ IsTangleEquivalence D D' U m tf tg ∧ IsMoveMatrix D D' U m tf tg

open Classical in
/-- The Koszul sign of renumbering the crossings by `σ` on the state `r`. -/
noncomputable def renumberSign (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : D.State) : ℤ :=
  (((∑ x ∈ Finset.univ.filter (fun x : Fin D.numCrossings × Fin D.numCrossings =>
      x.1 < x.2 ∧ σ x.2 < σ x.1), (((r x.1 : ℕ) * (r x.2 : ℕ) : ℕ) : ℤ)).negOnePow : ℤˣ) : ℤ)

/-- The points of the segments that take part in no crossing. -/
def plainSupport (D : DrawnDiagram) : Set (ℝ × ℝ) :=
  ⋃ e ∈ {e | D.IsPlain e}, segment ℝ (D.tail e) (D.head e)

/-- At time one the isotopy `ψ` has carried `D` onto `D'`, the crossing `c` to the crossing `σ c`
of the same sign: the start and the end of the over and of the under segment of a crossing go to
those of its image, and the segments in no crossing go onto those of `D'`, a point further along
one of them to a point further along.  Between the corners of a crossing a diagram is determined
by these data, and only the resolutions are followed there. -/
def CarriesDiagram (D D' : DrawnDiagram) (ψ : PlaneIsotopy)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) : Prop :=
  (∀ c, ψ.toFun 1 (D.tail (D.overEdge c)) = D'.tail (D'.overEdge (σ c)) ∧
    ψ.toFun 1 (D.head (D.overEdge c)) = D'.head (D'.overEdge (σ c)) ∧
    ψ.toFun 1 (D.tail (D.underEdge c)) = D'.tail (D'.underEdge (σ c)) ∧
    ψ.toFun 1 (D.head (D.underEdge c)) = D'.head (D'.underEdge (σ c))) ∧
  (∀ c, D'.IsPositive (σ c) ↔ D.IsPositive c) ∧
  ψ.toFun 1 '' plainSupport D = plainSupport D' ∧
  ∀ e e', D.IsPlain e → D'.IsPlain e' → ∀ s t s' t' : ℝ, s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
    s' ∈ Set.Icc 0 1 → t' ∈ Set.Icc 0 1 →
    ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) s) =
      AffineMap.lineMap (D'.tail e') (D'.head e') s' →
    ψ.toFun 1 (AffineMap.lineMap (D.tail e) (D.head e) t) =
      AffineMap.lineMap (D'.tail e') (D'.head e') t' →
    s < t → s' < t'

/-- The chain map is made of the traces of the isotopy `φ`, which carries the uncoloured diagram `D`
onto `D'` and the crossing `c` to the crossing `σ c`: it joins matched resolutions only, and between
two such it is the map of the trace, with the sign of reordering the tensor factors.  The traces
have to be foams, so the isotopy is at rest near the times `0` and `1` and piecewise linear. -/
def IsTracingMap (φ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (f : GradedChainMap N D D' 0) : Prop :=
  D.IsUncoloured ∧ D'.IsUncoloured ∧ CarriesDiagram D D' φ σ ∧
    ∀ (r : D.State) (r' : D'.State),
      ((∃ c, (r c : ℕ) ≠ r' (σ c)) → f.component r r' = 0) ∧
      ((∀ c, (r c : ℕ) = r' (σ c)) → ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        IsTraceFoam φ W ∧ f.component r r' = renumberSign σ r • StateSpace.foamMap N ℤ W)

/-- The chain map of an isotopy `ψ` of the plane that carries the uncoloured diagram `D` onto
`D'`, orientations and crossing signs included, the crossing `c` to the crossing `σ c` and each
resolution onto the matched one: on every resolution the trace of the isotopy, with the sign of
reordering the tensor factors.  The signs being kept, matched resolutions lie in one homological
degree.

The isotopy may move at all times and bend segments.  Its traces become foams when it is followed
by an isotopy `χ` that leaves the resolutions of `D'` in place at the end; all such isotopies give
the same map (`FoamCat.IsIsotopyMap.toFun_eq`).  If the traces of `ψ` are foams themselves, the map
is the one made of these traces (`FoamCat.isIsotopyMap_iff_isTracingMap`).  Such maps exist: if
crossings share no corner, every isotopy that carries `D` onto `D'`, the two segments of each
crossing onto those of its image, ends on the plain segments and at the corners like isotopies that
have a map, and they all have the same one (`FoamCat.CarriesDiagram.existsUnique_isIsotopyMap`).
The map of one isotopy after another is the composite of their maps
(`FoamCat.IsIsotopyMap.trans_iff`).

See more: mww-invariants-4-manifolds p.11
Convention: links are uncoloured, every label being 1, as in the source's complexes; planar isotopies include subdividing segments; formal reorderings of crossings are the same step with the constant isotopy, their sign that of permuting factors of degrees the choices. -/
def IsIsotopyMap (ψ : PlaneIsotopy) (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (f : GradedChainMap N D D' 0) : Prop :=
  CarriesDiagram D D' ψ σ ∧ ∃ χ φ : PlaneIsotopy,
    (∀ r, ∀ x ∈ webSupport (D'.resolution r), χ.toFun 1 x = x) ∧
      (∀ t x, φ.toFun t x = χ.toFun t (ψ.toFun t x)) ∧ IsTracingMap φ σ f

/-- The chain map of a flat piece `T` of surface, of thickness one, over the disc `U`, in which
neither diagram has a crossing: on every resolution the piece inside and walls outside, with
coefficient one.  Births,
deaths and saddles are of this kind.  As an event a death has minus this map
(`FoamCat.IsFlatEvent`), so in the maps of link cobordisms a sphere with `N - 1` dots is `1`, as in
the source: `FoamCat.RoundCircle.exists_isFlatMap_sphere_eq_id`.  The shape of the piece determines
the map (`FloerLinks.FlatMap.toFun_eq_of_relHomeomorph`), and births, deaths and saddles have
such maps (`FloerLinks.MorseFlat.exists_isFlatMap_birth`,
`FloerLinks.MorseFlat.exists_isFlatMap_death`,
`FloerLinks.MorseFlat.SquareInDisc.exists_isFlatMap_saddle`).  The map of two pieces on top of
each other is the composite of their maps (`FloerLinks.FlatMap.isFlatMap_compose`), so a piece
that a movie of births, deaths and saddles sweeps out has the composite of theirs.

See more: mww-invariants-4-manifolds p.12
Convention: departure: a sphere with N-1 dots is -1, so dotted caps and cups are minus the source's; undecorated cups, caps and saddles have coefficient one. Any flat crossingless piece in a disc is allowed, a composite of Morse moves. -/
def IsFlatMap (U : Set (ℝ × ℝ)) (T : LocalTerm N) (f : GradedChainMap N D D' d) : Prop :=
  ∃ m, AgreeOutside D D' U m ∧ D.numCrossings = m ∧ D'.numCrossings = m ∧ T.coeff = 1 ∧
    T.dots = [] ∧ (∀ p ∈ T.pieces, p.2 = 1) ∧ ∀ (r : D.State) (r' : D'.State),
      (¬SameOuter D D' m r r' → f.component r r' = 0) ∧
      (SameOuter D D' m r r' → ∃ W : FoamBetween (D.resolution r) (D'.resolution r'),
        T.IsRealizedBy U W ∧ f.component r r' = StateSpace.foamMap N ℤ W)

end FoamCat
