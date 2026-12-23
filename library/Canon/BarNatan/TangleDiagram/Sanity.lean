/-
Tests for tangle diagrams in a disk.
-/
import Canon.BarNatan.OrientedTangle
import Canon.BarNatan.TangleDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarEuler
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.BarNatan.RegionCocycle
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.RegionTree
import Canon.Lemmas.BarNatan.Through

namespace BarNatan.TangleDiagramSanity

open BarNatan TangleDiagram

/-! ### Diagrams used in the tests -/

/-- The standard diagram of the trefoil with three crossings in a disk, drawn as the closure of
a braid with two strands that cross three times.  At every crossing the dart `0` is the lower
right one, so that the strand through the darts `1` and `3` runs from the lower left to the upper
right; it passes over iff `b`, and for `b = true` the knot is the right-handed trefoil.  The
regions `0`, `2`, `4` are the three bigons, `1` is the triangle in the middle, and `3` is the
region outside, in which the boundary of the disk lies. -/
def trefoil (b : Bool) : TangleDiagram 0 :=
  ofTable 0 3 ![9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6] (fun _ => b) 5
    ![0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 0, 3] 3

/-- The standard diagram of the trefoil placed in the disk so that the boundary of the disk lies
in one of the three bigons, the region `0`: the same crossings, arcs and regions as `trefoil`,
with another region at the base point of the disk. -/
def trefoilBigon (b : Bool) : TangleDiagram 0 :=
  ofTable 0 3 ![9, 4, 7, 10, 1, 8, 11, 2, 5, 0, 3, 6] (fun _ => b) 5
    ![0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 0, 3] 0

/-- The standard diagram of the Hopf link with two crossings, drawn as the closure of a braid
with two strands that cross twice; the darts are placed as in `trefoil`. -/
def hopf (b : Bool) : TangleDiagram 0 :=
  ofTable 0 2 ![5, 4, 7, 6, 1, 0, 3, 2] (fun _ => b) 4 ![0, 1, 2, 3, 2, 1, 0, 3] 3

/-- The standard diagram of the figure-eight knot with four crossings; at every crossing the
strand through the darts `1` and `3` passes over. -/
def figureEight : TangleDiagram 0 :=
  ofTable 0 4 ![11, 12, 7, 6, 15, 8, 3, 2, 5, 14, 13, 0, 1, 10, 9, 4] (fun _ => true) 6
    ![0, 1, 2, 3, 2, 4, 0, 3, 0, 4, 5, 1, 2, 1, 5, 4] 3

/-- A closed curve with one crossing, in the shape of the digit eight lying on its side: the
darts `0` and `1` are joined by one lobe and the darts `2` and `3` by the other.  The regions `1`
and `2` are the insides of the lobes, and the boundary of the disk lies in the region `0`. -/
def curl (b : Bool) : TangleDiagram 0 :=
  ofTable 0 1 ![1, 0, 3, 2] (fun _ => b) 3 ![0, 1, 0, 2] 0

/-- Two strands across a disk with four ends that cross once: the end `p` is joined to the dart
`p` of the crossing. -/
def crossing (b : Bool) : TangleDiagram 4 :=
  ofTable 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (fun _ => b) 4 ![0, 1, 2, 3, 3, 0, 1, 2] 3

/-- The arcs of two closed curves that cross each other in one point only: each of the two
strands through the crossing returns to it on the opposite side.  Two closed curves in a disk
cross an even number of times, so these are not the arcs of a tangle diagram. -/
def virtualArcs : ArcDiagram (Fin 1) (fun _ => 4) 0 :=
  tableArcs 0 1 ![2, 3, 0, 1] (by decide) (by decide)

/-- The wiring diagram without marked points that consists of `n` closed curves. -/
def loopsArcs (n : ℕ) : ArcDiagram (Fin 0) (fun _ => 4) 0 where
  pair := id
  pair_pair := fun _ => rfl
  pair_ne := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  loops := n

/-- The arcs of one strand across a disk with two ends. -/
def strandArcs : ArcDiagram (Fin 0) (fun _ => 4) 2 :=
  tableArcs 2 0 ![1, 0] (by decide) (by decide)

/-- The arcs of two strands across a disk with four ends that cross once: the end `p` is joined
to the dart `p` of the crossing. -/
def crossedStrandsArcs : ArcDiagram (Fin 1) (fun _ => 4) 4 :=
  tableArcs 4 1 ![4, 5, 6, 7, 0, 1, 2, 3] (by decide) (by decide)

/-- The arcs of two closed curves side by side, each with one crossing: at each of the two
crossings the darts `0` and `1` are joined, and so are the darts `2` and `3`. -/
def twoCurlsArcs : ArcDiagram (Fin 2) (fun _ => 4) 0 :=
  tableArcs 0 2 ![1, 0, 3, 2, 5, 4, 7, 6] (by decide) (by decide)

/-- The diagram without ends and without crossings that consists of one closed curve: the
region `0` is the outside, where the boundary of the disk lies, and the region `1` the
inside. -/
def circle : TangleDiagram 0 where
  numCrossings := 0
  arcs := loopsArcs 1
  oddOver := Fin.elim0
  regions := 2
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := fun _ => s(0, 1)
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel

/-- Two closed curves side by side: the region `0` is the outside, where the boundary of the
disk lies, and the regions `1` and `2` are the insides of the two curves. -/
def circlesApart : TangleDiagram 0 where
  numCrossings := 0
  arcs := loopsArcs 2
  oddOver := Fin.elim0
  regions := 3
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := ![s(0, 1), s(0, 2)]
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel

/-- Two closed curves one inside the other: the region `0` is the outside, where the boundary of
the disk lies, the region `1` lies between the two curves and the region `2` inside both. -/
def circlesNested : TangleDiagram 0 where
  numCrossings := 0
  arcs := loopsArcs 2
  oddOver := Fin.elim0
  regions := 3
  region := fun x => x.elim Fin.elim0 fun y => y.1.elim0
  base := fun _ => 0
  sides := ![s(0, 1), s(1, 2)]
  isRegions := by
    unfold BarNatan.ArcDiagram.IsRegions
    decide +kernel

/-- The arcs of the split diagram of a Hopf link and a closed curve with one crossing: the
crossings `0` and `1` are those of `hopf` and the crossing `2` is that of `curl`. -/
def hopfCurlArcs : ArcDiagram (Fin 3) (fun _ => 4) 0 :=
  tableArcs 0 3 ![5, 4, 7, 6, 1, 0, 3, 2, 9, 8, 11, 10] (by decide) (by decide)

/-- The split diagram of a Hopf link and a closed curve with one crossing, the curve lying in
the region `ρ` of the diagram of the Hopf link: the regions `0` to `3` are those of `hopf`, the
lobes of the curve are the regions `4` and `5`, and the boundary of the disk lies in the region
`3`. -/
def hopfCurl (b : Bool) (ρ : Fin 4) : TangleDiagram 0 :=
  ofTable 0 3 ![5, 4, 7, 6, 1, 0, 3, 2, 9, 8, 11, 10] (fun _ => b) 6
    ![0, 1, 2, 3, 2, 1, 0, 3, ρ.castAdd 2, 4, ρ.castAdd 2, 5] 3 (by decide) (by decide)
    (by
      unfold BarNatan.ArcDiagram.IsRegions
      revert ρ
      decide +kernel)

/-! ### The record -/

/-- The marked points are listed with the ends first and then the darts of each crossing. -/
theorem pointEquiv_values : pointEquiv 2 1 (Sum.inl 1) = 1 ∧
    pointEquiv 2 1 (Sum.inr ⟨0, 0⟩) = 2 ∧ pointEquiv 2 1 (Sum.inr ⟨0, 3⟩) = 5 ∧
    pointEquiv 4 2 (Sum.inr ⟨1, 2⟩) = 10 := by
  decide

/-- The regions at the base points given by a table: the base point of the disk lies in the
region that is named, and the base point of the small disk around a crossing on the piece of
its boundary that ends at the dart `0`.  For the table of the curl this is the region `1` both
times, although the pieces that end at the darts `1` and `3` border the region `0`. -/
theorem tableBase_values :
    tableBase 2 1 (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3) 1 none = 1 ∧
    tableBase 2 1 (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3) 1 (some 0) = 1 ∧
    (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3) (pointEquiv 2 1 (Sum.inr ⟨0, 1⟩)) = 0 ∧
    (![0, 1, 1, 0, 2, 0] : Fin (2 + 1 * 4) → Fin 3) (pointEquiv 2 1 (Sum.inr ⟨0, 3⟩)) = 0 := by
  decide

/-- The arcs of the curl: the end `0` is joined to the dart `0`, the end `1` to the dart `3`, and
the darts `1` and `2` to each other. -/
theorem kink_pair (b : Bool) :
    (kink b).arcs.pair (Sum.inl 0) = Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩ ∧
    (kink b).arcs.pair (Sum.inl 1) = Sum.inr ⟨(0 : Fin 1), (3 : Fin 4)⟩ ∧
    (kink b).arcs.pair (Sum.inr ⟨(0 : Fin 1), (1 : Fin 4)⟩) =
      Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩ := by
  revert b
  decide

/-- The regions of the curl: the inside of the curl, the region `2`, lies between the darts `1`
and `2`, and the region at the base point of the disk, which lies between the ends `1` and `0`,
is the region `1`. -/
theorem kink_region (b : Bool) :
    (kink b).region (Sum.inr ⟨(0 : Fin 1), (2 : Fin 4)⟩) = (2 : Fin 3) ∧
    (kink b).region (Sum.inl 1) = (1 : Fin 3) ∧ (kink b).base none = (1 : Fin 3) ∧
    (kink b).base (some (0 : Fin 1)) =
      (kink b).region (Sum.inr ⟨(0 : Fin 1), (0 : Fin 4)⟩) := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A diagram given by tables has no closed curves without crossings, and the crossings and over
strands that were prescribed. -/
theorem ofTable_values (b : Bool) : (kink b).numCrossings = 1 ∧ (kink b).arcs.loops = 0 ∧
    (kink b).oddOver = fun _ => b :=
  ⟨rfl, rfl, rfl⟩

/-- The numbers of crossings of the pictures of the Reidemeister moves and of the standard
diagrams of the trefoil, the Hopf link and the figure-eight knot. -/
theorem numCrossings_values (b : Bool) (h : Equiv.Perm (Fin 3)) :
    strand.numCrossings = 0 ∧ (kink b).numCrossings = 1 ∧ parallel.numCrossings = 0 ∧
    bigon.numCrossings = 2 ∧ (triangle h).numCrossings = 3 ∧ (triangle' h).numCrossings = 3 ∧
    (trefoil b).numCrossings = 3 ∧ (hopf b).numCrossings = 2 ∧ figureEight.numCrossings = 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The numbers of regions: a strand cuts the disk in two, its curl encloses a third region, two
strands cut the disk in three, two strands that cross twice in five, three strands around a
triangle in seven; the diagrams of the trefoil, of the Hopf link and of the figure-eight knot
have five, four and six regions, two more than crossings. -/
theorem regions_values (b : Bool) (h : Equiv.Perm (Fin 3)) :
    strand.regions = 2 ∧ (kink b).regions = 3 ∧ parallel.regions = 3 ∧ bigon.regions = 5 ∧
    (triangle h).regions = 7 ∧ (triangle' h).regions = 7 ∧ (trefoil b).regions = 5 ∧
    (hopf b).regions = 4 ∧ figureEight.regions = 6 ∧ (curl b).regions = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The marked points of a tangle diagram come in pairs: a diagram with `k` ends and `n`
crossings has an even number `k + 4 n` of them, so `k` is even. -/
theorem even_ends {k : ℕ} (T : TangleDiagram k) : Even k := by
  have h := even_card_of_involutive T.arcs.pair T.arcs.pair_pair T.arcs.pair_ne
  have h2 : Fintype.card (ArcEnd (Fin T.numCrossings) (fun _ => 4) k) =
      k + T.numCrossings * 4 := by
    simp [ArcEnd]
  rw [h2] at h
  rcases h with ⟨m, hm⟩
  exact ⟨m - 2 * T.numCrossings, by omega⟩

/-- There is no tangle diagram with three ends. -/
theorem isEmpty_tangleDiagram_three : IsEmpty (TangleDiagram 3) :=
  ⟨fun T => absurd (even_ends T) (by decide)⟩

/-! ### Planarity and the regions -/

/-- The record of the planar arc diagram that a tangle diagram is outside small disks around its
crossings. -/
def outside {k : ℕ} (T : TangleDiagram k) : PlanarArcCode (Fin T.numCrossings) (fun _ => 4) k :=
  .mk T.arcs T.regions T.region T.base T.sides T.isRegions

/-- The arcs of a tangle diagram can be drawn disjointly in the disk. -/
theorem isDrawable_arcs {k : ℕ} (T : TangleDiagram k) : T.arcs.IsDrawable :=
  (outside T).planar

/-- Two closed curves that cross each other in one point only cannot be drawn in a disk. -/
theorem virtualArcs_not_isDrawable : ¬ virtualArcs.IsDrawable := by decide +kernel

/-- The arcs of the tangle diagrams are exactly the arcs, between the ends and the darts of the
crossings, that can be drawn in the disk, and the over strands are arbitrary. -/
theorem exists_arcs_eq_iff {k n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) k)
    (o : Fin n → Bool) :
    (∃ T : TangleDiagram k, (⟨T.numCrossings, T.arcs, T.oddOver⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) k × (Fin m → Bool)) = ⟨n, A, o⟩) ↔
      A.IsDrawable := by
  constructor
  · rintro ⟨T, h⟩
    have hT := isDrawable_arcs T
    obtain ⟨m, B, o', rg, r, bs, sd, hB⟩ := T
    cases h
    exact hT
  · intro h
    obtain ⟨P, rfl⟩ := ArcDiagram.IsDrawable.exists_planarArcCode h
    exact ⟨⟨n, P.toArcDiagram, o, P.regions, P.region, P.base, P.sides, P.isRegions⟩, rfl⟩

/-- No tangle diagram has the arcs of two closed curves that cross in one point only. -/
theorem not_exists_arcs_eq_virtualArcs (o : Fin 1 → Bool) : ¬ ∃ T : TangleDiagram 0,
    (⟨T.numCrossings, T.arcs, T.oddOver⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 0 × (Fin m → Bool)) = ⟨1, virtualArcs, o⟩ :=
  fun h => virtualArcs_not_isDrawable ((exists_arcs_eq_iff _ o).1 h)

/-- Pictures that exist: the disk without arcs, one closed curve, one strand across the disk,
two strands that cross once, and two closed curves side by side with one crossing each are the
arcs of tangle diagrams. -/
theorem exists_arcs_eq_examples :
    (∃ T : TangleDiagram 0, (⟨T.numCrossings, T.arcs⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 0) = ⟨0, loopsArcs 0⟩) ∧
    (∃ T : TangleDiagram 0, (⟨T.numCrossings, T.arcs⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 0) = ⟨0, loopsArcs 1⟩) ∧
    (∃ T : TangleDiagram 2, (⟨T.numCrossings, T.arcs⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 2) = ⟨0, strandArcs⟩) ∧
    (∃ T : TangleDiagram 4, (⟨T.numCrossings, T.arcs⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 4) = ⟨1, crossedStrandsArcs⟩) ∧
    ∃ T : TangleDiagram 0, (⟨T.numCrossings, T.arcs⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) 0) = ⟨2, twoCurlsArcs⟩ :=
  ⟨((exists_arcs_eq_iff (loopsArcs 0) Fin.elim0).2 (by decide +kernel)).imp fun _ h =>
      congrArg (fun x => (⟨x.1, x.2.1⟩ : Σ m, ArcDiagram (Fin m) (fun _ => 4) 0)) h,
    ⟨circle, rfl⟩,
    ((exists_arcs_eq_iff strandArcs Fin.elim0).2 (by decide +kernel)).imp fun _ h =>
      congrArg (fun x => (⟨x.1, x.2.1⟩ : Σ m, ArcDiagram (Fin m) (fun _ => 4) 2)) h,
    ⟨crossing false, rfl⟩,
    ((exists_arcs_eq_iff twoCurlsArcs fun _ => false).2 (by decide +kernel)).imp fun _ h =>
      congrArg (fun x => (⟨x.1, x.2.1⟩ : Σ m, ArcDiagram (Fin m) (fun _ => 4) 0)) h⟩

/-- An arc has the same region on one of its sides all along: the piece of circle that ends at
one of its ends and the piece that starts at its other end border the same region. -/
theorem region_rotPerm_pair {k : ℕ} (T : TangleDiagram k)
    (x : ArcEnd (Fin T.numCrossings) (fun _ => 4) k) :
    T.region (ArcDiagram.rotPerm (Fin T.numCrossings) (fun _ => 4) k (T.arcs.pair x)) =
      T.region x :=
  (outside T).region_face x

/-- The regions at the base points: the base point of the disk lies on the piece of its boundary
that ends at the last end, and the base point of the small disk around a crossing on the piece
that ends at the dart `0`. -/
theorem region_base {k : ℕ} (T : TangleDiagram k) :
    (∀ q : Fin k, (q : ℕ) + 1 = k → T.region (Sum.inl q) = T.base none) ∧
      ∀ c : Fin T.numCrossings, T.region (Sum.inr ⟨c, 0⟩) = T.base (some c) :=
  ⟨(outside T).region_base.1, fun c => (outside T).region_base.2 c 0 rfl⟩

/-- The count of the regions: together with the connected pieces of the diagram outside its
crossings they are one more than the faces of these pieces and the closed curves without
crossings. -/
theorem card_regions {k : ℕ} (T : TangleDiagram k) :
    T.arcs.numFaces + T.arcs.loops + 1 = T.arcs.numPieces + T.regions :=
  (outside T).card_regions

/-- The two regions that a closed curve without crossings separates are different. -/
theorem not_isDiag_sides {k : ℕ} (T : TangleDiagram k) (l : Fin T.arcs.loops) :
    ¬ (T.sides l).IsDiag :=
  (outside T).not_isDiag_sides l

/-- Different closed curves without crossings separate different pairs of regions. -/
theorem sides_injective {k : ℕ} (T : TangleDiagram k) : Function.Injective T.sides :=
  (outside T).sides_injective

/-- A diagram without ends and without crossings that consists of `n` closed curves has `n + 1`
regions, wherever the curves lie: a closed curve cuts a region in two. -/
theorem regions_eq_loops_add_one (T : TangleDiagram 0) (h : T.numCrossings = 0) :
    T.regions = T.arcs.loops + 1 := by
  have hc := (outside T).card_regions
  obtain ⟨n, A, o, rg, r, bs, sd, hA⟩ := T
  subst h
  have h1 : A.numFaces = 0 := by
    unfold ArcDiagram.numFaces Diagram.numCycles
    rw [Fintype.card_eq_nat_card, Nat.card_eq_zero]
    exact Or.inl ⟨fun q => Quotient.inductionOn q fun x => x.elim Fin.elim0 fun y => y.1.elim0⟩
  have h2 : A.numPieces = 0 := by
    unfold ArcDiagram.numPieces
    rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.univ_eq_empty_iff]
    exact ⟨fun x => x.elim Fin.elim0 fun y => y.1.elim0⟩
  change A.numFaces + A.loops + 1 = A.numPieces + rg at hc
  change rg = A.loops + 1
  omega

/-- Two closed curves without crossings in a disk lie side by side or one inside the other, and
the record tells which: the region in which the boundary of the disk lies borders both curves in
the first diagram, and only one of them in the second. -/
theorem circlesApart_circlesNested :
    (∀ l, circlesApart.base none ∈ circlesApart.sides l) ∧
      ¬ ∀ l, circlesNested.base none ∈ circlesNested.sides l := by
  decide

/-! ### The regions are determined by the picture -/

/-- A diagram in one connected piece, without closed curves without crossings, determines the
regions of its record up to their numbering: two records with the same crossings and the same
arcs have region tables that differ by a renumbering of the regions, at the marked points, read
along the list of the marked points, at the base points of the small disks, and, when the
diagram has ends, at the base point of the disk. -/
theorem regions_unique {k : ℕ} (T T' : TangleDiagram k)
    (h : (⟨T.numCrossings, T.arcs⟩ : Σ m, ArcDiagram (Fin m) (fun _ => 4) k) =
      ⟨T'.numCrossings, T'.arcs⟩)
    (hp : T.arcs.numPieces = 1) (hl : T.arcs.loops = 0) :
    ∃ e : Fin T.regions ≃ Fin T'.regions,
      (∀ x x', (pointEquiv k T.numCrossings x : ℕ) = pointEquiv k T'.numCrossings x' →
        T'.region x' = e (T.region x)) ∧
      (∀ (c : Fin T.numCrossings) (c' : Fin T'.numCrossings), (c : ℕ) = c' →
        T'.base (some c') = e (T.base (some c))) ∧
      (0 < k → T'.base none = e (T.base none)) := by
  have hc := (outside T).card_regions
  have hc' := (outside T').card_regions
  have hb := (outside T).region_base
  have hb' := (outside T').region_base
  have hinj := fun x y => (outside T).sameCycle_of_region_eq (x := x) (y := y)
  have hinj' := fun x y => (outside T').sameCycle_of_region_eq (x := x) (y := y)
  have hcon := fun x y => (outside T).region_eq_of_sameCycle (x := x) (y := y)
  have hcon' := fun x y => (outside T').region_eq_of_sameCycle (x := x) (y := y)
  obtain ⟨n, A, o, m, r, b, s, hr⟩ := T
  obtain ⟨n', A', o', m', r', b', s', hr'⟩ := T'
  cases h
  change A.numPieces = 1 at hp
  change A.loops = 0 at hl
  change A.numFaces + A.loops + 1 = A.numPieces + m at hc
  change A.numFaces + A.loops + 1 = A.numPieces + m' at hc'
  change (∀ q : Fin k, (q : ℕ) + 1 = k → r (Sum.inl q) = b none) ∧
    ∀ (i : Fin n) (p : Fin 4), (p : ℕ) = 0 → r (Sum.inr ⟨i, p⟩) = b (some i) at hb
  change (∀ q : Fin k, (q : ℕ) + 1 = k → r' (Sum.inl q) = b' none) ∧
    ∀ (i : Fin n) (p : Fin 4), (p : ℕ) = 0 → r' (Sum.inr ⟨i, p⟩) = b' (some i) at hb'
  change ∀ x y, A.ball (ArcDiagram.circle x) (Fintype.card (Fin n)) =
    A.ball (ArcDiagram.circle y) (Fintype.card (Fin n)) → r x = r y →
      (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm).SameCycle x y at hinj
  change ∀ x y, A.ball (ArcDiagram.circle x) (Fintype.card (Fin n)) =
    A.ball (ArcDiagram.circle y) (Fintype.card (Fin n)) → r' x = r' y →
      (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm).SameCycle x y at hinj'
  change ∀ x y, (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm).SameCycle x y →
    r x = r y at hcon
  change ∀ x y, (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm).SameCycle x y →
    r' x = r' y at hcon'
  have hball : ∀ x y : ArcEnd (Fin n) (fun _ => 4) k,
      A.ball (ArcDiagram.circle x) (Fintype.card (Fin n)) =
        A.ball (ArcDiagram.circle y) (Fintype.card (Fin n)) := by
    intro x y
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hp
    have hx : A.ball (ArcDiagram.circle x) (Fintype.card (Fin n)) ∈ ({a} : Finset _) :=
      ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hy : A.ball (ArcDiagram.circle y) (Fintype.card (Fin n)) ∈ ({a} : Finset _) :=
      ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y)
    rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy]
  have hiff : ∀ x y, r x = r y ↔ r' x = r' y := fun x y =>
    ⟨fun hxy => hcon' x y (hinj x y (hball x y) hxy),
      fun hxy => hcon x y (hinj' x y (hball x y) hxy)⟩
  have hsurj : ∀ {m₀ : ℕ} (r₀ : ArcEnd (Fin n) (fun _ => 4) k → Fin m₀),
      (∀ x y, r₀ x = r₀ y →
        (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm).SameCycle x y) →
      A.numFaces = m₀ → Function.Surjective r₀ := by
    intro m₀ r₀ h₀ hm₀
    classical
    have hcard : (Finset.univ.image r₀).card = m₀ := by
      have h1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
          (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm))) ≤
            Nat.card {z // z ∈ Finset.univ.image r₀} := by
        refine Nat.card_le_card_of_surjective
          (fun z : {z // z ∈ Finset.univ.image r₀} => Quotient.mk _
            (Classical.choose (Finset.mem_image.1 z.2))) ?_
        intro q
        refine Quotient.inductionOn q fun x => ?_
        refine ⟨⟨r₀ x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩, Quotient.sound ?_⟩
        have h2 := (Classical.choose_spec (Finset.mem_image.1
          (Finset.mem_image_of_mem r₀ (Finset.mem_univ x)))).2
        exact h₀ _ _ h2
      have h3 : (Finset.univ.image r₀).card ≤ m₀ := by
        simpa using Finset.card_le_univ (Finset.univ.image r₀)
      have h4 : A.numFaces = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
          (ArcDiagram.rotPerm (Fin n) (fun _ => 4) k * A.pairPerm))) := by
        unfold ArcDiagram.numFaces Diagram.numCycles
        rw [Fintype.card_eq_nat_card]
      have h5 : Nat.card {z // z ∈ Finset.univ.image r₀} = (Finset.univ.image r₀).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      omega
    intro y
    have hy : y ∈ Finset.univ.image r₀ := by
      rw [Finset.eq_univ_of_card (Finset.univ.image r₀) (by rw [hcard, Fintype.card_fin])]
      exact Finset.mem_univ y
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx⟩
  have hs := hsurj r (fun x y => hinj x y (hball x y)) (by omega)
  have hs' := hsurj r' (fun x y => hinj' x y (hball x y)) (by omega)
  choose g hg using hs
  choose g' hg' using hs'
  refine ⟨⟨fun t => r' (g t), fun t => r (g' t), fun t => ?_, fun t => ?_⟩, ?_, ?_, ?_⟩
  · exact ((hiff _ _).2 (hg' (r' (g t)))).trans (hg t)
  · exact ((hiff _ _).1 (hg (r (g' t)))).trans (hg' t)
  · intro x x' hx
    obtain rfl : x = x' := (pointEquiv k n).injective (Fin.ext hx)
    change r' x = r' (g (r x))
    exact ((hiff _ _).1 (hg (r x))).symm
  · intro c c' hcc
    obtain rfl : c = c' := Fin.ext hcc
    change b' (some c) = r' (g (b (some c)))
    rw [← hb.2 c 0 rfl, ← hb'.2 c 0 rfl]
    exact ((hiff _ _).1 (hg _)).symm
  · intro hk
    have hq : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
      change k - 1 + 1 = k
      omega
    change b' none = r' (g (b none))
    rw [← hb.1 _ hq, ← hb'.1 _ hq]
    exact ((hiff _ _).1 (hg _)).symm

/-! ### The checkerboard colouring -/

/-- The regions of a tangle diagram can be coloured with two colours so that the two regions on
the two sides of every arc outside the crossings have different colours, the four corners at
every crossing are coloured alternately, and so are the two sides of every closed curve without
crossings. -/
theorem exists_checkerboard {k : ℕ} (T : TangleDiagram k) :
    ∃ f : Fin T.regions → Bool,
      (∀ x, f (T.region (T.arcs.pair x)) ≠ f (T.region x)) ∧
      (∀ (c : Fin T.numCrossings) (p : Fin 4),
        f (T.region (Sum.inr ⟨c, p + 1⟩)) ≠ f (T.region (Sum.inr ⟨c, p⟩))) ∧
      ∀ l, ¬ ((T.sides l).map f).IsDiag := by
  have hk : Even k := even_ends T
  have hface := (outside T).region_face
  have hz : (fun _ => 1 : ArcEnd (Fin T.numCrossings) (fun _ => 4) k → ZMod 2) ∈
      CombinatorialMapB.oneCycles (ZMod 2) (ArcDiagram.rotPerm (Fin T.numCrossings) (fun _ => 4) k)
        (outside T).toArcDiagram.pairPerm := by
    refine CombinatorialMapB.mem_oneCycles (outside T).toArcDiagram.pair_pair
      (outside T).toArcDiagram.pair_ne (fun _ => by decide) fun u hu => ?_
    refine ArcDiagram.sum_mul_eq_zero hu ?_ fun i => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact ZMod.natCast_eq_zero_iff_even.2 hk
    · decide
  obtain ⟨f, hf1, hf2⟩ : ∃ f : Fin T.regions → ZMod 2,
      (∀ x, f (T.region x) + f (T.region (T.arcs.pair x)) = 1) ∧
        ∀ l, sideSum f (T.sides l) = 1 :=
    (outside T).exists_regionPotential hz fun _ => 1
  have key : ∀ a b : ZMod 2, a + b = 1 → decide (b = 0) ≠ decide (a = 0) := by decide
  refine ⟨fun t => decide (f t = 0), fun x => key _ _ (hf1 x), fun c p => ?_, fun l => ?_⟩
  · have h1 := hface ((outside T).toArcDiagram.pair (Sum.inr ⟨c, p⟩))
    rw [(outside T).toArcDiagram.pair_pair] at h1
    have h2 : ArcDiagram.rotPerm (Fin T.numCrossings) (fun _ => 4) k (Sum.inr ⟨c, p⟩) =
        Sum.inr ⟨c, p + 1⟩ :=
      congrArg (fun q => (Sum.inr ⟨c, q⟩ : ArcEnd (Fin T.numCrossings) (fun _ => 4) k))
        (finRotate_apply p)
    rw [h2] at h1
    change T.region (Sum.inr ⟨c, p + 1⟩) = T.region (T.arcs.pair (Sum.inr ⟨c, p⟩)) at h1
    rw [h1]
    exact key _ _ (hf1 (Sum.inr ⟨c, p⟩))
  · have h3 := hf2 l
    induction hl : T.sides l using Sym2.ind with
    | _ a b =>
      rw [hl, sideSum_mk] at h3
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h4 => key _ _ h3 h4.symm

/-! ### Records that are no pictures, and the place of the boundary -/

/-- The regions of the curl cannot be chosen freely: every record with the crossing and the arcs
of the curl has three regions, so that the table in which the inside of the curl is not told
from the region around it is not a record. -/
theorem regions_eq_three_of_arcs_eq_kink (b : Bool) (T : TangleDiagram 2)
    (h : (⟨T.numCrossings, T.arcs⟩ : Σ m, ArcDiagram (Fin m) (fun _ => 4) 2) =
      ⟨1, (kink b).arcs⟩) : T.regions = 3 := by
  have hc := card_regions T
  obtain ⟨n, A, o, m, r, bs, s, hr⟩ := T
  cases h
  have h1 : (kink b).arcs.numFaces = 3 ∧ (kink b).arcs.loops = 0 ∧
      (kink b).arcs.numPieces = 1 := by
    cases b <;> decide +kernel
  change (kink b).arcs.numFaces + (kink b).arcs.loops + 1 = (kink b).arcs.numPieces + m at hc
  change m = 3
  omega

/-- The over strands are free: every choice of the over strands at the crossings of a tangle
diagram gives a tangle diagram with the same arcs and the same regions. -/
theorem exists_oddOver_eq {k : ℕ} (T : TangleDiagram k) (o : Fin T.numCrossings → Bool) :
    ∃ T' : TangleDiagram k, (⟨T'.numCrossings, T'.arcs, T'.oddOver⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) k × (Fin m → Bool)) = ⟨T.numCrossings, T.arcs, o⟩ ∧
      T'.regions = T.regions :=
  ⟨⟨T.numCrossings, T.arcs, o, T.regions, T.region, T.base, T.sides, T.isRegions⟩, rfl, rfl⟩

/-- The number of corners of crossings that lie in the region of the base point of the disk. -/
def cornersAtBase (T : TangleDiagram 0) : ℕ :=
  (Finset.univ.filter fun x : ArcEnd (Fin T.numCrossings) (fun _ => 4) 0 =>
    T.region x = T.base none).card

/-- A diagram without ends lies in a disk, and the record tells in which of its regions the
boundary of the disk lies: for the standard diagram of the trefoil this is the region around
the knot, with three corners, and in `trefoilBigon` it is one of the bigons, with two corners;
the two records have the same crossings, arcs and regions at the marked points. -/
theorem cornersAtBase_values (b : Bool) :
    cornersAtBase (trefoil b) = 3 ∧ cornersAtBase (trefoilBigon b) = 2 ∧
      (trefoil b).arcs = (trefoilBigon b).arcs ∧ (trefoil b).region = (trefoilBigon b).region := by
  cases b <;> exact ⟨by decide, by decide, rfl, rfl⟩

/-- A diagram in several pieces does not determine its regions.  The split diagram of a Hopf
link and a closed curve with one crossing has two pieces; its records with the curve in the
region of the boundary of the disk and with the curve in another region of the Hopf link have
the same crossings and arcs, and the region of the boundary of the disk has four corners in the
first and two in the second. -/
theorem hopfCurl_values (b : Bool) :
    hopfCurlArcs.numPieces = 2 ∧ (∀ ρ, (hopfCurl b ρ).arcs = hopfCurlArcs) ∧
    cornersAtBase (hopfCurl b 3) = 4 ∧ cornersAtBase (hopfCurl b 1) = 2 := by
  refine ⟨by decide +kernel, fun _ => rfl, ?_, ?_⟩
  · cases b <;> decide
  · cases b <;> decide

/-- The two records of the split diagram are different pictures: no renumbering of the regions
turns the regions of one into the regions of the other. -/
theorem hopfCurl_not_renumbering (b : Bool) : ¬ ∃ e : Fin 6 ≃ Fin 6,
    (∀ x : ArcEnd (Fin 3) (fun _ => 4) 0,
      (hopfCurl b 1).region x = e ((hopfCurl b 3).region x)) ∧
    (hopfCurl b 1).base none = e ((hopfCurl b 3).base none) := by
  rintro ⟨e, h1, h2⟩
  have key : (hopfCurl b 1).region (Sum.inr ⟨(2 : Fin 3), (0 : Fin 4)⟩) =
      (hopfCurl b 1).base none :=
    (h1 (Sum.inr ⟨2, 0⟩)).trans h2.symm
  revert key
  cases b <;> decide

/-! ### Diagrams placed into the holes of a planar arc diagram -/

/-- The crossings, arcs and over strands obtained by placing tangle diagrams into the holes of a
wiring diagram that can be drawn in the disk are those of a tangle diagram; the crossings of the
first diagram come first, then those of the second, and so on. -/
theorem exists_arcs_eq_subst {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (T : ∀ i, TangleDiagram (ks i)) :
    ∃ U : TangleDiagram k, (⟨U.numCrossings, U.arcs, U.oddOver⟩ :
      Σ m, ArcDiagram (Fin m) (fun _ => 4) k × (Fin m → Bool)) =
      ⟨∑ i, (T i).numCrossings, (D.subst fun i => (T i).arcs).reindex finSigmaFinEquiv,
        fun c => (T (finSigmaFinEquiv.symm c).1).oddOver (finSigmaFinEquiv.symm c).2⟩ :=
  (exists_arcs_eq_iff _ _).2
    ((ArcDiagram.isDrawable_reindex finSigmaFinEquiv _).2
      (hD.subst fun i => isDrawable_arcs (T i)))

/-- The planar arc diagram that the standard diagram of the trefoil is outside small disks
around its three crossings. -/
def trefoilArcs (b : Bool) : ArcDiagram (Fin 3) (fun _ => 4) 0 := (trefoil b).arcs

/-- The arcs of the diagram `crossing` of two strands that cross once. -/
def crossingArcs (b : Bool) : ArcDiagram (Fin 1) (fun _ => 4) 4 := (crossing b).arcs

/-- The dart `p` of the crossing `c` of a diagram with `n` crossings, as the dart `p` of the one
crossing of the diagram placed into the hole of `c`. -/
def inHole {k n : ℕ} : ArcEnd (Fin n) (fun _ => 4) k →
    ArcEnd (Σ _ : Fin n, Fin 1) (fun _ => 4) k :=
  Sum.map id fun y => ⟨⟨y.1, 0⟩, y.2⟩

/-- A tangle diagram is its crossings placed into the holes of the planar arc diagram that it is
outside small disks around them: placing the diagram `crossing` of one crossing into each of
the three holes of the standard diagram of the trefoil gives back the arcs of the trefoil, and
no closed curve without crossings. -/
theorem trefoil_subst_crossing (b : Bool) :
    (∀ x : ArcEnd (Fin 3) (fun _ => 4) 0,
      ((trefoilArcs b).subst fun _ => crossingArcs b).pair (inHole x) =
        inHole ((trefoilArcs b).pair x)) ∧
    ((trefoilArcs b).subst fun _ => crossingArcs b).loops = 0 := by
  revert b
  decide +kernel

/-! ### Relabelling -/

/-- Renumbering nothing changes nothing. -/
theorem relabel_refl {k n : ℕ} (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel (Equiv.refl _) (fun _ => 0) x = x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [relabel]

/-- Two relabellings compose to a relabelling: the renumberings of the crossings are composed
and the rotations of the darts are added. -/
theorem relabel_relabel {k n n' n'' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)
    (e' : Fin n' ≃ Fin n'') (r' : Fin n' → Fin 4) (x : ArcEnd (Fin n) (fun _ => 4) k) :
    relabel e' r' (relabel e r x) = relabel (e.trans e') (fun c => r c + r' (e c)) x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · simp [relabel, add_assoc]

/-- A relabelling keeps the ends and moves the dart `p` of the crossing `c` to the dart
`p + r c` of the crossing `e c`. -/
theorem relabel_values {n n' : ℕ} (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) (q : Fin 2)
    (c : Fin n) (p : Fin 4) :
    relabel e r (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 2) = Sum.inl q ∧
      relabel e r (Sum.inr ⟨c, p⟩ : ArcEnd (Fin n) (fun _ => 4) 2) = Sum.inr ⟨e c, p + r c⟩ :=
  ⟨rfl, rfl⟩

/-! ### The strands of the pictures of the Reidemeister moves -/

/-- The passage across a crossing to the opposite dart; the ends are not moved. -/
def across {k n : ℕ} : ArcEnd (Fin n) (fun _ => 4) k → ArcEnd (Fin n) (fun _ => 4) k :=
  Sum.map id fun y => ⟨y.1, y.2 + 2⟩

/-- The end at which the strand that enters a tangle diagram at the end `q` leaves it. -/
def strandEnd {k : ℕ} (T : TangleDiagram k) (q : Fin k) : Option (Fin k) :=
  Sum.elim some (fun _ => none) (through T.arcs.pair across (Sum.inl q))

/-- The passages of a strand through crossings, followed from the marked point `x` for at most
`n` crossings: `true` for a passage over the other strand, `false` for a passage under it. -/
def passes {k : ℕ} (T : TangleDiagram k) :
    ℕ → ArcEnd (Fin T.numCrossings) (fun _ => 4) k → List Bool
  | 0, _ => []
  | n + 1, x => Sum.elim (fun _ => [])
      (fun y => (decide (y.2 = 1 ∨ y.2 = 3) == T.oddOver y.1) ::
        passes T n (T.arcs.pair (Sum.inr ⟨y.1, y.2 + 2⟩))) x

/-- The passages over and under of the strand that enters a tangle diagram at the end `q`. -/
def strandPasses {k : ℕ} (T : TangleDiagram k) (q : Fin k) : List Bool :=
  passes T (2 * T.numCrossings) (T.arcs.pair (Sum.inl q))

/-- The strand of the curl joins the two ends, and so does the strand without a curl. -/
theorem strandEnd_kink : (∀ b, strandEnd (kink b) 0 = some 1) ∧ strandEnd strand 0 = some 1 := by
  decide

/-- The strand of the curl passes its crossing twice, once over and once under: first under when
the strand through the darts `1` and `3` is over, first over otherwise. -/
theorem strandPasses_kink : strandPasses (kink true) 0 = [false, true] ∧
    strandPasses (kink false) 0 = [true, false] := by
  decide

/-- The two strands of the second move join the ends `0` and `3`, and `1` and `2`, before and
after the move. -/
theorem strandEnd_bigon : strandEnd bigon 0 = some 3 ∧ strandEnd bigon 1 = some 2 ∧
    strandEnd parallel 0 = some 3 ∧ strandEnd parallel 1 = some 2 := by
  decide

/-- In the picture of the second move the strand from the end `0` passes over the other strand
at both crossings. -/
theorem strandPasses_bigon : strandPasses bigon 0 = [true, true] ∧
    strandPasses bigon 1 = [false, false] := by
  decide

/-- In the pictures of the third move the `i`-th strand joins the ends `i` and `i + 3`. -/
theorem strandEnd_triangle : ∀ (h : Equiv.Perm (Fin 3)) (i : Fin 3),
    strandEnd (triangle h) (Fin.castAdd 3 i) = some (Fin.natAdd 3 i) ∧
    strandEnd (triangle' h) (Fin.castAdd 3 i) = some (Fin.natAdd 3 i) := by
  decide

/-- Before the third move the strand `0` meets the strand `2` and then the strand `1`, the strand
`1` meets the strands `2` and `0`, the strand `2` meets the strands `1` and `0`; at each of
these crossings the strand at the greater height passes over the other. -/
theorem strandPasses_triangle : ∀ h : Equiv.Perm (Fin 3),
    strandPasses (triangle h) 0 = [decide (h 2 < h 0), decide (h 1 < h 0)] ∧
    strandPasses (triangle h) 1 = [decide (h 2 < h 1), decide (h 0 < h 1)] ∧
    strandPasses (triangle h) 2 = [decide (h 1 < h 2), decide (h 0 < h 2)] := by
  decide

/-- After the third move every strand meets the other two in the opposite order, and the strand
at the greater height still passes over the other. -/
theorem strandPasses_triangle' : ∀ h : Equiv.Perm (Fin 3),
    strandPasses (triangle' h) 0 = [decide (h 1 < h 0), decide (h 2 < h 0)] ∧
    strandPasses (triangle' h) 1 = [decide (h 0 < h 1), decide (h 2 < h 1)] ∧
    strandPasses (triangle' h) 2 = [decide (h 0 < h 2), decide (h 1 < h 2)] := by
  decide

/-- The knot of the standard diagram of the trefoil passes alternately over and under: followed
from a dart through all three crossings twice, it passes under, over, under, over, under, over
when the strands through the darts `1` and `3` are on top. -/
theorem passes_trefoil :
    passes (trefoil true) 6 (Sum.inr ⟨(0 : Fin 3), (0 : Fin 4)⟩) =
        [false, true, false, true, false, true] ∧
      passes (trefoil false) 6 (Sum.inr ⟨(0 : Fin 3), (0 : Fin 4)⟩) =
        [true, false, true, false, true, false] := by
  decide

end BarNatan.TangleDiagramSanity
