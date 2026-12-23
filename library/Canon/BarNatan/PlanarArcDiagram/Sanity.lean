/-
Tests for planar arc diagrams with their regions.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.PlanarRelations
import Canon.Lemmas.BarNatan.RegionExists
import Canon.Lemmas.BarNatan.RegionRadial
import Canon.Lemmas.BarNatan.RegionSubstAssocLoops
import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.BarNatan.RegionSubstUnit
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.TangleAct

namespace BarNatan.PlanarArcDiagramSanity

open BarNatan

/-! ### Diagrams used in the tests -/

/-- The disk without holes with one arc between its two marked points.  The arc cuts the disk
into two regions: the region `0` borders the piece of the outer circle from the marked point `0`
to the marked point `1`, counterclockwise, and the region `1` borders the other piece, which
carries the base point. -/
def arc : PlanarArcCode (Fin 0) (fun i => i.elim0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 0 } 2
    (Sum.elim id fun y => y.1.elim0) (fun _ => 1) Fin.elim0

/-- The disk without holes with one arc between its two marked points and one closed arc, which
lies in the region `r` of the diagram `arc`; the region `2` is the inside of the closed arc. -/
def arcLoop (r : Fin 2) : PlanarArcCode (Fin 0) (fun i => i.elim0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 1 } 3
    (Sum.elim Fin.castSucc fun y => y.1.elim0) (fun _ => 1) (fun _ => s(r.castSucc, 2))

/-- The diagram `arcLoop 0` with the names of the regions `1` and `2` exchanged. -/
def arcLoopRenamed : PlanarArcCode (Fin 0) (fun i => i.elim0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 1 } 3
    (Sum.elim ![0, 2] fun y => y.1.elim0) (fun _ => 2) (fun _ => s(0, 1))

/-- The disk without holes and without marked points with two closed arcs: the region `0`
borders the outer circle, the first closed arc separates the regions `0` and `1`, and the second
one separates the region `2` from the region `1`, when it lies inside the first, or from the
region `0`, when it lies beside it. -/
def circles (nested : Bool) : PlanarArcCode (Fin 0) (fun i => i.elim0) 0 :=
  .mk { pair := Sum.map id id, loops := 2,
        pair_ne := by rintro (q | y); exacts [q.elim0, y.1.elim0] } 3
    (Sum.elim Fin.elim0 fun y => y.1.elim0) (fun _ => 0) (![s(0, 1), s(if nested then 1 else 0, 2)])

/-- The disk with one hole, no marked points and one closed arc: the region `0` borders the outer
circle, the closed arc separates it from the region `1`, and the hole lies in the region `r`: the
closed arc runs round the hole when `r` is `1`, and beside it when `r` is `0`. -/
def holeLoop (r : Fin 2) : PlanarArcCode (Fin 1) (fun _ => 0) 0 :=
  .mk { pair := Sum.map id id, loops := 1,
        pair_ne := by rintro (q | y); exacts [q.elim0, y.2.elim0] } 2
    (Sum.elim Fin.elim0 fun y => y.2.elim0) (fun c => c.elim 0 fun _ => r) (fun _ => s(0, 1))

/-- The disk with one hole without marked points and one arc between the two marked points of
the outer circle, as in `arc`: the hole is not joined to the rest and lies in the region `r`. -/
def arcHole (r : Fin 2) : PlanarArcCode (Fin 1) (fun _ => 0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 0,
        pair_ne := by rintro (q | y); exacts [by revert q; decide, y.2.elim0] } 2
    (Sum.elim id fun y => y.2.elim0) (fun c => c.elim 1 fun _ => r) Fin.elim0

/-- The disk with one hole whose two marked points are joined by an arc, and no marked point on
the outer circle.  The region `0` borders the piece of the boundary of the hole that carries its
base point, the region `1` borders the other piece, and the outer circle lies in the region `r`:
the arc passes on one side of the hole or on the other. -/
def closeUp (r : Fin 2) : PlanarArcCode (Fin 1) (fun _ => 2) 0 :=
  .mk { pair := Sum.map id fun y => ⟨y.1, Fin.rev y.2⟩, loops := 0 } 2
    (Sum.elim Fin.elim0 fun y => y.2) (fun c => c.elim r fun _ => 0) Fin.elim0

/-- The radial diagram without marked points: a disk with one hole and nothing else. -/
def radialZero : PlanarArcCode (Fin 1) (fun _ => 0) 0 :=
  .mk (ArcDiagram.radial 0) 1
    (fun _ => 0) (fun _ => 0) Fin.elim0

/-- The radial diagram with two arcs: the region `0` lies between the arcs at the marked points
`0` and `1`, counterclockwise, and the region `1` on the other side, where the base points
are. -/
def radialTwo : PlanarArcCode (Fin 1) (fun _ => 2) 2 :=
  .mk (ArcDiagram.radial 2) 2
    (Sum.elim id fun y => Fin.rev y.2) (fun _ => 1) Fin.elim0

/-- The radial diagram with three arcs: the region `q` lies between the arcs at the marked
points `q` and `q + 1`, counterclockwise. -/
def radialThree : PlanarArcCode (Fin 1) (fun _ => 3) 3 :=
  .mk (ArcDiagram.radial 3) 3
    (Sum.elim id fun y => (finRotate 3).symm y.2) (fun _ => 2) Fin.elim0

/-- The wiring diagram of a picture with four inputs, each with two marked points, and four
marked points on the outer circle: one strand runs from the marked point `0` of the outer circle
through the holes `0` and `1` to the marked point `1`, a second strand runs from the marked
point `2` through the hole `2` to the marked point `3`, the two marked points of the hole `3`
are joined by an arc, and there is one closed arc. -/
def fourInputWiring : ArcDiagram (Fin 4) (fun _ => 2) 4 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨1, 1⟩, Sum.inr ⟨2, 0⟩, Sum.inr ⟨2, 1⟩]
    fun y => ![![Sum.inl 0, Sum.inr ⟨1, 0⟩], ![Sum.inr ⟨0, 1⟩, Sum.inl 1],
      ![Sum.inl 2, Sum.inl 3], ![Sum.inr ⟨3, 1⟩, Sum.inr ⟨3, 0⟩]] y.1 y.2
  loops := 1

/-- A planar arc diagram with four inputs and the wiring diagram `fourInputWiring`.  The two
strands cut the disk into the regions `0`, `1` and `2`, the region `1` lying between them and
bordering the base points of the outer circle and of the holes `0`, `1` and `2`.  The arc at the
hole `3` encloses the region `3` together with the hole; this piece is not joined to the rest
and lies in the region `r`.  The closed arc lies in the region `0` and its inside is the region
`4`. -/
def fourInput (r : Fin 3) : PlanarArcCode (Fin 4) (fun _ => 2) 4 :=
  .mk fourInputWiring 5
    (Sum.elim ![0, 1, 2, 1]
      fun y => ![![1, 0], ![1, 0], ![1, 2], ![3, r.castLE (by decide)]] y.1 y.2)
    (fun c => c.elim 1 ![1, 1, 1, 3]) (fun _ => s(0, 4))

/-- The disk without holes and without marked points with one closed arc, its empty set of
holes labelled by pairs: the region `0` borders the outer circle and the region `1` is the inside
of the closed arc. -/
def circle : PlanarArcCode (Σ _ : Fin 1, Fin 0) (fun c => c.2.elim0) 0 :=
  .mk { pair := Sum.map id id, loops := 1,
        pair_ne := by rintro (q | y); exacts [q.elim0, y.1.2.elim0] } 2
    (Sum.elim Fin.elim0 fun y => y.1.2.elim0) (fun _ => 0) (fun _ => s(0, 1))

/-- The diagram `arcLoop r`, its empty set of holes labelled by pairs. -/
def arcLoopPairs (r : Fin 2) : PlanarArcCode (Σ _ : Fin 1, Fin 0) (fun c => c.2.elim0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 1,
        pair_ne := by rintro (q | y); exacts [by revert q; decide, y.1.2.elim0] } 3
    (Sum.elim Fin.castSucc fun y => y.1.2.elim0) (fun _ => 1) (fun _ => s(r.castSucc, 2))

/-- The diagram `arcHole r`, its hole labelled by a pair. -/
def arcHolePairs (r : Fin 2) : PlanarArcCode (Σ _ : Fin 1, Fin 1) (fun _ => 0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 0,
        pair_ne := by rintro (q | y); exacts [by revert q; decide, y.2.elim0] } 2
    (Sum.elim id fun y => y.2.elim0) (fun c => c.elim 1 fun _ => r) Fin.elim0

/-- The disk with one hole without marked points, labelled by a pair, one arc between the two
marked points of the outer circle and one closed arc in the region `0` of the diagram `arc`; the
region `2` is the inside of the closed arc, and the hole lies in the region `t`. -/
def arcLoopHolePairs (t : Fin 3) : PlanarArcCode (Σ _ : Fin 1, Fin 1) (fun _ => 0) 2 :=
  .mk { pair := Sum.map Fin.rev id, loops := 1,
        pair_ne := by rintro (q | y); exacts [by revert q; decide, y.2.elim0] } 3
    (Sum.elim Fin.castSucc fun y => y.2.elim0) (fun c => c.elim 1 fun _ => t) (fun _ => s(0, 2))

/-- Two holes without marked points in a disk without marked points, and no arc: the holes and
the outer circle lie in one region. -/
def twoHoles : PlanarArcCode (Fin 2) (fun _ => 0) 0 :=
  .mk { pair := fun x => x, loops := 0,
        pair_pair := fun _ => rfl,
        pair_ne := fun x => x.elim (fun q => q.elim0) fun y => y.2.elim0 } 1
    (fun _ => 0) (fun _ => 0) Fin.elim0

/-- The disk with two holes without marked points and one closed arc, its holes numbered as the
holes of the diagrams placed into the two holes of a diagram: the region `0` borders the outer
circle and contains the second hole, the closed arc separates it from the region `1`, and the
first hole lies in the region `r`: the closed arc runs round the first hole when `r` is `1`, and
beside the two holes when `r` is `0`. -/
def twoHolesLoop (r : Fin 2) : PlanarArcCode (Fin (∑ _i : Fin 2, 1)) (fun _ => 0) 0 :=
  .mk { pair := Sum.map id id, loops := 1,
        pair_ne := by rintro (q | y); exacts [q.elim0, y.2.elim0] } 2
    (Sum.elim Fin.elim0 fun y => y.2.elim0)
    (fun c => c.elim 0 fun c => if (finSigmaFinEquiv.symm c).1 = 0 then r else 0)
    (fun _ => s(0, 1))

/-! ### The regions are forced by the picture -/

/-- An arc across a disk cuts it into two regions. -/
theorem regions_arc : arc.regions = 2 ∧ arc.region (Sum.inl 0) ≠ arc.region (Sum.inl 1) := by
  decide

/-- The numbers of regions of the records of the tests: a closed arc adds a region, a hole
without marked points adds none, and `k` radial arcs cut the ring into `k` regions. -/
theorem regions_values : (arcLoop 0).regions = 3 ∧ (circles true).regions = 3 ∧
    (holeLoop 0).regions = 2 ∧ (arcHole 0).regions = 2 ∧ (closeUp 0).regions = 2 ∧
    radialZero.regions = 1 ∧ radialTwo.regions = 2 ∧ radialThree.regions = 3 := by
  decide

/-- An arc across a disk without holes and without closed arcs always cuts it into exactly two
regions, one on each side of the arc: so it is in every record of a planar arc diagram with two
marked points, no holes and no closed arcs. -/
theorem regions_eq_two_of_arc (D : PlanarArcCode (Fin 0) (fun i => i.elim0) 2)
    (h : (PlanarArcDiagram.mk D).toArcDiagram.loops = 0) :
    D.regions = 2 ∧ D.region (Sum.inl 0) ≠ D.region (Sum.inl 1) := by
  replace h : D.toArcDiagram.loops = 0 := h
  have hp : ∀ x, D.toArcDiagram.pair x = arc.toArcDiagram.pair x := by
    have key : ∀ f : ArcEnd (Fin 0) (fun i => i.elim0) 2 → ArcEnd (Fin 0) (fun i => i.elim0) 2,
        (∀ x, f x ≠ x) → ∀ x, f x = arc.toArcDiagram.pair x := by
      decide
    exact key D.toArcDiagram.pair D.toArcDiagram.pair_ne
  have hD : D.toArcDiagram = arc.toArcDiagram := ArcDiagram.ext hp h
  have hc := D.card_regions
  rw [hD] at hc
  have hr : D.regions = 2 := by
    have h2 : arc.toArcDiagram.numFaces = 2 ∧ arc.toArcDiagram.numPieces = 1 ∧
        arc.toArcDiagram.loops = 0 := by decide
    omega
  refine ⟨hr, fun he => ?_⟩
  have hconn := D.connected (fun r => decide (r = D.region (Sum.inl 0))) (fun x => by
    have hx : D.region x = D.region (Sum.inl 0) := by
      rcases x with q | y
      · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · rfl
        · exact he.symm
      · exact y.1.elim0
    rw [hx, hp x]
    have hx' : D.region (arc.toArcDiagram.pair x) = D.region (Sum.inl 0) := by
      rcases x with q | y
      · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
        · exact he.symm
        · rfl
      · exact y.1.elim0
    rw [hx']) (fun l => (h ▸ l).elim0)
  obtain ⟨r, hr'⟩ : ∃ r : Fin D.regions, r ≠ D.region (Sum.inl 0) := by
    by_contra hne
    rw [not_exists] at hne
    have hne : ∀ r : Fin D.regions, r = D.region (Sum.inl 0) := fun r => not_not.1 (hne r)
    have hsub : Subsingleton (Fin D.regions) := ⟨fun a b => (hne a).trans (hne b).symm⟩
    have hcard := Fintype.card_le_one_iff_subsingleton.2 hsub
    rw [Fintype.card_fin] at hcard
    omega
  have h1 := hconn r (D.region (Sum.inl 0))
  simp [hr'] at h1

/-- Every record of a planar arc diagram with the wiring diagram `fourInputWiring` has five
regions: three
cut out by the two strands, one enclosed by the arc at the hole `3`, and the inside of the closed
arc. -/
theorem regions_eq_five_of_fourInput (D : PlanarArcCode (Fin 4) (fun _ => 2) 4)
    (h : (PlanarArcDiagram.mk D).toArcDiagram = fourInputWiring) : D.regions = 5 := by
  replace h : D.toArcDiagram = fourInputWiring := h
  have hc := D.card_regions
  have h0 := (fourInput 0).card_regions
  rw [h] at hc
  exact Nat.add_left_cancel (hc.symm.trans h0)

set_option maxRecDepth 8192 in
/-- Two arcs that cross are not the arcs of a planar arc diagram. -/
theorem not_exists_crossing :
    ¬ ∃ D : PlanarArcDiagram (Fin 0) (fun i => i.elim0) 4,
      D.toArcDiagram.pair (Sum.inl 0) = Sum.inl 2 := by
  rintro ⟨D, h⟩
  let C : ArcDiagram (Fin 0) (fun i => i.elim0) 4 :=
    { pair := Sum.map (fun q => ![2, 3, 0, 1] q) id, loops := 0 }
  have key : ∀ g : Fin 4 → Fin 4, (∀ q, g (g q) = q) → (∀ q, g q ≠ q) → g 0 = 2 →
      ∀ q, g q = ![2, 3, 0, 1] q := by
    decide
  have h0 : D.toArcDiagram.outerPair 0 = 2 := by
    apply Sum.inl_injective (β := Σ i : Fin 0, Fin i.elim0)
    rw [ArcDiagram.inl_outerPair]
    exact h
  have hg := key D.toArcDiagram.outerPair D.toArcDiagram.outerPair_outerPair
    D.toArcDiagram.outerPair_ne h0
  have hD : D.toArcDiagram = { C with loops := D.toArcDiagram.loops } := by
    refine ArcDiagram.ext (fun x => ?_) rfl
    rcases x with q | y
    · change D.toArcDiagram.pair (Sum.inl q) = Sum.inl (![2, 3, 0, 1] q)
      rw [← ArcDiagram.inl_outerPair, hg]
    · exact y.1.elim0
  have hp := D.planar
  rw [hD, ArcDiagram.isDrawable_setLoops_iff] at hp
  revert hp
  decide

/-- The arcs between marked points of a planar arc diagram can be drawn disjointly: its wiring
diagram passes the count of `BarNatan.ArcDiagram.IsDrawable`. -/
theorem isDrawable_toArcDiagram {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : PlanarArcDiagram ι ks k) : D.toArcDiagram.IsDrawable :=
  D.planar

/-- A wiring diagram is the wiring diagram of a planar arc diagram exactly when it passes the
count of `BarNatan.ArcDiagram.IsDrawable`: regions can be built for every planar wiring diagram. -/
theorem isDrawable_iff_exists {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : ArcDiagram ι ks k) :
    D.IsDrawable ↔ ∃ P : PlanarArcDiagram ι ks k, P.toArcDiagram = D :=
  ⟨fun h => h.exists_planarArcDiagram, by
    rintro ⟨P, rfl⟩
    exact P.planar⟩

/-- The two sides of a closed arc of a planar arc diagram are different regions, in every record
of the diagram: a record in which a closed arc has the same region on both of its sides is not a
record of a planar arc diagram. -/
theorem not_isDiag_sides {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (X : PlanarArcDiagram ι ks k) :
    ∀ D : PlanarArcCode ι ks k, PlanarArcDiagram.mk D = X →
      ∀ l : Fin D.toArcDiagram.loops, ¬ (D.sides l).IsDiag :=
  fun D _ l => D.not_isDiag_sides l

/-- Different closed arcs of a planar arc diagram separate different pairs of regions, in every
record of the diagram. -/
theorem sides_injective {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (X : PlanarArcDiagram ι ks k) :
    ∀ D : PlanarArcCode ι ks k, PlanarArcDiagram.mk D = X → Function.Injective D.sides :=
  fun D _ => D.sides_injective

/-! ### The same wiring diagram, different diagrams -/

/-- A closed arc on one side of an arc and on the other: the wiring diagrams agree, and the two
diagrams are different, since only in the first the closed arc borders the region at the piece of
the outer circle from the marked point `0` to the marked point `1`. -/
theorem ne_arcLoop :
    (PlanarArcDiagram.mk (arcLoop 0)).toArcDiagram =
      (PlanarArcDiagram.mk (arcLoop 1)).toArcDiagram ∧
    PlanarArcDiagram.mk (arcLoop 0) ≠ PlanarArcDiagram.mk (arcLoop 1) := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨eL, eR, h⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h0 := h.region (Sum.inl 0)
  have hs := h.sides (0 : Fin 1)
  have hmem : eR ((arcLoop 0).region (Sum.inl 0)) ∈ (arcLoop 1).sides (eL (0 : Fin 1)) := by
    rw [hs]
    exact Sym2.mem_map.2 ⟨_, by decide, rfl⟩
  rw [← h0] at hmem
  revert hmem
  generalize eL (0 : Fin 1) = l
  revert l
  decide

/-- Two closed arcs, one inside the other or side by side: the wiring diagrams agree, and the two
diagrams are different, since only in the second every closed arc borders the region at the outer
circle. -/
theorem ne_circles :
    (PlanarArcDiagram.mk (circles true)).toArcDiagram =
      (PlanarArcDiagram.mk (circles false)).toArcDiagram ∧
    PlanarArcDiagram.mk (circles true) ≠ PlanarArcDiagram.mk (circles false) := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨eL, eR, h⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h0 := h.base none
  have hs := h.sides (1 : Fin 2)
  have hmem : ∀ l, (circles false).base none ∈ (circles false).sides l := by decide
  have h1 := hmem (eL (1 : Fin 2))
  rw [hs, h0, Sym2.mem_map] at h1
  obtain ⟨r, hr, hr'⟩ := h1
  have hr2 := eR.injective hr'
  subst hr2
  revert hr
  decide

/-- A closed arc round a hole and a closed arc beside a hole: the wiring diagrams agree, and the
two diagrams are different, since only in the second the hole lies in the region at the outer
circle. -/
theorem ne_holeLoop :
    (PlanarArcDiagram.mk (holeLoop 0)).toArcDiagram =
      (PlanarArcDiagram.mk (holeLoop 1)).toArcDiagram ∧
    PlanarArcDiagram.mk (holeLoop 0) ≠ PlanarArcDiagram.mk (holeLoop 1) := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨eL, eR, h⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h0 := h.base none
  have h1 := h.base (some 0)
  have he : (holeLoop 0).base none = (holeLoop 0).base (some 0) := by decide
  rw [he, ← h1] at h0
  revert h0
  decide

/-- A hole that is not joined to the rest, on one side of an arc and on the other: the wiring
diagrams agree, and the two diagrams are different, since only in the first the hole lies in the
region at the piece of the outer circle from the marked point `0` to the marked point `1`. -/
theorem ne_arcHole :
    (PlanarArcDiagram.mk (arcHole 0)).toArcDiagram =
      (PlanarArcDiagram.mk (arcHole 1)).toArcDiagram ∧
    PlanarArcDiagram.mk (arcHole 0) ≠ PlanarArcDiagram.mk (arcHole 1) := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨eL, eR, h⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h0 := h.region (Sum.inl 0)
  have h1 := h.base (some 0)
  have he : (arcHole 0).region (Sum.inl 0) = (arcHole 0).base (some 0) := by decide
  rw [he, ← h1] at h0
  revert h0
  decide

/-- An arc from a hole to itself that passes on one side of the hole and on the other: the
wiring diagrams agree, and the two diagrams are different, since only in the first the outer
circle lies in the region at the piece of the boundary of the hole with the base point. -/
theorem ne_closeUp :
    (PlanarArcDiagram.mk (closeUp 0)).toArcDiagram =
      (PlanarArcDiagram.mk (closeUp 1)).toArcDiagram ∧
    PlanarArcDiagram.mk (closeUp 0) ≠ PlanarArcDiagram.mk (closeUp 1) := by
  refine ⟨rfl, fun hne => ?_⟩
  obtain ⟨eL, eR, h⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h0 := h.base none
  have h1 := h.base (some 0)
  have he : (closeUp 0).base none = (closeUp 0).base (some 0) := by decide
  rw [he, ← h1] at h0
  revert h0
  decide

/-- The diagrams `fourInput r` have one wiring diagram. -/
theorem toArcDiagram_fourInput (r : Fin 3) :
    (PlanarArcDiagram.mk (fourInput r)).toArcDiagram = fourInputWiring :=
  rfl

/-- The piece at the hole `3` of the diagram with four inputs can lie in each of the three
regions that the two strands cut out, and these are three different planar arc diagrams. -/
theorem mk_fourInput_injective :
    Function.Injective fun r : Fin 3 => PlanarArcDiagram.mk (fourInput r) := by
  intro r r' hne
  obtain ⟨eL, eR, hR⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 hne
  have h3 : (r'.castLE (by decide) : Fin 5) = eR (r.castLE (by decide) : Fin 5) :=
    hR.region (Sum.inr ⟨3, 1⟩)
  have hfix : ∀ q : Fin 3, eR (q.castLE (by decide) : Fin 5) = (q.castLE (by decide) : Fin 5) := by
    intro q
    fin_cases q
    · exact (hR.region (Sum.inl 0)).symm
    · exact (hR.region (Sum.inl 1)).symm
    · exact (hR.region (Sum.inl 2)).symm
  rw [hfix] at h3
  exact (Fin.castLE_injective _ h3).symm

/-! ### The numbering of the closed arcs and of the regions does not matter -/

/-- Numbering the regions of a picture in another order gives the same planar arc diagram. -/
theorem eq_arcLoopRenamed :
    PlanarArcDiagram.mk (arcLoop 0) = PlanarArcDiagram.mk arcLoopRenamed := by
  refine PlanarArcDiagram.mk_eq_mk_iff.2
    ⟨Equiv.refl _, Equiv.swap (1 : Fin 3) (2 : Fin 3), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Two records give the same planar arc diagram exactly when they have the same arcs between
marked points and their closed arcs and regions correspond under renumbering. -/
theorem mk_eq_mk_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D D' : PlanarArcCode ι ks k) :
    PlanarArcDiagram.mk D = PlanarArcDiagram.mk D' ↔
      ∃ (eL : Fin D.toArcDiagram.loops ≃ Fin D'.toArcDiagram.loops)
        (eR : Fin D.regions ≃ Fin D'.regions),
        (∀ x, D'.toArcDiagram.pair x = D.toArcDiagram.pair x) ∧
        (∀ x, D'.region x = eR (D.region x)) ∧ (∀ c, D'.base c = eR (D.base c)) ∧
        ∀ l, D'.sides (eL l) = (D.sides l).map eR :=
  PlanarArcDiagram.mk_eq_mk_iff

/-- Every planar arc diagram has a record. -/
theorem exists_mk {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : PlanarArcDiagram ι ks k) : ∃ d : PlanarArcCode ι ks k, PlanarArcDiagram.mk d = D :=
  D.exists_mk

/-- Differing by the numbering of the closed arcs and of the regions is an equivalence relation
on records, and two records give the same planar arc diagram exactly when they differ so. -/
theorem iso_equivalence {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} :
    Equivalence (PlanarArcCode.Iso (ι := ι) (ks := ks) (k := k)) ∧
      ∀ D D' : PlanarArcCode ι ks k,
        PlanarArcDiagram.mk D = PlanarArcDiagram.mk D' ↔ D.Iso D' :=
  ⟨PlanarArcCode.iso_equivalence, fun _ _ => PlanarArcDiagram.mk_eq_mk_iff⟩

/-- The wiring diagram of a planar arc diagram is the wiring diagram of any of its records. -/
theorem toArcDiagram_mk {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : PlanarArcCode ι ks k) : (PlanarArcDiagram.mk D).toArcDiagram = D.toArcDiagram :=
  rfl

/-! ### Radial diagrams -/

/-- The wiring diagrams of the radial diagrams of the tests are the radial ones. -/
theorem toArcDiagram_radial :
    (PlanarArcDiagram.mk radialZero).toArcDiagram = ArcDiagram.radial 0 ∧
    (PlanarArcDiagram.mk radialTwo).toArcDiagram = ArcDiagram.radial 2 ∧
    (PlanarArcDiagram.mk radialThree).toArcDiagram = ArcDiagram.radial 3 :=
  ⟨rfl, rfl, rfl⟩

/-- In a record of a planar arc diagram with the radial wiring diagram the region at the piece
of the outer circle
from the marked point `q` to the next one, counterclockwise, is the region at the piece of the
boundary of the hole from its marked point `q` to the next one: the two pieces lie between the
same two radial arcs. -/
theorem region_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : (PlanarArcDiagram.mk D).toArcDiagram = ArcDiagram.radial k) (q : Fin k) :
    D.region (Sum.inl q) = D.region (Sum.inr ⟨0, finRotate k q⟩) := by
  replace h : D.toArcDiagram = ArcDiagram.radial k := h
  have h1 := D.region_face (Sum.inl q)
  have h2 : D.toArcDiagram.pair (Sum.inl q) = Sum.inr ⟨0, q⟩ := by
    rw [h]
    rfl
  rw [h2] at h1
  exact h1.symm

/-- The regions of the radial diagram with three arcs: the piece of the boundary of the hole
that ends at the marked point `p`, counterclockwise, borders the same region as the piece of the
outer circle between the marked points `p - 1` and `p`, and the three regions are different. -/
theorem region_radialThree :
    radialThree.region (Sum.inr ⟨0, 1⟩) = radialThree.region (Sum.inl 0) ∧
    radialThree.region (Sum.inr ⟨0, 2⟩) = radialThree.region (Sum.inl 1) ∧
    radialThree.region (Sum.inr ⟨0, 0⟩) = radialThree.region (Sum.inl 2) ∧
    radialThree.region (Sum.inl 0) ≠ radialThree.region (Sum.inl 1) ∧
    radialThree.region (Sum.inl 1) ≠ radialThree.region (Sum.inl 2) ∧
    radialThree.region (Sum.inl 0) ≠ radialThree.region (Sum.inl 2) := by
  decide

/-- Radial arcs cut the ring into different regions: in a record with the radial wiring diagram
the pieces of the outer circle that start at different marked points border different
regions. -/
theorem region_injective_of_radial {k : ℕ} (D : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : (PlanarArcDiagram.mk D).toArcDiagram = ArcDiagram.radial k) (q q' : Fin k)
    (hq : D.region (Sum.inl q) = D.region (Sum.inl q')) : q = q' := by
  rw [region_radial D h, region_radial D h] at hq
  exact (finRotate k).injective (PlanarArcCode.eq_of_region_eq_of_radial D h _ _ hq)

/-- Any two records of planar arc diagrams with the radial wiring diagram differ by the numbering
of their regions: the regions of a radial diagram are forced. -/
theorem iso_of_radial {k : ℕ} (D D' : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : (PlanarArcDiagram.mk D).toArcDiagram = ArcDiagram.radial k)
    (h' : (PlanarArcDiagram.mk D').toArcDiagram = ArcDiagram.radial k) : D.Iso D' :=
  PlanarArcCode.iso_of_radial D D' h h'

/-- There is exactly one planar arc diagram with the radial wiring diagram with `k` arcs: the
radial diagram. -/
theorem existsUnique_radial (k : ℕ) :
    ∃! D : PlanarArcDiagram (Fin 1) (fun _ => k) k, D.toArcDiagram = ArcDiagram.radial k := by
  obtain ⟨D, hD⟩ := (ArcDiagram.isDrawable_radial k).exists_planarArcDiagram
  refine ⟨D, hD, fun D' hD' => ?_⟩
  obtain ⟨d, rfl⟩ := D.exists_mk
  obtain ⟨d', rfl⟩ := D'.exists_mk
  exact PlanarArcDiagram.mk_eq_mk_iff.2 (PlanarArcCode.iso_of_radial d' d hD' hD)

/-- A record with three radial arcs has three regions. -/
theorem regions_eq_three_of_radial (D : PlanarArcCode (Fin 1) (fun _ => 3) 3)
    (h : (PlanarArcDiagram.mk D).toArcDiagram = ArcDiagram.radial 3) : D.regions = 3 := by
  obtain ⟨-, eR, -⟩ := PlanarArcCode.iso_of_radial D radialThree h rfl
  have hc := Fintype.card_congr eR
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  exact hc

/-! ### Placing diagrams into holes -/

/-- Placing an arc into the hole of `closeUp r` closes the arc of `closeUp r` up: the result is
the disk with one closed arc, which is a new closed curve through the seam, and its two regions
are the two regions of `closeUp r`, each glued to a region of the arc.  So it is for the records,
and hence for the planar arc diagrams. -/
theorem isSubst_closeUp_arc :
    ((closeUp 0).IsSubst (fun _ => arc) (Equiv.refl _) circle ∧
      (closeUp 1).IsSubst (fun _ => arc) (Equiv.refl _) circle) ∧
    (PlanarArcDiagram.mk (closeUp 0)).IsSubst (fun _ => PlanarArcDiagram.mk arc) (Equiv.refl _)
      (PlanarArcDiagram.mk circle) ∧
    (PlanarArcDiagram.mk (closeUp 1)).IsSubst (fun _ => PlanarArcDiagram.mk arc) (Equiv.refl _)
      (PlanarArcDiagram.mk circle) := by
  have key : (closeUp 0).IsSubst (fun _ => arc) (Equiv.refl _) circle ∧
      (closeUp 1).IsSubst (fun _ => arc) (Equiv.refl _) circle := by
    refine ⟨⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) fun y : (_ : Fin 1) × Fin 2 => Fin.rev y.2, ?_⟩,
      ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => Fin.rev a) fun y : (_ : Fin 1) × Fin 2 => y.2, ?_⟩⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨key, PlanarArcDiagram.isSubst_mk_iff.2 key.1, PlanarArcDiagram.isSubst_mk_iff.2 key.2⟩

/-- The radial diagram is a unit on the outside: placing a diagram into the hole of a radial
diagram gives the same diagram, and its closed arc stays in its region.  So it is for the
records, and hence for the planar arc diagrams. -/
theorem isSubst_radialTwo_arcLoop :
    (radialTwo.IsSubst (fun _ => arcLoop 0) (Equiv.refl _) (arcLoopPairs 0) ∧
      radialTwo.IsSubst (fun _ => arcLoop 1) (Equiv.refl _) (arcLoopPairs 1)) ∧
    (PlanarArcDiagram.mk radialTwo).IsSubst (fun _ => PlanarArcDiagram.mk (arcLoop 0))
      (Equiv.refl _) (PlanarArcDiagram.mk (arcLoopPairs 0)) ∧
    (PlanarArcDiagram.mk radialTwo).IsSubst (fun _ => PlanarArcDiagram.mk (arcLoop 1))
      (Equiv.refl _) (PlanarArcDiagram.mk (arcLoopPairs 1)) := by
  have key : radialTwo.IsSubst (fun _ => arcLoop 0) (Equiv.refl _) (arcLoopPairs 0) ∧
      radialTwo.IsSubst (fun _ => arcLoop 1) (Equiv.refl _) (arcLoopPairs 1) := by
    refine ⟨⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a.castSucc) fun y : (_ : Fin 1) × Fin 3 => y.2, ?_⟩,
      ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a.castSucc) fun y : (_ : Fin 1) × Fin 3 => y.2, ?_⟩⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨key, PlanarArcDiagram.isSubst_mk_iff.2 key.1, PlanarArcDiagram.isSubst_mk_iff.2 key.2⟩

/-- The radial diagram is a unit on the inside: placing a radial diagram into the hole of a
diagram gives the same diagram, and a hole that is not joined to the rest stays in its region.
So it is for the records, and hence for the planar arc diagrams. -/
theorem isSubst_arcHole_radialZero :
    ((arcHole 0).IsSubst (fun _ => radialZero) (Equiv.refl _) (arcHolePairs 0) ∧
      (arcHole 1).IsSubst (fun _ => radialZero) (Equiv.refl _) (arcHolePairs 1)) ∧
    (PlanarArcDiagram.mk (arcHole 0)).IsSubst (fun _ => PlanarArcDiagram.mk radialZero)
      (Equiv.refl _) (PlanarArcDiagram.mk (arcHolePairs 0)) ∧
    (PlanarArcDiagram.mk (arcHole 1)).IsSubst (fun _ => PlanarArcDiagram.mk radialZero)
      (Equiv.refl _) (PlanarArcDiagram.mk (arcHolePairs 1)) := by
  have key : (arcHole 0).IsSubst (fun _ => radialZero) (Equiv.refl _) (arcHolePairs 0) ∧
      (arcHole 1).IsSubst (fun _ => radialZero) (Equiv.refl _) (arcHolePairs 1) := by
    refine ⟨⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) fun _ : (_ : Fin 1) × Fin 1 => (0 : Fin 2), ?_⟩,
      ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a) fun _ : (_ : Fin 1) × Fin 1 => (1 : Fin 2), ?_⟩⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨key, PlanarArcDiagram.isSubst_mk_iff.2 key.1, PlanarArcDiagram.isSubst_mk_iff.2 key.2⟩

/-- The hole does not change its region when a radial diagram is placed into it: the diagram
with the hole in the other region is not the result, whatever records are taken. -/
theorem not_isSubst_arcHole_radialZero :
    ¬ (PlanarArcDiagram.mk (arcHole 0)).IsSubst (fun _ => PlanarArcDiagram.mk radialZero)
      (Equiv.refl _) (PlanarArcDiagram.mk (arcHolePairs 1)) := by
  rw [PlanarArcDiagram.isSubst_mk_iff]
  rintro ⟨-, J, h⟩
  have h1 := h.base_hole ⟨0, 0⟩
  have h2 := h.seam_base 0
  have h3 := h.region_outer 0
  have h4 : (arcHolePairs 1).base (some ⟨0, 0⟩) = (arcHolePairs 1).region (Sum.inl 0) := by
    rw [h1, h3]
    exact h2.symm
  revert h4
  decide

/-- Placing the disk with a hole and a closed arc into a hole that lies in the region `0` glues
the region at the outer circle of the placed diagram to that region: the closed arc lands in the
region `0`, and the hole of the placed diagram stays beside the closed arc or inside it. -/
theorem isSubst_arcHole_holeLoop :
    ((arcHole 0).IsSubst (fun _ => holeLoop 0) (Equiv.refl _) (arcLoopHolePairs 0) ∧
      (arcHole 0).IsSubst (fun _ => holeLoop 1) (Equiv.refl _) (arcLoopHolePairs 2)) ∧
    (PlanarArcDiagram.mk (arcHole 0)).IsSubst (fun _ => PlanarArcDiagram.mk (holeLoop 0))
      (Equiv.refl _) (PlanarArcDiagram.mk (arcLoopHolePairs 0)) ∧
    (PlanarArcDiagram.mk (arcHole 0)).IsSubst (fun _ => PlanarArcDiagram.mk (holeLoop 1))
      (Equiv.refl _) (PlanarArcDiagram.mk (arcLoopHolePairs 2)) := by
  have key : (arcHole 0).IsSubst (fun _ => holeLoop 0) (Equiv.refl _) (arcLoopHolePairs 0) ∧
      (arcHole 0).IsSubst (fun _ => holeLoop 1) (Equiv.refl _) (arcLoopHolePairs 2) := by
    refine ⟨⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a.castSucc)
        fun y : (_ : Fin 1) × Fin 2 => ![(0 : Fin 3), 2] y.2, ?_⟩,
      ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun a : Fin 2 => a.castSucc)
        fun y : (_ : Fin 1) × Fin 2 => ![(0 : Fin 3), 2] y.2, ?_⟩⟩ <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨key, PlanarArcDiagram.isSubst_mk_iff.2 key.1, PlanarArcDiagram.isSubst_mk_iff.2 key.2⟩

/-- One diagram placed into one hole, the other hole being left as it is by the radial diagram:
placing the closed arc round a hole into the first hole of `twoHoles` gives the diagram with
the closed arc round the first hole, and it does not give the diagram with the closed arc beside
the two holes, which has the same wiring diagram. -/
theorem isSubst_twoHoles_holeLoop_iff (r : Fin 2) :
    (PlanarArcDiagram.mk twoHoles).IsSubst
      (fun i => PlanarArcDiagram.mk (![holeLoop 1, radialZero] i)) finSigmaFinEquiv
      (PlanarArcDiagram.mk (twoHolesLoop r)) ↔ r = 1 := by
  have h1 : (PlanarArcDiagram.mk twoHoles).IsSubst
      (fun i => PlanarArcDiagram.mk (![holeLoop 1, radialZero] i)) finSigmaFinEquiv
      (PlanarArcDiagram.mk (twoHolesLoop 1)) := by
    refine PlanarArcDiagram.isSubst_mk_iff.2 ⟨ArcDiagram.ext (by decide) (by decide),
      Sum.elim (fun _ => (0 : Fin 2)) fun y =>
        if y.1 = 0 then Fin.ofNat 2 (y.2 : ℕ) else (0 : Fin 2), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  refine ⟨fun h => ?_, fun hr => hr ▸ h1⟩
  by_contra hr
  obtain rfl : r = 0 := by omega
  obtain ⟨eL, eR, hR⟩ := PlanarArcDiagram.mk_eq_mk_iff.1 (h.unique h1)
  have h0 := hR.base none
  have h2 := hR.base (some (finSigmaFinEquiv ⟨0, 0⟩))
  have he : (twoHolesLoop 0).base none =
      (twoHolesLoop 0).base (some (finSigmaFinEquiv ⟨0, 0⟩)) := by
    decide
  rw [he, ← h2] at h0
  revert h0
  decide

/-- Whether a planar arc diagram is the result of placing planar arc diagrams into the holes of
a planar arc diagram can be read off any records of the diagrams. -/
theorem isSubst_mk_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] (D : PlanarArcCode ι ks k)
    (E : ∀ i, PlanarArcCode (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι')
    (F : PlanarArcCode ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k) :
    (PlanarArcDiagram.mk D).IsSubst (fun i => PlanarArcDiagram.mk (E i)) τ
      (PlanarArcDiagram.mk F) ↔ D.IsSubst E τ F :=
  PlanarArcDiagram.isSubst_mk_iff

/-- The wiring diagram of the result of placing diagrams into holes is the composition of the
wiring diagrams. -/
theorem toArcDiagram_eq_of_isSubst {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] {D : PlanarArcDiagram ι ks k}
    {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)} {τ : (Σ i, κ i) ≃ ι'}
    {F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k} (h : D.IsSubst E τ F) :
    F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ := by
  obtain ⟨d, e, f, rfl, he, rfl, h⟩ := h
  obtain rfl : (fun i => PlanarArcDiagram.mk (e i)) = E := funext he
  exact h.1

/-- Planar arc diagrams can be placed into the holes of any planar arc diagram, and the result
is unique: placing diagrams into holes is an operation on planar arc diagrams. -/
theorem existsUnique_isSubst {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] (D : PlanarArcDiagram ι ks k)
    (E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃! F : PlanarArcDiagram ι' (fun c => ls (τ.symm c).1 (τ.symm c).2) k, D.IsSubst E τ F :=
  let ⟨F, hF⟩ := D.exists_isSubst E τ
  ⟨F, hF, fun _ hF' => hF'.unique hF⟩

/-- The radial diagrams are units on the inside, for every planar arc diagram: the result of
placing radial diagrams into all its holes is the diagram itself, and nothing else. -/
theorem isSubst_radial_right_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (D : PlanarArcDiagram ι ks k) (R : ∀ i, PlanarArcDiagram (Fin 1) (fun _ => ks i) (ks i))
    (hR : ∀ i, (R i).toArcDiagram = ArcDiagram.radial (ks i)) (F : PlanarArcDiagram ι ks k) :
    D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) F ↔ F = D := by
  have key : D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) D := by
    obtain ⟨d, rfl⟩ := D.exists_mk
    choose r hr using fun i => (R i).exists_mk
    obtain rfl : (fun i => PlanarArcDiagram.mk (r i)) = R := funext hr
    exact PlanarArcDiagram.isSubst_mk_iff.2 (PlanarArcCode.isSubst_radial_right d r hR)
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

/-- The radial diagrams are units on the outside, for every planar arc diagram: the result of
placing it into the hole of a radial diagram is the diagram itself, and nothing else. -/
theorem isSubst_radial_left_iff {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    (R : PlanarArcDiagram (Fin 1) (fun _ => k) k) (hR : R.toArcDiagram = ArcDiagram.radial k)
    (D F : PlanarArcDiagram ι ks k) :
    R.IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => ι) F ↔ F = D := by
  have key : R.IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => ι) D := by
    obtain ⟨d, rfl⟩ := D.exists_mk
    obtain ⟨r, rfl⟩ := R.exists_mk
    exact PlanarArcDiagram.isSubst_mk_iff.2 (PlanarArcCode.isSubst_radial_left r d hR)
  exact ⟨fun h => h.unique key, fun h => h ▸ key⟩

/-- Placing diagrams into holes is associative: if `F` is the result of placing the diagrams
`E i` into the holes of `D`, every `H i` is the result of placing the diagrams `G i j` into the
holes of `E i`, and `K` is the result of placing the `H i` into the holes of `D`, then `K` is
also the result of placing the `G i j` into the holes of `F`. -/
theorem isSubst_assoc {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
    {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
    {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
    {ms : ∀ i j, μ i j → ℕ}
    {D : PlanarArcDiagram ι ks k} {E : ∀ i, PlanarArcDiagram (κ i) (ls i) (ks i)}
    {G : ∀ i j, PlanarArcDiagram (μ i j) (ms i j) (ls i j)}
    {F : PlanarArcDiagram (Σ i, κ i) (fun c => ls c.1 c.2) k}
    {H : ∀ i, PlanarArcDiagram (Σ j, μ i j) (fun c => ms i c.1 c.2) (ks i)}
    {K : PlanarArcDiagram (Σ i, Σ j, μ i j) (fun c => ms c.1 c.2.1 c.2.2) k}
    (hF : D.IsSubst E (Equiv.refl _) F) (hH : ∀ i, (E i).IsSubst (G i) (Equiv.refl _) (H i))
    (hK : D.IsSubst H (Equiv.refl _) K) :
    F.IsSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain rfl : (fun i => PlanarArcDiagram.mk (e i)) = E := funext he
  choose g hg using fun i j => (G i j).exists_mk
  obtain rfl : (fun i j => PlanarArcDiagram.mk (g i j)) = G := funext fun i => funext (hg i)
  obtain ⟨f, rfl⟩ := F.exists_mk
  choose h hh using fun i => (H i).exists_mk
  obtain rfl : (fun i => PlanarArcDiagram.mk (h i)) = H := funext hh
  obtain ⟨k', rfl⟩ := K.exists_mk
  exact PlanarArcDiagram.isSubst_mk_iff.2
    ((PlanarArcDiagram.isSubst_mk_iff.1 hF).assoc
      (fun i => PlanarArcDiagram.isSubst_mk_iff.1 (hH i)) (PlanarArcDiagram.isSubst_mk_iff.1 hK))

end BarNatan.PlanarArcDiagramSanity
