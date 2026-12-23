/-
Tests for the combinatorial hat Heegaard Floer homology of nice Heegaard diagrams.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.HeegaardFloer.CliffordTorus
import Canon.Lemmas.HeegaardFloer.Codes
import Canon.Lemmas.HeegaardFloer.Degree
import Canon.Lemmas.HeegaardFloer.MirrorDiagram
import Canon.Lemmas.HeegaardFloer.ProjectiveTorus
import Canon.Lemmas.HeegaardFloer.SphereCircles
import Canon.Lemmas.Homology.DifferentialModule
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardManifold
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `HeegaardFloer.IsHatHomology`

The complex of a cell code is computed on the codes of `Canon.Lemmas.HeegaardFloer.Codes`:
diagrams of genus one of the three-sphere with one, three and five crossings, of the product of
the circle and the two-sphere, and of lens spaces, and a diagram of genus two of the
three-sphere. The tests check the regions, the generators, the bigons and squares that are
counted, the differential, and the dimension of the homology: one for the three-sphere, two for
the product of the circle and the two-sphere, `p` for the lens space `L(p, q)`. Codes that are
not nice or not admissible are given, and unions of regions that are not counted: a union that
is not a disc, a disc with a corner of three quarters, a square with a point of the generators
inside.

A periodic domain is refused also when the code has no generator. The crossing charts of the
examples are coherently oriented, and the identity and complex conjugation of the disc are not.

On the topological side, the four quarters of the unit disc that carry the corners at a crossing
are described, and two disjoint parallel circles on the torus are shown to have no cell code: one
of the two annuli has no corner. In every cell code the two ends of an arc lie on circles of the
same family, so no region has a single corner, and every region without the basepoint is an open
disc. The standard diagram of genus one of the three-sphere, a meridian and a longitude of the
Clifford torus, has the code with one crossing and no other. Two great circles of the two-sphere
have the code of two circles that cross twice: their complement consists of four bigons, so that
the regions without the basepoint are open discs with two corners each. The three-sphere has hat
Heegaard Floer homology of dimension one, from its splitting into two balls and from the standard
diagram of genus one, and the relation `IsHatHomology` is shown to hold only for compact connected
spaces and finite-dimensional vector spaces.

A diagram with a non-zero differential is built on the Clifford torus: the lower circle is the
graph of a piecewise linear profile over the first angle and the upper circle is the graph of
the same profile over the second angle. The two circles cross at three points and cut the torus
into two bigons and an octagon; this is a Heegaard diagram of the three-sphere whose code is the
finger code, so that the differential of its complex counts a bigon and the homology has
dimension one. The finger code is nice exactly when the corners of the octagon lie in the region
of the basepoint.

A diagram of another space is read as well: real projective three-space, the quotient of the unit
sphere of `ℝ⁴` by the antipodal map, with the image of the Clifford torus as Heegaard surface and
the images of a lower and of an upper circle of the torus. The two circles cross at two points and
cut the surface into two squares; the code of this diagram is the code of the lens space
`L(2, 1)`, every code of the diagram has two crossings, and the hat homology of real projective
three-space has dimension two.
-/

namespace HeegaardFloer

open Set Complex

/-! ### Regions -/

/-- Going around the bigon at the corner `(0, 0)` of the finger diagram one meets the corner
`(1, 1)` next. -/
theorem faceNext_fingerEdge : faceNext fingerEdge (0, 0) = (1, 1) := by decide

/-- The corner `(0, 0)` of the finger diagram lies in a bigon. -/
theorem faceOf_fingerEdge_bigon : faceOf fingerEdge (0, 0) = {(0, 0), (1, 1)} := by decide

/-- The corner `(0, 1)` of the finger diagram lies in the octagon. -/
theorem faceOf_fingerEdge_octagon : faceOf fingerEdge (0, 1) = fingerBase := by decide

/-- With the basepoint in the octagon, the other regions of the finger diagram are two
bigons. -/
theorem faces_fingerEdge :
    faces fingerEdge fingerBase = {{(0, 0), (1, 1)}, {(1, 3), (2, 2)}} := by decide

/-- The complement of a meridian and a longitude in the torus is one square, whose four corners
are the four corners at the crossing. -/
theorem faceOf_torusEdge : faceOf torusEdge (0, 0) = Finset.univ := by decide

/-- A region of the diagram of the lens space `L(5, 2)` is a square. -/
theorem faceOf_lensEdge : faceOf (lensEdge 5 2) (0, 0) = {(0, 0), (1, 1), (3, 2), (2, 3)} := by
  decide

/-- With the basepoint in the annulus, the other regions of the diagram of the product of the
circle and the two-sphere are two bigons. -/
theorem faces_productEdge :
    faces productEdge productBase = {{(0, 0), (1, 1)}, {(0, 2), (1, 3)}} := by decide

/-- The diagram of genus two has a region with twelve corners. -/
theorem faceOf_doubleEdge : faceOf doubleEdge (0, 1) = doubleBase := by decide

/-- With the basepoint in the region with twelve corners, the other regions of the diagram of
genus two are two squares. -/
theorem faces_doubleEdge : faces doubleEdge doubleBase =
    {{(0, 0), (1, 3), (4, 0), (2, 1)}, {(0, 2), (1, 1), (3, 0), (2, 3)}} := by decide

/-- With the basepoint in the octagon, the other regions of the diagram with five crossings are
two squares and two bigons. -/
theorem faces_nestedEdge : faces nestedEdge nestedBase =
    {{(0, 2), (2, 3), (4, 2), (3, 1)}, {(1, 2), (3, 3), (4, 0), (2, 1)}, {(2, 2), (4, 3)},
      {(3, 2), (4, 1)}} := by decide

/-! ### Nice codes -/

/-- The finger diagram with the basepoint in the octagon is nice. -/
theorem isNiceCode_fingerEdge : IsNiceCode fingerEdge fingerBase := by decide

/-- The finger diagram with the basepoint in a bigon is not nice: the octagon has no
basepoint. -/
theorem not_isNiceCode_fingerEdge : ¬ IsNiceCode fingerEdge {(0, 0), (1, 1)} := by decide

/-- The diagram of a lens space is nice wherever the basepoint is: all its regions are
squares. -/
theorem isNiceCode_lensEdge : IsNiceCode (lensEdge 5 2) ∅ := by decide

/-- The diagram of the product of the circle and the two-sphere is nice. -/
theorem isNiceCode_productEdge : IsNiceCode productEdge productBase := by decide

/-- The diagram of genus two with the basepoint in the region with twelve corners is nice. -/
theorem isNiceCode_doubleEdge : IsNiceCode doubleEdge doubleBase := by decide

/-- A region with twelve corners is neither a bigon nor a square. -/
theorem not_isNiceCode_doubleEdge : ¬ IsNiceCode doubleEdge ∅ := by decide

/-- The diagram with five crossings with the basepoint in the octagon is nice. -/
theorem isNiceCode_nestedEdge : IsNiceCode nestedEdge nestedBase := by decide

/-- The diagram with one crossing, whose only region holds the basepoint, is nice. -/
theorem isNiceCode_torusEdge : IsNiceCode torusEdge Finset.univ := by decide

/-! ### Codes whose faces away from the basepoint are bigons and squares -/

/-- With the basepoint in the octagon, the other regions of the finger diagram are two bigons. -/
theorem hasBigonSquareFaces_fingerEdge : HasBigonSquareFaces fingerEdge fingerBase := by decide

/-- With the basepoint in a bigon of the finger diagram, the octagon is a region without
basepoint, and it is neither a bigon nor a square. -/
theorem not_hasBigonSquareFaces_fingerEdge :
    ¬ HasBigonSquareFaces fingerEdge {(0, 0), (1, 1)} := by decide

/-- All the regions of the diagram of a lens space are squares, wherever the basepoint is. -/
theorem hasBigonSquareFaces_lensEdge : HasBigonSquareFaces (lensEdge 5 2) ∅ := by decide

/-- With the basepoint in the annulus, the other regions of the diagram of the product of the
circle and the two-sphere are two bigons. -/
theorem hasBigonSquareFaces_productEdge : HasBigonSquareFaces productEdge productBase := by
  decide

/-- With the basepoint in the region with twelve corners, the other regions of the diagram of
genus two are two squares. -/
theorem hasBigonSquareFaces_doubleEdge : HasBigonSquareFaces doubleEdge doubleBase := by decide

/-- A region with twelve corners is neither a bigon nor a square. -/
theorem not_hasBigonSquareFaces_doubleEdge : ¬ HasBigonSquareFaces doubleEdge ∅ := by decide

/-- With the basepoint in the octagon, the other regions of the diagram with five crossings are
squares and bigons. -/
theorem hasBigonSquareFaces_nestedEdge : HasBigonSquareFaces nestedEdge nestedBase := by decide

/-- The diagram with one crossing has a single region, which holds the basepoint. -/
theorem hasBigonSquareFaces_torusEdge : HasBigonSquareFaces torusEdge Finset.univ := by decide

section Circuits

open Function

/-- The number of corners of the boundary circuit through a corner that comes back to itself is
the least number of steps after which it comes back. -/
theorem card_faceOf_eq_minimalPeriod {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {d : Fin m × ZMod 4} (hd : d ∈ periodicPts (faceNext edge)) :
    (faceOf edge d).card = minimalPeriod (faceNext edge) d := by
  have hpos := minimalPeriod_pos_of_mem_periodicPts hd
  have hle : minimalPeriod (faceNext edge) d ≤ 4 * m := by
    have h := minimalPeriod_le_card (f := faceNext edge) (x := d)
    rwa [Fintype.card_prod, Fintype.card_fin, ZMod.card, mul_comm] at h
  have himage : faceOf edge d =
      (Finset.range (minimalPeriod (faceNext edge) d)).image fun n => (faceNext edge)^[n] d := by
    ext e
    simp only [faceOf, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, -, rfl⟩
      exact ⟨n % minimalPeriod (faceNext edge) d, Nat.mod_lt _ hpos,
        iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, lt_of_lt_of_le hn hle, rfl⟩
  rw [himage, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab

/-- In a code whose arcs are exchanged by an involution, a corner on a boundary circuit with
exactly two or exactly four corners comes back to itself after two or after four steps. -/
theorem HasBigonSquareFaces.isNiceCode {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} (h : HasBigonSquareFaces edge P)
    (hedge : ∀ d, edge (edge d) = d) : IsNiceCode edge P := by
  have hinj : Injective (faceNext edge) := by
    intro a b hab
    have e1 : (faceNext edge a).1 = (faceNext edge b).1 := congrArg Prod.fst hab
    have e2 : (faceNext edge a).2 = (faceNext edge b).2 := congrArg Prod.snd hab
    have h1 : edge a = edge b := Prod.ext e1 (sub_left_injective e2)
    rw [← hedge a, h1, hedge b]
  intro d hd
  have hper := hinj.mem_periodicPts d
  have hcard := card_faceOf_eq_minimalPeriod hper
  rcases h d hd with h2 | h4
  · exact Or.inl (isPeriodicPt_iff_minimalPeriod_dvd.2 (by rw [← hcard, h2]))
  · exact Or.inr (isPeriodicPt_iff_minimalPeriod_dvd.2 (by rw [← hcard, h4]))

/-- A nice code in which no corner away from the basepoint is its own next corner has bigons and
squares for faces away from the basepoint. -/
theorem IsNiceCode.hasBigonSquareFaces {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} (h : IsNiceCode edge P)
    (hne : ∀ d, d ∉ P → faceNext edge d ≠ d) : HasBigonSquareFaces edge P := by
  intro d hd
  have hper : d ∈ periodicPts (faceNext edge) := by
    rcases h d hd with h2 | h4
    · exact mk_mem_periodicPts (by norm_num) h2
    · exact mk_mem_periodicPts (by norm_num) h4
  have hone : minimalPeriod (faceNext edge) d ≠ 1 := fun h1 =>
    hne d hd (minimalPeriod_eq_one_iff_isFixedPt.1 h1)
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  rw [card_faceOf_eq_minimalPeriod hper]
  rcases h d hd with h2 | h4
  · have hdvd : minimalPeriod (faceNext edge) d ∣ 2 := isPeriodicPt_iff_minimalPeriod_dvd.1 h2
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    left
    omega
  · have hdvd : minimalPeriod (faceNext edge) d ∣ 4 := isPeriodicPt_iff_minimalPeriod_dvd.1 h4
    have hle := Nat.le_of_dvd (by norm_num) hdvd
    have h3 : minimalPeriod (faceNext edge) d ≠ 3 := fun h3 => by
      rw [h3] at hdvd
      exact absurd hdvd (by decide)
    omega

/-- In a code with bigons and squares for faces no corner away from the basepoint is its own next
corner: a boundary circuit with a single corner is neither a bigon nor a square. -/
theorem HasBigonSquareFaces.faceNext_ne {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} (h : HasBigonSquareFaces edge P) {d : Fin m × ZMod 4}
    (hd : d ∉ P) : faceNext edge d ≠ d := by
  intro h'
  have hper : d ∈ periodicPts (faceNext edge) := mk_mem_periodicPts one_pos h'
  have hone : minimalPeriod (faceNext edge) d = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 h'
  have hcard := card_faceOf_eq_minimalPeriod hper
  rcases h d hd with h2 | h4 <;> omega

/-- The code with one crossing whose arcs join the end `0` to the end `1` and the end `2` to the
end `3` has a corner that is its own next corner.  With this corner alone away from the
basepoint the corner comes back to itself after two steps, so that the code is nice, but its
boundary circuit has one corner, which is neither a bigon nor a square. -/
theorem isNiceCode_and_not_hasBigonSquareFaces :
    faceNext (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2)) (0, 0) =
        (0, 0) ∧
      faceOf (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2)) (0, 0) =
        {(0, 0)} ∧
      IsNiceCode (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2))
        {(0, 1), (0, 2), (0, 3)} ∧
      ¬ HasBigonSquareFaces
        (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2))
        {(0, 1), (0, 2), (0, 3)} := by
  decide

end Circuits

/-! ### Generators -/

/-- The crossings `0` and `3` of the diagram of genus two lie on different lower circles and on
different upper circles. -/
theorem isGenerator_doubleEdge : IsGenerator doubleCirc {0, 3} := by decide

/-- The crossings `0` and `2` lie on the same upper circle. -/
theorem not_isGenerator_doubleEdge_upper : ¬ IsGenerator doubleCirc {0, 2} := by
  decide

/-- The crossings `0` and `1` lie on the same lower circle. -/
theorem not_isGenerator_doubleEdge_lower : ¬ IsGenerator doubleCirc {0, 1} := by
  decide

/-- A single crossing is not a generator in genus two. -/
theorem not_isGenerator_doubleEdge_single : ¬ IsGenerator doubleCirc {0} := by
  decide

/-- Three crossings are not a generator in genus two. -/
theorem not_isGenerator_doubleEdge_triple : ¬ IsGenerator doubleCirc {0, 3, 4} := by
  decide

/-- The diagram of genus two has three generators. -/
theorem card_isGenerator_doubleEdge :
    Fintype.card {x : Finset (Fin 5) // IsGenerator doubleCirc x} = 3 := by decide

/-- In genus one the generators are the crossings: five for the lens space `L(5, 2)`. -/
theorem card_isGenerator_lensEdge :
    Fintype.card {x : Finset (Fin 5) // IsGenerator (fun _ => (0 : Fin 1)) x} = 5 := by
  decide

/-! ### Bigons and squares -/

/-- A corner is reached from its neighbour on either side at the same crossing. -/
theorem grow_torusEdge_neighbour :
    grow torusEdge {(0, 0), (0, 1), (0, 2)} {(0, 1)} = {(0, 0), (0, 1), (0, 2)} := by decide

/-- A corner is reached from the corner before it on the boundary of its region, and not from
the corner after it. -/
theorem grow_fingerEdge_next :
    grow fingerEdge {(0, 0), (1, 1), (2, 2)} {(0, 0)} = {(0, 0), (1, 1)} ∧
      grow fingerEdge {(0, 1), (1, 0)} {(1, 0)} = {(1, 0)} := by decide

/-- A bigon of the finger diagram is an empty embedded bigon from the crossing `0` to the
crossing `1`. -/
theorem isEmptyPolygon_fingerEdge :
    IsEmptyPolygon fingerEdge fingerBase 1 {(0, 0), (1, 1)} {0} {1} := by decide

/-- The same bigon does not run from the crossing `1` to the crossing `0`. -/
theorem not_isEmptyPolygon_fingerEdge_reverse :
    ¬ IsEmptyPolygon fingerEdge fingerBase 1 {(0, 0), (1, 1)} {1} {0} := by decide

/-- A bigon is not a square. -/
theorem not_isEmptyPolygon_fingerEdge_square :
    ¬ IsEmptyPolygon fingerEdge fingerBase 2 {(0, 0), (1, 1)} {0} {1} := by decide

/-- A square of the diagram of genus two is an empty embedded square from the generator
`{0, 4}` to the generator `{1, 2}`. -/
theorem isEmptyPolygon_doubleEdge :
    IsEmptyPolygon doubleEdge doubleBase 2 {(0, 0), (1, 3), (4, 0), (2, 1)} {0, 4} {1, 2} := by
  decide

/-- The two bigons of the diagram of the product of the circle and the two-sphere meet at both
crossings, corner to corner: their union is not a disc. -/
theorem not_isEmbeddedDisc_productEdge :
    ¬ IsEmbeddedDisc productEdge {(0, 0), (1, 1), (0, 2), (1, 3)} := by decide

/-- The two bigons of the finger diagram meet at one crossing, corner to corner: their union is
not a disc. -/
theorem not_isEmbeddedDisc_fingerEdge :
    ¬ IsEmbeddedDisc fingerEdge {(0, 0), (1, 1), (1, 3), (2, 2)} := by decide

/-- The torus without a square is not a disc. -/
theorem not_isEmbeddedDisc_lensEdge :
    ¬ IsEmbeddedDisc (lensEdge 3 1) (Finset.univ \ {(0, 0), (1, 1), (2, 2), (1, 3)}) := by decide

/-- Two of the four squares of the diagram of the lens space `L(4, 1)` form an annulus: it is
connected and it is a surface with boundary, but it is not a disc. -/
theorem not_isEmbeddedDisc_annulus :
    ¬ IsEmbeddedDisc (lensEdge 4 1)
      {(0, 1), (0, 2), (0, 3), (1, 2), (2, 0), (3, 0), (3, 1), (3, 3)} := by decide

/-- In the diagram of the lens space `L(11, 2)` the union of an annulus of three squares and of a
square that does not touch it has Euler characteristic one, like a disc, but it is not
connected. -/
theorem not_isEmbeddedDisc_annulus_and_square :
    ¬ IsEmbeddedDisc (lensEdge 11 2)
      {(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 2), (9, 0), (10, 0),
        (10, 1), (5, 0), (6, 1), (8, 2), (7, 3)} := by decide +kernel

/-- The four squares around the crossing `4` of the diagram of the lens space `L(10, 3)` form an
empty embedded square from `{0, 8}` to `{2, 6}`. -/
theorem isEmptyPolygon_lensBlock :
    IsEmptyPolygon (lensEdge 10 3) ∅ 2 lensBlock {0, 8} {2, 6} := by decide +kernel

/-- The same square is not empty when the crossing `4` in its interior is a point of the two
sets. -/
theorem not_isEmptyPolygon_lensBlock :
    ¬ IsEmptyPolygon (lensEdge 10 3) ∅ 2 lensBlock {0, 4, 8} {2, 4, 6} := by decide

/-- The union of a square and a bigon of the diagram with five crossings is an empty embedded
bigon from the crossing `0` to the crossing `3`. -/
theorem isEmptyPolygon_nestedEdge :
    IsEmptyPolygon nestedEdge nestedBase 1
      {(0, 2), (2, 3), (4, 2), (3, 1), (2, 2), (4, 3)} {0} {3} := by decide

/-- The union of the two squares and the two bigons of the diagram with five crossings is a disc
whose boundary turns at four crossings; at two of them it has three corners, so that it is not
an embedded bigon. -/
theorem not_isEmptyPolygon_nestedEdge :
    ¬ IsEmptyPolygon nestedEdge nestedBase 1
      {(0, 2), (2, 3), (4, 2), (3, 1), (1, 2), (3, 3), (4, 0), (2, 1), (2, 2), (4, 3), (3, 2),
        (4, 1)} {0, 1} {2, 3} := by decide

/-- In the finger diagram one bigon runs from the crossing `0` to the crossing `1`, one from the
crossing `2` to the crossing `1`, and none from the crossing `1` to the crossing `0`. -/
theorem polygonCount_fingerEdge :
    polygonCount fingerEdge fingerBase {0} {1} = 1 ∧
      polygonCount fingerEdge fingerBase {2} {1} = 1 ∧
      polygonCount fingerEdge fingerBase {1} {0} = 0 := by decide

/-- In the diagram of the product of the circle and the two-sphere two bigons run from the
crossing `0` to the crossing `1`. -/
theorem polygonCount_productEdge : polygonCount productEdge productBase {0} {1} = 2 := by decide

/-- In the diagram of genus two one square runs from the generator `{0, 4}` to the generator
`{1, 2}`, and none backwards. -/
theorem polygonCount_doubleEdge :
    polygonCount doubleEdge doubleBase {0, 4} {1, 2} = 1 ∧
      polygonCount doubleEdge doubleBase {1, 2} {0, 4} = 0 := by decide

/-- In the diagram of genus two of the sum of two copies of the product of the circle and the
two-sphere, where each lower circle crosses one upper circle twice, two bigons run from the
generator `{0, 2}` to `{1, 2}`. A bigon at the crossings `0` and `1` and a bigon at the crossings
`2` and `3` have four corners together, but they are no square from `{0, 2}` to `{1, 3}`: their
union is not a disc. -/
theorem polygonCount_two_bigons :
    polygonCount (fun d : Fin 4 × ZMod 4 => (![1, 0, 3, 2] d.1, 2 - d.2))
        {(0, 1), (1, 0), (0, 3), (1, 2), (2, 1), (3, 0), (2, 3), (3, 2)} {0, 2} {1, 2} = 2 ∧
      polygonCount (fun d : Fin 4 × ZMod 4 => (![1, 0, 3, 2] d.1, 2 - d.2))
        {(0, 1), (1, 0), (0, 3), (1, 2), (2, 1), (3, 0), (2, 3), (3, 2)} {0, 2} {1, 3} = 0 := by
  decide

/-- A square of the diagram of a lens space joins no two generators. -/
theorem polygonCount_lensEdge :
    polygonCount (lensEdge 3 1) {(0, 0), (1, 1), (2, 2), (1, 3)} {0} {1} = 0 := by decide

/-- In the diagram with five crossings a bigon made of two regions runs from the crossing `0` to
the crossing `3`; the union of that bigon and a third region is a disc from the crossing `0` to
the crossing `4` with three corners at one crossing, and is not counted. -/
theorem polygonCount_nestedEdge :
    polygonCount nestedEdge nestedBase {0} {3} = 1 ∧
      polygonCount nestedEdge nestedBase {0} {4} = 0 := by decide

/-! ### The differential and the homology -/

/-- In the finger diagram the differential of the generator `{0}` is the generator `{1}`. -/
theorem hatDifferential_fingerEdge :
    hatDifferential fingerEdge (fun _ => (0 : Fin 1)) fingerBase
        (Pi.single ⟨{0}, by decide⟩ 1) = Pi.single ⟨{1}, by decide⟩ 1 := by
  decide +kernel

/-- The homology of the complex of a code has finite dimension. -/
theorem finite_hatHomology {m g : ℕ} (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (circ : Fin m × Bool → Fin g) (P : Finset (Fin m × ZMod 4)) :
    Module.Finite (ZMod 2) (hatHomology edge circ P) := by
  unfold hatHomology
  infer_instance

/-- The dimension of the homology of a code, from the matrix `M` of its differential and a rank
factorisation `M = B * C` through `Fin r`: the number of generators minus `2 * r`. -/
theorem finrank_hatHomology_of_factorization {m g r : ℕ}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)}
    (M : Matrix {x : Finset (Fin m) // IsGenerator circ x}
      {x : Finset (Fin m) // IsGenerator circ x} (ZMod 2))
    (hM : (Matrix.of fun y x : {x : Finset (Fin m) // IsGenerator circ x} =>
      (polygonCount edge P x.1 y.1 : ZMod 2)) = M)
    (B : Matrix {x : Finset (Fin m) // IsGenerator circ x} (Fin r) (ZMod 2))
    (C B' : Matrix (Fin r) {x : Finset (Fin m) // IsGenerator circ x} (ZMod 2))
    (C' : Matrix {x : Finset (Fin m) // IsGenerator circ x} (Fin r) (ZMod 2))
    (h : M * M = 0 ∧ M = B * C ∧ B' * B = 1 ∧ C * C' = 1) :
    Module.finrank (ZMod 2) (hatHomology edge circ P) =
      Fintype.card {x : Finset (Fin m) // IsGenerator circ x} - 2 * r := by
  subst hM
  have := DifferentialModule.finrank_homology_mulVecLin (K := ZMod 2) (p := Fin r) _ h.1 B C B' C'
    h.2.1 h.2.2.1 h.2.2.2
  rwa [Fintype.card_fin] at this

/-- The differential of the diagram with five crossings: six pairs of generators are joined by
one bigon, the others by none. -/
theorem polygonCount_nestedEdge_matrix :
    (Matrix.of fun y x :
        {x : Finset (Fin 5) // IsGenerator (fun _ => (0 : Fin 1)) x} =>
      (polygonCount nestedEdge nestedBase x.1 y.1 : ZMod 2)) =
    Matrix.of fun y x => if (x.1, y.1) ∈ ({({0}, {2}), ({0}, {3}), ({1}, {2}), ({1}, {3}),
      ({2}, {4}), ({3}, {4})} : Finset (Finset (Fin 5) × Finset (Fin 5))) then 1 else 0 := by
  decide +kernel

/-- The differential of the diagram with five crossings squares to zero: the two ways from the
crossing `0` to the crossing `4` cancel. -/
theorem hatDifferential_comp_self_nestedEdge :
    hatDifferential nestedEdge (fun _ => (0 : Fin 1)) nestedBase ∘ₗ
      hatDifferential nestedEdge (fun _ => (0 : Fin 1)) nestedBase = 0 := by
  unfold hatDifferential
  rw [← Matrix.mulVecLin_mul, polygonCount_nestedEdge_matrix,
    show (Matrix.of fun y x :
        {x : Finset (Fin 5) // IsGenerator (fun _ => (0 : Fin 1)) x} =>
      if (x.1, y.1) ∈ ({({0}, {2}), ({0}, {3}), ({1}, {2}), ({1}, {3}),
        ({2}, {4}), ({3}, {4})} : Finset (Finset (Fin 5) × Finset (Fin 5))) then (1 : ZMod 2)
      else 0) * (Matrix.of fun y x => if (x.1, y.1) ∈ ({({0}, {2}), ({0}, {3}), ({1}, {2}),
        ({1}, {3}), ({2}, {4}), ({3}, {4})} : Finset (Finset (Fin 5) × Finset (Fin 5))) then 1
      else 0) = 0 by decide +kernel,
    Matrix.mulVecLin_zero]

/-- The homology of the diagram with five crossings of the three-sphere has dimension one: the
differential has rank two on five generators. -/
theorem finrank_hatHomology_nestedEdge :
    Module.finrank (ZMod 2)
      (hatHomology nestedEdge (fun _ => (0 : Fin 1)) nestedBase) = 1 :=
  (finrank_hatHomology_of_factorization (r := 2) _ polygonCount_nestedEdge_matrix
    (Matrix.of fun y k => if (k = 0 ∧ (y.1 = {2} ∨ y.1 = {3})) ∨ (k = 1 ∧ y.1 = {4}) then 1 else 0)
    (Matrix.of fun k x => if (k = 0 ∧ (x.1 = {0} ∨ x.1 = {1})) ∨ (k = 1 ∧ (x.1 = {2} ∨ x.1 = {3}))
      then 1 else 0)
    (Matrix.of fun k y => if (k = 0 ∧ y.1 = {2}) ∨ (k = 1 ∧ y.1 = {4}) then 1 else 0)
    (Matrix.of fun x k => if (k = 0 ∧ x.1 = {0}) ∨ (k = 1 ∧ x.1 = {2}) then 1 else 0)
    (by decide +kernel)).trans (by decide)

/-- The homology of the diagram with one crossing of the three-sphere has dimension one. -/
theorem finrank_hatHomology_torusEdge :
    Module.finrank (ZMod 2)
      (hatHomology torusEdge (fun _ => (0 : Fin 1)) Finset.univ) = 1 :=
  (finrank_hatHomology_of_factorization (r := 0) _ rfl 0 0 0 0 (by decide +kernel)).trans
    (by decide)

/-- The homology of the finger diagram of the three-sphere has dimension one: the differential
has rank one on three generators. -/
theorem finrank_hatHomology_fingerEdge :
    Module.finrank (ZMod 2)
      (hatHomology fingerEdge (fun _ => (0 : Fin 1)) fingerBase) = 1 :=
  (finrank_hatHomology_of_factorization (r := 1) _ rfl
    (Matrix.of fun y _ => if y.1 = {1} then 1 else 0)
    (Matrix.of fun _ x => if x.1 = {1} then 0 else 1)
    (Matrix.of fun _ y => if y.1 = {1} then 1 else 0)
    (Matrix.of fun x _ => if x.1 = {0} then 1 else 0)
    (by decide +kernel)).trans (by decide)

/-- The homology of the diagram of genus two of the three-sphere has dimension one: the two
squares give a differential of rank one on three generators. -/
theorem finrank_hatHomology_doubleEdge :
    Module.finrank (ZMod 2) (hatHomology doubleEdge doubleCirc doubleBase) = 1 :=
  (finrank_hatHomology_of_factorization (r := 1) _ rfl
    (Matrix.of fun y _ => if y.1 = {1, 2} then 1 else 0)
    (Matrix.of fun _ x => if x.1 = {1, 2} then 0 else 1)
    (Matrix.of fun _ y => if y.1 = {1, 2} then 1 else 0)
    (Matrix.of fun x _ => if x.1 = {0, 3} then 1 else 0)
    (by decide +kernel)).trans (by decide)

/-- The homology of the diagram of the product of the circle and the two-sphere has dimension
two: the two bigons cancel modulo two. -/
theorem finrank_hatHomology_productEdge :
    Module.finrank (ZMod 2)
      (hatHomology productEdge (fun _ => (0 : Fin 1)) productBase) = 2 :=
  (finrank_hatHomology_of_factorization (r := 0) _ rfl 0 0 0 0 (by decide +kernel)).trans
    (by decide)

/-- The homology of the diagram of the projective space `L(2, 1)` has dimension two. -/
theorem finrank_hatHomology_lensEdge_two :
    Module.finrank (ZMod 2)
      (hatHomology (lensEdge 2 1) (fun _ => (0 : Fin 1))
        {(0, 0), (1, 1), (0, 2), (1, 3)}) = 2 :=
  (finrank_hatHomology_of_factorization (r := 0) _ rfl 0 0 0 0 (by decide +kernel)).trans
    (by decide)

/-- The homology of the diagram of the lens space `L(3, 1)` has dimension three. -/
theorem finrank_hatHomology_lensEdge_three :
    Module.finrank (ZMod 2)
      (hatHomology (lensEdge 3 1) (fun _ => (0 : Fin 1))
        {(0, 0), (1, 1), (2, 2), (1, 3)}) = 3 :=
  (finrank_hatHomology_of_factorization (r := 0) _ rfl 0 0 0 0 (by decide +kernel)).trans
    (by decide)

/-! ### Admissible codes -/

/-- A domain has the same multiplicity at all corners of a boundary circuit. -/
theorem IsDomain.apply_eq_of_mem_faceOf {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} {φ : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)}
    (h : IsDomain edge P φ x y) {d e : Fin m × ZMod 4} (he : e ∈ faceOf edge d) : φ e = φ d := by
  have key : ∀ n : ℕ, φ ((faceNext edge)^[n] d) = φ d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', h.1, ih]
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 he
  exact key n

/-- The domains from a set of crossing points to itself do not depend on the set. -/
theorem isDomain_self_iff {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {P : Finset (Fin m × ZMod 4)} {φ : Fin m × ZMod 4 → ℤ} (x y : Finset (Fin m)) :
    IsDomain edge P φ x x ↔ IsDomain edge P φ y y := by
  unfold IsDomain
  simp only [sub_self]

/-- When a code has a generator, it is admissible if and only if, for every generator, every
domain from the generator to itself without negative multiplicities vanishes. -/
theorem isAdmissibleCode_iff {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)} {x₀ : Finset (Fin m)}
    (h₀ : IsGenerator circ x₀) :
    IsAdmissibleCode edge P ↔ ∀ x, IsGenerator circ x → ∀ φ : Fin m × ZMod 4 → ℤ,
      IsDomain edge P φ x x → (∀ d, 0 ≤ φ d) → ∀ d, φ d = 0 :=
  ⟨fun h x _ φ hφ => h φ ((isDomain_self_iff x ∅).1 hφ),
    fun h φ hφ => h x₀ h₀ φ ((isDomain_self_iff ∅ x₀).1 hφ)⟩

/-- Admissibility is a condition also on a code without generators.  When the two crossings of
the code of two circles that cross twice are put on the first of two circles in each family,
there is no generator, and with the basepoint in one bigon the code is still not admissible. -/
theorem not_isAdmissibleCode_of_isEmpty_generator :
    (∀ x : Finset (Fin 2), ¬ IsGenerator (fun _ : Fin 2 × Bool => (0 : Fin 2)) x) ∧
      ¬ IsAdmissibleCode productEdge {(0, 1), (1, 0)} := by
  refine ⟨by decide, fun h => ?_⟩
  have := h (fun d => if d ∈ ({(0, 0), (1, 1), (0, 3), (1, 2)} : Finset (Fin 2 × ZMod 4))
    then 1 else 0) ⟨by decide, by decide, by decide⟩ (by decide) (0, 0)
  exact absurd this (by decide)

/-- The diagram with one crossing is admissible: all its corners lie in the region of the
basepoint. -/
theorem isAdmissibleCode_torusEdge :
    IsAdmissibleCode torusEdge Finset.univ :=
  fun _ h _ d => h.2.1 d (Finset.mem_univ d)

/-- The finger diagram is admissible: a domain from a generator to itself that avoids the octagon
vanishes. -/
theorem isAdmissibleCode_fingerEdge :
    IsAdmissibleCode fingerEdge fingerBase := by
  intro φ h _ d
  have h0 := h.2.2 0
  have h2 := h.2.2 2
  rw [sub_self] at h0 h2
  have a : φ (0, 0) = 0 := by
    have := h.2.1 (0, 1) (by decide)
    have := h.2.1 (0, 2) (by decide)
    have := h.2.1 (0, 3) (by decide)
    omega
  have b : φ (2, 2) = 0 := by
    have := h.2.1 (2, 0) (by decide)
    have := h.2.1 (2, 1) (by decide)
    have := h.2.1 (2, 3) (by decide)
    omega
  have hc : ∀ d : Fin 3 × ZMod 4,
      d ∈ fingerBase ∨ d ∈ faceOf fingerEdge (0, 0) ∨ d ∈ faceOf fingerEdge (2, 2) := by decide
  rcases hc d with hd | hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans a
  · exact (h.apply_eq_of_mem_faceOf hd).trans b

/-- The diagram of the product of the circle and the two-sphere is admissible: a domain from a
generator to itself that avoids the annulus is a multiple of the difference of the two bigons,
and has a negative multiplicity unless it vanishes. -/
theorem isAdmissibleCode_productEdge :
    IsAdmissibleCode productEdge productBase := by
  intro φ h hφ d
  have h0 := h.2.2 0
  rw [sub_self] at h0
  have h1 := h.2.1 (0, 1) (by decide)
  have h3 := h.2.1 (0, 3) (by decide)
  have p0 := hφ (0, 0)
  have p2 := hφ (0, 2)
  have a : φ (0, 0) = 0 := by omega
  have b : φ (0, 2) = 0 := by omega
  have hc : ∀ d : Fin 2 × ZMod 4,
      d ∈ productBase ∨ d ∈ faceOf productEdge (0, 0) ∨ d ∈ faceOf productEdge (0, 2) := by
    decide
  rcases hc d with hd | hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans a
  · exact (h.apply_eq_of_mem_faceOf hd).trans b

/-- The diagram of genus two is admissible. -/
theorem isAdmissibleCode_doubleEdge :
    IsAdmissibleCode doubleEdge doubleBase := by
  intro φ h _ d
  have h3 := h.2.2 3
  have h4 := h.2.2 4
  rw [sub_self] at h3 h4
  have a : φ (4, 0) = 0 := by
    have := h.2.1 (4, 1) (by decide)
    have := h.2.1 (4, 2) (by decide)
    have := h.2.1 (4, 3) (by decide)
    omega
  have b : φ (3, 0) = 0 := by
    have := h.2.1 (3, 1) (by decide)
    have := h.2.1 (3, 2) (by decide)
    have := h.2.1 (3, 3) (by decide)
    omega
  have hc : ∀ d : Fin 5 × ZMod 4,
      d ∈ doubleBase ∨ d ∈ faceOf doubleEdge (4, 0) ∨ d ∈ faceOf doubleEdge (3, 0) := by decide
  rcases hc d with hd | hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans a
  · exact (h.apply_eq_of_mem_faceOf hd).trans b

/-- The diagram of the projective space is admissible: the square without the basepoint has the
multiplicity zero in every domain from a generator to itself. -/
theorem isAdmissibleCode_lensEdge_two :
    IsAdmissibleCode (lensEdge 2 1) {(0, 0), (1, 1), (0, 2), (1, 3)} := by
  intro φ h _ d
  have h0 := h.2.2 0
  rw [sub_self] at h0
  have e : φ (0, 3) = φ (0, 1) := h.apply_eq_of_mem_faceOf (by decide)
  have a : φ (0, 1) = 0 := by
    have := h.2.1 (0, 0) (by decide)
    have := h.2.1 (0, 2) (by decide)
    omega
  have hc : ∀ d : Fin 2 × ZMod 4, d ∈ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset _) ∨
      d ∈ faceOf (lensEdge 2 1) (0, 1) := by decide
  rcases hc d with hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans a

/-- The diagram of the lens space `L(3, 1)` is admissible. -/
theorem isAdmissibleCode_lensEdge_three :
    IsAdmissibleCode (lensEdge 3 1) {(0, 0), (1, 1), (2, 2), (1, 3)} := by
  intro φ h _ d
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  rw [sub_self] at h0 h1
  have e03 : φ (0, 3) = φ (0, 1) := h.apply_eq_of_mem_faceOf (by decide)
  have e12 : φ (1, 2) = φ (0, 1) := h.apply_eq_of_mem_faceOf (by decide)
  have e02 : φ (0, 2) = φ (1, 0) := h.apply_eq_of_mem_faceOf (by decide)
  have z00 := h.2.1 (0, 0) (by decide)
  have z11 := h.2.1 (1, 1) (by decide)
  have z13 := h.2.1 (1, 3) (by decide)
  have a : φ (0, 1) = 0 := by omega
  have b : φ (1, 0) = 0 := by omega
  have hc : ∀ d : Fin 3 × ZMod 4, d ∈ ({(0, 0), (1, 1), (2, 2), (1, 3)} : Finset _) ∨
      d ∈ faceOf (lensEdge 3 1) (0, 1) ∨ d ∈ faceOf (lensEdge 3 1) (1, 0) := by decide
  rcases hc d with hd | hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans a
  · exact (h.apply_eq_of_mem_faceOf hd).trans b

/-- The diagram with five crossings is admissible. -/
theorem isAdmissibleCode_nestedEdge :
    IsAdmissibleCode nestedEdge nestedBase := by
  intro φ h _ d
  have h0 := h.2.2 0
  have h1 := h.2.2 1
  have h2 := h.2.2 2
  have h3 := h.2.2 3
  rw [sub_self] at h0 h1 h2 h3
  have c : φ (0, 2) = 0 := by
    have := h.2.1 (0, 0) (by decide)
    have := h.2.1 (0, 1) (by decide)
    have := h.2.1 (0, 3) (by decide)
    omega
  have a : φ (1, 2) = 0 := by
    have := h.2.1 (1, 0) (by decide)
    have := h.2.1 (1, 1) (by decide)
    have := h.2.1 (1, 3) (by decide)
    omega
  have e21 : φ (2, 1) = φ (1, 2) := h.apply_eq_of_mem_faceOf (by decide)
  have e23 : φ (2, 3) = φ (0, 2) := h.apply_eq_of_mem_faceOf (by decide)
  have e31 : φ (3, 1) = φ (0, 2) := h.apply_eq_of_mem_faceOf (by decide)
  have e33 : φ (3, 3) = φ (1, 2) := h.apply_eq_of_mem_faceOf (by decide)
  have b : φ (2, 2) = 0 := by
    have := h.2.1 (2, 0) (by decide)
    omega
  have b' : φ (3, 2) = 0 := by
    have := h.2.1 (3, 0) (by decide)
    omega
  have hc : ∀ d : Fin 5 × ZMod 4, d ∈ nestedBase ∨ d ∈ faceOf nestedEdge (0, 2) ∨
      d ∈ faceOf nestedEdge (1, 2) ∨ d ∈ faceOf nestedEdge (2, 2) ∨
      d ∈ faceOf nestedEdge (3, 2) := by decide
  rcases hc d with hd | hd | hd | hd | hd
  · exact h.2.1 d hd
  · exact (h.apply_eq_of_mem_faceOf hd).trans c
  · exact (h.apply_eq_of_mem_faceOf hd).trans a
  · exact (h.apply_eq_of_mem_faceOf hd).trans b
  · exact (h.apply_eq_of_mem_faceOf hd).trans b'

/-- Two circles on the two-sphere that cross twice cut it into four bigons. With the basepoint in
one of them the code is nice, but it is not admissible: the two bigons next to that of the
basepoint form a domain from a generator to itself with multiplicities zero and one. -/
theorem not_isAdmissibleCode_productEdge :
    IsNiceCode productEdge {(0, 1), (1, 0)} ∧
      ¬ IsAdmissibleCode productEdge {(0, 1), (1, 0)} := by
  refine ⟨by decide, fun h => ?_⟩
  have := h
    (fun d => if d ∈ ({(0, 0), (1, 1), (0, 3), (1, 2)} : Finset (Fin 2 × ZMod 4)) then 1 else 0)
    ⟨by decide, by decide, by decide⟩ (by decide) (0, 0)
  exact absurd this (by decide)

/-! ### Spaces -/

/-- The quarter `0` of the unit disc is its part in the open first quadrant, between the
directions `1` and `i`. -/
theorem mem_sector_zero (z : ℂ) : z ∈ sector 0 ↔ ‖z‖ < 1 ∧ 0 < z.re ∧ 0 < z.im := by
  simp [sector]

/-- The quarter `1` of the unit disc lies between the directions `i` and `-1`. -/
theorem mem_sector_one (z : ℂ) : z ∈ sector 1 ↔ ‖z‖ < 1 ∧ z.re < 0 ∧ 0 < z.im := by
  have : (1 : ZMod 4).val = 1 := rfl
  simp [sector, this, and_comm]

/-- The quarter `2` of the unit disc lies between the directions `-1` and `-i`. -/
theorem mem_sector_two (z : ℂ) : z ∈ sector 2 ↔ ‖z‖ < 1 ∧ z.re < 0 ∧ z.im < 0 := by
  have : (2 : ZMod 4).val = 2 := rfl
  simp [sector, this, pow_two]

/-- The quarter `3` of the unit disc lies between the directions `-i` and `1`. -/
theorem mem_sector_three (z : ℂ) : z ∈ sector 3 ↔ ‖z‖ < 1 ∧ 0 < z.re ∧ z.im < 0 := by
  have : (3 : ZMod 4).val = 3 := rfl
  simp [sector, this, pow_succ, and_comm]

/-- On a connected surface without circles the empty code is a cell code. -/
theorem isCellCode_empty {Y : Type*} [TopologicalSpace Y] {S : Set Y} (hS : IsPreconnected S)
    {w : Y} (hw : w ∈ S) (a b : Fin 0 × Circle → Y) :
    IsCellCode S a b w (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅ := by
  have hc : ∀ c : Fin 0 × Circle → Y, range c = ∅ := fun c =>
    range_eq_empty_iff.2 ⟨fun q => q.1.elim0⟩
  have hS' : S \ (range a ∪ range b) = S := by simp [hc]
  refine ⟨fun p => p.elim0, fun p => p.elim0, ⟨fun p => p.elim0, fun y => ?_⟩, fun p => p.elim0,
    fun p => p.elim0, fun p => p.elim0, fun d => d.1.elim0, ⟨?_, fun d => d.1.elim0⟩,
    fun d => d.1.elim0, ?_⟩
  · simp [hc]
  · rw [hS']
    exact hw
  · intro y hy hwy
    rw [hS'] at hy
    refine absurd ?_ hwy
    rw [region, hS', hS.connectedComponentIn hy]
    exact hw

/-- Two disjoint parallel circles cut the torus into two annuli. With the basepoint in one of
them, the other one is a region without a corner: the empty code is not a cell code of this
picture. -/
theorem not_isCellCode_parallel :
    ¬ IsCellCode (univ : Set (Circle × Circle)) (fun q : Fin 1 × Circle => (q.2, (1 : Circle)))
      (fun q : Fin 1 × Circle => (q.2, (-1 : Circle))) (1, Circle.exp (Real.pi / 2))
      (fun d : Fin 0 × ZMod 4 => d) (fun _ : Fin 0 × Bool => (0 : Fin 1)) ∅ := by
  rintro ⟨pt, c, -, -, -, -, -, -, -, h⟩
  have hC : ∀ v : Circle × Circle,
      v ∈ range (fun q : Fin 1 × Circle => (q.2, (1 : Circle))) ∪
        range (fun q : Fin 1 × Circle => (q.2, (-1 : Circle))) ↔ ((v.2 : Circle) : ℂ).im = 0 := by
    rintro ⟨u, v⟩
    have hv : (v : ℂ).re * (v : ℂ).re + (v : ℂ).im * (v : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    constructor
    · rintro (⟨q, hq⟩ | ⟨q, hq⟩)
      · rw [← hq]; simp
      · rw [← hq]; simp
    · intro h0
      change (v : ℂ).im = 0 at h0
      rw [h0, mul_zero, add_zero] at hv
      rcases mul_self_eq_one_iff.1 hv with h1 | h1
      · refine Or.inl ⟨(0, u), Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_))⟩
        · simpa using h1.symm
        · simpa using h0.symm
      · refine Or.inr ⟨(0, u), Prod.ext rfl (Circle.ext (Complex.ext ?_ ?_))⟩
        · simpa using h1.symm
        · simpa using h0.symm
  have hy : ((1 : Circle), Circle.exp (-(Real.pi / 2))) ∈ (univ : Set (Circle × Circle)) \
      (range (fun q : Fin 1 × Circle => (q.2, (1 : Circle))) ∪
        range (fun q : Fin 1 × Circle => (q.2, (-1 : Circle)))) := by
    refine ⟨mem_univ _, ?_⟩
    rw [hC]
    simp [Circle.coe_exp]
  obtain ⟨d, -⟩ := h _ hy (fun hw => by
    have hK := isPreconnected_connectedComponentIn
      (x := ((1 : Circle), Circle.exp (-(Real.pi / 2))))
      (F := (univ : Set (Circle × Circle)) \
        (range (fun q : Fin 1 × Circle => (q.2, (1 : Circle))) ∪
          range (fun q : Fin 1 × Circle => (q.2, (-1 : Circle)))))
    have hf : Continuous fun v : Circle × Circle => ((v.2 : Circle) : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
    obtain ⟨v, hv, hv0⟩ := hK.intermediate_value (mem_connectedComponentIn hy) hw hf.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ by simp [Circle.coe_exp])
    exact (connectedComponentIn_subset _ _ hv).2 ((hC v).2 hv0))
  exact d.1.elim0

/-- The two ends of an arc lie on circles of the same family: in a cell code of closed sets of
circles, `edge` keeps the parity of the ends. -/
theorem IsCellCode.val_edge_mod_two {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y}
    {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P)
    (ha : IsClosed (range a)) (hb : IsClosed (range b)) (d : Fin m × ZMod 4) :
    (edge d).2.val % 2 = d.2.val % 2 := by
  obtain ⟨pt, c, ⟨-, hpt⟩, -, hc, -, he, -⟩ := h
  obtain ⟨-, -, f, hf, -, -, harc, ⟨ε₁, hε₁, hstart⟩, ⟨ε₂, hε₂, hend⟩, -⟩ := he d
  -- the arc, as a map of the interval
  have hf0 : ContinuousOn (fun t : ℝ => f t 0) (Icc 0 1) :=
    hf.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  have hu : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t : ℝ => f t 0) ⁻¹' range a) :=
    hf0.preimage_isClosed_of_isClosed isClosed_Icc ha
  have hv : IsClosed (Icc (0 : ℝ) 1 ∩ (fun t : ℝ => f t 0) ⁻¹' range b) :=
    hf0.preimage_isClosed_of_isClosed isClosed_Icc hb
  have hcases := isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1)) _ _ hu hv
    (fun t ht => (harc t ht).1.elim (fun h' => Or.inl ⟨Ioo_subset_Icc_self ht, h'⟩)
      fun h' => Or.inr ⟨Ioo_subset_Icc_self ht, h'⟩)
    (eq_empty_of_forall_notMem fun t ht =>
      (harc t ht.1).2 ((hpt _).2 ⟨ht.2.1.2, ht.2.2.2⟩))
  -- a point near the start and a point near the end
  have h1 : min ε₁ 1 / 2 ∈ Ioo (0 : ℝ) ε₁ ∧ min ε₁ 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    have := min_le_left ε₁ 1
    have := min_le_right ε₁ 1
    have : 0 < min ε₁ 1 := lt_min hε₁ one_pos
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have h2 : 1 - min ε₂ 1 / 2 ∈ Ioo (1 - ε₂) (1 : ℝ) ∧ 1 - min ε₂ 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
    have := min_le_left ε₂ 1
    have := min_le_right ε₂ 1
    have : 0 < min ε₂ 1 := lt_min hε₂ one_pos
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r₁, hr₁, e₁⟩ := hstart _ h1.1
  obtain ⟨r₂, hr₂, e₂⟩ := hend _ h2.1
  have hball : ∀ (r : ℝ) (j : ZMod 4), r ∈ Ioo (0 : ℝ) 1 →
      (r : ℂ) * I ^ j.val ∈ Metric.ball (0 : ℂ) 1 := fun r j hr => by
    rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have k₁ := (hc d.1).2.2 _ (hball r₁ d.2 hr₁)
  have k₂ := (hc (edge d).1).2.2 _ (hball r₂ (edge d).2 hr₂)
  rw [← e₁] at k₁
  rw [← e₂] at k₂
  rcases hcases with hsub | hsub
  · have i₁ := (im_ofReal_mul_I_pow_eq_zero_iff hr₁.1.ne' d.2).1 (k₁.1.1 (hsub h1.2).2)
    have i₂ := (im_ofReal_mul_I_pow_eq_zero_iff hr₂.1.ne' (edge d).2).1 (k₂.1.1 (hsub h2.2).2)
    rw [i₁, i₂]
  · have i₁ := (re_ofReal_mul_I_pow_eq_zero_iff hr₁.1.ne' d.2).1 (k₁.2.1 (hsub h1.2).2)
    have i₂ := (re_ofReal_mul_I_pow_eq_zero_iff hr₂.1.ne' (edge d).2).1 (k₂.2.1 (hsub h2.2).2)
    rw [i₁, i₂]

/-- No region of a cell code has a single corner. -/
theorem IsCellCode.faceNext_ne {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y}
    {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P)
    (ha : IsClosed (range a)) (hb : IsClosed (range b)) (d : Fin m × ZMod 4) :
    faceNext edge d ≠ d := by
  intro h'
  have h1 := h.val_edge_mod_two ha hb d
  have h2 : (edge d).2 - 1 = d.2 := congrArg Prod.snd h'
  have h3 : (edge d).2 = d.2 + 1 := by rw [← h2]; ring
  rw [h3] at h1
  exact (by decide : ∀ j : ZMod 4, (j + 1).val % 2 ≠ j.val % 2) d.2 h1

/-- For a cell code the two ways of saying that the regions without the basepoint are bigons and
squares agree: the boundary circuit of a corner has exactly two or exactly four corners if and
only if the corner comes back to itself after two or after four steps. -/
theorem IsCellCode.hasBigonSquareFaces_iff_isNiceCode {Y : Type*} [TopologicalSpace Y] {m g : ℕ}
    {S : Set Y} {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P) (ha : IsClosed (range a)) (hb : IsClosed (range b)) :
    HasBigonSquareFaces edge P ↔ IsNiceCode edge P := by
  obtain ⟨pt, c, -, -, -, -, hedge, -⟩ := id h
  exact ⟨fun hf => hf.isNiceCode fun d => (hedge d).1,
    fun hn => hn.hasBigonSquareFaces fun d _ => h.faceNext_ne ha hb d⟩


/-! ### Orientation of the crossing charts -/

/-- A chart of the plane onto the unit disc and its composite with complex conjugation are not
coherently oriented: along a family of embedded discs the number of turns of the image of a
small circle around the image of the centre is constant, and it is `1` for the identity and `-1`
for conjugation. -/
theorem not_areCoherentlyOriented_conj {c : Fin 2 → OpenPartialHomeomorph (univ : Set ℂ) ℂ}
    (h0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (((c 0).symm z : (univ : Set ℂ)) : ℂ) = z)
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (((c 1).symm z : (univ : Set ℂ)) : ℂ) = (starRingEnd ℂ) z) :
    ¬ AreCoherentlyOriented c := by
  intro hc
  obtain ⟨k, hk, hinj, hends⟩ := hc 0 1
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hhalf : ∀ z : ℂ, ‖z‖ = 1 → z / 2 ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_div, hz]
    norm_num
  let G : Icc (0 : ℝ) 1 × Metric.sphere (0 : ℂ) 1 → ℂ := fun v =>
    k v.1 ((v.2 : ℂ) / 2) - k v.1 0
  have hG : Continuous G := by
    refine Continuous.sub ?_ ?_
    · exact hk.comp_continuous (by fun_prop :
        Continuous fun v : Icc (0 : ℝ) 1 × Metric.sphere (0 : ℂ) 1 => ((v.1 : ℝ), (v.2 : ℂ) / 2))
        fun v => ⟨v.1.2, hhalf _ (mem_sphere_zero_iff_norm.1 v.2.2)⟩
    · exact hk.comp_continuous (by fun_prop :
        Continuous fun v : Icc (0 : ℝ) 1 × Metric.sphere (0 : ℂ) 1 => ((v.1 : ℝ), (0 : ℂ)))
        fun v => ⟨v.1.2, h00⟩
  have hne : ∀ (t : Icc (0 : ℝ) 1) (z : ℂ), ‖z‖ = 1 → k t (z / 2) - k t 0 ≠ 0 := by
    intro t z hz h
    have h2 := (hinj t t.2).1 (hhalf z hz) h00 (sub_eq_zero.1 h)
    rw [div_eq_zero_iff] at h2
    rcases h2 with rfl | h2
    · simp at hz
    · norm_num at h2
  have hcont : ∀ t : Icc (0 : ℝ) 1,
      ContinuousOn (fun z : ℂ => k t (z / 2) - k t 0) (Metric.sphere 0 1) := fun t => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hG.comp (continuous_const.prodMk continuous_id : Continuous fun z => (t, z))
  choose N hN using fun t : Icc (0 : ℝ) 1 => ModelDisk.exists_hasWinding (hcont t) (hne t)
  have hloc : IsLocallyConstant N := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t₀
    have hev : ∀ᶠ t in nhds t₀, ∀ z ∈ (univ : Set (Metric.sphere (0 : ℂ) 1)),
        0 < (G (t, z) / G (t₀, z)).re := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ => ?_
      have hc' : Continuous fun v : Icc (0 : ℝ) 1 × Metric.sphere (0 : ℂ) 1 =>
          (G v / G (t₀, v.2)).re :=
        Complex.continuous_re.comp (hG.div (hG.comp (continuous_const.prodMk continuous_snd))
          fun v => hne t₀ _ (mem_sphere_zero_iff_norm.1 v.2.2))
      refine hc'.continuousAt.eventually_const_lt ?_
      change 0 < (G (t₀, z) / G (t₀, z)).re
      rw [div_self (hne t₀ _ (mem_sphere_zero_iff_norm.1 z.2))]
      exact one_pos
    filter_upwards [hev] with t ht
    have hq : ModelDisk.HasWinding
        (fun z : ℂ => (k t (z / 2) - k t 0) / (k t₀ (z / 2) - k t₀ 0)) 0 :=
      ModelDisk.hasWinding_of_re_pos
        ((hcont t).div (hcont t₀) fun z hz => hne t₀ z (mem_sphere_zero_iff_norm.1 hz))
        fun z hz => ht ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ trivial
    have := ((hN t₀).mul hq).congr (h := fun z : ℂ => k t (z / 2) - k t 0)
      fun z hz => mul_div_cancel₀ _ (hne t₀ z hz)
    rw [add_zero] at this
    exact (hN t).unique this
  have hw : ModelDisk.HasWinding (fun z : ℂ => z / 2) 1 := by
    have h := ((ModelDisk.hasWinding_sub_const (a := 0) (by simp)).mul
      (ModelDisk.hasWinding_const (c := 1 / 2) (by norm_num))).congr (h := fun z : ℂ => z / 2)
      fun z _ => by ring
    simpa using h
  have hN0 : N ⟨0, left_mem_Icc.2 zero_le_one⟩ = 1 := by
    refine (hN _).unique (hw.congr fun z hz => ?_)
    rw [(hends _ (hhalf z hz)).1, (hends _ h00).1, h0 _ (hhalf z hz), h0 _ h00, sub_zero]
  have hN1 : N ⟨1, right_mem_Icc.2 zero_le_one⟩ = -1 := by
    refine (hN _).unique (hw.conj.congr fun z hz => ?_)
    rw [(hends _ (hhalf z hz)).2, (hends _ h00).2, h1 _ (hhalf z hz), h1 _ h00, map_zero,
      sub_zero]
  have := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [hN0, hN1] at this
  norm_num at this

/-- The identity and complex conjugation are charts of the plane onto the unit disc, and the
pair of them is not coherently oriented. -/
theorem exists_not_areCoherentlyOriented :
    ∃ c : Fin 2 → OpenPartialHomeomorph (univ : Set ℂ) ℂ,
      (∀ p, (c p).target = Metric.ball 0 1) ∧ ¬ AreCoherentlyOriented c := by
  let c₀ : OpenPartialHomeomorph (univ : Set ℂ) ℂ :=
    (Homeomorph.Set.univ ℂ).toOpenPartialHomeomorph.trans
      (OpenPartialHomeomorph.ofSet (Metric.ball 0 1) Metric.isOpen_ball)
  have hc₀ : c₀.target = Metric.ball 0 1 := by simp [c₀]
  exact ⟨![c₀, mirrorChart c₀], Fin.forall_fin_two.2 ⟨hc₀, mirrorChart_target c₀ hc₀⟩,
    not_areCoherentlyOriented_conj (fun _ _ => rfl) (fun _ _ => rfl)⟩

/-- Two spheres side by side, each with two great circles that cross at the poles, and the
basepoint on the first sphere: the picture has four crossings, and each sphere alone has a code.
Together they have none, as no family of embedded discs joins a chart of one sphere to a chart
of the other: the crossings of a code lie on one component of the surface, and their charts are
compared there. -/
theorem not_isCellCode_two_spheres
    {a b : Fin 2 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} × Fin 2}
    (ha : ∀ q, ((a q).1 : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im) ∧ (a q).2 = q.1)
    (_hb : ∀ q, ((b q).1 : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im) ∧ (b q).2 = q.1)
    {w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} × Fin 2}
    (_hw : (w.1 : ℂ × ℝ).1.re < 0 ∧ 0 < (w.1 : ℂ × ℝ).1.im ∧ w.2 = 0) :
    ¬ IsCellCode univ a b w
      (fun d : Fin 4 × ZMod 4 => ((![1, 0, 3, 2] : Fin 4 → Fin 4) d.1, 2 - d.2))
      (fun q => (![0, 0, 1, 1] : Fin 4 → Fin 2) q.1) {(0, 1), (1, 0)} := by
  rintro ⟨pt, c, -, hcirc, hc, hcoh, -⟩
  have hside : ∀ i, (pt i).2 = (![0, 0, 1, 1] : Fin 4 → Fin 2) i := fun i => by
    obtain ⟨⟨u, hu⟩, -⟩ := hcirc i
    rw [← hu]
    exact (ha _).2
  obtain ⟨k, hk, -, hends⟩ := hcoh 0 2
  have h00 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hline : ContinuousOn (fun t : ℝ => (k t 0).2) (Icc 0 1) :=
    continuous_snd.comp_continuousOn
      (hk.comp (f := fun t : ℝ => (t, (0 : ℂ))) (by fun_prop) fun t ht => ⟨ht, h00⟩)
  have h := isPreconnected_Icc.constant hline (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  rw [(hends 0 h00).1, (hends 0 h00).2, (hc 0).2.1, (hc 2).2.1, hside, hside] at h
  simp at h

/-- The corners of one boundary circuit lie in one region: in a cell code a corner lies in the
region of the basepoint exactly when the next corner of its circuit does. -/
theorem IsCellCode.faceNext_mem_iff {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y}
    {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P) (d : Fin m × ZMod 4) :
    faceNext edge d ∈ P ↔ d ∈ P := by
  obtain ⟨pt, c, -, -, hc, -, he, ⟨-, hP⟩, -⟩ := h
  obtain ⟨-, -, f, hf, -, -, -, -, -, hside⟩ := he d
  obtain ⟨hd, hn, hS⟩ := hside 1 ⟨one_pos, le_rfl⟩
  have hline : IsPreconnected ((fun t => f t 1) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hf.comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  have hsub : (fun t => f t 1) '' Icc (0 : ℝ) 1 ⊆ S \ (range a ∪ range b) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hS t ht
  have hcorner : ∀ (e : Fin m × ZMod 4), IsPreconnected (cornerSet (c e.1) e.2) ∧
      cornerSet (c e.1) e.2 ⊆ S \ (range a ∪ range b) := by
    intro e
    have hsec : sector e.2 ⊆ Metric.ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2 hz.1
    refine ⟨(Convex.isPreconnected ?_).image _ ?_, ?_⟩
    · let L : ℂ →ₗ[ℝ] ℂ := LinearMap.mulRight ℝ ((-I) ^ e.2.val)
      have : sector e.2 = Metric.ball 0 1 ∩
          (L ⁻¹' {z : ℂ | 0 < z.re} ∩ L ⁻¹' {z : ℂ | 0 < z.im}) := by
        ext z
        simp [sector, L]
      rw [this]
      exact (convex_ball _ _).inter
        (((convex_halfSpace_re_gt 0).linear_preimage L).inter
          ((convex_halfSpace_im_gt 0).linear_preimage L))
    · refine continuous_subtype_val.comp_continuousOn ((c e.1).continuousOn_symm.mono ?_)
      rw [(hc e.1).1]
      exact hsec
    · rintro _ ⟨z, hz, rfl⟩
      have h0 := re_ne_zero_and_im_ne_zero_of_quarter hz.2.1 hz.2.2
      refine ⟨((c e.1).symm z).2, ?_⟩
      rintro (h' | h')
      · exact h0.2 (((hc e.1).2.2 z (hsec hz)).1.1 h')
      · exact h0.1 (((hc e.1).2.2 z (hsec hz)).2.1 h')
  have key : ∀ (e e' : Fin m × ZMod 4) {y y' : Y}, y ∈ cornerSet (c e.1) e.2 →
      y' ∈ cornerSet (c e'.1) e'.2 → y ∈ (fun t => f t 1) '' Icc (0 : ℝ) 1 →
      y' ∈ (fun t => f t 1) '' Icc (0 : ℝ) 1 → e ∈ P → e' ∈ P := by
    intro e e' y y' hy hy' hl hl' he
    rw [hP] at he ⊢
    have h1 := connectedComponentIn_eq (he hy)
    have h2 := hline.subset_connectedComponentIn hl hsub hl'
    rw [← h1] at h2
    have h3 := (hcorner e').1.subset_connectedComponentIn hy' (hcorner e').2
    rwa [← connectedComponentIn_eq h2] at h3
  exact ⟨key _ _ hn hd ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩,
    key _ _ hd hn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩⟩

/-- In a cell code every region other than that of the basepoint is an open disc: a bigon or a
square is a disc with two or four corners, and not an annulus with two corners on one of its
boundary circles. -/
theorem nonempty_homeomorph_region_of_isCellCode {Y : Type*} [TopologicalSpace Y] {m g : ℕ}
    {S : Set Y} {a b : Fin g × Circle → Y} {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P) {y : Y} (hy : y ∈ S \ (range a ∪ range b))
    (hw : w ∉ region S (range a ∪ range b) y) :
    Nonempty (region S (range a ∪ range b) y ≃ₜ Metric.ball (0 : ℂ) 1) := by
  obtain ⟨pt, c, -, -, -, -, hedge, ⟨hwS, hP⟩, hdisc, hcorner⟩ := h
  obtain ⟨d, hd⟩ := hcorner y hy hw
  obtain ⟨-, -, k, -, -, -, -, -, -, hk⟩ := hedge d
  have hx := (hk 1 ⟨one_pos, le_rfl⟩).1
  have h1 := connectedComponentIn_eq (hd hx)
  have hdP : d ∉ P := fun hdP => by
    have h2 := connectedComponentIn_eq ((hP d).1 hdP hx)
    refine hw ?_
    change w ∈ connectedComponentIn _ y
    rw [h1, ← h2]
    exact mem_connectedComponentIn hwS
  obtain ⟨y', hy', he⟩ := hdisc d hdP
  have h2 := connectedComponentIn_eq (hy' hx)
  rwa [region, h2, ← h1] at he

/-- The single chart of the standard diagram of genus one is coherently oriented. -/
theorem areCoherentlyOriented_cliffordChart :
    AreCoherentlyOriented (fun _ : Fin 1 => cliffordChart) := fun _ _ =>
  ⟨fun _ z => cliffordPoint z, (continuous_cliffordPoint.comp continuous_snd).continuousOn,
    fun _ _ => ⟨injOn_cliffordPoint_closedBall.mono Metric.ball_subset_closedBall,
      fun z _ => cliffordPoint_mem z⟩, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The two charts at the poles of the two-sphere are coherently oriented: the symmetry that
exchanges the poles is a rotation by a half turn, which is joined to the identity by the
rotations about the same axis. -/
theorem areCoherentlyOriented_sphereChart :
    AreCoherentlyOriented (fun p : Fin 2 => sphereChart p.val) := by
  intro p q
  let R : ℝ → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} :=
    fun θ v => ⟨(((Real.cos θ * (v : ℂ × ℝ).1.re + Real.sin θ * (v : ℂ × ℝ).2 : ℝ) : ℂ) +
        ((v : ℂ × ℝ).1.im : ℂ) * I,
      Real.cos θ * (v : ℂ × ℝ).2 - Real.sin θ * (v : ℂ × ℝ).1.re), by
      have h : ‖(v : ℂ × ℝ).1‖ ^ 2 + (v : ℂ × ℝ).2 ^ 2 = 1 := v.2
      rw [Complex.sq_norm, Complex.normSq_apply] at h
      change ‖_‖ ^ 2 + _ = 1
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      linear_combination h + ((v : ℂ × ℝ).1.re ^ 2 + (v : ℂ × ℝ).2 ^ 2) * Real.cos_sq_add_sin_sq θ⟩
  have hR : Continuous (Function.uncurry R) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hinj : ∀ θ, Function.Injective (R θ) := by
    intro θ u v h
    have hre := congrArg (fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (x : ℂ × ℝ).1.re) h
    have him := congrArg (fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (x : ℂ × ℝ).1.im) h
    have ht := congrArg (fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (x : ℂ × ℝ).2) h
    simp [R, Complex.cos_ofReal_re, Complex.sin_ofReal_re] at hre him ht
    refine Subtype.ext (Prod.ext (Complex.ext ?_ him) ?_)
    · linear_combination Real.cos θ * hre - Real.sin θ * ht +
        ((v : ℂ × ℝ).1.re - (u : ℂ × ℝ).1.re) * Real.cos_sq_add_sin_sq θ
    · linear_combination Real.sin θ * hre + Real.cos θ * ht +
        ((v : ℂ × ℝ).2 - (u : ℂ × ℝ).2) * Real.cos_sq_add_sin_sq θ
  have hflip : ∀ (n : Fin 2) v, R ((n.val : ℝ) * Real.pi) v = sphereFlip^[n.val] v := by
    intro n v
    refine Subtype.ext ?_
    fin_cases n
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [R]
    · refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [R, sphereFlip]
  refine ⟨fun t z => R (((1 - t) * p.val + t * q.val) * Real.pi) (polePoint z),
    (hR.comp (((by fun_prop : Continuous fun v : ℝ × ℂ =>
      ((1 - v.1) * p.val + v.1 * q.val) * Real.pi)).prodMk
      (continuous_polePoint.comp continuous_snd))).continuousOn,
    fun t _ => ⟨fun z hz z' hz' h => ?_, fun z _ => mem_univ _⟩, fun z _ => ?_⟩
  · have h' := congrArg (fun x : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} => (x : ℂ × ℝ).1)
      (hinj _ h)
    simpa [polePoint_coe (mem_ball_zero_iff.1 hz).le,
      polePoint_coe (mem_ball_zero_iff.1 hz').le] using h'
  · constructor
    · simp only [sub_zero, one_mul, zero_mul, add_zero]
      exact hflip p _
    · simp only [sub_self, one_mul, zero_mul, zero_add]
      exact hflip q _

/-- The three frames of the finger diagram are coherently oriented: their linear parts have
negative determinants, and so has every convex combination of them. -/
theorem areCoherentlyOriented_fingerChart :
    AreCoherentlyOriented (fun p : Fin 3 => cliffordChartComp (fingerFrameHomeomorph p)) := by
  intro p q
  let e : Fin 3 → ℝ := fun r => if r = 1 then 1 else 0
  have he : ∀ (r : Fin 3) (z : ℂ), fingerFrame r z = fingerCenter r +
      ⟨((3 - 2 * e r) * z.re - 2 * e r * z.im) / 12,
        (-2 * e r * z.re + (-3 + 4 * e r) * z.im) / 12⟩ := by
    intro r z
    by_cases hr : r = 1
    · apply Complex.ext <;> simp [fingerFrame, e, hr] <;> ring
    · apply Complex.ext <;> simp [fingerFrame, e, hr] <;> ring
  have hew : ∀ r, 0 ≤ e r ∧ e r ≤ 1 := fun r => by
    by_cases hr : r = 1 <;> simp [e, hr]
  let M : ℝ → ℂ → ℂ := fun w z =>
    ⟨((3 - 2 * w) * z.re - 2 * w * z.im) / 12, (-2 * w * z.re + (-3 + 4 * w) * z.im) / 12⟩
  refine ⟨fun t z => cliffordPoint
      (((1 - t : ℝ) : ℂ) * fingerCenter p + (t : ℂ) * fingerCenter q +
        M ((1 - t) * e p + t * e q) z),
    (continuous_cliffordPoint.comp (((by fun_prop : Continuous fun v : ℝ × ℂ =>
      ((1 - v.1 : ℝ) : ℂ) * fingerCenter p + (v.1 : ℂ) * fingerCenter q)).add
      (continuous_complex_mk (by fun_prop) (by fun_prop)))).continuousOn,
    fun t ht => ⟨fun z hz z' hz' h => ?_, fun z _ => cliffordPoint_mem _⟩, fun z _ => ?_⟩
  · obtain ⟨w, hw, hw0, hw1⟩ : ∃ w, (1 - t) * e p + t * e q = w ∧ 0 ≤ w ∧ w ≤ 1 :=
      ⟨_, rfl, by nlinarith [hew p, hew q, ht.1, ht.2], by nlinarith [hew p, hew q, ht.1, ht.2]⟩
    beta_reduce at h
    rw [hw] at h
    obtain ⟨x1, x2⟩ := abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    obtain ⟨y1, y2⟩ := abs_lt.1 ((abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
    obtain ⟨x1', x2'⟩ := abs_lt.1 ((abs_re_le_norm z').trans_lt (mem_ball_zero_iff.1 hz'))
    obtain ⟨y1', y2'⟩ := abs_lt.1 ((abs_im_le_norm z').trans_lt (mem_ball_zero_iff.1 hz'))
    have hpi := Real.pi_gt_three
    have h' := eq_of_cliffordPoint_eq h (by
      simp [M]; rw [abs_lt]; constructor <;> nlinarith) (by
      simp [M]; rw [abs_lt]; constructor <;> nlinarith)
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp [M] at hre him
    have hdet : -12 * w ^ 2 + 18 * w - 9 ≠ 0 := by nlinarith [sq_nonneg (4 * w - 3)]
    refine Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hdet))
      (sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_left hdet))
    · linear_combination (-3 + 4 * w) * hre + (2 * w) * him
    · linear_combination (2 * w) * hre + (3 - 2 * w) * him
  · simp only [cliffordChartComp_symm_apply]
    constructor
    · change cliffordPoint _ = cliffordPoint (fingerFrame p z)
      rw [he]
      simp [M]
    · change cliffordPoint _ = cliffordPoint (fingerFrame q z)
      rw [he]
      simp [M]

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere in
/-- Translated charts of the torus in real projective three-space are coherently oriented. -/
theorem areCoherentlyOriented_projectiveChart
    {c : Fin 2 → OpenPartialHomeomorph projectiveTorus ℂ}
    (hc : ∀ p, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((c p).symm z : Manifold3.SphereQuotient Quaternion.signSubgroup) =
        projectivePoint (projectiveCenter p + z)) :
    AreCoherentlyOriented c := fun p q =>
  ⟨fun t z => projectivePoint
      (((1 - t : ℝ) : ℂ) * projectiveCenter p + (t : ℂ) * projectiveCenter q + z),
    (continuous_projectivePoint.comp (by fun_prop)).continuousOn,
    fun _ _ => ⟨(projectivePoint_add_injOn _).mono Metric.ball_subset_closedBall,
      fun _ _ => projectivePoint_mem _⟩,
    fun z hz => ⟨by rw [hc p z hz]; simp, by rw [hc q z hz]; simp⟩⟩

section Clifford

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The code with one crossing is read off the standard diagram of genus one of the three-sphere:
on the Clifford torus of the unit sphere of `ℂ × ℂ`, the lower circle `u ↦ (u / √2, 1 / √2)` and
the upper circle `u ↦ (1 / √2, u / √2)` cross once, each of them is a single arc from the
crossing to itself, and their complement is one region, which holds the basepoint and all four
corners. -/
theorem isCellCode_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w ∈ ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry α) ∪ range (Function.uncurry β))) :
    IsCellCode
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (Function.uncurry α) (Function.uncurry β) w torusEdge (fun _ => 0) Finset.univ := by
  have hconn := isPreconnected_cliffordTorus_diff hα hβ
  have hpt : ∀ y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      y ∈ range (fun _ : Fin 1 => cliffordPoint 0) ↔
        y ∈ range (Function.uncurry α) ∧ y ∈ range (Function.uncurry β) := by
    intro y
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨(cliffordPoint_mem_range_lower hα (by simp [Real.pi_pos])).2 (by simp),
        (cliffordPoint_mem_range_upper hβ (by simp [Real.pi_pos])).2 (by simp)⟩
    · rintro ⟨⟨⟨i, u⟩, rfl⟩, ⟨j, v⟩, hv⟩
      have h1 := (Manifold3.clifford_lower_eq_upper_iff 1 1 hα hβ i j u v).1 hv.symm
      refine ⟨0, Subtype.ext ?_⟩
      change (cliffordPoint 0 : ℂ × ℂ) = (α i u : ℂ × ℂ)
      rw [hα, h1.1]
      refine Prod.ext ?_ ?_
      · rw [cliffordPoint_fst]; simp
      · rw [cliffordPoint_snd]; simp
  have hcorner : ∀ d : Fin 1 × ZMod 4, cornerSet cliffordChart d.2 ⊆
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry α) ∪ range (Function.uncurry β)) := by
    rintro d _ ⟨z, hz, rfl⟩
    exact ⟨cliffordPoint_mem z, cliffordPoint_notMem_of_quarter hα hβ hz.1 hz.2.1 hz.2.2⟩
  refine ⟨fun _ => cliffordPoint 0, fun _ => cliffordChart,
    ⟨fun p q _ => Subsingleton.elim p q, hpt⟩, fun p => ⟨?_, ?_⟩,
    fun p => ⟨rfl, rfl, fun z hz => ?_⟩,
    areCoherentlyOriented_cliffordChart,
    fun d => ⟨?_, ?_, cliffordArc d.2, (continuous_cliffordArc d.2).continuousOn,
      cliffordArc_zero_zero d.2, cliffordArc_one_zero d.2, fun t ht => ?_,
      ⟨1 / 8, by norm_num, fun t ht => cliffordArc_eq_of_lt d.2 ht⟩,
      ⟨1 / 8, by norm_num, fun t ht => cliffordArc_eq_of_gt d.2 ht⟩,
      fun s hs => ⟨?_, ?_, fun t ht =>
        ⟨cliffordPoint_mem _, cliffordArc_notMem_range hα hβ d.2 ht hs⟩⟩⟩,
    ⟨hw, fun d => ⟨fun _ => ?_, fun _ => Finset.mem_univ d⟩⟩,
    fun d hd => absurd (Finset.mem_univ d) hd, fun y hy hwy => ?_⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨0, rfl⟩).1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨0, rfl⟩).2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hpi := Real.two_le_pi
    exact ⟨cliffordPoint_mem_range_lower hα (by linarith [Complex.abs_im_le_norm z]),
      cliffordPoint_mem_range_upper hβ (by linarith [Complex.abs_re_le_norm z])⟩
  · exact Prod.ext rfl ((by decide : ∀ j : ZMod 4, j + 2 + 2 = j) d.2)
  · exact fun h => (by decide : ∀ j : ZMod 4, j + 2 ≠ j) d.2 (congrArg Prod.snd h)
  · have h := cliffordArc_mem_range hα hβ d.2 ht
    exact ⟨h.1, fun h' => h.2 ((hpt _).1 h')⟩
  · obtain ⟨z, hz, hz'⟩ := cliffordArc_zero d.2 hs
    exact ⟨z, hz, hz'⟩
  · obtain ⟨z, hz, hz'⟩ := cliffordArc_one d.2 hs
    have h1 : (faceNext torusEdge d).2 = d.2 + 1 := by
      change d.2 + 2 - 1 = d.2 + 1
      ring
    rw [h1]
    exact ⟨z, hz, hz'⟩
  · rw [region, hconn.connectedComponentIn hw]
    exact hcorner d
  · refine absurd ?_ hwy
    rw [region, hconn.connectedComponentIn hy]
    exact hw



/-- The standard diagram of genus one of the three-sphere has no other code with one crossing:
the two ends of each circle at the crossing are joined to each other, and all four corners lie
in the region of the basepoint. -/
theorem isCellCode_clifford_iff
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hw : w ∈ ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry α) ∪ range (Function.uncurry β)))
    (edge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4) (circ : Fin 1 × Bool → Fin 1)
    (P : Finset (Fin 1 × ZMod 4)) :
    IsCellCode
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (Function.uncurry α) (Function.uncurry β) w edge circ P ↔
      edge = torusEdge ∧ P = Finset.univ := by
  have hd := Manifold3.isHeegaardDiagram_clifford 1 1 hα hβ
  have hcl : ∀ {γ : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}},
      (∀ i, Topology.IsEmbedding (γ i)) → IsClosed (range (Function.uncurry γ)) := by
    intro γ hγ
    have : range (Function.uncurry γ) = ⋃ i, range (γ i) := by
      ext y
      simp [Function.uncurry]
    rw [this]
    exact isClosed_iUnion_of_finite fun i => (isCompact_range (hγ i).continuous).isClosed
  constructor
  · intro h
    have hpar := h.val_edge_mod_two (hcl hd.lower_isEmbedding) (hcl hd.upper_isEmbedding)
    obtain ⟨pt, c, -, -, hc, -, he, ⟨-, hP⟩, -, -⟩ := h
    refine ⟨funext fun d => Prod.ext (Subsingleton.elim _ _) ?_, Finset.eq_univ_iff_forall.2
      fun d => (hP d).2 ?_⟩
    · have h1 : (edge d).2 ≠ d.2 := fun h' =>
        (he d).2.1 (Prod.ext (Subsingleton.elim _ _) h')
      exact (by decide : ∀ j k : ZMod 4, k.val % 2 = j.val % 2 → k ≠ j → k = j + 2) _ _
        (hpar d) h1
    · rw [region, (isPreconnected_cliffordTorus_diff hα hβ).connectedComponentIn hw]
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz.1
      have h0 := re_ne_zero_and_im_ne_zero_of_quarter hz.2.1 hz.2.2
      refine ⟨((c d.1).symm z).2, ?_⟩
      rintro (h' | h')
      · exact h0.2 (((hc d.1).2.2 z hz').1.1 h')
      · exact h0.1 (((hc d.1).2.2 z hz').2.1 h')
  · rintro ⟨rfl, rfl⟩
    obtain rfl : circ = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
    exact isCellCode_clifford hα hβ hw

/-- Every code of the standard diagram of genus one of the three-sphere has exactly one
crossing. -/
theorem eq_one_of_isCellCode_clifford
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2))
    {w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} {m : ℕ}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin 1}
    {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (Function.uncurry α) (Function.uncurry β) w edge circ P) : m = 1 := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, -⟩ := h
  have h1 : ∀ y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      y ∈ range (Function.uncurry α) ∧ y ∈ range (Function.uncurry β) ↔ y = α 0 1 := by
    intro y
    constructor
    · rintro ⟨⟨⟨i, u⟩, rfl⟩, ⟨j, v⟩, hv⟩
      have h2 := (Manifold3.clifford_lower_eq_upper_iff 1 1 hα hβ i j u v).1 hv.symm
      change α i u = α 0 1
      rw [h2.1, Subsingleton.elim i 0]
    · rintro rfl
      exact ⟨⟨(0, 1), rfl⟩, ⟨(0, 1),
        ((Manifold3.clifford_lower_eq_upper_iff 1 1 hα hβ 0 0 1 1).2 ⟨rfl, rfl⟩).symm⟩⟩
  obtain ⟨p₀, -⟩ := (hpt _).2 ((h1 _).2 rfl)
  have hsub : Subsingleton (Fin m) :=
    ⟨fun p q => hinj (((h1 _).1 ((hpt _).1 ⟨p, rfl⟩)).trans
      ((h1 _).1 ((hpt _).1 ⟨q, rfl⟩)).symm)⟩
  have hle : m ≤ 1 := Fin.subsingleton_iff_le_one.1 hsub
  have hpos : 0 < m := Fin.pos p₀
  omega

end Clifford

section Sphere

variable {a b : Fin 1 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}

/-- The code of two circles that cross twice is read off two great circles of the two-sphere
`‖ζ‖ ^ 2 + t ^ 2 = 1` in `ℂ × ℝ`: the circle `Im ζ = 0` and the circle `Re ζ = 0` cross at the
two poles, the four half circles between the poles are the arcs, and the complement consists of
four bigons, open discs with one corner at each pole. With the basepoint in the bigon over the
quarter `Re ζ < 0 < Im ζ`, the corners of its region are `(0, 1)` and `(1, 0)`. -/
theorem isCellCode_sphere_productEdge
    (ha : ∀ q : Fin 1 × Circle, (a q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im))
    (hb : ∀ q : Fin 1 × Circle, (b q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im))
    {w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (hw : (w : ℂ × ℝ).1.re < 0 ∧ 0 < (w : ℂ × ℝ).1.im) :
    IsCellCode univ a b w productEdge (fun _ => 0) {(0, 1), (1, 0)} := by
  have hedge : ∀ d : Fin 2 × ZMod 4, productEdge d = (1 - d.1, 2 - d.2) := by decide
  have hnext : ∀ d : Fin 2 × ZMod 4, faceNext productEdge d = (1 - d.1, 1 - d.2) := by decide
  have hP : ∀ d : Fin 2 × ZMod 4, d ∈ ({(0, 1), (1, 0)} : Finset (Fin 2 × ZMod 4)) ↔
      (if d.1 = 0 then d.2 else 1 - d.2) = 1 := by decide
  have hpole : (polePoint 0 : ℂ × ℝ).1 = 0 := (fst_eq_zero_iff _).2 (Or.inl rfl)
  have hpt : ∀ y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1},
      y ∈ range (fun p : Fin 2 => sphereFlip^[p.val] (polePoint 0)) ↔
        y ∈ range a ∧ y ∈ range b := by
    intro y
    rw [mem_range_sphere_lower ha, mem_range_sphere_upper hb]
    constructor
    · rintro ⟨p, rfl⟩
      have h := (sphereFlip_iterate_fst_eq_zero p.val (polePoint 0)).2 hpole
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨him, hre⟩
      rcases (fst_eq_zero_iff y).1 (Complex.ext hre him) with h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
  have hcorner : ∀ (p : Fin 2) (j : ZMod 4), cornerSet (sphereChart p.val) j ⊆
      sphereQuarter (if p = 0 then j else 1 - j) := by
    rintro p j _ ⟨z, hz, rfl⟩
    exact sphereFlip_iterate_mem_sphereQuarter p (polePoint_mem_sphereQuarter hz.1 hz.2.1 hz.2.2)
  have hregion : ∀ {j : ZMod 4} {y : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}},
      y ∈ sphereQuarter j → region univ (range a ∪ range b) y = sphereQuarter j :=
    fun hy => connectedComponentIn_sphereQuarter ha hb hy
  have hw1 : w ∈ sphereQuarter 1 := by
    change 0 < ((w : ℂ × ℝ).1 * (-I) ^ (1 : ZMod 4).val).re ∧
      0 < ((w : ℂ × ℝ).1 * (-I) ^ (1 : ZMod 4).val).im
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
    simp only [mul_neg, neg_re, mul_I_re, neg_neg, neg_im, mul_I_im, Left.neg_pos_iff]
    exact ⟨hw.2, hw.1⟩
  have hinj : Function.Injective fun p : Fin 2 => sphereFlip^[p.val] (polePoint 0) := by
    intro p q h
    fin_cases p <;> fin_cases q
    · rfl
    · exact absurd h polePoint_zero_ne_sphereFlip
    · exact absurd h.symm polePoint_zero_ne_sphereFlip
    · rfl
  refine ⟨fun p => sphereFlip^[p.val] (polePoint 0), fun p => sphereChart p.val,
    ⟨hinj, hpt⟩, fun p => ⟨?_, ?_⟩, fun p => ⟨rfl, rfl, fun z hz => ?_⟩,
    areCoherentlyOriented_sphereChart,
    fun d => ⟨(by decide : ∀ d : Fin 2 × ZMod 4, productEdge (productEdge d) = d) d,
      (by decide : ∀ d : Fin 2 × ZMod 4, productEdge d ≠ d) d,
      fun t s => sphereFlip^[d.1.val] (sphereArc d.2 t s),
      ((continuous_sphereFlip_iterate d.1.val).comp (continuous_sphereArc d.2)).continuousOn,
      congrArg sphereFlip^[d.1.val] (sphereArc_zero_zero d.2), ?_, fun t ht => ?_,
      ⟨1 / 2, by norm_num, fun t ht => ?_⟩, ⟨1 / 2, by norm_num, fun t ht => ?_⟩,
      fun s hs => ⟨?_, ?_, fun t ht => ⟨mem_univ _, ?_⟩⟩⟩,
    ⟨sphereQuarter_subset ha hb 1 hw1, fun d => ?_⟩, fun d hd => ?_, fun y hy hwy => ?_⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨p, rfl⟩).1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨p, rfl⟩).2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · have h1 : (polePoint z : ℂ × ℝ).1 = z := by
      rw [polePoint_coe (mem_ball_zero_iff.1 hz).le]
    constructor
    · change sphereFlip^[p.val] (polePoint z) ∈ range a ↔ z.im = 0
      rw [mem_range_sphere_lower ha, sphereFlip_iterate_im, h1]
    · change sphereFlip^[p.val] (polePoint z) ∈ range b ↔ z.re = 0
      rw [mem_range_sphere_upper hb, sphereFlip_iterate_re_eq_zero, h1]
  · rw [hedge d]
    change sphereFlip^[d.1.val] (sphereArc d.2 1 0) = sphereFlip^[(1 - d.1).val] (polePoint 0)
    rw [sphereArc_one_zero, sphereFlip_iterate_sphereFlip]
  · have h := sphereArc_im_eq_zero_or_re_eq_zero d.2 ht
    refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩
    · rcases h.1 with h1 | h1
      · exact Or.inl ((mem_range_sphere_lower ha _).2 (by rw [sphereFlip_iterate_im]; exact h1))
      · exact Or.inr ((mem_range_sphere_upper hb _).2
          ((sphereFlip_iterate_re_eq_zero _ _).2 h1))
    · have h2 := (sphereFlip_iterate_fst_eq_zero p.val (polePoint 0)).2 hpole
      have hp' : sphereFlip^[p.val] (polePoint 0) = sphereFlip^[d.1.val] (sphereArc d.2 t 0) := hp
      rw [hp'] at h2
      exact h.2 ((sphereFlip_iterate_fst_eq_zero d.1.val _).1 h2)
  · obtain ⟨r, hr, h⟩ := sphereArc_eq_of_lt d.2 ht
    exact ⟨r, hr, congrArg sphereFlip^[d.1.val] h⟩
  · obtain ⟨r, hr, h⟩ := sphereArc_eq_of_gt d.2 ht
    refine ⟨r, hr, ?_⟩
    rw [hedge d]
    change sphereFlip^[d.1.val] (sphereArc d.2 t 0) =
      sphereFlip^[(1 - d.1).val] (polePoint (r * I ^ (2 - d.2).val))
    rw [h, sphereFlip_iterate_sphereFlip]
  · obtain ⟨z, hz, hz'⟩ := sphereArc_zero d.2 hs
    exact ⟨z, hz, congrArg sphereFlip^[d.1.val] hz'⟩
  · obtain ⟨z, hz, hz'⟩ := sphereArc_one d.2 hs
    rw [hnext d]
    refine ⟨z, hz, ?_⟩
    change sphereFlip^[(1 - d.1).val] (polePoint z) = sphereFlip^[d.1.val] (sphereArc d.2 1 s)
    rw [← hz', sphereFlip_iterate_sphereFlip]
  · have h := sphereArc_re_ne_zero_and_im_ne_zero d.2 ht hs
    rintro (h' | h')
    · rw [mem_range_sphere_lower ha, sphereFlip_iterate_im] at h'
      exact h.2 h'
    · rw [mem_range_sphere_upper hb, sphereFlip_iterate_re_eq_zero] at h'
      exact h.1 h'
  · rw [hregion hw1, hP d]
    constructor
    · intro h
      have h1 := hcorner d.1 d.2
      rwa [h] at h1
    · intro h
      obtain ⟨z, hz⟩ := exists_norm_lt_one_and_quarter d.2.val
      have hz' : sphereFlip^[d.1.val] (polePoint z) ∈ cornerSet (sphereChart d.1.val) d.2 :=
        ⟨z, hz, rfl⟩
      exact sphereQuarter_unique (hcorner d.1 d.2 hz') (h hz')
  · refine ⟨sphereQuarterPoint (if d.1 = 0 then d.2 else 1 - d.2) 0, ?_, ?_⟩
    · rw [hregion (sphereQuarterPoint_mem _ _)]
      exact hcorner d.1 d.2
    · rw [hregion (sphereQuarterPoint_mem _ _)]
      exact nonempty_homeomorph_sphereQuarter _
  · have hre : (y : ℂ × ℝ).1.re ≠ 0 := fun h =>
      hy.2 (Or.inr ((mem_range_sphere_upper hb y).2 h))
    have him : (y : ℂ × ℝ).1.im ≠ 0 := fun h =>
      hy.2 (Or.inl ((mem_range_sphere_lower ha y).2 h))
    obtain ⟨k, hk⟩ := exists_mem_sphereQuarter hre him
    refine ⟨(0, k), ?_⟩
    rw [hregion hk]
    have h1 := hcorner 0 k
    rwa [if_pos rfl] at h1

/-- Two circles with this code exist on the two-sphere: the code `productEdge` with the corners
`(0, 1)` and `(1, 0)` in the region of the basepoint, which is nice and not admissible, is the
code of a picture. -/
theorem exists_isCellCode_sphere_productEdge :
    ∃ (a b : Fin 1 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1})
      (w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}), Continuous a ∧ Continuous b ∧
        IsCellCode univ a b w productEdge (fun _ => 0) {(0, 1), (1, 0)} := by
  have h : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    intro u
    have h1 := Complex.sq_norm (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h1
    linarith
  have ha : ∀ q : Fin 1 × Circle, ((((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im) : ℂ × ℝ) ∈
      {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} := by
    intro q
    change ‖(((q.2 : ℂ).re : ℝ) : ℂ)‖ ^ 2 + (q.2 : ℂ).im ^ 2 = 1
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h q.2
  have hb : ∀ q : Fin 1 × Circle, ((((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im) : ℂ × ℝ) ∈
      {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1} := by
    intro q
    change ‖(((q.2 : ℂ).re : ℝ) : ℂ) * I‖ ^ 2 + (q.2 : ℂ).im ^ 2 = 1
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact h q.2
  have hw := sphereQuarterPoint_mem 1 0
  change 0 < ((sphereQuarterPoint 1 0 : ℂ × ℝ).1 * (-I) ^ (1 : ZMod 4).val).re ∧
    0 < ((sphereQuarterPoint 1 0 : ℂ × ℝ).1 * (-I) ^ (1 : ZMod 4).val).im at hw
  rw [show (1 : ZMod 4).val = 1 from rfl, pow_one] at hw
  simp only [mul_neg, neg_re, mul_I_re, neg_neg, neg_im, mul_I_im, Left.neg_pos_iff] at hw
  exact ⟨fun q => ⟨_, ha q⟩, fun q => ⟨_, hb q⟩, sphereQuarterPoint 1 0,
    Continuous.subtype_mk (by fun_prop) _, Continuous.subtype_mk (by fun_prop) _,
    isCellCode_sphere_productEdge (fun _ => rfl) (fun _ => rfl) ⟨hw.2, hw.1⟩⟩

/-- A code names the circles through its crossings. If the first lower map traces a great circle
and the second stays at one point of it off the upper circles, no crossing can be labelled with
the second. -/
theorem not_isCellCode_wrong_circle
    {a b : Fin 2 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (_ha : ∀ u : Circle, (a (0, u) : ℂ × ℝ) = (((u : ℂ).re : ℂ), (u : ℂ).im))
    (ha' : ∀ u : Circle, (a (1, u) : ℂ × ℝ) = (1, 0))
    (hb : ∀ q : Fin 2 × Circle, (b q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ) * I, (q.2 : ℂ).im))
    {w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (_hw : (w : ℂ × ℝ).1.re < 0 ∧ 0 < (w : ℂ × ℝ).1.im) :
    ¬ IsCellCode univ a b w productEdge (fun q => if q.2 then 0 else 1) {(0, 1), (1, 0)} := by
  rintro ⟨pt, -, ⟨-, hpt⟩, hcirc, -⟩
  obtain ⟨⟨u, hu⟩, -⟩ := hcirc 0
  obtain ⟨q, hq⟩ := ((hpt (pt 0)).1 ⟨0, rfl⟩).2
  have h := congrArg (fun x : ℂ × ℝ => x.1.re)
    ((ha' u).symm.trans ((congrArg Subtype.val (hu.trans hq.symm)).trans (hb q)))
  simp at h

/-- The same for the upper circles: if the first upper map traces a great circle and the second stays
at one point of it off the lower circles, no crossing can be labelled with the second. -/
theorem not_isCellCode_wrong_upper_circle
    {a b : Fin 2 × Circle → {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (ha : ∀ q : Fin 2 × Circle, (a q : ℂ × ℝ) = (((q.2 : ℂ).re : ℂ), (q.2 : ℂ).im))
    (_hb : ∀ u : Circle, (b (0, u) : ℂ × ℝ) = (((u : ℂ).re : ℂ) * I, (u : ℂ).im))
    (hb' : ∀ u : Circle, (b (1, u) : ℂ × ℝ) = (I, 0))
    {w : {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1}}
    (_hw : (w : ℂ × ℝ).1.re < 0 ∧ 0 < (w : ℂ × ℝ).1.im) :
    ¬ IsCellCode univ a b w productEdge (fun q => if q.2 then 1 else 0) {(0, 1), (1, 0)} := by
  rintro ⟨pt, -, ⟨-, hpt⟩, hcirc, -⟩
  obtain ⟨-, u, hu⟩ := hcirc 0
  obtain ⟨q, hq⟩ := ((hpt (pt 0)).1 ⟨0, rfl⟩).1
  have h := congrArg (fun x : ℂ × ℝ => x.1.im)
    ((hb' u).symm.trans ((congrArg Subtype.val (hu.trans hq.symm)).trans (ha q)))
  simp at h

end Sphere

section Spaces

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

/-- The homology of the empty code has dimension one: the empty set is the only generator. -/
theorem finrank_hatHomology_empty :
    Module.finrank (ZMod 2)
      (hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) = 1 :=
  (finrank_hatHomology_of_factorization (r := 0) _ rfl 0 0 0 0 (by decide +kernel)).trans
    (by decide)

/-- A space with a Heegaard splitting of genus zero has hat Heegaard Floer homology of dimension
one. -/
theorem isHatHomology_of_isHeegaardSplitting_zero {H₁ H₂ : Set Y}
    (h : Manifold3.IsHeegaardSplitting 0 H₁ H₂) : IsHatHomology Y (ZMod 2) := by
  obtain ⟨w, hw⟩ := h.inter_nonempty
  refine ⟨0, H₁, H₂, fun i => i.elim0, fun i => i.elim0, w, 0, fun d => d, fun q => q.1, ∅,
    Manifold3.isHeegaardDiagram_zero_iff.2 h,
    isCellCode_empty h.isConnected_inter.isPreconnected hw _ _, fun d => d.1.elim0,
    fun _ _ _ d => d.1.elim0, ?_⟩
  have := finite_hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (by rw [finrank_hatHomology_empty, Module.finrank_self])

/-- The hat Heegaard Floer homology of the three-sphere has dimension one. -/
theorem isHatHomology_sphere :
    IsHatHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ZMod 2) :=
  isHatHomology_of_isHeegaardSplitting_zero
    (Manifold3.isHeegaardSplitting_hemispheres (by simp) (EuclideanSpace.single 0 1) (by simp))

/-- The empty code. With no circles its complex has one generator, the empty set, and it is the
code of the diagram of genus zero, which gives the hat homology of the three-sphere. With one
circle in each family its complex has no generator and vanishes; but then it is not the code of
two disjoint parallel circles on the torus, which leave an annulus without corners away from the
basepoint, so that the relation does not read the zero complex off that picture. -/
theorem isHatHomology_sphere_and_not_isCellCode_parallel :
    IsHatHomology (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ZMod 2) ∧
      Module.finrank (ZMod 2)
        (hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun q : Fin 0 × Bool => q.1) ∅) = 1 ∧
      ¬ IsCellCode (univ : Set (Circle × Circle)) (fun q : Fin 1 × Circle => (q.2, (1 : Circle)))
        (fun q : Fin 1 × Circle => (q.2, (-1 : Circle))) (1, Circle.exp (Real.pi / 2))
        (fun d : Fin 0 × ZMod 4 => d) (fun _ : Fin 0 × Bool => (0 : Fin 1)) ∅ ∧
      Module.finrank (ZMod 2)
        (hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun _ : Fin 0 × Bool => (0 : Fin 1)) ∅) =
          0 := by
  refine ⟨isHatHomology_sphere, finrank_hatHomology_empty, not_isCellCode_parallel, ?_⟩
  have : IsEmpty {x : Finset (Fin 0) // IsGenerator (fun _ : Fin 0 × Bool => (0 : Fin 1)) x} :=
    ⟨fun x => absurd x.2 (by decide +revert)⟩
  have : Subsingleton
      (hatHomology (fun d : Fin 0 × ZMod 4 => d) (fun _ : Fin 0 × Bool => (0 : Fin 1)) ∅) := by
    unfold hatHomology
    infer_instance
  exact Module.finrank_zero_of_subsingleton

/-- The hat Heegaard Floer homology of the unit sphere of `ℂ × ℂ` has dimension one, also when it
is computed from the standard diagram of genus one. -/
theorem isHatHomology_complexSphere :
    IsHatHomology {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} (ZMod 2) := by
  have hmem : ∀ u v : Circle, (((u : ℂ) / √2, (v : ℂ) / √2) : ℂ × ℂ) ∈
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun u v => by
    have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change ‖(u : ℂ) / (√2 : ℝ)‖ ^ 2 + ‖(v : ℂ) / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, hc2]
    norm_num
  have hπ := Real.pi_pos
  have hw : cliffordPoint (Real.pi + Real.pi * Complex.I) ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
          (⟨_, hmem u 1⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})) ∪
        range (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
          (⟨_, hmem 1 u⟩ : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}))) := by
    refine ⟨cliffordPoint_mem _, ?_⟩
    rintro (h | h)
    · have := (cliffordPoint_mem_range_lower (fun _ _ => rfl)
        (by simp [abs_of_pos hπ, hπ])).1 h
      simp [hπ.ne'] at this
    · have := (cliffordPoint_mem_range_upper (fun _ _ => rfl)
        (by simp [abs_of_pos hπ, hπ])).1 h
      simp [hπ.ne'] at this
  have := finite_hatHomology torusEdge (fun _ => (0 : Fin 1)) Finset.univ
  exact ⟨1, _, _, _, _, _, 1, torusEdge, fun _ => 0, Finset.univ,
    Manifold3.isHeegaardDiagram_clifford 1 1 (fun _ _ => rfl) (fun _ _ => rfl),
    isCellCode_clifford (fun _ _ => rfl) (fun _ _ => rfl) hw, hasBigonSquareFaces_torusEdge,
    isAdmissibleCode_torusEdge, FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (by rw [finrank_hatHomology_torusEdge, Module.finrank_self])⟩

/-- The conventions of the codes at the standard diagram of genus one of the three-sphere, whose
code has one crossing, with its four corners in the region of the basepoint. The corners at a
crossing are the images of the four open quarters of the unit disc in a chart, in their order
around the centre: the quarters hold the points `(1 + i) / 2`, `(-1 + i) / 2`, `(-1 - i) / 2` and
`(1 - i) / 2` in this order, and none of them holds `2 + 2 i`. In the search that tests whether a
union of regions is connected, one step from the corner `(0, 1)` reaches its two neighbours
`(0, 0)` and `(0, 2)` at the crossing. The homology of the complex has dimension one, and it is
the hat homology of the three-sphere. -/
theorem isHatHomology_complexSphere_torusEdge :
    (1 + I) / 2 ∈ sector 0 ∧ (-1 + I) / 2 ∈ sector 1 ∧ (-1 - I) / 2 ∈ sector 2 ∧
      (1 - I) / 2 ∈ sector 3 ∧ (∀ j, (2 + 2 * I : ℂ) ∉ sector j) ∧
      grow torusEdge {(0, 0), (0, 1), (0, 2)} {(0, 1)} = {(0, 0), (0, 1), (0, 2)} ∧
      Module.finrank (ZMod 2) (hatHomology torusEdge (fun _ => (0 : Fin 1)) Finset.univ) = 1 ∧
      IsHatHomology {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} (ZMod 2) := by
  have hn : ∀ z : ℂ, z.re * z.re + z.im * z.im < 1 → ‖z‖ < 1 := fun z h => by
    rw [Complex.norm_def, Complex.normSq_apply]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using h)
  refine ⟨?_, ?_, ?_, ?_, fun j h => ?_, by decide, finrank_hatHomology_torusEdge,
    isHatHomology_complexSphere⟩
  · exact (mem_sector_zero _).2 ⟨hn _ (by norm_num), by norm_num, by norm_num⟩
  · exact (mem_sector_one _).2 ⟨hn _ (by norm_num), by norm_num, by norm_num⟩
  · exact (mem_sector_two _).2 ⟨hn _ (by norm_num), by norm_num, by norm_num⟩
  · exact (mem_sector_three _).2 ⟨hn _ (by norm_num), by norm_num, by norm_num⟩
  · have h2 := Complex.abs_re_le_norm (2 + 2 * I : ℂ)
    norm_num at h2
    linarith [h.1]

/-- A region counts as a bigon or a square by the number of its corners, not by the return of a
walk around it. The three-sphere has hat homology of dimension one. In the code with one
crossing whose arcs join the end `0` to the end `1` and the end `2` to the end `3`, the code of
no diagram, the corner `(0, 0)` is its own next corner; with this corner alone away from the
basepoint the code is nice, but its circuit with one corner is neither a bigon nor a square. -/
theorem isHatHomology_complexSphere_and_not_hasBigonSquareFaces :
    IsHatHomology {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} (ZMod 2) ∧
      faceNext (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2)) (0, 0) =
        (0, 0) ∧
      IsNiceCode (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2))
        {(0, 1), (0, 2), (0, 3)} ∧
      ¬ HasBigonSquareFaces
        (fun d : Fin 1 × ZMod 4 => (d.1, (![1, 0, 3, 2] : Fin 4 → ZMod 4) d.2))
        {(0, 1), (0, 2), (0, 3)} :=
  ⟨isHatHomology_complexSphere, isNiceCode_and_not_hasBigonSquareFaces.1,
    isNiceCode_and_not_hasBigonSquareFaces.2.2.1, isNiceCode_and_not_hasBigonSquareFaces.2.2.2⟩

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-! ### Values read off diagrams -/

section Diagrams

variable {H₁ H₂ : Set Y} {w : Y}

/-- The hat Heegaard Floer homology is read off any nice admissible diagram: a vector space of
finite dimension is the hat homology of `Y` as soon as its dimension is that of the homology of
the complex of the code of one nice admissible diagram of `Y`. -/
theorem isHatHomology_of_finrank_eq {g m : ℕ} {a b : Fin g → Circle → Y}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
    {P : Finset (Fin m × ZMod 4)} (hD : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P)
    (hn : HasBigonSquareFaces edge P) (ha : IsAdmissibleCode edge P)
    [Module.Finite (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (hatHomology edge circ P)) :
    IsHatHomology Y V :=
  haveI := finite_hatHomology edge circ P
  ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hD, hc, hn, ha,
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hV⟩

/-- A diagram of genus one with the finger code gives hat homology of dimension one: the complex
has three generators, and its differential, which counts one bigon, has rank one. -/
theorem isHatHomology_of_isCellCode_fingerEdge {a b : Fin 1 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w fingerEdge
      (fun _ => 0) fingerBase) : IsHatHomology Y (ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc hasBigonSquareFaces_fingerEdge isAdmissibleCode_fingerEdge
    (by rw [finrank_hatHomology_fingerEdge, Module.finrank_self])

/-- A diagram of genus one with the code with five crossings gives hat homology of dimension
one: the complex has five generators, and its differential, which counts six bigons, has rank
two. -/
theorem isHatHomology_of_isCellCode_nestedEdge {a b : Fin 1 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w nestedEdge
      (fun _ => 0) nestedBase) : IsHatHomology Y (ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc hasBigonSquareFaces_nestedEdge isAdmissibleCode_nestedEdge
    (by rw [finrank_hatHomology_nestedEdge, Module.finrank_self])

/-- A diagram of genus two with the code `doubleEdge` gives hat homology of dimension one: the
complex has three generators, and its differential, which counts one square, has rank one. -/
theorem isHatHomology_of_isCellCode_doubleEdge {a b : Fin 2 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 2 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w doubleEdge
      doubleCirc doubleBase) : IsHatHomology Y (ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc hasBigonSquareFaces_doubleEdge isAdmissibleCode_doubleEdge
    (by rw [finrank_hatHomology_doubleEdge, Module.finrank_self])

/-- A diagram of genus one with the code of two isotopic circles that cross twice, the diagram
of the product of the circle and the two-sphere, gives hat homology of dimension two: the two
bigons between the two generators cancel modulo two. -/
theorem isHatHomology_of_isCellCode_productEdge {a b : Fin 1 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w productEdge
      (fun _ => 0) productBase) : IsHatHomology Y (Fin 2 → ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc hasBigonSquareFaces_productEdge isAdmissibleCode_productEdge
    (by rw [finrank_hatHomology_productEdge, Module.finrank_fin_fun])

/-- With the corners of two opposite regions in the region of the basepoint, the code of two
circles that cross twice is admissible, and every diagram of genus one with this code gives hat
homology of dimension two: the two bigons that are left both run from the crossing `0` to the
crossing `1`, they cancel modulo two, and the homology of the complex has dimension two. -/
theorem isHatHomology_of_isCellCode_productEdge_of_isAdmissibleCode :
    (∀ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {K₁ K₂ : Set Z} {z : Z}
        {a b : Fin 1 → Circle → Z}, Manifold3.IsHeegaardDiagram 1 K₁ K₂ a b →
        IsCellCode (K₁ ∩ K₂) (Function.uncurry a) (Function.uncurry b) z productEdge
          (fun _ => 0) productBase → IsHatHomology Z (Fin 2 → ZMod 2)) ∧
      IsAdmissibleCode productEdge productBase ∧
      polygonCount productEdge productBase {0} {1} = 2 ∧
      polygonCount productEdge productBase {1} {0} = 0 ∧
      Module.finrank (ZMod 2) (hatHomology productEdge (fun _ => (0 : Fin 1)) productBase) = 2 :=
  ⟨fun hD hc => isHatHomology_of_isCellCode_productEdge hD hc, isAdmissibleCode_productEdge,
    polygonCount_productEdge, by decide, finrank_hatHomology_productEdge⟩

/-- Admissibility is asked for besides niceness. Every diagram of genus one with the code of two
circles that cross twice and the corners of two opposite regions in the region of the basepoint
gives hat homology of dimension two. With the corners of a single bigon there, as for two great
circles of the two-sphere, the code is still nice, but it is no longer admissible, and the
homology of its complex vanishes: of the three bigons that are left, two run from the crossing
`0` to the crossing `1` and one runs back, so that the differential has rank one. -/
theorem isHatHomology_of_isCellCode_productEdge_and_not_isAdmissibleCode :
    (∀ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {K₁ K₂ : Set Z} {z : Z}
        {a b : Fin 1 → Circle → Z}, Manifold3.IsHeegaardDiagram 1 K₁ K₂ a b →
        IsCellCode (K₁ ∩ K₂) (Function.uncurry a) (Function.uncurry b) z productEdge
          (fun _ => 0) productBase → IsHatHomology Z (Fin 2 → ZMod 2)) ∧
      IsNiceCode productEdge {(0, 1), (1, 0)} ∧
      ¬ IsAdmissibleCode productEdge {(0, 1), (1, 0)} ∧
      polygonCount productEdge {(0, 1), (1, 0)} {0} {1} = 2 ∧
      polygonCount productEdge {(0, 1), (1, 0)} {1} {0} = 1 ∧
      Module.finrank (ZMod 2)
        (hatHomology productEdge (fun _ => (0 : Fin 1)) {(0, 1), (1, 0)}) = 0 :=
  ⟨fun hD hc => isHatHomology_of_isCellCode_productEdge hD hc,
    not_isAdmissibleCode_productEdge.1, not_isAdmissibleCode_productEdge.2, by decide, by decide,
    (finrank_hatHomology_of_factorization (r := 1) _ rfl
      (Matrix.of fun y _ => if y.1 = {0} then 1 else 0)
      (Matrix.of fun _ x => if x.1 = {1} then 1 else 0)
      (Matrix.of fun _ y => if y.1 = {0} then 1 else 0)
      (Matrix.of fun x _ => if x.1 = {1} then 1 else 0)
      (by decide +kernel)).trans (by decide)⟩

/-- A diagram of genus one with the code of the projective space `L(2, 1)` gives hat homology of
dimension two. -/
theorem isHatHomology_of_isCellCode_lensEdge_two {a b : Fin 1 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w (lensEdge 2 1)
      (fun _ => 0) {(0, 0), (1, 1), (0, 2), (1, 3)}) : IsHatHomology Y (Fin 2 → ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc (by decide) isAdmissibleCode_lensEdge_two
    (by rw [finrank_hatHomology_lensEdge_two, Module.finrank_fin_fun])

/-- A diagram of genus one with the code of the lens space `L(3, 1)` gives hat homology of
dimension three: three generators and no bigon or square between them. -/
theorem isHatHomology_of_isCellCode_lensEdge_three {a b : Fin 1 → Circle → Y}
    (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w (lensEdge 3 1)
      (fun _ => 0) {(0, 0), (1, 1), (2, 2), (1, 3)}) : IsHatHomology Y (Fin 3 → ZMod 2) :=
  isHatHomology_of_finrank_eq hD hc (by decide) isAdmissibleCode_lensEdge_three
    (by rw [finrank_hatHomology_lensEdge_three, Module.finrank_fin_fun])

/-- Every diagram of genus two with the code `doubleEdge` gives hat homology of dimension one.
The one square that its differential counts is the empty embedded square from the generator
`{0, 4}` to the generator `{1, 2}`, whose four corners lie at four crossings. -/
theorem isHatHomology_of_isCellCode_doubleEdge_and_isEmptyPolygon :
    (∀ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {K₁ K₂ : Set Z} {z : Z}
        {a b : Fin 2 → Circle → Z}, Manifold3.IsHeegaardDiagram 2 K₁ K₂ a b →
        IsCellCode (K₁ ∩ K₂) (Function.uncurry a) (Function.uncurry b) z doubleEdge
          doubleCirc doubleBase → IsHatHomology Z (ZMod 2)) ∧
      IsEmptyPolygon doubleEdge doubleBase 2 {(0, 0), (1, 3), (4, 0), (2, 1)} {0, 4} {1, 2} ∧
      polygonCount doubleEdge doubleBase {0, 4} {1, 2} = 1 :=
  ⟨fun hD hc => isHatHomology_of_isCellCode_doubleEdge hD hc, isEmptyPolygon_doubleEdge,
    polygonCount_doubleEdge.1⟩

/-- Every diagram of genus one with the code with five crossings gives hat homology of dimension
one. The union of its two squares and its two bigons is a disc, but it is no polygon of the
differential: its boundary turns at four crossings, and at two of them it has three corners. -/
theorem isHatHomology_of_isCellCode_nestedEdge_and_not_isEmptyPolygon :
    (∀ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {K₁ K₂ : Set Z} {z : Z}
        {a b : Fin 1 → Circle → Z}, Manifold3.IsHeegaardDiagram 1 K₁ K₂ a b →
        IsCellCode (K₁ ∩ K₂) (Function.uncurry a) (Function.uncurry b) z nestedEdge
          (fun _ => 0) nestedBase → IsHatHomology Z (ZMod 2)) ∧
      ¬ IsEmptyPolygon nestedEdge nestedBase 1
        {(0, 2), (2, 3), (4, 2), (3, 1), (1, 2), (3, 3), (4, 0), (2, 1), (2, 2), (4, 3), (3, 2),
          (4, 1)} {0, 1} {2, 3} :=
  ⟨fun hD hc => isHatHomology_of_isCellCode_nestedEdge hD hc, not_isEmptyPolygon_nestedEdge⟩

/-- Every diagram of genus one with the code of the lens space `L(3, 1)` gives hat homology of
dimension three. A polygon of the differential holds no point of its two generators in its
interior: in the diagram of the lens space `L(10, 3)` the four squares around the crossing `4`
form an empty embedded square from `{0, 8}` to `{2, 6}`, but not from `{0, 4, 8}` to
`{2, 4, 6}`. -/
theorem isHatHomology_of_isCellCode_lensEdge_three_and_not_isEmptyPolygon_lensBlock :
    (∀ {Z : Type*} [TopologicalSpace Z] [T2Space Z] {K₁ K₂ : Set Z} {z : Z}
        {a b : Fin 1 → Circle → Z}, Manifold3.IsHeegaardDiagram 1 K₁ K₂ a b →
        IsCellCode (K₁ ∩ K₂) (Function.uncurry a) (Function.uncurry b) z (lensEdge 3 1)
          (fun _ => 0) {(0, 0), (1, 1), (2, 2), (1, 3)} → IsHatHomology Z (Fin 3 → ZMod 2)) ∧
      IsEmptyPolygon (lensEdge 10 3) ∅ 2 lensBlock {0, 8} {2, 6} ∧
      ¬ IsEmptyPolygon (lensEdge 10 3) ∅ 2 lensBlock {0, 4, 8} {2, 4, 6} :=
  ⟨fun hD hc => isHatHomology_of_isCellCode_lensEdge_three hD hc, isEmptyPolygon_lensBlock,
    not_isEmptyPolygon_lensBlock⟩

end Diagrams

/-- The relation depends on the vector space only up to isomorphism. -/
theorem IsHatHomology.of_linearEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (h : IsHatHomology Y V) (e : V ≃ₗ[ZMod 2] W) : IsHatHomology Y W := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, ⟨f⟩⟩ := h
  exact ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, ⟨e.symm.trans f⟩⟩

/-- The relation depends on the space only up to homeomorphism: a homeomorphism carries the
diagram, with its basepoint, charts and regions, to a diagram with the same code.  No
orientation enters, and the homeomorphism may reverse one. -/
theorem IsHatHomology.of_homeomorph {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (h : IsHatHomology Y V) (e : Y ≃ₜ Z) : IsHatHomology Z V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, h5⟩ := h
  refine ⟨g, e '' H₁, e '' H₂, fun i => e ∘ a i, fun i => e ∘ b i, e w, m, edge, circ, P,
    h1.image e, ?_, h3, h4, h5⟩
  have h2' := h2.image e.isEmbedding
  rw [Set.image_inter e.injective] at h2'
  exact h2'

/-- Orientation.  A code lists the four ends at a crossing in their cyclic order for one of the
two orientations of the surface.  Seen from the other side of the surface the end `j` at a
crossing is the end `-j` and the corner `j` is the corner `-j - 1`; this is the code `edge'`,
`P'`, and the same diagram has it, read with the complex conjugates of the charts.  The empty
embedded bigons and squares of `edge'` from `y` to `x` are as many as those of `edge` from `x`
to `y`: the differential is transposed, the two homologies have the same dimension, and both are
hat homologies of the space. -/
theorem isHatHomology_hatHomology_mirror {g m : ℕ} {H₁ H₂ : Set Y} {w : Y}
    {a b : Fin g → Circle → Y} {edge edge' : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P P' : Finset (Fin m × ZMod 4)}
    (hD : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P)
    (hn : HasBigonSquareFaces edge P) (ha : IsAdmissibleCode edge P)
    (hedge' : ∀ p j, edge' (p, j) = ((edge (p, -j)).1, -(edge (p, -j)).2))
    (hP' : ∀ p j, (p, j) ∈ P' ↔ (p, -j - 1) ∈ P) :
    IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge' circ P' ∧
      (∀ x y, polygonCount edge' P' y x = polygonCount edge P x y) ∧
      Module.finrank (ZMod 2) (hatHomology edge' circ P') =
        Module.finrank (ZMod 2) (hatHomology edge circ P) ∧
      IsHatHomology Y (hatHomology edge circ P) ∧ IsHatHomology Y (hatHomology edge' circ P') := by
  obtain rfl : edge' = mirrorEdge edge := funext fun d => hedge' d.1 d.2
  obtain rfl : P' = mirrorBase P := Finset.ext fun d => (hP' d.1 d.2).trans mem_mirrorBase.symm
  have hedge : ∀ d, edge (edge d) = d := fun d => by
    obtain ⟨pt, c, -, -, -, -, he, -⟩ := hc
    exact (he d).1
  exact ⟨hc.mirror, fun x y => polygonCount_mirror hedge P x y,
    finrank_hatHomology_mirror hedge circ P,
    ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hD, hc, hn, ha, ⟨LinearEquiv.refl _ _⟩⟩,
    ⟨g, H₁, H₂, a, b, w, m, mirrorEdge edge, circ, mirrorBase P, hD, hc.mirror,
      (hasBigonSquareFaces_mirror hedge).2 hn, (isAdmissibleCode_mirror hedge).2 ha,
      ⟨LinearEquiv.refl _ _⟩⟩⟩

/-- The relation does not depend on the side of the surface from which the codes are read, that
is, on the orientation: a vector space is a hat homology of the space exactly when it is
isomorphic to the homology of a code `edge'`, `P'` obtained from a nice admissible code `edge`,
`P` of a diagram of the space by renaming the end `j` at every crossing as `-j` and the corner
`j` as `-j - 1`. -/
theorem isHatHomology_iff_exists_mirror :
    IsHatHomology Y V ↔ ∃ (g : ℕ) (H₁ H₂ : Set Y) (a b : Fin g → Circle → Y) (w : Y) (m : ℕ)
      (edge edge' : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
      (P P' : Finset (Fin m × ZMod 4)),
      Manifold3.IsHeegaardDiagram g H₁ H₂ a b ∧
        IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w edge circ P ∧
        HasBigonSquareFaces edge P ∧ IsAdmissibleCode edge P ∧
        (∀ p j, edge' (p, j) = ((edge (p, -j)).1, -(edge (p, -j)).2)) ∧
        (∀ p j, (p, j) ∈ P' ↔ (p, -j - 1) ∈ P) ∧
        Nonempty (V ≃ₗ[ZMod 2] hatHomology edge' circ P') := by
  constructor
  · rintro ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, h2, h3, h4, ⟨f⟩⟩
    have hedge : ∀ d, edge (edge d) = d := fun d => by
      obtain ⟨pt, c, -, -, -, -, he, -⟩ := h2
      exact (he d).1
    have := finite_hatHomology edge circ P
    have := finite_hatHomology (mirrorEdge edge) circ (mirrorBase P)
    obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      (finrank_hatHomology_mirror hedge circ P)
    exact ⟨g, H₁, H₂, a, b, w, m, edge, mirrorEdge edge, circ, P, mirrorBase P, h1, h2, h3, h4,
      fun _ _ => rfl, fun _ _ => mem_mirrorBase, ⟨f.trans e.symm⟩⟩
  · rintro ⟨g, H₁, H₂, a, b, w, m, edge, edge', circ, P, P', h1, h2, h3, h4, hedge', hP', hf⟩
    obtain rfl : edge' = mirrorEdge edge := funext fun d => hedge' d.1 d.2
    obtain rfl : P' = mirrorBase P := Finset.ext fun d => (hP' d.1 d.2).trans mem_mirrorBase.symm
    have hedge : ∀ d, edge (edge d) = d := fun d => by
      obtain ⟨pt, c, -, -, -, -, he, -⟩ := h2
      exact (he d).1
    exact ⟨g, H₁, H₂, a, b, w, m, mirrorEdge edge, circ, mirrorBase P, h1, h2.mirror,
      (hasBigonSquareFaces_mirror hedge).2 h3, (isAdmissibleCode_mirror hedge).2 h4, hf⟩

/-- The finger code seen from the other side is another code: its arc that leaves the crossing
`0` along the end `1` arrives at the crossing `2`, not `1`, and its bigon runs from the crossing
`1` to the crossing `0`, not from `0` to `1`.  A diagram with the finger code has it too, and the
homology of its complex is again a hat homology of the space, of dimension one. -/
theorem isHatHomology_hatHomology_mirror_fingerEdge {H₁ H₂ : Set Y} {w : Y}
    {a b : Fin 1 → Circle → Y} {edge' : Fin 3 × ZMod 4 → Fin 3 × ZMod 4}
    {P' : Finset (Fin 3 × ZMod 4)} (hD : Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b)
    (hc : IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w fingerEdge
      (fun _ => 0) fingerBase)
    (hedge' : ∀ p j, edge' (p, j) = ((fingerEdge (p, -j)).1, -(fingerEdge (p, -j)).2))
    (hP' : ∀ p j, (p, j) ∈ P' ↔ (p, -j - 1) ∈ fingerBase) :
    fingerEdge (0, 1) = (1, 1) ∧ edge' (0, 1) = (2, 3) ∧
      polygonCount fingerEdge fingerBase {0} {1} = 1 ∧
      polygonCount fingerEdge fingerBase {1} {0} = 0 ∧
      polygonCount edge' P' {1} {0} = 1 ∧ polygonCount edge' P' {0} {1} = 0 ∧
      IsHatHomology Y (hatHomology edge' (fun _ => (0 : Fin 1)) P') ∧
      Module.finrank (ZMod 2) (hatHomology edge' (fun _ => (0 : Fin 1)) P') = 1 := by
  have h := isHatHomology_hatHomology_mirror hD hc hasBigonSquareFaces_fingerEdge
    isAdmissibleCode_fingerEdge hedge' hP'
  obtain rfl : edge' = mirrorEdge fingerEdge := funext fun d => hedge' d.1 d.2
  obtain rfl : P' = mirrorBase fingerBase :=
    Finset.ext fun d => (hP' d.1 d.2).trans mem_mirrorBase.symm
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, h.2.2.2.2, ?_⟩
  rw [h.2.2.1, finrank_hatHomology_fingerEdge]

/-- Hat Heegaard Floer homology is finite-dimensional. -/
theorem IsHatHomology.finite (h : IsHatHomology Y V) : Module.Finite (ZMod 2) V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, -, -, -, -, ⟨f⟩⟩ := h
  have := finite_hatHomology edge circ P
  exact Module.Finite.equiv f.symm

/-- A space with hat Heegaard Floer homology is compact. -/
theorem IsHatHomology.compactSpace (h : IsHatHomology Y V) : CompactSpace Y := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, -⟩ := h
  exact h1.isHeegaardSplitting.compactSpace

/-- A space with hat Heegaard Floer homology is connected. -/
theorem IsHatHomology.connectedSpace (h : IsHatHomology Y V) : ConnectedSpace Y := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, -⟩ := h
  exact h1.isHeegaardSplitting.connectedSpace

/-- A space with hat Heegaard Floer homology is a three-manifold without boundary: every point
has a neighbourhood homeomorphic to an open subset of `ℝ³`. -/
theorem IsHatHomology.exists_chart (h : IsHatHomology Y V) (y : Y) :
    ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 3)), y ∈ e.source := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, h1, -⟩ := h
  exact h1.isHeegaardSplitting.exists_chart y

/-- The real line has no hat Heegaard Floer homology: it is not compact. -/
theorem not_isHatHomology_real : ¬ IsHatHomology ℝ V := fun h =>
  NoncompactSpace.noncompact_univ h.compactSpace.isCompact_univ

/-- No space has a hat Heegaard Floer homology of infinite dimension. -/
theorem not_isHatHomology_finsupp : ¬ IsHatHomology Y (ℕ →₀ ZMod 2) := fun h => by
  have := h.finite
  exact (Module.rank_lt_aleph0_iff.2 this).ne (by simp)

end Spaces

section Finger

variable {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}

/-- The finger diagram on the Clifford torus of the unit sphere of `ℂ × ℂ`, with angle
coordinates `θ` and `φ` on the torus: the lower circle is the graph `φ = f θ` and the upper
circle is the graph `θ = f φ` of one piecewise linear profile `f` that vanishes outside a short
interval. It is a Heegaard diagram of genus one of the three-sphere: each circle is the image of
a circle of the standard diagram under a homeomorphism of the sphere that keeps the two solid
tori. -/
theorem isHeegaardDiagram_finger
    (hα : ∀ i u, (α i u : ℂ × ℂ) =
      ((u : ℂ) / √2, exp (fingerShear ((u : ℂ) / √2) * I) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) =
      (exp (fingerShear ((u : ℂ) / √2) * I) / √2, (u : ℂ) / √2)) :
    Manifold3.IsHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      α β := by
  have hα₀ : ∀ i u, (fingerTwist.symm (α i u) : ℂ × ℂ) =
      ((u : ℂ) / √2, ((1 : Circle) : ℂ) / √2) := by
    intro i u
    rw [coe_fingerTwist_symm, hα]
    refine Prod.ext rfl ?_
    simp only
    rw [div_mul_eq_mul_div, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Circle.coe_one]
  have hβ₀ : ∀ j u, (fingerTwistUpper.symm (β j u) : ℂ × ℂ) =
      (((1 : Circle) : ℂ) / √2, (u : ℂ) / √2) := by
    intro j u
    rw [coe_fingerTwistUpper_symm, hβ]
    refine Prod.ext ?_ rfl
    simp only
    rw [div_mul_eq_mul_div, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, Circle.coe_one]
  obtain ⟨hs, ha, -⟩ := Manifold3.isHeegaardDiagram_iff.1
    (Manifold3.isHeegaardDiagram_clifford 1 1 hα₀ (β := fun j u => fingerTwistUpper.symm (β j u))
      hβ₀)
  obtain ⟨-, -, hb⟩ := Manifold3.isHeegaardDiagram_iff.1
    (Manifold3.isHeegaardDiagram_clifford 1 1 (α := fun i u => fingerTwist.symm (α i u)) hα₀
      hβ₀)
  have ha' := ha.image fingerTwist
  have hb' := hb.image fingerTwistUpper
  rw [image_setOf_norm_eq fingerTwist norm_fingerTwist fun x y => x ≤ y,
    image_setOf_norm_eq fingerTwist norm_fingerTwist fun x y => y ≤ x] at ha'
  rw [image_setOf_norm_eq fingerTwistUpper norm_fingerTwistUpper fun x y => x ≤ y,
    image_setOf_norm_eq fingerTwistUpper norm_fingerTwistUpper fun x y => y ≤ x] at hb'
  have e1 : (fun i => fingerTwist ∘ fun u => fingerTwist.symm (α i u)) = α :=
    funext fun i => funext fun u => fingerTwist.apply_symm_apply _
  have e2 : (fun j => fingerTwistUpper ∘ fun u => fingerTwistUpper.symm (β j u)) = β :=
    funext fun j => funext fun u => fingerTwistUpper.apply_symm_apply _
  rw [e1] at ha'
  rw [e2] at hb'
  exact Manifold3.isHeegaardDiagram_iff.2 ⟨hs, ha', hb'⟩

/-- The code of the finger diagram is the finger code: the two circles cross at three points,
and they cut the torus into two bigons and an octagon, which contains the basepoint. -/
theorem isCellCode_finger
    (hα : ∀ i u, (α i u : ℂ × ℂ) =
      ((u : ℂ) / √2, exp (fingerShear ((u : ℂ) / √2) * I) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) =
      (exp (fingerShear ((u : ℂ) / √2) * I) / √2, (u : ℂ) / √2)) :
    IsCellCode
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖})
      (Function.uncurry α) (Function.uncurry β) (cliffordPoint (Real.pi + Real.pi * I))
      fingerEdge (fun _ => 0) fingerBase := by
  have hC : ∀ z : ℂ, cliffordPoint z ∈ range (Function.uncurry α) ∪ range (Function.uncurry β) ↔
      ¬ FingerOff z.re z.im := by
    intro z
    rw [mem_union, cliffordPoint_mem_range_fingerLower hα,
      cliffordPoint_mem_range_fingerUpper hβ, FingerOff]
    tauto
  have hpt : ∀ y : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      y ∈ range (fun p : Fin 3 => cliffordPoint (fingerCenter p)) ↔
        y ∈ range (Function.uncurry α) ∧ y ∈ range (Function.uncurry β) := by
    intro y
    constructor
    · rintro ⟨p, rfl⟩
      rw [cliffordPoint_mem_range_fingerLower hα, cliffordPoint_mem_range_fingerUpper hβ]
      exact (onFinger_and_onFinger_iff_exists _).2 ⟨p, rfl⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ : ∃ z, cliffordPoint z = y := by
        obtain ⟨⟨i, u⟩, rfl⟩ := h1
        exact exists_cliffordPoint_eq_fingerLower hα i u
      rw [cliffordPoint_mem_range_fingerLower hα] at h1
      rw [cliffordPoint_mem_range_fingerUpper hβ] at h2
      exact (onFinger_and_onFinger_iff_exists z).1 ⟨h1, h2⟩
  have hw : cliffordPoint (Real.pi + Real.pi * I) ∈
      ({p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∩
        {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}) \
        (range (Function.uncurry α) ∪ range (Function.uncurry β)) :=
    ⟨cliffordPoint_mem _, fun h => (hC _).1 h (by simpa using fingerBig_pi_pi.fingerOff)⟩
  have hL := fingerBigon_region (f := fun z => z.re) (g := fun z => z.im)
    (Or.inl fun z => ⟨rfl, rfl⟩) hC
  have hU := fingerBigon_region (f := fun z => z.im) (g := fun z => z.re)
    (Or.inr fun z => ⟨rfl, rfl⟩) hC
  have hcL : ∀ d : Fin 3 × ZMod 4, d = (1, 3) ∨ d = (2, 2) →
      cornerSet (cliffordChartComp (fingerFrameHomeomorph d.1)) d.2 ⊆
        cliffordPoint '' {z : ℂ | FingerBigon z.re z.im} := by
    rintro d hd _ ⟨z, hz, rfl⟩
    exact ⟨fingerFrame d.1 z, (fingerBigon_fingerFrame hz.1 hz.2.1 hz.2.2).1 hd, rfl⟩
  have hcU : ∀ d : Fin 3 × ZMod 4, d = (0, 0) ∨ d = (1, 1) →
      cornerSet (cliffordChartComp (fingerFrameHomeomorph d.1)) d.2 ⊆
        cliffordPoint '' {z : ℂ | FingerBigon z.im z.re} := by
    rintro d hd _ ⟨z, hz, rfl⟩
    exact ⟨fingerFrame d.1 z, (fingerBigon_fingerFrame hz.1 hz.2.1 hz.2.2).2 hd, rfl⟩
  have hcases : ∀ d : Fin 3 × ZMod 4, d ∉ fingerBase →
      (d = (1, 3) ∨ d = (2, 2)) ∨ (d = (0, 0) ∨ d = (1, 1)) := by decide
  choose g hg using exists_isFrameArc
  refine ⟨fun p => cliffordPoint (fingerCenter p),
    fun p => cliffordChartComp (fingerFrameHomeomorph p),
    ⟨injective_cliffordPoint_fingerCenter, hpt⟩, fun p => ⟨?_, ?_⟩,
    fun p => ⟨cliffordChartComp_target fun z hz =>
      mem_ball_zero_iff.2 (norm_fingerFrame_lt p (mem_ball_zero_iff.1 hz)),
      congrArg cliffordPoint (fingerFrame_apply_zero p), fun z hz => ?_⟩,
    areCoherentlyOriented_fingerChart,
    fun d => ⟨(by decide : ∀ d : Fin 3 × ZMod 4, fingerEdge (fingerEdge d) = d) d,
      (by decide : ∀ d : Fin 3 × ZMod 4, fingerEdge d ≠ d) d,
      fun t s => cliffordPoint (g d t s),
      (continuous_cliffordPoint.comp (hg d).1).continuousOn, (hg d).2.1, (hg d).2.2.1,
      fun t ht => ?_, (hg d).2.2.2.2.1, (hg d).2.2.2.2.2.1,
      fun s hs => ⟨?_, ?_, fun t ht => ⟨cliffordPoint_mem _, fun h =>
        (hC _).1 h (((hg d).2.2.2.2.2.2 s hs).2.2 t ht)⟩⟩⟩,
    ⟨hw, fun d => ?_⟩, fun d hd => ?_, fun y hy hwy => ?_⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨p, rfl⟩).1
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · obtain ⟨⟨i, u⟩, hu⟩ := ((hpt _).1 ⟨p, rfl⟩).2
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨u, hu⟩
  · change (cliffordPoint (fingerFrame p z) ∈ range (Function.uncurry α) ↔ z.im = 0) ∧
      (cliffordPoint (fingerFrame p z) ∈ range (Function.uncurry β) ↔ z.re = 0)
    rw [cliffordPoint_mem_range_fingerLower hα, cliffordPoint_mem_range_fingerUpper hβ]
    exact onFinger_fingerFrame_iff p (mem_ball_zero_iff.1 hz)
  · have h := (hg d).2.2.2.1 t ht
    refine ⟨?_, fun h' => ?_⟩
    · rcases h.1 with h1 | h1
      · exact Or.inl ((cliffordPoint_mem_range_fingerLower hα _).2 h1)
      · exact Or.inr ((cliffordPoint_mem_range_fingerUpper hβ _).2 h1)
    · have h2 := (hpt _).1 h'
      rw [cliffordPoint_mem_range_fingerLower hα, cliffordPoint_mem_range_fingerUpper hβ] at h2
      exact h.2 h2
  · obtain ⟨z, hz, h⟩ := ((hg d).2.2.2.2.2.2 s hs).1
    exact ⟨z, hz, h⟩
  · obtain ⟨z, hz, h⟩ := ((hg d).2.2.2.2.2.2 s hs).2.1
    exact ⟨z, hz, h⟩
  · constructor
    · intro hd
      refine Subset.trans ?_
        (fingerBig_image_subset_connectedComponentIn hC cliffordPoint_pi_mem_fingerBig_image)
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨m, n, h⟩ := exists_fingerBig_fingerFrame hd hz.1 hz.2.1 hz.2.2
      exact ⟨⟨(fingerFrame d.1 z).re + m * (2 * Real.pi),
        (fingerFrame d.1 z).im + n * (2 * Real.pi)⟩, h, cliffordPoint_eq_of ⟨m, rfl⟩ ⟨n, rfl⟩⟩
    · intro h
      by_contra hd
      obtain ⟨z, hz⟩ := exists_norm_lt_one_and_quarter d.2.val
      have hy : cliffordPoint (fingerFrame d.1 z) ∈
          cornerSet (cliffordChartComp (fingerFrameHomeomorph d.1)) d.2 := ⟨z, hz, rfl⟩
      have hy' := connectedComponentIn_eq (h hy)
      have hww := mem_connectedComponentIn hw
      rw [hy'] at hww
      rcases hcases d hd with hd' | hd'
      · rw [hL.2.1 _ (hcL d hd' hy)] at hww
        exact hL.2.2.2 hww
      · rw [hU.2.1 _ (hcU d hd' hy)] at hww
        exact hU.2.2.2 hww
  · rcases hcases d hd with hd' | hd'
    · obtain ⟨y, hy⟩ := hL.1
      refine ⟨y, ?_, ?_⟩
      · change _ ⊆ connectedComponentIn _ y
        rw [hL.2.1 y hy]
        exact hcL d hd'
      · change Nonempty (↥(connectedComponentIn _ y) ≃ₜ _)
        rw [hL.2.1 y hy]
        exact hL.2.2.1
    · obtain ⟨y, hy⟩ := hU.1
      refine ⟨y, ?_, ?_⟩
      · change _ ⊆ connectedComponentIn _ y
        rw [hU.2.1 y hy]
        exact hcU d hd'
      · change Nonempty (↥(connectedComponentIn _ y) ≃ₜ _)
        rw [hU.2.1 y hy]
        exact hU.2.2.1
  · rcases mem_fingerBig_image_or_bigon hC hy with h | h | h
    · exact absurd (fingerBig_image_subset_connectedComponentIn hC h
        cliffordPoint_pi_mem_fingerBig_image) hwy
    · refine ⟨(1, 3), ?_⟩
      change _ ⊆ connectedComponentIn _ y
      rw [hL.2.1 y h]
      exact hcL (1, 3) (Or.inl rfl)
    · refine ⟨(0, 0), ?_⟩
      change _ ⊆ connectedComponentIn _ y
      rw [hU.2.1 y h]
      exact hcU (0, 0) (Or.inl rfl)

/-- The three-sphere has a Heegaard diagram of genus one whose code is the finger code, with
three crossing points, two bigons and an octagon around the basepoint. The differential of its
complex does not vanish: it carries the first crossing to the middle one, along one of the
bigons. The homology of the complex, of dimension one, is the hat Heegaard Floer homology of the
three-sphere. -/
theorem exists_isCellCode_fingerEdge :
    ∃ (H₁ H₂ : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (a b : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b ∧
        IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w fingerEdge
          (fun _ => 0) fingerBase ∧
        hatDifferential fingerEdge (fun _ => (0 : Fin 1)) fingerBase
          (Pi.single ⟨{0}, by decide⟩ 1) = Pi.single ⟨{1}, by decide⟩ 1 ∧
        Module.finrank (ZMod 2) (hatHomology fingerEdge (fun _ => (0 : Fin 1)) fingerBase) = 1 ∧
        IsHatHomology {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
          (hatHomology fingerEdge (fun _ => (0 : Fin 1)) fingerBase) := by
  have hmem : ∀ u v : ℂ, ‖u‖ = 1 → ‖v‖ = 1 → ((u / √2, v / √2) : ℂ × ℂ) ∈
      {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} := fun u v hu hv => by
    have hc2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    change ‖u / (√2 : ℝ)‖ ^ 2 + ‖v / (√2 : ℝ)‖ ^ 2 = 1
    rw [norm_div, norm_div, hu, hv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, hc2]
    norm_num
  have hD := isHeegaardDiagram_finger
    (α := fun _ u => ⟨_, hmem u (exp (fingerShear ((u : ℂ) / √2) * I)) (Circle.norm_coe u)
      (norm_exp_ofReal_mul_I _)⟩)
    (β := fun _ u => ⟨_, hmem (exp (fingerShear ((u : ℂ) / √2) * I)) u
      (norm_exp_ofReal_mul_I _) (Circle.norm_coe u)⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  have hc := isCellCode_finger
    (α := fun _ u => ⟨_, hmem u (exp (fingerShear ((u : ℂ) / √2) * I)) (Circle.norm_coe u)
      (norm_exp_ofReal_mul_I _)⟩)
    (β := fun _ u => ⟨_, hmem (exp (fingerShear ((u : ℂ) / √2) * I)) u
      (norm_exp_ofReal_mul_I _) (Circle.norm_coe u)⟩) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨_, _, _, _, _, hD, hc, hatDifferential_fingerEdge, finrank_hatHomology_fingerEdge,
    ⟨1, _, _, _, _, _, 3, fingerEdge, fun _ => 0, fingerBase, hD, hc,
      hasBigonSquareFaces_fingerEdge,
      isAdmissibleCode_fingerEdge, ⟨LinearEquiv.refl _ _⟩⟩⟩

/-- In the finger diagram of the three-sphere the place of the basepoint decides whether
Definition 3.1 of the source holds: whatever corners are taken for the region of the basepoint,
the finger code is nice exactly when the eight corners of the octagon are among them. The
diagram has its basepoint in the octagon, so that the relation reads the hat homology of the
three-sphere off it; with the basepoint in one of the two bigons the octagon would be a region
with eight corners away from the basepoint, and the relation would not use the diagram. -/
theorem exists_isCellCode_fingerEdge_hasBigonSquareFaces_iff :
    ∃ (H₁ H₂ : Set {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (a b : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1})
      (w : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}),
      Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b ∧
        IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w fingerEdge
          (fun _ => 0) fingerBase ∧
        (∀ P : Finset (Fin 3 × ZMod 4), HasBigonSquareFaces fingerEdge P ↔ fingerBase ⊆ P) ∧
        ¬ HasBigonSquareFaces fingerEdge {(0, 0), (1, 1)} ∧
        ¬ HasBigonSquareFaces fingerEdge {(1, 3), (2, 2)} ∧
        IsHatHomology {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} (ZMod 2) := by
  obtain ⟨H₁, H₂, a, b, w, hD, hc, -⟩ := exists_isCellCode_fingerEdge
  refine ⟨H₁, H₂, a, b, w, hD, hc, fun P => ⟨fun h d hd => ?_, fun h d hd => Or.inl ?_⟩,
    by decide, by decide, isHatHomology_of_isCellCode_fingerEdge hD hc⟩
  · by_contra hdP
    rcases h d hdP with h2 | h4
    · exact (by decide : ∀ d ∈ fingerBase, (faceOf fingerEdge d).card ≠ 2) d hd h2
    · exact (by decide : ∀ d ∈ fingerBase, (faceOf fingerEdge d).card ≠ 4) d hd h4
  · exact (by decide : ∀ d : Fin 3 × ZMod 4, d ∉ fingerBase → (faceOf fingerEdge d).card = 2) d
      fun hd' => hd (h hd')

end Finger

/-! ### Real projective three-space -/

section Projective

open scoped Real

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- The code of the projective space `L(2, 1)` is read off the standard Heegaard diagram of genus
one of real projective three-space, the quotient of the unit sphere of `ℝ⁴` by the antipodal
map. The Heegaard surface is the image of the Clifford torus, the lower circle is the image of
`u ↦ (-i u, 1) / √2` and the upper circle the image of `u ↦ (1, -i u) / √2`. The two circles
cross at two points and cut the torus into two squares; with the basepoint at the image of
`(i, i) / √2`, the corners of its region are `(0, 0)`, `(1, 1)`, `(0, 2)` and `(1, 3)`. -/
theorem isCellCode_projectiveCover :
    IsCellCode
      (Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
        Manifold3.projectiveCover (Manifold3.cliffordLower 1 (Circle.exp (-(π / 2)) * u)))
      (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
        Manifold3.projectiveCover (Manifold3.cliffordUpper 1 (Circle.exp (-(π / 2)) * u)))
      (Manifold3.projectiveCover
        (Manifold3.cliffordLower (Circle.exp (π / 2)) (Circle.exp (π / 2))))
      (lensEdge 2 1) (fun _ => 0) {(0, 0), (1, 1), (0, 2), (1, 3)} := by
  change IsCellCode projectiveTorus projectiveLower projectiveUpper
    (projectivePoint ⟨π / 2, π / 2⟩) _ _ _
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  choose c hct hcs using fun p : Fin 2 => exists_projectiveChart (projectiveCenter p)
  have hz0 : (⟨π / 2, π / 2⟩ : ℂ) ∈ angleSquare ((0 : ℤ) * π) :=
    ⟨⟨by change ((0 : ℤ) : ℝ) * π < π / 2; simp; linarith,
      by change π / 2 < ((0 : ℤ) : ℝ) * π + π; simp; linarith⟩,
      by change 0 < π / 2; linarith, by change π / 2 < π; linarith⟩
  have hw0 : projectivePoint ⟨π / 2, π / 2⟩ ∈ projectivePoint '' angleSquare 0 :=
    ⟨_, by simpa using hz0, rfl⟩
  have hw1 : projectivePoint ⟨3 * π / 2, π / 2⟩ ∈ projectivePoint '' angleSquare π :=
    ⟨_, ⟨⟨by change π < 3 * π / 2; linarith, by change 3 * π / 2 < π + π; linarith⟩,
      by change 0 < π / 2; linarith, by change π / 2 < π; linarith⟩, rfl⟩
  have hreg0 : ∀ y ∈ projectivePoint '' angleSquare 0,
      region projectiveTorus (range projectiveLower ∪ range projectiveUpper) y =
        projectivePoint '' angleSquare 0 := fun y hy => by
    have h := connectedComponentIn_projectivePoint_angleSquare (m := 0) (y := y)
      (by simpa using hy)
    simpa [region] using h
  have hreg1 : ∀ y ∈ projectivePoint '' angleSquare π,
      region projectiveTorus (range projectiveLower ∪ range projectiveUpper) y =
        projectivePoint '' angleSquare π := fun y hy => by
    have h := connectedComponentIn_projectivePoint_angleSquare (m := 1) (y := y)
      (by simpa using hy)
    simpa [region] using h
  have hdisj : ∀ y, y ∈ projectivePoint '' angleSquare 0 →
      y ∉ projectivePoint '' angleSquare π := by
    rintro _ ⟨z, hz, rfl⟩ h
    have h1 := projectivePoint_mem_image_angleSquare_zero_iff.1 ⟨z, hz, rfl⟩
    have h2 := projectivePoint_mem_image_angleSquare_pi_iff.1 h
    linarith
  have hcorner : ∀ d : Fin 2 × ZMod 4,
      (d ∈ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset (Fin 2 × ZMod 4)) →
        cornerSet (c d.1) d.2 ⊆ projectivePoint '' angleSquare 0) ∧
      (d ∉ ({(0, 0), (1, 1), (0, 2), (1, 3)} : Finset (Fin 2 × ZMod 4)) →
        cornerSet (c d.1) d.2 ⊆ projectivePoint '' angleSquare π) := by
    intro d
    constructor
    · rintro hd _ ⟨z, hz, rfl⟩
      beta_reduce
      rw [hcs d.1 z (mem_ball_zero_iff.2 hz.1)]
      exact (projectivePoint_center_add_mem_of_quarter hz.1 hz.2.1 hz.2.2).1 hd
    · rintro hd _ ⟨z, hz, rfl⟩
      beta_reduce
      rw [hcs d.1 z (mem_ball_zero_iff.2 hz.1)]
      exact (projectivePoint_center_add_mem_of_quarter hz.1 hz.2.1 hz.2.2).2 hd
  have hcne : ∀ d : Fin 2 × ZMod 4, (cornerSet (c d.1) d.2).Nonempty := fun d => by
    obtain ⟨z, hz, -⟩ := projectiveArc_zero d.1 d.2 (s := 1) ⟨one_pos, le_rfl⟩
    exact ⟨_, z, hz, rfl⟩
  have he1 : ∀ d : Fin 2 × ZMod 4, lensEdge 2 1 d = (d.1 + 1, d.2 + 2) := by decide
  have he2 : ∀ d : Fin 2 × ZMod 4, faceNext (lensEdge 2 1) d = (d.1 + 1, d.2 + 1) := by decide
  have hball : ∀ (r : ℝ) (n : ℕ), r ∈ Ioo (0 : ℝ) 1 → (r : ℂ) * I ^ n ∈ Metric.ball (0 : ℂ) 1 :=
    fun r n hr => by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, norm_I, one_pow, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
  refine ⟨fun p => projectivePoint (projectiveCenter p), c,
    ⟨injective_projectivePoint_projectiveCenter, mem_range_projectiveCenter_iff⟩,
    fun p => ?_, fun p => ⟨hct p, ?_, fun z hz => ?_⟩,
    areCoherentlyOriented_projectiveChart hcs,
    fun d => ⟨?_, ?_, fun t s => projectivePoint (projectiveArc d.1 d.2 t s),
      (continuous_projectivePoint.comp (continuous_projectiveArc d.1 d.2)).continuousOn, ?_, ?_,
      fun t ht => ?_, ⟨1 / 8, by norm_num, fun t ht => ?_⟩, ⟨1 / 8, by norm_num, fun t ht => ?_⟩,
      fun s hs => ⟨?_, ?_, fun t ht =>
        ⟨projectivePoint_mem _, projectiveArc_notMem_range d.1 d.2 ht hs⟩⟩⟩,
    ⟨⟨projectivePoint_mem _, projectivePoint_notMem_of_mem_angleSquare (m := 0) ?_⟩,
      fun d => ⟨fun hd => ?_, fun h => ?_⟩⟩,
    fun d hd => ⟨projectivePoint ⟨3 * π / 2, π / 2⟩, ?_, ?_⟩, fun y hy hwy => ?_⟩
  · have h := (mem_range_projectiveCenter_iff _).1 ⟨p, rfl⟩
    obtain ⟨⟨⟨i, u⟩, hu⟩, ⟨j, v⟩, hv⟩ := h
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨⟨u, hu⟩, v, hv⟩
  · rw [hcs p 0 (Metric.mem_ball_self one_pos), add_zero]
  · have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    rw [hcs p z hz]
    exact ⟨projectivePoint_center_add_mem_range_lower p
        (by linarith [Complex.abs_im_le_norm z]),
      projectivePoint_center_add_mem_range_upper p (by linarith [Complex.abs_re_le_norm z])⟩
  · exact (by decide : ∀ d : Fin 2 × ZMod 4, lensEdge 2 1 (lensEdge 2 1 d) = d) d
  · exact (by decide : ∀ d : Fin 2 × ZMod 4, lensEdge 2 1 d ≠ d) d
  · change projectivePoint (projectiveArc d.1 d.2 0 0) = _
    rw [projectiveArc_zero_zero]
  · change projectivePoint (projectiveArc d.1 d.2 1 0) = _
    rw [projectivePoint_projectiveArc_one_zero, he1]
  · have h := projectiveArc_mem_range d.1 d.2 ht
    exact ⟨h.1, fun h' => h.2 ((mem_range_projectiveCenter_iff _).1 h')⟩
  · obtain ⟨r, hr, he⟩ := projectiveArc_eq_of_lt d.1 d.2 ht
    refine ⟨r, hr, ?_⟩
    beta_reduce
    rw [hcs d.1 _ (hball r _ hr), he]
  · obtain ⟨r, hr, he⟩ := projectivePoint_projectiveArc_eq_of_gt d.1 d.2 ht
    refine ⟨r, hr, ?_⟩
    beta_reduce
    rw [he1, hcs _ _ (hball r _ hr), he]
  · obtain ⟨z, hz, he⟩ := projectiveArc_zero d.1 d.2 hs
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [hcs d.1 z (mem_ball_zero_iff.2 hz.1), he]
  · obtain ⟨z, hz, he⟩ := projectiveArc_one d.1 d.2 hs
    rw [he2]
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [hcs _ z (mem_ball_zero_iff.2 hz.1), he]
  · exact hz0
  · rw [hreg0 _ hw0]
    exact (hcorner d).1 hd
  · by_contra hd
    obtain ⟨y, hy⟩ := hcne d
    have h1 := h hy
    rw [hreg0 _ hw0] at h1
    exact hdisj y h1 ((hcorner d).2 hd hy)
  · rw [hreg1 _ hw1]
    exact (hcorner d).2 hd
  · rw [hreg1 _ hw1]
    exact nonempty_homeomorph_projectivePoint_angleSquare π
  · obtain ⟨z, -, rfl⟩ := exists_projectivePoint_eq hy.1
    rcases projectivePoint_mem_image_angleSquare_or hy.2 with h | h
    · rw [hreg0 _ h] at hwy
      exact absurd hw0 hwy
    · refine ⟨(0, 1), ?_⟩
      rw [hreg1 _ h]
      exact (hcorner (0, 1)).2 (by decide)

/-- Every code of the standard Heegaard diagram of genus one of real projective three-space has
exactly two crossings: the two circles meet in two points. -/
theorem eq_two_of_isCellCode_projectiveCover
    {w : Manifold3.SphereQuotient Quaternion.signSubgroup} {m : ℕ}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin 1}
    {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode
      (Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        Manifold3.projectiveCover '' {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2})
      (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
        Manifold3.projectiveCover (Manifold3.cliffordLower 1 (Circle.exp (-(π / 2)) * u)))
      (Function.uncurry fun (_ : Fin 1) (u : Circle) =>
        Manifold3.projectiveCover (Manifold3.cliffordUpper 1 (Circle.exp (-(π / 2)) * u)))
      w edge circ P) : m = 2 := by
  obtain ⟨pt, c, ⟨hinj, hpt⟩, -⟩ := h
  have hrange : range pt = range fun p : Fin 2 => projectivePoint (projectiveCenter p) := by
    ext y
    rw [hpt y]
    exact (mem_range_projectiveCenter_iff y).symm
  exact Fin.equiv_iff_eq.1 ⟨(Equiv.ofInjective pt hinj).trans ((Equiv.setCongr hrange).trans
    (Equiv.ofInjective _ injective_projectivePoint_projectiveCenter).symm)⟩

/-- A value read off a diagram of a space other than the three-sphere. Real projective
three-space, the quotient of the unit sphere of `ℝ⁴` by the antipodal map, has a Heegaard diagram
of genus one whose code is the code of the lens space `L(2, 1)`: two crossings, four arcs, and two
squares, one of which holds the basepoint. The complex of the code has two generators and its
homology has dimension two, so that the hat Heegaard Floer homology of real projective
three-space has dimension two. -/
theorem exists_isCellCode_lensEdge_two :
    ∃ (H₁ H₂ : Set (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (a b : Fin 1 → Circle → Manifold3.SphereQuotient Quaternion.signSubgroup)
      (w : Manifold3.SphereQuotient Quaternion.signSubgroup),
      Manifold3.IsHeegaardDiagram 1 H₁ H₂ a b ∧
        IsCellCode (H₁ ∩ H₂) (Function.uncurry a) (Function.uncurry b) w (lensEdge 2 1)
          (fun _ => 0) {(0, 0), (1, 1), (0, 2), (1, 3)} ∧
        HasBigonSquareFaces (lensEdge 2 1) {(0, 0), (1, 1), (0, 2), (1, 3)} ∧
        IsAdmissibleCode (lensEdge 2 1)
          {(0, 0), (1, 1), (0, 2), (1, 3)} ∧
        Fintype.card {x : Finset (Fin 2) // IsGenerator (fun _ => (0 : Fin 1)) x} = 2 ∧
        Module.finrank (ZMod 2)
          (hatHomology (lensEdge 2 1) (fun _ => (0 : Fin 1))
            {(0, 0), (1, 1), (0, 2), (1, 3)}) = 2 ∧
        IsHatHomology (Manifold3.SphereQuotient Quaternion.signSubgroup) (Fin 2 → ZMod 2) :=
  ⟨_, _, _, _, _, Manifold3.isHeegaardDiagram_projectiveCover, isCellCode_projectiveCover,
    by decide, isAdmissibleCode_lensEdge_two, by decide, finrank_hatHomology_lensEdge_two,
    isHatHomology_of_isCellCode_lensEdge_two Manifold3.isHeegaardDiagram_projectiveCover
      isCellCode_projectiveCover⟩

/-- Real projective three-space has hat Heegaard Floer homology of dimension two. -/
theorem isHatHomology_projectiveSpace :
    IsHatHomology (Manifold3.SphereQuotient Quaternion.signSubgroup) (Fin 2 → ZMod 2) :=
  isHatHomology_of_isCellCode_lensEdge_two Manifold3.isHeegaardDiagram_projectiveCover
    isCellCode_projectiveCover

end Projective

end HeegaardFloer
