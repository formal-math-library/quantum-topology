/-
Pictures of planar arc diagrams in the disc.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Hyperbola
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.Underlying.Extension

/-!
# Pictures of planar arc diagrams

A planar arc diagram is a class of pictures up to planar isotopy. Here a picture consists of round
holes in the unit disc and of disjoint strands outside the holes. Curves in the disc are placed into
the holes, and surfaces in the cylinder over the disc are placed into the cylinders over the holes.
The strands run radially into the holes, and the curves and surfaces are continued along the rays,
so that no corners arise.

## Main definitions

* `RefinedNotions.markedPoint k`: the marked points of a circle.
* `RefinedNotions.ArcPicture ks p`: the pictures with `ks i` marked points on the hole `i` and with the
  marked points `p` on the unit circle.
* `RefinedNotions.PictureOf D p`: the pictures of the planar arc diagram `D`.
* `RefinedNotions.ArcPicture.curve`, `RefinedNotions.ArcPicture.surface`: curves and surfaces are placed
  into the holes.
* `RefinedNotions.crossingCurve`, `RefinedNotions.crossingSurface`: the smoothings of a crossing and the
  saddle between them.
-/

open Set Metric BarNatan CylinderCobordism Underlying
open scoped Topology

noncomputable section

namespace RefinedNotions

/-- The `k` **marked points of the unit circle**, counterclockwise from the base point `-1`.

See more: bar-natan-tangles-cobordisms p.23
Convention: of the placements that the source allows the one at equal distances, with the base point half way between the last point and the first. -/
def markedPoint (k : ℕ) (j : Fin k) : ℂ :=
  Complex.exp ((((2 * j + 1) / k - 1) * Real.pi : ℝ) * Complex.I)

/-- The rays from the circle of radius `2` outwards in the directions of the marked points. -/
def spokes (k : ℕ) : Set ℂ :=
  {w | ∃ j : Fin k, ∃ r : ℝ, 2 ≤ r ∧ w = r * markedPoint k j}

/-- A **picture of a planar arc diagram**: disjoint round holes in the closed unit disc, and
disjoint smooth strands outside the holes, each of which is closed or joins two marked points. There
are `ks i` marked points on the circle around the hole `i`, and the marked points on the unit circle
are those of the list `p`. Near a hole the strands are radial.

See more: bar-natan-tangles-cobordisms p.22
Convention: a picture without orientations, not up to isotopy; the output disc is the unit disc; the holes are round, with marked points at equal distances, counterclockwise from the base point, and with radial strands near them; a marked point at the base point of the unit circle comes last. -/
structure ArcPicture {d : ℕ} (ks : Fin d → ℕ) {k : ℕ} (p : Fin k → ℂ) where
  /-- The centre of each hole. -/
  center : Fin d → ℂ
  /-- The hole `i` has the radius `2 * ‖axis i‖`, and its base point lies in the direction
  `-axis i`. -/
  axis : Fin d → ℂ
  /-- The union of the strands. -/
  strands : Set ℂ
  /-- The marked points `p` are numbered counterclockwise from the base point `-1`. -/
  strictMono_arg : StrictMono fun j => (p j).arg
  /-- The holes are not points. -/
  axis_ne_zero : ∀ i, axis i ≠ 0
  /-- The holes lie in the open unit disc. -/
  closedBall_subset : ∀ i, closedBall (center i) (3 * ‖axis i‖) ⊆ ball 0 1
  /-- The holes are disjoint. -/
  disjoint : Pairwise fun i j =>
    Disjoint (closedBall (center i) (3 * ‖axis i‖)) (closedBall (center j) (3 * ‖axis j‖))
  /-- Near the hole `i` the strands are the rays to its marked points. -/
  mem_strands_iff : ∀ i w, ‖w‖ ≤ 3 → (center i + axis i * w ∈ strands ↔ w ∈ spokes (ks i))
  /-- The strands form a closed set. -/
  isClosed_strands : IsClosed strands
  /-- Outside the holes the strands are smooth curves, transverse to the unit circle. -/
  isNeatCurve : IsNeatCurve (strands \ ⋃ i, closedBall (center i) (2 * ‖axis i‖))
  /-- The strands meet the unit circle in its marked points. -/
  strands_inter_sphere : strands ∩ sphere 0 1 = range p

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The point of the plane with the coordinate `w` about the hole `i`. -/
def hole (i : Fin d) (w : ℂ) : ℂ :=
  P.center i + P.axis i * w

/-- The marked points of a picture. -/
def point : ArcEnd (Fin d) ks k → ℂ :=
  Sum.elim p fun x => P.hole x.1 (2 * markedPoint (ks x.1) x.2)

/-- The wiring diagram `D` is that of the picture: the marked points on the strand of `x` are `x`
and `D.pair x`, and `D.loops` is the number of the closed strands. -/
def IsPictureOf (D : ArcDiagram (Fin d) ks k) : Prop :=
  (∀ x y, P.point y ∈ connectedComponentIn P.strands (P.point x) ↔ y = x ∨ y = D.pair x) ∧
  {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K}.encard = D.loops

variable {P} in
theorem IsPictureOf.mem_iff {D : ArcDiagram (Fin d) ks k} (h : P.IsPictureOf D)
    (x y : ArcEnd (Fin d) ks k) :
    P.point y ∈ connectedComponentIn P.strands (P.point x) ↔ y = x ∨ y = D.pair x :=
  h.1 x y

variable {P} in
theorem IsPictureOf.encard_eq {D : ArcDiagram (Fin d) ks k} (h : P.IsPictureOf D) :
    {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K}.encard = D.loops :=
  h.2

/-- The disc without the holes and without the strands. -/
def field : Set ℂ :=
  closedBall 0 1 \ (P.strands ∪ ⋃ i, P.hole i '' ball 0 2)

/-- A point of a circle next to a marked point, after it on the unit circle and before it on a hole,
counterclockwise. -/
def nextTo (ε : ℝ) : ArcEnd (Fin d) ks k → ℂ :=
  Sum.elim (fun j => p j * Complex.exp (ε * Complex.I))
    fun x => P.hole x.1 (2 * markedPoint (ks x.1) x.2 * Complex.exp (-ε * Complex.I))

/-- The picture is described by the record `D`: its wiring diagram is that of `D`, the components
`C r` of the disc without the holes and the strands are the regions of `D`, in the places where `D`
says, and the closed strands `L l` lie between the regions that `D` names. -/
def Shows (D : PlanarArcCode (Fin d) ks k) : Prop :=
  P.IsPictureOf D.toArcDiagram ∧
  ∃ (C : Fin D.regions → Set ℂ) (L : Fin D.toArcDiagram.loops → Set ℂ),
    C.Injective ∧ range C = connectedComponentIn P.field '' P.field ∧
    L.Injective ∧
    range L = {K ∈ connectedComponentIn P.strands '' P.strands | ∀ x, P.point x ∉ K} ∧
    (∀ x, ∀ᶠ ε in 𝓝[>] 0, P.nextTo ε x ∈ C (D.region x)) ∧
    (∀ᶠ ε : ℝ in 𝓝[>] 0, -Complex.exp (ε * Complex.I) ∈ C (D.base none)) ∧
    (∀ i, P.hole i (-2) ∈ C (D.base (some i))) ∧
    ∀ l a, a ∈ D.sides l ↔ L l ⊆ closure (C a)

variable {P} in
/-- A record may be replaced by another record of the same planar arc diagram. -/
theorem Shows.of_iso {D D' : PlanarArcCode (Fin d) ks k} (hP : P.Shows D) (h : D.Iso D') :
    P.Shows D' := by
  have h0 := h.toArcDiagram_eq
  obtain ⟨eL, eR, -, hr, hb, hs⟩ := h
  obtain ⟨h1, C, L, hC, hC', hL, hL', h2, h3, h4, h5⟩ := hP
  refine ⟨h0 ▸ h1, C ∘ eR.symm, L ∘ eL.symm, hC.comp eR.symm.injective,
    (eR.symm.surjective.range_comp C).trans hC', hL.comp eL.symm.injective,
    (eL.symm.surjective.range_comp L).trans hL', fun x => ?_, ?_, fun i => ?_, fun l a => ?_⟩
  · simpa [hr] using h2 x
  · simpa [hb] using h3
  · simpa [hb] using h4 i
  · obtain ⟨l, rfl⟩ := eL.surjective l
    obtain ⟨a, rfl⟩ := eR.surjective a
    rw [hs, Sym2.mem_map]
    simpa using h5 l a

/-- The curve in the disc that arises if the curves `T i` are placed into the holes. -/
def curve (T : Fin d → Set ℂ) : Set ℂ :=
  P.strands ∪ ⋃ i, P.hole i '' (closedBall 0 2 ∩ shrink ⁻¹' T i)

/-- The surface in the cylinder that arises if the surfaces `C i` are placed into the cylinders over
the holes. Over the strands it is vertical. -/
def surface (C : Fin d → Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  P.strands ×ˢ Icc 0 1 ∪
    ⋃ i, Prod.map (P.hole i) id '' (closedBall 0 2 ×ˢ univ ∩ Prod.map shrink id ⁻¹' C i)

end ArcPicture

/-- The **pictures of the planar arc diagram** `D` with the marked points `p` on the unit circle.

See more: bar-natan-tangles-cobordisms p.22
Convention: a diagram is a class of pictures up to planar isotopy; these are the pictures themselves, and the arcs and the regions of a picture tell which diagram it shows. -/
structure PictureOf {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} (D : PlanarArcDiagram (Fin d) ks k)
    (p : Fin k → ℂ) extends ArcPicture ks p where
  /-- The picture is described by the records of `D`. -/
  shows : Quot.lift toArcPicture.Shows (fun _ _ h => propext ⟨(·.of_iso h), (·.of_iso h.symm)⟩) D

/-! ### Crossings -/

/-- The parameter of the hyperbola of a smoothing of a crossing. -/
def crossingParameter (oddOver b : Bool) : ℝ :=
  if oddOver = b then 1 / 2 else -1 / 2

/-- The curve of a smoothing of a crossing, a hyperbola through the four marked points. With a
positive parameter it joins the marked point `0` to `3`, and with a negative one to `1`. -/
def crossingCurve (oddOver b : Bool) : Set ℂ :=
  hyperbola (crossingParameter oddOver b)

/-- The surface between two smoothings of a crossing, with the smoothing `b` at the top and the
smoothing `b'` at the bottom. Between different smoothings it is a saddle. -/
def crossingSurface (oddOver b b' : Bool) : Set (ℂ × ℝ) :=
  saddleSurface fun t => AffineMap.lineMap (crossingParameter oddOver b')
    (crossingParameter oddOver b) (Real.smoothTransition (2 * t - 1 / 2))

end RefinedNotions
