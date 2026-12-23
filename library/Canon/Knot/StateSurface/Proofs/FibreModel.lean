/-
The corners of the faces and the two sides of the bands of a drawing of a state surface.
-/
import Canon.Knot.StateSurface.Proofs.Injective.Regions

/-!
# Corners and band sides of a drawing

In each quadrant of a box of a drawing a point of the plane marks the face at that corner, named
by the slot that has this face on its left.  A form on the points over a box vanishes on the band
and on no other point between the two arcs; its sign is the side of the band.

## Main definitions

* `SkeinStructure.StateSurface.Drawing.cornerPoint`: the marked points.
* `SkeinStructure.StateSurface.Drawing.bandForm`, `SkeinStructure.StateSurface.Drawing.bandDomain`.
* `SkeinStructure.StateSurface.Drawing.whiteFace`,
  `SkeinStructure.StateSurface.Drawing.IsUnder`: the faces of the plane off the surface, and the
  points below the plane off the surface which are under a marked point.

## Main results

* `SkeinStructure.StateSurface.Drawing.mem_band_iff_bandForm_eq_zero`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold
open Canon (planeHeightHomeomorph groundPoint groundPoint_planeHeightHomeomorph)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  (d : Drawing L F V) (c : Fin C.numCrossings)

/-- The model point of the corner between a slot and the next one: outside the band, in the
quadrant between the two arms, where slot `1` is along the first axis and slot `2` along the
second. -/
def cornerCoord : Fin 4 → ℝ × ℝ :=
  ![(3 / 4, -(3 / 4)), (3 / 4, 3 / 4), (-(3 / 4), 3 / 4), (-(3 / 4), -(3 / 4))]

/-- The marked point of the face on the left of a slot. -/
def cornerPoint (x : Fin C.numCrossings × Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  planeHeightHomeomorph (d.box x.1 (cornerCoord x.2), 0)

/-- The face of the plane off the surface at a point of the plane. -/
def whiteAt (F : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ × ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  connectedComponentIn ({p | p 2 = 0} \ F) (planeHeightHomeomorph (q, 0))

/-- The face of the plane off the surface on the left of a slot. -/
def whiteFace (x : Fin C.numCrossings × Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  whiteAt F (d.box x.1 (cornerCoord x.2))

/-- A point below the plane, off the surface, whose piece there reaches the marked point of the
face on the left of a slot. -/
def IsUnder (x : Fin C.numCrossings × Fin 4) (p : EuclideanSpace ℝ (Fin 3)) : Prop :=
  p ∈ {q | q 2 < 0} \ F ∧ d.cornerPoint x ∈ closure (connectedComponentIn ({q | q 2 < 0} \ F) p)

/-- The form of a band at a point over its box: negative on the side of the slots `1` and `2`. -/
def bandForm (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((d.coord c p).1 - (d.coord c p).2) * p 2 -
    ((d.coord c p).1 * d.hi c ((d.coord c p).1 - (d.coord c p).2) -
      (d.coord c p).2 * d.lo c ((d.coord c p).2 - (d.coord c p).1))

/-- The points over a box between the two edges of the band with the same first band coordinate. -/
def bandDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ d.aboveBox c ∧ |(d.coord c p).1 - (d.coord c p).2| < 1 ∧
    d.lo c ((d.coord c p).2 - (d.coord c p).1) < p 2 ∧
    p 2 < d.hi c ((d.coord c p).1 - (d.coord c p).2)}

variable {d c}

/-- The form of a band is continuous over its box. -/
theorem continuousAt_bandForm {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.aboveBox c) :
    ContinuousAt (d.bandForm c) p := by
  have hc := continuousAt_coord hp
  have ha : Continuous (d.hi c) := d.continuous_hi c
  have hb : Continuous (d.lo c) := d.continuous_lo c
  have h : ContinuousAt (fun r => (d.coord c r, r 2)) p :=
    hc.prodMk (by fun_prop)
  exact ContinuousAt.comp (g := fun u : (ℝ × ℝ) × ℝ => (u.1.1 - u.1.2) * u.2 -
    (u.1.1 * d.hi c (u.1.1 - u.1.2) - u.1.2 * d.lo c (u.1.2 - u.1.1))) (by fun_prop) h

/-- The domain of a band is open. -/
theorem isOpen_bandDomain : IsOpen (d.bandDomain c) := by
  refine isOpen_iff_mem_nhds.2 fun p ⟨hp, hs, h1, h2⟩ => ?_
  have hc := continuousAt_coord hp
  have hz : Continuous fun r : EuclideanSpace ℝ (Fin 3) => r 2 := by fun_prop
  filter_upwards [isOpen_aboveBox.mem_nhds hp,
    ((continuous_abs.comp (continuous_fst.sub continuous_snd)).continuousAt.comp hc).eventually
      (eventually_lt_nhds hs),
    (((d.continuous_lo c).comp (continuous_snd.sub continuous_fst)).continuousAt.comp hc
      ).eventually_lt hz.continuousAt h1,
    hz.continuousAt.eventually_lt
      (((d.continuous_hi c).comp (continuous_fst.sub continuous_snd)).continuousAt.comp hc) h2]
    with r h0 hs' ha hb
  exact ⟨h0, hs', ha, hb⟩

/-- In the domain of a band the band is the zero set of its form. -/
theorem mem_band_iff_bandForm_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ d.bandDomain c) :
    p ∈ d.band c ↔ d.bandForm c p = 0 := by
  obtain ⟨hab, hs, h1, h2⟩ := hp
  constructor
  · rintro ⟨⟨s, u⟩, ⟨hsI, huI⟩, rfl⟩
    have hco := coord_eq (bandBase_mem_square hsI huI)
      (groundPoint_bandPoint (d := d) (c := c) (s, u))
    rw [bandForm, hco, bandPoint_height]
    simp only [bandBase]
    rw [show (1 - u) * s - -(u * s) = s by ring, show -(u * s) - (1 - u) * s = -s by ring]
    ring
  · intro h
    have e := eq_lift_coord hab
    set x := (d.coord c p).1 with hx
    set y := (d.coord c p).2 with hy
    set hi := d.hi c (x - y) with hhi
    set lo := d.lo c (y - x) with hlo
    have hne : 0 < hi - lo := by linarith
    rw [bandForm, ← hx, ← hy, ← hhi, ← hlo] at h
    obtain ⟨s0, s1⟩ := abs_lt.1 hs
    have hu : (hi - p 2) / (hi - lo) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hne.le, by rw [div_le_one hne]; linarith⟩
    refine ⟨(x - y, (hi - p 2) / (hi - lo)), ⟨⟨s0.le, s1.le⟩, hu⟩, ?_⟩
    have hy' : y = -((hi - p 2) / (hi - lo) * (x - y)) := by
      field_simp
      linarith
    have hxy : bandBase (x - y) ((hi - p 2) / (hi - lo)) = d.coord c p := by
      refine Prod.ext ?_ hy'.symm
      show (1 - _) * (x - y) = x
      linarith [hy']
    rw [bandPoint, hxy, e]
    refine congrArg planeHeightHomeomorph (Prod.ext (by rw [← e]) ?_)
    show (1 - _) * d.hi c (x - y) + _ * d.lo c (-(x - y)) = _
    rw [neg_sub, ← hhi, ← hlo]
    simp only [(groundPoint_planeHeightHomeomorph _).2]
    field_simp
    ring

variable (d)

/-- The domain of a band misses the link. -/
theorem notMem_carrier_of_mem_bandDomain {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ d.bandDomain c) : p ∉ L.carrier := by
  obtain ⟨hab, -, h1, h2⟩ := hp
  intro hL
  rw [eq_lift_coord hab] at hL
  rcases (d.mem_carrier_iff c _ (openSquare_subset (coord_spec hab).1) _).1 hL with
    ⟨h0, hz⟩ | ⟨h0, hz⟩
  · rw [h0, sub_zero] at h2
    linarith
  · rw [h0, sub_zero] at h1
    linarith

end SkeinStructure.StateSurface.Drawing
