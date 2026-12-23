/-
Tests of the definitions of graph claspers: the standard model, general properties, the empty
clasper, the standard strict tree clasper of degree one, a tree clasper with a leaf, the flat
Y-clasper, the hexagonal ring, a clasper with two components and the folded clasper.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.HexRingLines
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.ClaspLinking
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.YTree
import Canon.Lemmas.Clasper.SphereEdge
import Canon.Lemmas.Clasper.TreeCount
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.MoebiusLoop
import Canon.Lemmas.Clasper.TurnOver
import Canon.Lemmas.Clasper.YTreeCompare
import Canon.Lemmas.Clasper.TreeSurgery.Tame
import Canon.Lemmas.Clasper.AtlasTransport
import Canon.Lemmas.Clasper.SurgeryEquivalent
import Canon.Lemmas.Clasper.SurgeryPush
import Canon.Lemmas.Clasper.LinkSurgeryIndependence
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Tests for graph claspers

* The standard model: the slots, the pieces, the symmetries of the band, and the standard solid
  torus with its clasp and its Borromean crossings.
* General properties of graph claspers: the count of ends, the disjointness of the
  constituents, position with respect to the link, the associated framed link, and the count of
  a tree clasper: one edge less than constituents, and `n + 2` disk-leaves on `n` nodes if it is
  strict.
* Examples: the empty clasper, and a strict tree clasper of degree one for two lines in
  `ℝ × ℂ`, once with simple and once with trivial disk-leaves, and once for three lines, two of
  which cross the same disk-leaf; a second atlas of the same surface, in which the band is
  half-twisted; a disk-leaf joined to an annular leaf, which is an admissible tree clasper but
  not a strict one; the flat Y-clasper, a tree clasper with a node and three annular leaves,
  which is not admissible.
* The tubes of an atlas, with the framing and the sense of the clasps and of the Borromean
  rings.
* The framed link does not depend on the sides of the surface: the tubes of an atlas in which
  star charts are turned over are the same solid tori, with both coordinates reversed; the two
  atlases of the standard example, with and without a half twist in the band, give the same
  solid tori.
* The identity map does not realise surgery on a graph clasper with an edge.
* A surgery map carries a link to a link; strict tree claspers with at most one node are tame,
  for every system of solid tori; and two surgery maps through one system of solid tori differ
  by a diffeomorphism supported near the clasper, so that they give isotopic links.  Any two
  surgery maps, through whatever atlases and solid tori, carry a link to equivalent links, so
  that surgery on a tame clasper from a link has one result.  A tame clasper is tame inside every
  neighbourhood of its surface.
* Two more examples: the hexagonal ring, six nodes joined in a ring, each with a disk-leaf, a
  strict graph clasper with connected surface which is not a tree clasper, and a simple one for
  the six vertical lines through the centres of its disk-leaves; and the split pair, a simple
  graph clasper with two components of which only one has a disk-leaf, which is not admissible.
* The Y-tree, one node joined to three disk-leaves: a strict tree clasper with a node which is
  tame.
* A simple strict tree clasper for a link with two components in the 3-sphere, which is tame.
* The link type of the framed link: the two components of an edge form a Hopf link with linking
  number `-1`, the framing is that of the surface, and the components at a node are pairwise
  unlinked.
* The effect of surgery on an edge: the surgery map of the clasp, given by formulas, realises
  surgery on the edge between two disk-leaves and on the edge from a leaf to a disk-leaf, and
  clasps the two loops through the ends of the edge, whose linking number goes from `0` to `1`.
* The folded clasper: a node joined with itself by an edge whose band is half-twisted in every
  atlas, so that the node and the band form a Möbius band.

The strict tree clasper of degree one, `Clasper.edgeTree` with its case `Clasper.stdTree`, is
built in `Canon.Lemmas.Clasper.EdgeTree`, with the facts about the standard model that its atlas
needs.
-/

namespace Clasper

open scoped Manifold ContDiff

/-! ### The slots -/

/-- Slot `1` points in the direction `-1/2 + (√3/2) i`, at `120` degrees. -/
theorem slotDir_one : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have h : (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
  unfold slotDir
  rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

/-- Slot `2` points in the direction `-1/2 - (√3/2) i`, at `240` degrees. -/
theorem slotDir_two : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h : (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by push_cast; ring
  unfold slotDir
  rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, h, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · simp
    ring
  · simp

/-- The directions of the slots are third roots of unity. -/
theorem slotDir_pow_three (k : Fin 3) : slotDir k ^ 3 = 1 := by
  unfold slotDir
  rw [← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (((2 * Real.pi * ((k : ℕ) : ℝ) / 3 : ℝ) : ℂ) * Complex.I) =
      ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- The rotation to a slot and back. -/
theorem conj_slotDir_mul_slotDir (k : Fin 3) (ζ : ℂ) :
    (starRingEnd ℂ) (slotDir k) * (slotDir k * ζ) = ζ := by
  rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (slotDir k)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, norm_slotDir]
  simp

/-- The direction of the next slot is obtained by a turn of `120` degrees. -/
theorem slotDir_succ (k : Fin 3) : slotDir (k + 1) = slotDir k * slotDir 1 := by
  fin_cases k
  · simp [slotDir_zero]
  · unfold slotDir
    rw [← Complex.exp_add]
    congr 1
    simp
    ring
  · have h := slotDir_pow_three 1
    have h2 : slotDir 2 = slotDir 1 * slotDir 1 := by
      unfold slotDir
      rw [← Complex.exp_add]
      congr 1
      simp
      ring
    show slotDir 0 = slotDir 2 * slotDir 1
    rw [slotDir_zero, h2, ← h]
    ring

/-- The rotation to slot `1` turns the plane by `120` degrees and keeps the height. -/
theorem slotRot_one_apply : slotRot 1 (5, 2) = (5, ⟨-1, Real.sqrt 3⟩) := by
  rw [slotRot, slotDir_one]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp
  · simp

/-! ### The standard pieces -/

/-- The standard disc is cut off beyond the chord at slot `0`. -/
theorem notMem_stdDisc_of_two_lt {p : ℝ × ℂ} (h : 2 < p.2.re) : p ∉ stdDisc := by
  rintro ⟨-, -, h3⟩
  have := h3 0
  rw [slotDir_zero] at this
  simp at this
  linarith

/-- Opposite to slot `0` the standard disc reaches the distance `29/10` from the centre. -/
theorem neg_mem_stdDisc : ((0 : ℝ), (-(29 / 10) : ℂ)) ∈ stdDisc := by
  refine ⟨rfl, ?_, fun k => ?_⟩
  · show ‖(-(29 / 10) : ℂ)‖ ≤ 29 / 10
    rw [norm_neg]
    have : ((29 / 10 : ℝ) : ℂ) = 29 / 10 := by push_cast; ring
    rw [← this, Complex.norm_real]
    norm_num
  · show ((starRingEnd ℂ) (slotDir k) * (-(29 / 10) : ℂ)).re ≤ 2
    fin_cases k
    · simp [slotDir_zero]
      norm_num
    · simp [slotDir_one]
      norm_num
    · simp [slotDir_two]
      norm_num

/-- The standard disc lies within the distance `29/10` from the centre, in the plane of height
`0`. -/
theorem norm_le_of_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) : p.1 = 0 ∧ ‖p.2‖ ≤ 29 / 10 :=
  ⟨hp.1, hp.2.1⟩

/-- The standard annulus is the standard disc without the open disc of radius `1/2`: the point
`1/2` belongs to it and the point `1/4` does not. -/
theorem stdAnnulus_hole : ((0 : ℝ), (1 / 2 : ℂ)) ∈ stdAnnulus ∧
    ((0 : ℝ), (1 / 4 : ℂ)) ∉ stdAnnulus := by
  have e1 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  have e2 : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
  constructor
  · refine ⟨?_, ?_⟩
    · have := mem_stdDisc_of_real (r := 1 / 2) (by norm_num) (by norm_num)
      rwa [e1] at this
    · show 1 / 2 ≤ ‖(1 / 2 : ℂ)‖
      rw [← e1, Complex.norm_real]
      norm_num
  · rintro ⟨-, h⟩
    have h' : 1 / 2 ≤ ‖(1 / 4 : ℂ)‖ := h
    rw [← e2, Complex.norm_real] at h'
    norm_num at h'

/-- On the positive real axis the standard annulus reaches from its inner boundary circle, of
radius `1/2`, to the chord at slot `0`. -/
theorem real_mem_stdAnnulus_iff {r : ℝ} (h0 : 0 ≤ r) :
    ((0 : ℝ), (r : ℂ)) ∈ stdAnnulus ↔ 1 / 2 ≤ r ∧ r ≤ 2 := by
  constructor
  · rintro ⟨⟨-, -, h3⟩, h⟩
    have h' : 1 / 2 ≤ ‖(r : ℂ)‖ := h
    rw [Complex.norm_real, Real.norm_of_nonneg h0] at h'
    have h4 := h3 0
    rw [slotDir_zero] at h4
    simp at h4
    exact ⟨h', h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨mem_stdDisc_of_real h0 h2, ?_⟩
    show 1 / 2 ≤ ‖(r : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1

/-- The standard band is the rectangle with the corners `2 ± 21/10 i` and `16/5 ± 21/10 i`. -/
theorem mem_stdBand_iff (p : ℝ × ℂ) :
    p ∈ stdBand ↔ p.1 = 0 ∧ p.2.re ∈ Set.Icc (2 : ℝ) (16 / 5) ∧
      p.2.im ∈ Set.Icc (-(21 / 10) : ℝ) (21 / 10) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, ⟨h2, h3⟩, abs_le.1 h4⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    exact ⟨h1, h2, h3, abs_le.2 h4⟩

/-- The standard band lies in the box on which the charts at the two ends overlap. -/
theorem stdBand_subset_stdOverlap : stdBand ⊆ stdOverlap := by
  rintro p ⟨h1, h2, h3, h4⟩
  refine ⟨by rw [h1]; simp, by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩

/-- The standard band lies in the box around it. -/
theorem stdBand_subset_stdStrip : stdBand ⊆ stdStrip := by
  rintro p ⟨h1, h2, h3, h4⟩
  exact ⟨by rw [h1]; simp, by linarith, by linarith, lt_of_le_of_lt h4 (by norm_num)⟩

/-- The points of the standard band have distance at least `2` from the vertical axis. -/
theorem two_le_norm_of_mem_stdBand {p : ℝ × ℂ} (hp : p ∈ stdBand) : 2 ≤ ‖p.2‖ :=
  le_trans (le_trans hp.2.1 (le_abs_self _)) (Complex.abs_re_le_norm _)

/-- The standard disc lies in the chart domain of a node. -/
theorem stdDisc_subset_nodeDomain : stdDisc ⊆ nodeDomain := fun p hp =>
  Or.inl ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩

/-- The standard annulus lies in the chart domain of a leaf. -/
theorem stdAnnulus_subset_leafDomain : stdAnnulus ⊆ leafDomain := fun _ hp =>
  ⟨stdDisc_subset_diskLeafDomain hp.1, lt_of_lt_of_le (by norm_num) hp.2⟩

/-- The vertical axis, which runs through the hole of the standard annulus, does not meet the
chart domain of a leaf. -/
theorem axis_notMem_leafDomain (h : ℝ) : (h, (0 : ℂ)) ∉ leafDomain := by
  rintro ⟨-, h2⟩
  simp at h2
  linarith

/-- The standard band at the slot of a place lies in the chart domain of the constituent at
that place. -/
theorem slotRot_stdBand_subset_chartDomain {nl nd nn : ℕ}
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    slotRot (endSlot x) '' stdBand ⊆ chartDomain (endConstituent x) := by
  rintro _ ⟨p, hp, rfl⟩
  rcases x with l | d | ⟨v, k⟩
  · show slotRot 0 p ∈ leafDomain
    rw [slotRot_zero]
    exact ⟨Or.inr (stdBand_subset_stdStrip hp),
      lt_of_lt_of_le (by norm_num) (two_le_norm_of_mem_stdBand hp)⟩
  · show slotRot 0 p ∈ diskLeafDomain
    rw [slotRot_zero]
    exact Or.inr (stdBand_subset_stdStrip hp)
  · show slotRot k p ∈ nodeDomain
    exact Or.inr (Set.mem_iUnion.2 ⟨k, Set.mem_image_of_mem _ (stdBand_subset_stdStrip hp)⟩)

/-! ### The symmetries of the band -/

/-- The half turn about the horizontal axis across the band. -/
theorem stdFlip_true (p : ℝ × ℂ) :
    stdFlip true p = (-p.1, 26 / 5 - (starRingEnd ℂ) p.2) := by
  simp [stdFlip]

/-- The half turn about the horizontal axis across the band reverses the height and keeps the
coordinate across the band. -/
theorem stdFlip_true_apply : stdFlip true (1 / 2, ⟨2, 1⟩) = (-(1 / 2), ⟨16 / 5, 1⟩) := by
  refine Prod.ext (by simp [stdFlip]) (Complex.ext ?_ ?_)
  · simp [stdFlip]
    norm_num
  · simp [stdFlip]

/-- Both symmetries of the band reverse the coordinate along the band about its middle
`13/5`. -/
theorem stdFlip_snd_re (b : Bool) (q : ℝ × ℂ) : (stdFlip b q).2.re = 26 / 5 - q.2.re := by
  cases b <;> simp [stdFlip]

/-- The symmetries of the band preserve the box on which the charts overlap. -/
theorem stdFlip_mem_stdOverlap (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    stdFlip b p ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  cases b
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4

/-- The half turn of the standard model about the axis of slot `0` maps the standard disc into
itself. -/
theorem conj_mem_stdDisc {p : ℝ × ℂ} (hp : p ∈ stdDisc) :
    (-p.1, (starRingEnd ℂ) p.2) ∈ stdDisc := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simp [h1], by simpa using h2, fun k => ?_⟩
  have e0 := h3 0
  have e1 := h3 1
  have e2 := h3 2
  rw [slotDir_zero] at e0
  rw [slotDir_one] at e1
  rw [slotDir_two] at e2
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, map_one, Complex.one_re,
    Complex.one_im] at e0 e1 e2
  fin_cases k
  · simp only [Fin.zero_eta, slotDir_zero, map_one, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.one_re, Complex.one_im]
    linarith
  · simp only [Fin.mk_one, slotDir_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  · simp only [Fin.reduceFinMk, slotDir_two, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith

/-- The two symmetries of the band carry the standard disc onto the same disc at the other end
of the band. -/
theorem stdFlip_true_image_stdDisc : stdFlip true '' stdDisc = stdFlip false '' stdDisc := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, conj_mem_stdDisc hp, by simp [stdFlip]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, conj_mem_stdDisc hp, by simp [stdFlip]⟩

/-- A point of the chart domain of a disk-leaf whose image under the half turn about the axis
across the band lies in that domain as well lies in the box around the band. -/
theorem mem_stdOverlap_of_stdFlip_true_mem {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain)
    (hp' : stdFlip true p ∈ diskLeafDomain) : p ∈ stdOverlap := by
  rw [stdFlip_true] at hp'
  have hre : (26 / 5 - (starRingEnd ℂ) p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
  have him : (26 / 5 - (starRingEnd ℂ) p.2 : ℂ).im = p.2.im := by simp
  have hn := Complex.sq_norm p.2
  rw [Complex.normSq_apply] at hn
  have hn' := Complex.sq_norm (26 / 5 - (starRingEnd ℂ) p.2)
  rw [Complex.normSq_apply, hre, him] at hn'
  have h0 := norm_nonneg p.2
  have h0' := norm_nonneg (26 / 5 - (starRingEnd ℂ) p.2 : ℂ)
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rcases hp' with ⟨-, h2'⟩ | ⟨-, h2', h3', h4'⟩
    · have e1 : p.2.re < 3 := lt_of_le_of_lt (Complex.re_le_norm _) h2
      have e2 : 26 / 5 - p.2.re < 3 := by
        have := Complex.re_le_norm (26 / 5 - (starRingEnd ℂ) p.2 : ℂ)
        rw [hre] at this
        linarith
      refine ⟨h1, by linarith, by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> nlinarith
    · simp only [hre, him] at h2' h3' h4'
      have e1 : p.2.re < 3 := lt_of_le_of_lt (Complex.re_le_norm _) h2
      exact ⟨h1, by linarith, by linarith, h4'⟩
  · rcases hp' with ⟨-, h2'⟩ | ⟨-, h2', h3', h4'⟩
    · have e2 : 26 / 5 - p.2.re < 3 := by
        have := Complex.re_le_norm (26 / 5 - (starRingEnd ℂ) p.2 : ℂ)
        rw [hre] at this
        linarith
      exact ⟨h1, by linarith, h3, h4⟩
    · simp only [hre, him] at h2' h3' h4'
      exact ⟨h1, by linarith, h3, h4⟩

/-! ### The standard solid torus -/

/-- The coordinates of a point of the standard solid torus. -/
theorem stdTube_apply (t : ℝ) (w : ℂ) :
    stdTube (t, w) = (-(Real.sin (3 * t) / 4) - w.im / 20,
      ⟨1 + (2 + w.re / 20) * Real.cos t, (2 + w.re / 20) * Real.sin t⟩) := by
  unfold stdTube
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im]

/-- The core of the standard solid torus: a circle of radius `2` about the point `1` whose
height is `-sin (3t) / 4`. -/
theorem stdTube_core (t : ℝ) :
    stdTube (t, 0) = (-(Real.sin (3 * t) / 4), ⟨1 + 2 * Real.cos t, 2 * Real.sin t⟩) := by
  rw [stdTube_apply]
  simp

/-- The core starts at the point `3`, at height `0`. -/
theorem stdTube_zero : stdTube (0, 0) = (0, 3) := by
  rw [stdTube_core]
  refine Prod.ext (by simp) (Complex.ext ?_ ?_)
  · simp
    norm_num
  · simp

/-- The real direction of the disc coordinate points outwards along the radius, by `1/20`. -/
theorem stdTube_zero_one : stdTube (0, 1) = (0, 61 / 20) := by
  rw [stdTube_apply]
  refine Prod.ext (by simp) (Complex.ext ?_ ?_)
  · simp
    norm_num
  · simp

/-- The imaginary direction of the disc coordinate points downwards, by `1/20`. -/
theorem stdTube_zero_I : stdTube (0, Complex.I) = (-(1 / 20), 3) := by
  rw [stdTube_apply]
  refine Prod.ext (by simp) (Complex.ext ?_ ?_)
  · simp
    norm_num
  · simp

/-- The framing.  The parallel `t ↦ stdTube (t, 1)` of the core of the standard solid torus runs
beside the core at the same height, on the same ray from the centre `1` of the circle, farther
from it by the factor `41/40`: it is the core pushed off along the standard surface. -/
theorem stdTube_parallel (t : ℝ) :
    (stdTube (t, 1)).1 = (stdTube (t, 0)).1 ∧
      (stdTube (t, 1)).2 - 1 = (41 / 40 : ℝ) • ((stdTube (t, 0)).2 - 1) := by
  rw [stdTube_apply, stdTube_apply]
  refine ⟨by simp, Complex.ext ?_ ?_⟩
  · simp
    ring
  · simp
    ring

/-- The parallel of the core of the standard solid torus never passes over or under the core:
the core lies over the circle of radius `2` about the point `1` and the parallel over the circle
of radius `41/20`.  So the framing is that of the standard surface, without any twist. -/
theorem stdTube_parallel_norm (t : ℝ) :
    ‖(stdTube (t, 0)).2 - 1‖ = 2 ∧ ‖(stdTube (t, 1)).2 - 1‖ = 41 / 20 := by
  have h : ∀ ρ : ℝ, 0 ≤ ρ → ‖(⟨1 + ρ * Real.cos t, ρ * Real.sin t⟩ : ℂ) - 1‖ = ρ := by
    intro ρ hρ
    have h1 : ‖(⟨1 + ρ * Real.cos t, ρ * Real.sin t⟩ : ℂ) - 1‖ ^ 2 = ρ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith [Real.sin_sq_add_cos_sq t]
    exact (sq_eq_sq₀ (norm_nonneg _) hρ).1 h1
  rw [stdTube_apply, stdTube_apply]
  constructor
  · have := h 2 (by norm_num)
    simpa using this
  · have := h (41 / 20) (by norm_num)
    convert this using 4 <;> simp <;> norm_num

/-- The standard solid torus is closed up: its parametrisation has period `2π` in the first
variable. -/
theorem stdTube_periodic (t : ℝ) (w : ℂ) : stdTube (t + 2 * Real.pi, w) = stdTube (t, w) := by
  unfold stdTube
  have h1 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have h2 : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [h1, h2]

/-- The parametrisation of the standard solid torus takes the same value when its first variable
changes by a multiple of `2π`. -/
theorem stdTube_add_int_mul_two_pi (t : ℝ) (m : ℤ) (w : ℂ) :
    stdTube (t + m * (2 * Real.pi), w) = stdTube (t, w) := by
  unfold stdTube
  have h1 : Real.sin (3 * (t + m * (2 * Real.pi))) = Real.sin (3 * t) := by
    have : 3 * (t + m * (2 * Real.pi)) = 3 * t + ((3 * m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have h2 : Complex.exp (((t + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩
  simp only [h1, h2]

/-- On its way out along the band the core passes the point `13/5 - 6/5 i` at the height
`117/500`. -/
theorem stdTube_clasp_out {t : ℝ} (hc : Real.cos t = 4 / 5) (hs : Real.sin t = -3 / 5) :
    stdTube (t, 0) = (117 / 500, ⟨13 / 5, -6 / 5⟩) := by
  rw [stdTube_core, Real.sin_three_mul, hc, hs]
  refine Prod.ext (by norm_num) (Complex.ext (by norm_num) (by norm_num))

/-- On its way back the core passes the point `13/5 + 6/5 i` at the height `-117/500`. -/
theorem stdTube_clasp_back {t : ℝ} (hc : Real.cos t = 4 / 5) (hs : Real.sin t = 3 / 5) :
    stdTube (t, 0) = (-117 / 500, ⟨13 / 5, 6 / 5⟩) := by
  rw [stdTube_core, Real.sin_three_mul, hc, hs]
  refine Prod.ext (by norm_num) (Complex.ext (by norm_num) (by norm_num))

/-- The clasp.  The core of the other end of an edge, seen through either symmetry of the band,
passes over the same two points of the plane as the core of this end, namely `13/5 ∓ 6/5 i`, at
the opposite heights: at the first point this core is above (height `117/500` against
`-117/500`), at the second one it is below.  So the two cores are clasped. -/
theorem stdFlip_stdTube_clasp (b : Bool) {t : ℝ} (hc : Real.cos t = 4 / 5)
    (hs : Real.sin t = 3 / 5) :
    stdFlip b (stdTube (if b then -t else t, 0)) = (-117 / 500, ⟨13 / 5, -6 / 5⟩) ∧
      stdFlip b (stdTube (if b then t else -t, 0)) = (117 / 500, ⟨13 / 5, 6 / 5⟩) := by
  have hc' : Real.cos (-t) = 4 / 5 := by rw [Real.cos_neg, hc]
  have hs' : Real.sin (-t) = -3 / 5 := by rw [Real.sin_neg, hs]; ring
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [stdTube_clasp_back hc hs, stdTube_clasp_out hc' hs', stdFlip_false, stdFlip_false]
    constructor
    · refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp <;> norm_num
    · refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp <;> norm_num
  · simp only [if_true]
    rw [stdTube_clasp_back hc hs, stdTube_clasp_out hc' hs']
    constructor
    · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [stdFlip] <;> norm_num
    · refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [stdFlip] <;> norm_num

/-- The tubes of the atlas with the half twist are those of the atlas without it: the standard
solid torus seen through one symmetry of the band is the standard solid torus seen through the
other one, with both of its coordinates reversed. -/
theorem stdFlip_true_stdTube (t : ℝ) (w : ℂ) :
    stdFlip true (stdTube (t, w)) = stdFlip false (stdTube (-t, (starRingEnd ℂ) w)) := by
  rw [stdTube_apply, stdTube_apply, stdFlip_true, stdFlip_false]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [mul_neg, Real.sin_neg]
    ring
  · simp
  · simp

/-- The Borromean rings.  At a crossing of the cores at the slots `k` and `k + 1` of a node,
that is where the two cores pass over the same point of the plane, the core at the slot `k` is
above. -/
theorem slotRot_core_above (k : Fin 3) {t s : ℝ}
    (h : (slotRot k (stdTube (t, 0))).2 = (slotRot (k + 1) (stdTube (s, 0))).2) :
    (slotRot (k + 1) (stdTube (s, 0))).1 < (slotRot k (stdTube (t, 0))).1 := by
  simp only [slotRot, stdTube_core] at h ⊢
  rw [slotDir_succ, mul_assoc] at h
  have h' := mul_left_cancel₀ (Complex.exp_ne_zero _ : slotDir k ≠ 0) h
  rw [slotDir_one] at h'
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp only [Complex.mul_re, Complex.mul_im] at hre him
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sin_three_mul, Real.sin_three_mul]
  set c := Real.cos t
  set σ := Real.sin t
  set c' := Real.cos s
  set σ' := Real.sin s
  set r := Real.sqrt 3
  have e1 : σ ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have e2 : σ' ^ 2 + c' ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  have hn : (1 + 2 * c) ^ 2 + (2 * σ) ^ 2 = (1 + 2 * c') ^ 2 + (2 * σ') ^ 2 := by
    rw [hre, him]
    linear_combination ((1 + 2 * c') ^ 2 + (2 * σ') ^ 2) / 4 * h3
  have hc : c = c' := by nlinarith
  rw [← hc] at hre him
  have hσ' : σ' = -(r / 2 * (1 + 2 * c)) := by
    have : r * (1 + 2 * c) = r * (-1 / 2 * (1 + 2 * c) - r / 2 * (2 * σ')) := by rw [← hre]
    nlinarith
  have hσ : σ = r / 2 * (1 + 2 * c) := by
    rw [hσ'] at him
    linarith
  have hq : 16 * c ^ 2 + 12 * c - 1 = 0 := by
    have : σ ^ 2 = 3 / 4 * (1 + 2 * c) ^ 2 := by
      rw [hσ]
      linear_combination (1 + 2 * c) ^ 2 / 4 * h3
    nlinarith
  have hc1 : c < 1 / 2 := by nlinarith
  have hc2 : (1 + 2 * c) ^ 2 > 0 := by
    apply sq_pos_of_ne_zero
    intro h0
    have : c = -1 / 2 := by linarith
    rw [this] at hq
    norm_num at hq
  have hss : σ' = -σ := by rw [hσ', hσ]
  rw [hss]
  have hkey : 0 < σ * (1 - 4 * c ^ 2) := by
    have : σ * (1 - 4 * c ^ 2) = r / 2 * ((1 + 2 * c) ^ 2 * (1 - 2 * c)) := by rw [hσ]; ring
    rw [this]
    have : 0 < (1 + 2 * c) ^ 2 * (1 - 2 * c) := mul_pos hc2 (by linarith)
    positivity
  have h5 : σ ^ 3 = σ * (1 - c ^ 2) := by
    have : σ ^ 2 = 1 - c ^ 2 := by linarith
    rw [← this]
    ring
  have h6 : (-σ) ^ 3 = -(σ * (1 - c ^ 2)) := by rw [neg_pow, h5]; ring
  rw [h5, h6]
  linarith

/-- The standard solid torus `‖w‖ ≤ 1` lies in the chart domain of a leaf, at distance more than
`1/2` from the vertical axis; so it runs around the hole of a leaf and around the points in
which a disk-leaf meets the link. -/
theorem stdTube_mem_leafDomain (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    stdTube (t, w) ∈ leafDomain ∧ 1 / 2 < ‖(stdTube (t, w)).2‖ := by
  rw [stdTube_apply]
  have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 1 := (Complex.abs_im_le_norm w).trans hw
  rw [abs_le] at hre him
  set ρ : ℝ := 2 + w.re / 20 with hρ
  have hρ1 : 39 / 20 ≤ ρ := by rw [hρ]; linarith
  have hρ2 : ρ ≤ 41 / 20 := by rw [hρ]; linarith
  set c := Real.cos t
  set s := Real.sin t
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hs3 := Real.sin_le_one (3 * t)
  have hs3' := Real.neg_one_le_sin (3 * t)
  have hc1 : c ≤ 1 := Real.cos_le_one t
  have hc2 : -1 ≤ c := Real.neg_one_le_cos t
  have hs1 : s ≤ 1 := Real.sin_le_one t
  have hs2 : -1 ≤ s := Real.neg_one_le_sin t
  set ζ : ℂ := ⟨1 + ρ * c, ρ * s⟩ with hζ
  have hn : ‖ζ‖ ^ 2 = 1 + 2 * ρ * c + ρ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hζ]
    nlinarith
  have h0 := norm_nonneg ζ
  have hh : |(-(Real.sin (3 * t) / 4) - w.im / 20)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hlow : 1 / 2 < ‖ζ‖ := by
    by_contra hcon
    have : ‖ζ‖ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  refine ⟨⟨?_, by linarith⟩, hlow⟩
  by_cases hpos : 0 < 1 + ρ * c
  · right
    refine ⟨hh, hpos, ?_, ?_⟩
    · show 1 + ρ * c < 7 / 2
      nlinarith
    · show |ρ * s| < 11 / 5
      rw [abs_lt]
      constructor <;> nlinarith
  · left
    refine ⟨hh, ?_⟩
    show ‖ζ‖ < 3
    have : ‖ζ‖ ^ 2 < 9 := by nlinarith
    nlinarith

/-- The rotation to a slot maps the chart domain of a disk-leaf into the chart domain of a
node. -/
theorem slotRot_mem_nodeDomain (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain) :
    slotRot k p ∈ nodeDomain := by
  rcases hp with ⟨h1, h2⟩ | h
  · left
    refine ⟨h1, ?_⟩
    show ‖slotDir k * p.2‖ < 3
    rw [norm_mul, norm_slotDir, one_mul]
    exact h2
  · right
    exact Set.mem_iUnion.2 ⟨k, Set.mem_image_of_mem _ h⟩

/-- The standard solid torus at the slot of a place lies in the chart domain of the constituent
at that place. -/
theorem slotRot_stdTube_mem_chartDomain {nl nd nn : ℕ} (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)
    (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    slotRot (endSlot x) (stdTube (t, w)) ∈ chartDomain (endConstituent x) := by
  rcases x with l | d | ⟨v, k⟩
  · show slotRot 0 _ ∈ leafDomain
    rw [slotRot_zero]
    exact (stdTube_mem_leafDomain t hw).1
  · show slotRot 0 _ ∈ diskLeafDomain
    rw [slotRot_zero]
    exact (stdTube_mem_leafDomain t hw).1.1
  · show slotRot k _ ∈ nodeDomain
    exact slotRot_mem_nodeDomain k (stdTube_mem_leafDomain t hw).1.1

/-! ### General properties of graph claspers -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- In an atlas of star charts, two points of standard discs have the same image only if they
are the same point of the same chart: the charts overlap only over the bands, beyond the chords
of the standard discs. -/
theorem IsAtlas.eq_of_mem_stdDisc {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (hA : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {p p' : ℝ × ℂ} (hp : p ∈ chartDomain c) (hp' : p' ∈ chartDomain c') (hd : p ∈ stdDisc)
    (hd' : p' ∈ stdDisc) (h : χ c p = χ c' p') : c = c' ∧ p = p' := by
  obtain ⟨-, -, -, -, -, -, hglue, -⟩ := hA
  rcases (hglue c c' p p' hp hp').1 h with h | ⟨x, y, -, -, -, -, q, -, rfl, rfl⟩
  · exact h
  · have h1 := hd.2.2 (endSlot x)
    have h2 := hd'.2.2 (endSlot y)
    simp only [slotRot, conj_slotDir_mul_slotDir, stdFlip_snd_re] at h1 h2
    linarith

namespace GraphClasper

/-- The ends of the edges are as many as the places at the constituents: one at each leaf and
at each disk-leaf, three at each node. -/
theorem two_mul_numEdges (G : GraphClasper o γ) :
    2 * G.numEdges = G.numLeaves + G.numDiskLeaves + 3 * G.numNodes := by
  obtain ⟨ends, -, -, -⟩ := G.exists_atlas'
  have h := Fintype.card_congr ends
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- There is no graph clasper that consists of a single leaf: a leaf needs an edge, and an edge
has two ends. -/
theorem not_single_leaf (G : GraphClasper o γ) :
    ¬ (G.numLeaves = 1 ∧ G.numDiskLeaves = 0 ∧ G.numNodes = 0) := by
  rintro ⟨h1, h2, h3⟩
  have := G.two_mul_numEdges
  omega

/-- A graph clasper with at least one edge lives in a manifold of dimension three. -/
theorem finrank_eq_three (G : GraphClasper o γ) (hG : 0 < G.numEdges) :
    Module.finrank ℝ E = 3 := by
  obtain ⟨ends, twist, χ, -, hint, hl, hd, hn, he, -⟩ := G.exists_atlas'
  have hmem := slotRot_stdBand_subset_chartDomain (ends.symm (⟨0, hG⟩, false))
    (Set.mem_image_of_mem _ two_mem_stdBand)
  obtain ⟨A, -, -⟩ := (hint _ _ hmem).2
  exact A.finrank_eq.symm.trans Manifold3.finrank_real_prod_complex

/-- The underlying surface of a graph clasper lies in the interior of the manifold. -/
theorem carrier_subset_interior (G : GraphClasper o γ) : G.carrier ⊆ I.interior M := by
  obtain ⟨ends, twist, χ, -, hint, hl, hd, hn, he, -⟩ := G.exists_atlas'
  rintro x (((hx | hx) | hx) | hx)
  · obtain ⟨l, hx⟩ := Set.mem_iUnion.1 hx
    rw [hl] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint (Sum.inl l) p (stdAnnulus_subset_leafDomain hp)).1
  · obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
    rw [hd] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint (Sum.inr (Sum.inl d)) p (stdDisc_subset_diskLeafDomain hp)).1
  · obtain ⟨v, hx⟩ := Set.mem_iUnion.1 hx
    rw [hn] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint (Sum.inr (Sum.inr v)) p (stdDisc_subset_nodeDomain hp)).1
  · obtain ⟨e, hx⟩ := Set.mem_iUnion.1 hx
    have h := he (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h
    rw [h] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact (hint _ p (slotRot_stdBand_subset_chartDomain _ hp)).1

/-- Different constituents of a graph clasper are disjoint. -/
theorem disjoint_constituents (G : GraphClasper o γ) :
    (∀ l l', l ≠ l' → Disjoint (G.leaf l) (G.leaf l')) ∧
    (∀ d d', d ≠ d' → Disjoint (G.diskLeaf d) (G.diskLeaf d')) ∧
    (∀ v v', v ≠ v' → Disjoint (G.node v) (G.node v')) ∧
    (∀ l d, Disjoint (G.leaf l) (G.diskLeaf d)) ∧
    (∀ l v, Disjoint (G.leaf l) (G.node v)) ∧
    ∀ d v, Disjoint (G.diskLeaf d) (G.node v) := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  have hl := hA.2.2.1
  have hd := hA.2.2.2.1
  have hn := hA.2.2.2.2.1
  have key : ∀ (c c' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes)
      (S S' : Set (ℝ × ℂ)), S ⊆ chartDomain c → S' ⊆ chartDomain c' → S ⊆ stdDisc →
      S' ⊆ stdDisc → c ≠ c' → Disjoint (χ c '' S) (χ c' '' S') := by
    intro c c' S S' hS hS' hSd hSd' hcc
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', h⟩
    exact hcc (hA.eq_of_mem_stdDisc (hS hp) (hS' hp') (hSd hp) (hSd' hp') h.symm).1
  have hann : stdAnnulus ⊆ stdDisc := fun _ hp => hp.1
  refine ⟨fun l l' h => ?_, fun d d' h => ?_, fun v v' h => ?_, fun l d => ?_, fun l v => ?_,
    fun d v => ?_⟩
  · rw [hl, hl]
    exact key (Sum.inl l) (Sum.inl l') _ _ stdAnnulus_subset_leafDomain
      stdAnnulus_subset_leafDomain hann hann (fun e => h (Sum.inl.inj e))
  · rw [hd, hd]
    exact key (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inl d')) _ _ stdDisc_subset_diskLeafDomain
      stdDisc_subset_diskLeafDomain subset_rfl subset_rfl
      (fun e => h (Sum.inl.inj (Sum.inr.inj e)))
  · rw [hn, hn]
    exact key (Sum.inr (Sum.inr v)) (Sum.inr (Sum.inr v')) _ _ stdDisc_subset_nodeDomain
      stdDisc_subset_nodeDomain subset_rfl subset_rfl
      (fun e => h (Sum.inr.inj (Sum.inr.inj e)))
  · rw [hl, hd]
    exact key (Sum.inl l) (Sum.inr (Sum.inl d)) _ _ stdAnnulus_subset_leafDomain
      stdDisc_subset_diskLeafDomain hann subset_rfl (by simp)
  · rw [hl, hn]
    exact key (Sum.inl l) (Sum.inr (Sum.inr v)) _ _ stdAnnulus_subset_leafDomain
      stdDisc_subset_nodeDomain hann subset_rfl (by simp)
  · rw [hd, hn]
    exact key (Sum.inr (Sum.inl d)) (Sum.inr (Sum.inr v)) _ _ stdDisc_subset_diskLeafDomain
      stdDisc_subset_nodeDomain subset_rfl subset_rfl (by simp)

/-- A disk-leaf of a graph clasper is a disc: a continuous injective image of the standard
disc. -/
theorem exists_injOn_diskLeaf (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    ∃ φ : ℝ × ℂ → M, ContinuousOn φ stdDisc ∧ Set.InjOn φ stdDisc ∧
      φ '' stdDisc = G.diskLeaf d := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  refine ⟨χ (Sum.inr (Sum.inl d)), ((hA.1 _).continuousOn).mono stdDisc_subset_diskLeafDomain,
    fun p hp p' hp' h => ?_, (hA.2.2.2.1 d).symm⟩
  exact (hA.eq_of_mem_stdDisc (c := Sum.inr (Sum.inl d)) (c' := Sum.inr (Sum.inl d))
    (stdDisc_subset_diskLeafDomain hp) (stdDisc_subset_diskLeafDomain hp') hp hp' h).2

/-- The leaves of a graph clasper for `γ` are disjoint from `γ`. -/
theorem leaf_disjoint (G : GraphClasper o γ) (l : Fin G.numLeaves) : Disjoint (G.leaf l) γ := by
  obtain ⟨ends, twist, χ, -, -, hl, -, -, -, -, hγl, -⟩ := G.exists_atlas'
  rw [Set.disjoint_left, hl]
  rintro _ ⟨p, hp, rfl⟩
  exact hγl l p (stdAnnulus_subset_leafDomain hp)

/-- The nodes of a graph clasper for `γ` are disjoint from `γ`. -/
theorem node_disjoint (G : GraphClasper o γ) (v : Fin G.numNodes) : Disjoint (G.node v) γ := by
  obtain ⟨ends, twist, χ, -, -, -, -, hn, -, -, -, hγn, -⟩ := G.exists_atlas'
  rw [Set.disjoint_left, hn]
  rintro _ ⟨p, hp, rfl⟩
  exact hγn v p (stdDisc_subset_nodeDomain hp)

/-- The edges of a graph clasper for `γ` are disjoint from `γ`. -/
theorem edge_disjoint (G : GraphClasper o γ) (e : Fin G.numEdges) : Disjoint (G.edge e) γ := by
  obtain ⟨ends, twist, χ, -, -, -, -, -, he, -, hγl, hγn, hγd⟩ := G.exists_atlas'
  have h := he (ends.symm (e, false))
  rw [Equiv.apply_symm_apply] at h
  rw [Set.disjoint_left, h]
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  rcases ends.symm (e, false) with l | d | ⟨v, k⟩
  · exact hγl l _ (slotRot_stdBand_subset_chartDomain (Sum.inl l) ⟨p, hp, rfl⟩)
  · obtain ⟨F, hF, hγ⟩ := hγd d
    have hmem : slotRot 0 p ∈ diskLeafDomain :=
      slotRot_stdBand_subset_chartDomain (nl := G.numLeaves) (nn := G.numNodes)
        (Sum.inr (Sum.inl d)) ⟨p, hp, rfl⟩
    intro hx
    have h1 := (hγ _ hmem).1 hx
    rw [slotRot_zero] at h1
    exact absurd (lt_of_le_of_lt (two_le_norm_of_mem_stdBand hp) (hF _ h1)) (by norm_num)
  · exact hγn v _ (slotRot_stdBand_subset_chartDomain (nl := G.numLeaves) (nd := G.numDiskLeaves)
      (Sum.inr (Sum.inr (v, k))) ⟨p, hp, rfl⟩)

/-- A disk-leaf of a graph clasper for `γ` meets `γ` in finitely many points. -/
theorem diskLeaf_inter_finite (G : GraphClasper o γ) (d : Fin G.numDiskLeaves) :
    (G.diskLeaf d ∩ γ).Finite := by
  obtain ⟨ends, twist, χ, -, -, -, hd, -, -, -, -, -, hγd⟩ := G.exists_atlas'
  obtain ⟨F, hF, hγ⟩ := hγd d
  refine (((F : Set ℂ).toFinite.image fun ζ : ℂ => χ (Sum.inr (Sum.inl d)) (0, ζ))).subset ?_
  rintro x ⟨hx, hxγ⟩
  rw [hd] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 := (hγ p (stdDisc_subset_diskLeafDomain hp)).1 hxγ
  refine ⟨p.2, h1, ?_⟩
  have : p = (0, p.2) := Prod.ext hp.1 rfl
  exact congrArg (χ (Sum.inr (Sum.inl d))) this.symm

/-- For a tree clasper, being admissible means having at least one disk-leaf. -/
theorem IsTree.isAdmissible_iff {G : GraphClasper o γ} (hT : G.IsTree) :
    G.IsAdmissible ↔ 0 < G.numDiskLeaves := by
  obtain ⟨x, hx⟩ := hT.1.nonempty
  constructor
  · intro h
    obtain ⟨d, -⟩ := h x hx
    exact d.pos
  · intro h y hy
    refine ⟨⟨0, h⟩, ?_⟩
    rw [hT.1.isPreconnected.connectedComponentIn hy]
    intro p hp
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨_, hp⟩)))

/-- An admissible graph clasper with at least one edge has a disk-leaf. -/
theorem IsAdmissible.numDiskLeaves_pos {G : GraphClasper o γ} (h : G.IsAdmissible)
    (hG : 0 < G.numEdges) : 0 < G.numDiskLeaves := by
  obtain ⟨ends, twist, χ, hA⟩ := G.exists_atlas'
  have he := hA.2.2.2.2.2.1 (ends.symm (⟨0, hG⟩, false))
  rw [Equiv.apply_symm_apply] at he
  have hx : χ (endConstituent (ends.symm (⟨0, hG⟩, false)))
      (slotRot (endSlot (ends.symm (⟨0, hG⟩, false))) (0, 2)) ∈ G.carrier := by
    refine Or.inr (Set.mem_iUnion.2 ⟨⟨0, hG⟩, ?_⟩)
    rw [he]
    exact ⟨_, ⟨_, two_mem_stdBand, rfl⟩, rfl⟩
  obtain ⟨d, -⟩ := h _ hx
  exact d.pos

/-- A strict graph clasper with at least one edge has a disk-leaf: a graph clasper made of nodes
and edges alone has no leaves, but it is not strict. -/
theorem IsStrict.numDiskLeaves_pos {G : GraphClasper o γ} (h : G.IsStrict)
    (hG : 0 < G.numEdges) : 0 < G.numDiskLeaves :=
  h.1.numDiskLeaves_pos hG

/-- A graph clasper without disk-leaves which has an edge is not strict, whether it has leaves
or not. -/
theorem not_isStrict_of_numDiskLeaves_eq_zero (G : GraphClasper o γ) (hG : 0 < G.numEdges)
    (h : G.numDiskLeaves = 0) : ¬ G.IsStrict := fun hs =>
  absurd (hs.numDiskLeaves_pos hG) (by omega)

/-- A tree clasper, in a Hausdorff manifold, has one edge less than it has leaves, disk-leaves
and nodes, and two more leaves and disk-leaves than nodes: its constituents, joined by the
edges, form a tree in which a node has three neighbours and every other constituent one. -/
theorem IsTree.counts [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree) :
    G.numEdges + 1 = G.numLeaves + G.numDiskLeaves + G.numNodes ∧
      G.numLeaves + G.numDiskLeaves = G.numNodes + 2 :=
  ⟨hT.numEdges_add_one, hT.numLeaves_add_numDiskLeaves⟩

/-- A strict tree clasper with `n` nodes, in a Hausdorff manifold, has `n + 2` disk-leaves and
`2 n + 1` edges. -/
theorem IsTree.counts_of_isStrict [T2Space M] {G : GraphClasper o γ} (hT : G.IsTree)
    (hS : G.IsStrict) : G.numDiskLeaves = G.numNodes + 2 ∧ G.numEdges = 2 * G.numNodes + 1 := by
  have h1 := hT.numDiskLeaves_eq hS
  have h2 := hT.numEdges_add_one
  have h3 := hS.2
  exact ⟨h1, by omega⟩

/-- A graph clasper for the empty set which has a disk-leaf is not simple. -/
theorem not_isSimple_of_link_empty (G : GraphClasper o (∅ : Set M)) (h : 0 < G.numDiskLeaves) :
    ¬ G.IsSimple := by
  intro hs
  obtain ⟨x, hx⟩ := hs ⟨0, h⟩
  rw [Set.inter_empty] at hx
  exact Set.singleton_ne_empty x hx.symm

/-! ### The associated framed link -/

/-- Every graph clasper has an associated framed link: there are solid tori around its
components in the neighbourhood covered by an atlas. -/
theorem exists_isSurgeryTube (G : GraphClasper o γ) : ∃ N κ, G.IsSurgeryTube N κ := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  refine ⟨_, fun x tw => χ (endConstituent (ends.symm x))
    (slotRot (endSlot (ends.symm x)) (stdTube tw)), ends, twist, χ, h, rfl, fun x t w _ => ?_⟩
  simp only [Equiv.symm_apply_apply]

/-- The solid tori of the associated framed link are closed up: their parametrisations have
period `2π` in the first variable. -/
theorem IsSurgeryTube.periodic {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    κ x (t + 2 * Real.pi, w) = κ x (t, w) := by
  obtain ⟨ends, twist, χ, -, -, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y _ w hw, hκ y t w hw, stdTube_periodic]

/-- The solid tori of the associated framed link lie in the neighbourhood `N`. -/
theorem IsSurgeryTube.mem {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : κ x (t, w) ∈ N := by
  obtain ⟨ends, twist, χ, -, rfl, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t w hw]
  exact Set.mem_iUnion.2 ⟨_, Set.mem_image_of_mem _ (slotRot_stdTube_mem_chartDomain y t hw)⟩

/-- The neighbourhood `N` contains the underlying surface. -/
theorem IsSurgeryTube.carrier_subset {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : G.carrier ⊆ N := by
  obtain ⟨ends, twist, χ, ⟨-, -, hl, hd, hn, he, -⟩, rfl, -⟩ := h
  rintro x (((hx | hx) | hx) | hx)
  · obtain ⟨l, hx⟩ := Set.mem_iUnion.1 hx
    rw [hl] at hx
    exact Set.mem_iUnion.2 ⟨Sum.inl l, Set.image_mono stdAnnulus_subset_leafDomain hx⟩
  · obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
    rw [hd] at hx
    exact Set.mem_iUnion.2 ⟨Sum.inr (Sum.inl d), Set.image_mono stdDisc_subset_diskLeafDomain hx⟩
  · obtain ⟨v, hx⟩ := Set.mem_iUnion.1 hx
    rw [hn] at hx
    exact Set.mem_iUnion.2 ⟨Sum.inr (Sum.inr v), Set.image_mono stdDisc_subset_nodeDomain hx⟩
  · obtain ⟨e, hx⟩ := Set.mem_iUnion.1 hx
    have h := he (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at h
    rw [h] at hx
    exact Set.mem_iUnion.2 ⟨_, Set.image_mono (slotRot_stdBand_subset_chartDomain _) hx⟩

/-- The solid tori of the associated framed link are disjoint from `γ`. -/
theorem IsSurgeryTube.notMem_link {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : κ x (t, w) ∉ γ := by
  obtain ⟨ends, twist, χ, ⟨-, -, -, -, -, -, -, hγl, hγn, hγd⟩, -, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  rw [hκ y t w hw]
  have hmem := slotRot_stdTube_mem_chartDomain y t hw
  rcases y with l | d | ⟨v, k⟩
  · exact hγl l _ hmem
  · obtain ⟨F, hF, hγ⟩ := hγd d
    intro hx
    have h1 := (hγ _ hmem).1 hx
    have h2 := hF _ h1
    have h3 : slotRot (endSlot (Sum.inr (Sum.inl d) :
        Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)) (stdTube (t, w)) =
        stdTube (t, w) := slotRot_zero _
    rw [h3] at h2
    exact absurd h2 (not_lt.2 (stdTube_mem_leafDomain t hw).2.le)
  · exact hγn v _ hmem

/-- The solid tori of the associated framed link are embedded and disjoint from each other: two
of their points agree if and only if they lie in the same solid torus, have the same disc
coordinate, and their first coordinates differ by a multiple of `2π`.  In particular the cores
are disjoint simple closed curves: the framed link is a link. -/
theorem IsSurgeryTube.eq_iff {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x x' : Fin G.numEdges × Bool) (t t' : ℝ) {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    κ x (t, w) = κ x' (t', w') ↔
      x = x' ∧ w = w' ∧ ∃ m : ℤ, t' = t + m * (2 * Real.pi) := by
  obtain ⟨ends, twist, χ, hA, -, hκ⟩ := h
  obtain ⟨y, rfl⟩ := ends.surjective x
  obtain ⟨y', rfl⟩ := ends.surjective x'
  rw [hκ y t w hw, hκ y' t' w' hw']
  have hw2 : ‖w‖ ≤ 2 := hw.trans (by norm_num)
  have hw2' : ‖w'‖ ≤ 2 := hw'.trans (by norm_num)
  have hre : ∀ z : ℂ, ‖z‖ ≤ 1 → -40 < z.re := fun z hz => by
    have h2 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
    linarith
  have hm := slotRot_stdTube_mem_chartDomain y t hw
  have hm' := slotRot_stdTube_mem_chartDomain y' t' hw'
  constructor
  · intro heq
    rcases (hA.2.2.2.2.2.2.1 _ _ _ _ hm hm').1 heq with
      ⟨hc, hp⟩ | ⟨x₁, y₁, -, -, -, -, q, hq, hp, hp'⟩
    · have hslot : endSlot y = endSlot y' := by
        by_contra hne
        exact slotRot_stdTube_ne_of_ne hne t t' hw2 hw2' hp
      have hx : y = y' := eq_of_endConstituent_eq_of_endSlot_eq hc hslot
      subst hx
      have h1 : stdTube (t, w) = stdTube (t', w') := slotRot_injective _ hp
      obtain ⟨h2, m, hm⟩ := exists_int_of_stdTube_eq (hre _ hw) (hre _ hw') h1
      exact ⟨rfl, h2, m, hm⟩
    · exfalso
      have hq' := stdFlip_mem_stdOverlap (twist (ends x₁).1) hq
      have e1 : endSlot y = endSlot x₁ := eq_of_slotRot_stdTube_eq_slotRot hw2 hq hp
      have e2 : endSlot y' = endSlot y₁ := eq_of_slotRot_stdTube_eq_slotRot hw2' hq' hp'
      rw [← e1] at hp
      rw [← e2] at hp'
      have h1 : stdTube (t, w) = q := slotRot_injective _ hp
      have h2 : stdTube (t', w') = stdFlip (twist (ends x₁).1) q := slotRot_injective _ hp'
      rw [← h1] at h2
      exact stdTube_ne_stdFlip_stdTube _ t' t hw2' hw2 h2
  · rintro ⟨hxx, rfl, m, rfl⟩
    have hyy := ends.injective hxx
    subst hyy
    rw [stdTube_add_int_mul_two_pi]

/-- The cores of the solid tori of the associated framed link are disjoint simple closed
curves. -/
theorem IsSurgeryTube.core_eq_iff {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x x' : Fin G.numEdges × Bool) (t t' : ℝ) :
    κ x (t, 0) = κ x' (t', 0) ↔ x = x' ∧ ∃ m : ℤ, t' = t + m * (2 * Real.pi) := by
  rw [h.eq_iff x x' t t' (w := 0) (w' := 0) (by simp) (by simp)]
  simp

/-- The neighbourhood `N` of the framed link lies in the interior of the manifold. -/
theorem IsSurgeryTube.subset_interior {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : N ⊆ I.interior M := by
  obtain ⟨ends, twist, χ, ⟨-, hint, -⟩, rfl, -⟩ := h
  intro p hp
  obtain ⟨c, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
  exact (hint c q hq).1

/-- The parametrisations of the solid tori preserve orientation, `ℝ × ℂ` being oriented by the core
followed by the disc.  So the sense of the clasps and of the Borromean rings depends on the
orientation of the manifold: the mirror images of these solid tori do not belong to the clasper. -/
theorem IsSurgeryTube.preservesAt {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ)
    (x : Fin G.numEdges × Bool) (t : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (κ x) (t, w) :=
  h.isFramedTubes.2.2.1 x (t, w) ⟨Set.mem_univ _, mem_ball_zero_iff.2 hw⟩

/-- A map realising surgery on a graph clasper moves only points of a compact subset of the
interior of the manifold: it fixes the points near the boundary and, in a manifold which is not
compact, the points far away. -/
theorem IsSurgeryMap.exists_isCompact_subset_interior {G : GraphClasper o γ} {f : M → M}
    (h : G.IsSurgeryMap f) : ∃ K, IsCompact K ∧ K ⊆ I.interior M ∧ ∀ p, p ∉ K → f p = p := by
  obtain ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hf⟩, -⟩ := h
  exact ⟨K, hK, hKN.trans hκ.subset_interior, hf⟩

/-- A map realising surgery on a graph clasper for `γ` is injective on `γ`: the result of
surgery from an embedded link is embedded. -/
theorem IsSurgeryMap.injOn_link {G : GraphClasper o γ} {f : M → M} (h : G.IsSurgeryMap f) :
    Set.InjOn f γ := by
  obtain ⟨N, κ, ν, hκ, -, -, -, hinj, -⟩ := h
  refine hinj.mono ?_
  intro p hp hcore
  obtain ⟨x, t, rfl⟩ : ∃ x t, κ x (t, 0) = p := by
    simpa [tubeCores] using hcore
  exact hκ.notMem_link x t (w := 0) (by simp) hp

/-! ### The empty clasper -/

/-- The empty graph clasper for `γ`: no constituents and no edges. -/
def emptyClasper (o : Manifold.Orientation I M) (γ : Set M) : GraphClasper o γ where
  numLeaves := 0
  numDiskLeaves := 0
  numNodes := 0
  numEdges := 0
  leaf := fun l => l.elim0
  diskLeaf := fun d => d.elim0
  node := fun v => v.elim0
  edge := fun e => e.elim0
  exists_atlas' := ⟨Equiv.equivOfIsEmpty _ _, fun e => e.elim0, fun c => isEmptyElim c,
    fun c => isEmptyElim c, fun c => isEmptyElim c, fun l => l.elim0, fun d => d.elim0,
    fun v => v.elim0, fun x => isEmptyElim x, fun c => isEmptyElim c, fun l => l.elim0,
    fun v => v.elim0, fun d => d.elim0⟩

/-- The underlying surface of the empty clasper is empty. -/
theorem carrier_emptyClasper : (emptyClasper o γ).carrier = ∅ := by
  simp [carrier, emptyClasper]

/-- The empty graph clasper is not a tree clasper. -/
theorem not_isTree_emptyClasper : ¬ (emptyClasper o γ).IsTree := by
  rintro ⟨h, -⟩
  rw [carrier_emptyClasper] at h
  exact Set.not_nonempty_empty h.nonempty

/-- The empty graph clasper is strict: it has no components and no leaves. -/
theorem isStrict_emptyClasper : (emptyClasper o γ).IsStrict := by
  refine ⟨fun x hx => ?_, rfl⟩
  rw [carrier_emptyClasper] at hx
  exact absurd hx (Set.notMem_empty x)

/-- Surgery on the empty graph clasper changes nothing: its only surgery map is the identity. -/
theorem isSurgeryMap_emptyClasper_iff (f : M → M) :
    (emptyClasper o γ).IsSurgeryMap f ↔ f = id := by
  constructor
  · rintro ⟨N, κ, ν, ⟨ends, twist, χ, -, hN, -⟩, ⟨K, -, hKN, hf⟩, -⟩
    funext p
    refine hf p fun hpK => ?_
    have hpN := hKN hpK
    rw [hN] at hpN
    obtain ⟨c, -⟩ := Set.mem_iUnion.1 hpN
    exact (inferInstance : IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0)).elim c
  · rintro rfl
    have : IsEmpty (Fin (emptyClasper o γ).numLeaves ⊕ Fin (emptyClasper o γ).numDiskLeaves ⊕
        Fin (emptyClasper o γ).numNodes) :=
      inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))
    have : IsEmpty (Fin (emptyClasper o γ).numLeaves ⊕ Fin (emptyClasper o γ).numDiskLeaves ⊕
        Fin (emptyClasper o γ).numNodes × Fin 3) :=
      inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0 × Fin 3))
    have : IsEmpty (Fin (emptyClasper o γ).numEdges × Bool) :=
      inferInstanceAs (IsEmpty (Fin 0 × Bool))
    refine ⟨∅, fun x => isEmptyElim x, fun x => isEmptyElim x, ?_,
      ⟨∅, isCompact_empty, subset_rfl, fun p _ => rfl⟩,
      ⟨inferInstance, fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      ?_, ?_, ?_,
      fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
      fun x => isEmptyElim x, ?_, fun x => isEmptyElim x⟩
    · obtain ⟨ends, twist, χ, h⟩ := (emptyClasper o γ).exists_atlas'
      refine ⟨ends, twist, χ, h, ?_, fun x => isEmptyElim x⟩
      simp
    · exact contMDiffOn_id
    · exact Set.injOn_id _
    · intro p _
      exact Manifold.Orientation.preservesAt_id o p
    · have hcore : tubeCores (M := M)
          (fun x : Fin (emptyClasper o γ).numEdges × Bool => isEmptyElim x) = ∅ := by
        simp [tubeCores]
      rw [hcore]
      simp

end GraphClasper

end General

/-! ### A strict tree clasper of degree one in `ℝ × ℂ` -/

/-- The half turn about the horizontal axis across the band is a smooth map of `ℝ × ℂ`. -/
theorem contMDiff_stdFlip_true : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (stdFlip true) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2) :=
    contDiff_fst.neg.prodMk (contDiff_const.sub (Complex.conjCLE.contDiff.comp contDiff_snd))
  have h2 : stdFlip true = fun p : ℝ × ℂ => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2) :=
    funext stdFlip_true
  rw [h2]
  exact h.contMDiff

/-- The half turn about the horizontal axis across the band preserves the orientation of
`ℝ × ℂ`: it reverses the height and reflects the plane. -/
theorem preservesAt_stdFlip_true (z : ℝ × ℂ) : stdOr.PreservesAt stdOr (stdFlip true) z := by
  have h2 : stdFlip true = fun p : ℝ × ℂ => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2) :=
    funext stdFlip_true
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (-p.1, (26 / 5 : ℂ) - Complex.conjCLE p.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (0 - (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) z :=
    hasFDerivAt_fst.neg.prodMk ((hasFDerivAt_const _ _).sub
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hasFDerivAt_snd))
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [h2, hd.fderiv]
  have h3 : (((-ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (0 - (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap ((-1 : ℝ) • LinearMap.id)
        ((-1 : ℝ) • Complex.conjAe.toLinearEquiv.toLinearMap) := by
    ext p <;> simp
  rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, Complex.det_conjAe, Complex.finrank_real_complex]
  norm_num

/-- The same surface as a graph clasper for the empty link: its two disk-leaves are trivial. -/
noncomputable def trivialTree : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) where
  numLeaves := 0
  numDiskLeaves := 2
  numNodes := 0
  numEdges := 1
  leaf := fun l => l.elim0
  diskLeaf := fun d => exChart (Sum.inr (Sum.inl d)) '' stdDisc
  node := fun v => v.elim0
  edge := fun _ => stdBand
  exists_atlas' := ⟨exEnds, fun _ => false, exChart,
    isAtlas_example ∅ fun _ => ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => by simp⟩⟩

section EdgeTree

variable (γ : Set (ℝ × ℂ))
  (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F)

/-- The charts `exChart`, the identity and the half turn about the vertical axis through the
midpoint of the band, form an atlas of the two discs joined by the standard band in which the
band has no half twist. -/
theorem isAtlas_edgeTree : IsAtlas stdOr γ (edgeTree γ hγ).leaf (edgeTree γ hγ).diskLeaf
    (edgeTree γ hγ).node (edgeTree γ hγ).edge exEnds (fun _ => false) exChart :=
  isAtlas_example γ hγ

end EdgeTree

/-- The underlying surface of the standard example. -/
theorem stdTree_carrier : stdTree.carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand :=
  edgeTree_carrier _ _

/-- The underlying surface of the standard example is connected. -/
theorem isConnected_stdTree_carrier : IsConnected stdTree.carrier :=
  isConnected_edgeTree_carrier _ _

/-- The standard example is a tree clasper. -/
theorem isTree_stdTree : stdTree.IsTree := isTree_edgeTree _ _

/-- The standard example is strict: it is admissible and has no leaves. -/
theorem isStrict_stdTree : stdTree.IsStrict := isStrict_edgeTree _ _

/-- The first disk-leaf of the standard example meets the two lines in one point. -/
theorem stdTree_diskLeaf_zero_inter :
    stdTree.diskLeaf (0 : Fin 2) ∩ stdLines = {(0, 0)} := by
  have : stdTree.diskLeaf (0 : Fin 2) = id '' stdDisc := rfl
  rw [this, Set.image_id]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, h | h⟩
    · exact Prod.ext hp.1 h
    · refine absurd hp (notMem_stdDisc_of_two_lt ?_)
      rw [h]
      norm_num
  · rintro rfl
    exact ⟨zero_mem_stdDisc, Or.inl rfl⟩

/-- The second disk-leaf of the standard example meets the two lines in one point. -/
theorem stdTree_diskLeaf_one_inter :
    stdTree.diskLeaf (1 : Fin 2) ∩ stdLines = {(0, 26 / 5)} := by
  have : stdTree.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
  rw [this]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h⟩
    rw [stdFlip_false] at h ⊢
    rcases h with h | h
    · refine absurd hq (notMem_stdDisc_of_two_lt ?_)
      rw [← sub_eq_zero.1 h]
      norm_num
    · have h' : q.2 = 0 := by simpa using h
      refine Prod.ext hq.1 ?_
      simp [h']
  · rintro rfl
    refine ⟨⟨(0, 0), zero_mem_stdDisc, ?_⟩, Or.inr rfl⟩
    rw [stdFlip_false]
    simp

/-- The standard example is simple. -/
theorem isSimple_stdTree : stdTree.IsSimple := by
  intro d
  change Fin 2 at d
  fin_cases d
  · exact ⟨_, stdTree_diskLeaf_zero_inter⟩
  · exact ⟨_, stdTree_diskLeaf_one_inter⟩

/-- The clasper with trivial disk-leaves is not simple. -/
theorem not_isSimple_trivialTree : ¬ trivialTree.IsSimple :=
  GraphClasper.not_isSimple_of_link_empty trivialTree (by show 0 < 2; norm_num)

/-- Three vertical lines in `ℝ × ℂ`: over the points `0` and `1/4` of the plane, which both lie
in the first disk-leaf of the example, and over the centre `26/5` of the second. -/
def threeLines : Set (ℝ × ℂ) := {p | p.2 = 0 ∨ p.2 = 1 / 4 ∨ p.2 = 26 / 5}

/-- The first chart of the example meets the three lines in two vertical segments and the second
chart in one. -/
theorem exChart_mem_threeLines (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ threeLines ↔ p.2 ∈ F := by
  have hre : ∀ p ∈ diskLeafDomain, p.2.re < 7 / 2 := by
    rintro p (⟨-, h2⟩ | ⟨-, -, h3, -⟩)
    · have h2' : ‖p.2‖ < 3 := h2
      linarith [Complex.re_le_norm p.2]
    · exact h3
  have hne : ∀ p ∈ diskLeafDomain, p.2 ≠ 26 / 5 := by
    intro p hp h
    have := hre p hp
    rw [h] at this
    norm_num at this
  have hne' : ∀ p ∈ diskLeafDomain, p.2 ≠ 99 / 20 := by
    intro p hp h
    have := hre p hp
    rw [h] at this
    norm_num at this
  fin_cases d
  · refine ⟨{0, 1 / 4}, fun ζ hζ => ?_, fun p hp => ?_⟩
    · rcases Finset.mem_insert.1 hζ with h | h
      · rw [h]
        norm_num
      · rw [Finset.mem_singleton.1 h]
        have e : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
        rw [← e, Complex.norm_real]
        norm_num
    · show p ∈ threeLines ↔ _
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd h (hne p hp)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
  · refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
    show stdFlip false p ∈ threeLines ↔ _
    rw [stdFlip_false, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · exact absurd (sub_eq_zero.1 h).symm (hne p hp)
      · have h' : p.2 = 99 / 20 := by
          have h2 : (26 / 5 : ℂ) - p.2 = 1 / 4 := h
          linear_combination -h2
        exact absurd h' (hne' p hp)
      · have h2 : (26 / 5 : ℂ) - p.2 = 26 / 5 := h
        linear_combination -h2
    · intro h
      right
      right
      show (26 / 5 : ℂ) - p.2 = 26 / 5
      rw [h, sub_zero]

/-- The two discs joined by the standard band are not a simple clasper for the three lines: two
of the lines cross the first disk-leaf. -/
theorem not_isSimple_edgeTree_threeLines :
    ¬ (edgeTree threeLines exChart_mem_threeLines).IsSimple := by
  intro h
  obtain ⟨x, hx⟩ := h (0 : Fin 2)
  have hd : (edgeTree threeLines exChart_mem_threeLines).diskLeaf (0 : Fin 2) = stdDisc := by
    show id '' stdDisc = stdDisc
    rw [Set.image_id]
  rw [hd] at hx
  have e : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by push_cast; ring
  have h1 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc ∩ threeLines := ⟨zero_mem_stdDisc, Or.inl rfl⟩
  have h2 : ((0 : ℝ), (1 / 4 : ℂ)) ∈ stdDisc ∩ threeLines := by
    refine ⟨?_, Or.inr (Or.inl rfl)⟩
    have := mem_stdDisc_of_real (r := 1 / 4) (by norm_num) (by norm_num)
    rwa [e] at this
  rw [hx] at h1 h2
  have h3 : ((0 : ℝ), (0 : ℂ)) = (0, 1 / 4) := (Set.mem_singleton_iff.1 h1).trans
    (Set.mem_singleton_iff.1 h2).symm
  have h4 : (0 : ℂ) = 1 / 4 := congrArg Prod.snd h3
  norm_num at h4

/-- The standard example has one edge and two disk-leaves, as the count of ends requires. -/
theorem stdTree_counts : stdTree.numEdges = 1 ∧ stdTree.numDiskLeaves = 2 ∧
    stdTree.numNodes = 0 ∧ stdTree.numLeaves = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### A half twist in the band -/

/-- The charts of the example with a half twist in the band: the identity for the first
disk-leaf and the half turn about the axis across the band for the second. -/
noncomputable def twistChart : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun l => l.elim0)
    (Sum.elim (fun d => if d = 0 then id else stdFlip true) (fun v => v.elim0))

/-- A half twist in the band.  The two discs joined by the standard band have also an atlas in
which the band is half-twisted: its second chart is the half turn about the axis across the
band, which turns the second disc over.  So a half twist of a band that ends at a disk-leaf
does not change the surface. -/
theorem isAtlas_example_twisted (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, twistChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    IsAtlas stdOr γ (fun l : Fin 0 => l.elim0)
      (fun d : Fin 2 => exChart (Sum.inr (Sum.inl d)) '' stdDisc) (fun v : Fin 0 => v.elim0)
      (fun _ : Fin 1 => stdBand) exEnds (fun _ => true) twistChart := by
  have hslot : ∀ x : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3, endSlot x = 0 := by
    rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · rfl
    · exact v.elim0
  have hcons : Function.Injective
      (endConstituent : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 → Fin 0 ⊕ Fin 2 ⊕ Fin 0) := by
    rintro (l | d | ⟨v, k⟩) (l' | d' | ⟨v', k'⟩) h
    all_goals first | exact l.elim0 | exact l'.elim0 | exact v.elim0 | exact v'.elim0 | skip
    simp only [endConstituent, Sum.map_inr, Sum.map_inl, id] at h
    exact congrArg _ (congrArg _ (Sum.inl.inj (Sum.inr.inj h)))
  have himg : ∀ S : Set (ℝ × ℂ), slotRot 0 '' S = S := by
    intro S
    have : slotRot 0 = id := funext slotRot_zero
    rw [this, Set.image_id]
  refine ⟨?_, ?_, fun l => l.elim0, ?_, fun v => v.elim0, ?_, ?_, fun l => l.elim0,
    fun v => v.elim0, hγ⟩
  · rintro (l | d | v)
    · exact l.elim0
    · fin_cases d
      · exact contMDiffOn_id
      · exact contMDiff_stdFlip_true.contMDiffOn
    · exact v.elim0
  · rintro (l | d | v) p -
    · exact l.elim0
    · refine ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, ?_⟩
      fin_cases d
      · exact Manifold.Orientation.preservesAt_id stdOr p
      · exact preservesAt_stdFlip_true p
    · exact v.elim0
  · intro d
    fin_cases d
    · rfl
    · exact stdFlip_true_image_stdDisc.symm
  · rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · fin_cases d
      · show stdBand = id '' (slotRot 0 '' stdBand)
        rw [himg, Set.image_id]
      · show stdBand = stdFlip true '' (slotRot 0 '' stdBand)
        rw [himg, stdFlip_image_stdBand]
    · exact v.elim0
  · rintro (l | d | v) (l' | d' | v') p p' hp hp'
    all_goals first | exact l.elim0 | exact l'.elim0 | exact v.elim0 | exact v'.elim0 | skip
    have hp1 : p ∈ diskLeafDomain := hp
    have hp1' : p' ∈ diskLeafDomain := hp'
    have hinj : ∀ x y : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3, x ≠ y →
        endConstituent x = Sum.inr (Sum.inl d) → endConstituent y = Sum.inr (Sum.inl d) → False :=
      fun x y hxy hx hy => hxy (hcons (hx.trans hy.symm))
    fin_cases d <;> fin_cases d'
    · show p = p' ↔ _
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · exact h
        · exact (hinj x y hxy hx hy).elim
    · show p = stdFlip true p' ↔ _
      constructor
      · intro h
        have h' : stdFlip true p = p' := by rw [h, stdFlip_stdFlip]
        refine Or.inr ⟨Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_true_mem hp1 (h' ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip true p)
        rw [slotRot_zero, h']
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
          exact (stdFlip_stdFlip true q).symm
    · show stdFlip true p = p' ↔ _
      constructor
      · intro h
        refine Or.inr ⟨Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0), by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_true_mem hp1 (h ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip true p)
        rw [slotRot_zero, h]
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
    · show stdFlip true p = stdFlip true p' ↔ _
      constructor
      · intro h
        have := congrArg (stdFlip true) h
        rw [stdFlip_stdFlip, stdFlip_stdFlip] at this
        exact Or.inl ⟨rfl, this⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · rw [h]
        · exact (hinj x y hxy hx hy).elim

/-- The standard strict tree clasper has also an atlas with a half twist in its band. -/
theorem isAtlas_stdTree_twisted : IsAtlas stdOr stdLines stdTree.leaf stdTree.diskLeaf
    stdTree.node stdTree.edge exEnds (fun _ => true) twistChart := by
  refine isAtlas_example_twisted stdLines fun d => ⟨{0}, fun ζ hζ => by
    rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
  have hne : p.2 ≠ 26 / 5 := by
    intro h
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
    · rw [h] at h2
      norm_num at h2
    · rw [h] at h3
      norm_num at h3
  rw [Finset.mem_singleton]
  fin_cases d
  · show p ∈ stdLines ↔ _
    exact ⟨fun h => h.resolve_right hne, fun h => Or.inl h⟩
  · show stdFlip true p ∈ stdLines ↔ _
    rw [stdFlip_true]
    have hc : (starRingEnd ℂ) (26 / 5 : ℂ) = 26 / 5 := by
      rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
    constructor
    · rintro (h | h)
      · refine absurd ?_ hne
        have h' : (starRingEnd ℂ) p.2 = 26 / 5 := (sub_eq_zero.1 h).symm
        rw [← hc] at h'
        exact (starRingEnd ℂ).injective h'
      · have h' : (starRingEnd ℂ) p.2 = 0 := by simpa using h
        simpa using h'
    · intro h
      right
      show (26 / 5 : ℂ) - (starRingEnd ℂ) p.2 = 26 / 5
      rw [h]
      simp

/-! ### A disk-leaf joined to an annular leaf: an admissible tree clasper which is not strict -/

/-- The standard disc contains the closed disc of radius `2`. -/
theorem mem_stdDisc_of_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 2) : ((0 : ℝ), z) ∈ stdDisc := by
  refine ⟨rfl, hz.trans (by norm_num), fun k => ?_⟩
  calc ((starRingEnd ℂ) (slotDir k) * z).re ≤ ‖(starRingEnd ℂ) (slotDir k) * z‖ :=
        Complex.re_le_norm _
    _ = ‖z‖ := by rw [norm_mul, RCLike.norm_conj, norm_slotDir, one_mul]
    _ ≤ 2 := hz

/-- The standard annulus is connected: every point of it is joined to the circle of radius
`1/2` by a radial segment. -/
theorem isConnected_stdAnnulus : IsConnected stdAnnulus := by
  have h00 : ((0 : ℝ), (0 : ℂ)) = 0 := rfl
  have hstar := starConvex_zero_iff.1 (h00 ▸ convex_stdDisc.starConvex zero_mem_stdDisc)
  have hray : ∀ ζ : ℂ, Continuous fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ) := fun ζ =>
    continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
  have hcont : Continuous fun θ : ℝ => ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) :=
    continuous_const.prodMk (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hC : IsPreconnected
      (Set.range fun θ : ℝ => ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))) :=
    isPreconnected_range hcont
  have hnorm : ∀ θ : ℝ, ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 / 2 := by
    intro θ
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hCsub : (Set.range fun θ : ℝ =>
      ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))) ⊆ stdAnnulus := by
    rintro _ ⟨θ, rfl⟩
    refine ⟨mem_stdDisc_of_norm_le_two ?_, ?_⟩
    · rw [hnorm]
      norm_num
    · show 1 / 2 ≤ ‖((1 / 2 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [hnorm]
  refine ⟨⟨_, hCsub ⟨0, rfl⟩⟩, ?_⟩
  refine isPreconnected_of_forall ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp ((0 : ℝ) * Complex.I))
    fun p hp => ?_
  obtain ⟨h, ζ⟩ := p
  have hh : h = 0 := hp.1.1
  subst hh
  have hζ : 1 / 2 ≤ ‖ζ‖ := hp.2
  have hζ0 : 0 < ‖ζ‖ := by linarith
  have hT : IsPreconnected ((fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ)) '' Set.Icc (1 / (2 * ‖ζ‖)) 1) :=
    isPreconnected_Icc.image _ (hray ζ).continuousOn
  have hle : 1 / (2 * ‖ζ‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hTsub : (fun t : ℝ => ((0 : ℝ), (t : ℂ) * ζ)) '' Set.Icc (1 / (2 * ‖ζ‖)) 1 ⊆
      stdAnnulus := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht0 : 0 ≤ t := le_trans (by positivity) ht1
    refine ⟨?_, ?_⟩
    · have := hstar hp.1 ht0 ht2
      have e : t • ((0 : ℝ), ζ) = ((0 : ℝ), (t : ℂ) * ζ) := by
        refine Prod.ext (by simp) ?_
        show t • ζ = (t : ℂ) * ζ
        exact Complex.real_smul
      rwa [e] at this
    · show 1 / 2 ≤ ‖(t : ℂ) * ζ‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      calc (1 : ℝ) / 2 = 1 / (2 * ‖ζ‖) * ‖ζ‖ := by field_simp
        _ ≤ t * ‖ζ‖ := by gcongr
  have hmeet : ((0 : ℝ), ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ) =
      ((0 : ℝ), ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)) := by
    refine Prod.ext rfl ?_
    show ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ =
      ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)
    have h1 := Complex.norm_mul_exp_arg_mul_I ζ
    have h2 : ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * (‖ζ‖ : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    calc ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) * ζ
        = ((1 / (2 * ‖ζ‖) : ℝ) : ℂ) *
            ((‖ζ‖ : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I)) := by
          rw [h1]
      _ = ((1 / 2 : ℝ) : ℂ) * Complex.exp ((Complex.arg ζ : ℝ) * Complex.I) := by
          rw [← mul_assoc, h2]
  refine ⟨_, Set.union_subset hCsub hTsub, Or.inl ⟨0, rfl⟩, Or.inr ⟨1, ⟨hle, le_rfl⟩, ?_⟩,
    IsPreconnected.union _ ⟨Complex.arg ζ, rfl⟩ ⟨1 / (2 * ‖ζ‖), ⟨le_rfl, hle⟩, hmeet⟩ hC hT⟩
  simp

/-- The charts of the second example: the half turn of the band for the leaf and the identity
for the disk-leaf. -/
noncomputable def mixedChart : Fin 1 ⊕ Fin 1 ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun _ => stdFlip false) (Sum.elim (fun _ => id) (fun v => v.elim0))

/-- The incidences of the second example: the disk-leaf and the leaf are the two ends of the
one edge. -/
def mixedEnds : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun _ => (0, true)) (Sum.elim (fun _ => (0, false)) (fun v => v.1.elim0))
  invFun eb := if eb.2 then Sum.inl 0 else Sum.inr (Sum.inl 0)
  left_inv := by
    rintro (l | d | ⟨v, k⟩)
    · fin_cases l; rfl
    · fin_cases d; rfl
    · exact v.elim0
  right_inv := by
    rintro ⟨e, b⟩
    fin_cases e
    cases b <;> rfl

/-- The standard disc and the image of the standard annulus under the half turn of the band,
joined by the standard band, form an atlas in standard position with respect to every set `γ`
which misses the chart of the annulus and meets the chart of the disc in the vertical segments
over finitely many points near the centre. -/
theorem isAtlas_mixed (γ : Set (ℝ × ℂ)) (hl : ∀ p ∈ leafDomain, stdFlip false p ∉ γ)
    (hd : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧ ∀ p ∈ diskLeafDomain, p ∈ γ ↔ p.2 ∈ F) :
    IsAtlas stdOr γ (fun _ : Fin 1 => stdFlip false '' stdAnnulus) (fun _ : Fin 1 => stdDisc)
      (fun v : Fin 0 => v.elim0) (fun _ : Fin 1 => stdBand) mixedEnds (fun _ => false)
      mixedChart := by
  have hslot : ∀ x : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3, endSlot x = 0 := by
    rintro (l | d | ⟨v, k⟩)
    · rfl
    · rfl
    · exact v.elim0
  have hcons : Function.Injective
      (endConstituent : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 → Fin 1 ⊕ Fin 1 ⊕ Fin 0) := by
    rintro (l | d | ⟨v, k⟩) (l' | d' | ⟨v', k'⟩) h
    all_goals first | exact v.elim0 | exact v'.elim0 | skip
    all_goals simp only [endConstituent, Sum.map_inr, Sum.map_inl, id] at h
    · exact congrArg _ (Sum.inl.inj h)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact congrArg _ (congrArg _ (Sum.inl.inj (Sum.inr.inj h)))
  have himg : ∀ S : Set (ℝ × ℂ), slotRot 0 '' S = S := by
    intro S
    have : slotRot 0 = id := funext slotRot_zero
    rw [this, Set.image_id]
  refine ⟨?_, ?_, fun l => rfl, fun d => (Set.image_id _).symm, fun v => v.elim0, ?_, ?_,
    fun l p hp => hl p hp, fun v => v.elim0, fun d => hd⟩
  · rintro (l | d | v)
    · exact contMDiff_stdFlip_false.contMDiffOn
    · exact contMDiffOn_id
    · exact v.elim0
  · rintro (l | d | v) p -
    · exact ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, preservesAt_stdFlip_false p⟩
    · exact ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial,
        Manifold.Orientation.preservesAt_id stdOr p⟩
    · exact v.elim0
  · rintro (l | d | ⟨v, k⟩)
    · show stdBand = stdFlip false '' (slotRot 0 '' stdBand)
      rw [himg, stdFlip_image_stdBand]
    · show stdBand = id '' (slotRot 0 '' stdBand)
      rw [himg, Set.image_id]
    · exact v.elim0
  · have hinj : ∀ (c : Fin 1 ⊕ Fin 1 ⊕ Fin 0) (x y : Fin 1 ⊕ Fin 1 ⊕ Fin 0 × Fin 3), x ≠ y →
        endConstituent x = c → endConstituent y = c → False :=
      fun c x y hxy hx hy => hxy (hcons (hx.trans hy.symm))
    rintro (l | d | v) (l' | d' | v') p p' hp hp'
    all_goals first | exact v.elim0 | exact v'.elim0 | skip
    · show stdFlip false p = stdFlip false p' ↔ _
      have hll : l = l' := Subsingleton.elim _ _
      subst hll
      constructor
      · intro h
        have := congrArg (stdFlip false) h
        rw [stdFlip_stdFlip, stdFlip_stdFlip] at this
        exact Or.inl ⟨rfl, this⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · rw [h]
        · exact (hinj _ x y hxy hx hy).elim
    · show stdFlip false p = p' ↔ _
      have hp1 : p ∈ diskLeafDomain := hp.1
      have hp1' : p' ∈ diskLeafDomain := hp'
      have hl0 : l = 0 := Subsingleton.elim _ _
      have hd0 : d' = 0 := Subsingleton.elim _ _
      subst hl0 hd0
      constructor
      · intro h
        refine Or.inr ⟨Sum.inl 0, Sum.inr (Sum.inl 0), by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_mem hp1 (h ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip false p)
        rw [slotRot_zero, h]
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
    · show p = stdFlip false p' ↔ _
      have hp1 : p ∈ diskLeafDomain := hp
      have hp1' : p' ∈ diskLeafDomain := hp'.1
      have hl0 : l' = 0 := Subsingleton.elim _ _
      have hd0 : d = 0 := Subsingleton.elim _ _
      subst hl0 hd0
      constructor
      · intro h
        have h' : stdFlip false p = p' := by rw [h, stdFlip_stdFlip]
        refine Or.inr ⟨Sum.inr (Sum.inl 0), Sum.inl 0, by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_mem hp1 (h' ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip false p)
        rw [slotRot_zero, h']
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
          exact (stdFlip_stdFlip false q).symm
    · show p = p' ↔ _
      have hdd : d = d' := Subsingleton.elim _ _
      subst hdd
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · exact h
        · exact (hinj _ x y hxy hx hy).elim

/-- The vertical line in `ℝ × ℂ` over the point `0` of the plane. -/
def stdAxis : Set (ℝ × ℂ) := {p | p.2 = 0}

/-- A graph clasper for the vertical line `stdAxis` in `ℝ × ℂ` with a leaf: the standard disc,
a disk-leaf which the line crosses once, joined by the standard band to an annular leaf, the
image of the standard annulus under the half turn of the band. -/
noncomputable def mixedTree : GraphClasper stdOr stdAxis where
  numLeaves := 1
  numDiskLeaves := 1
  numNodes := 0
  numEdges := 1
  leaf := fun _ => stdFlip false '' stdAnnulus
  diskLeaf := fun _ => stdDisc
  node := fun v => v.elim0
  edge := fun _ => stdBand
  exists_atlas' := ⟨mixedEnds, fun _ => false, mixedChart, isAtlas_mixed stdAxis
    (fun p hp h => by
      have h2 : (stdFlip false p).2 = 0 := h
      rw [stdFlip_false] at h2
      have h3 : p.2 = 26 / 5 := (sub_eq_zero.1 h2).symm
      rcases hp.1 with ⟨-, h4⟩ | ⟨-, -, h5, -⟩
      · rw [h3] at h4
        norm_num at h4
      · rw [h3] at h5
        norm_num at h5)
    ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num,
      fun p _ => by rw [Finset.mem_singleton]; rfl⟩⟩

/-- The underlying surface of the second example: a disc, an annulus and the band between
them. -/
theorem mixedTree_carrier :
    mixedTree.carrier = stdFlip false '' stdAnnulus ∪ stdDisc ∪ stdBand := by
  ext p
  simp only [GraphClasper.carrier, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (((⟨l, hl⟩ | ⟨d, hd⟩) | ⟨v, -⟩) | ⟨e, he⟩)
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hd)
    · exact v.elim0
    · exact Or.inr he
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl (Or.inl ⟨(0 : Fin 1), h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(0 : Fin 1), h⟩))
    · exact Or.inr ⟨(0 : Fin 1), h⟩

/-- The underlying surface of the second example is connected. -/
theorem isConnected_mixedTree_carrier : IsConnected mixedTree.carrier := by
  rw [mixedTree_carrier]
  have hD : IsConnected stdDisc := ⟨⟨_, zero_mem_stdDisc⟩, convex_stdDisc.isPreconnected⟩
  have hB : IsConnected stdBand := ⟨⟨_, two_mem_stdBand⟩, convex_stdBand.isPreconnected⟩
  have hA : IsConnected (stdFlip false '' stdAnnulus) :=
    isConnected_stdAnnulus.image _ contMDiff_stdFlip_false.continuous.continuousOn
  have hDB : IsConnected (stdDisc ∪ stdBand) :=
    IsConnected.union ⟨_, two_mem_stdDisc, two_mem_stdBand⟩ hD hB
  have h2 : stdFlip false (0, 2) ∈ stdBand := stdFlip_mem_stdBand false two_mem_stdBand
  have h2' : ((0 : ℝ), (2 : ℂ)) ∈ stdAnnulus := by
    refine ⟨two_mem_stdDisc, ?_⟩
    show 1 / 2 ≤ ‖(2 : ℂ)‖
    simp
    norm_num
  have : stdFlip false '' stdAnnulus ∪ stdDisc ∪ stdBand =
      (stdDisc ∪ stdBand) ∪ stdFlip false '' stdAnnulus := by
    rw [Set.union_assoc, Set.union_comm]
  rw [this]
  exact IsConnected.union ⟨_, Or.inr h2, Set.mem_image_of_mem _ h2'⟩ hDB hA

/-- The surface of the second example is not simply connected: it contains the annular leaf,
whose core circle winds once around the vertical line over `26/5`, and it does not meet that
line.  (Without the leaf it would be a disc with a band, which is contractible.) -/
theorem not_simplyConnectedSpace_mixedTree_carrier :
    ¬ SimplyConnectedSpace ↥mixedTree.carrier := by
  intro h
  let e : ℝ × ℂ ≃ₜ ℝ × ℂ :=
    { toFun := stdFlip false
      invFun := stdFlip false
      left_inv := stdFlip_stdFlip false
      right_inv := stdFlip_stdFlip false
      continuous_toFun := contMDiff_stdFlip_false.continuous
      continuous_invFun := contMDiff_stdFlip_false.continuous }
  have h' : SimplyConnectedSpace ↥(e '' mixedTree.carrier) :=
    (e.image mixedTree.carrier).symm.toHomotopyEquiv.simplyConnectedSpace
  refine not_simplyConnectedSpace_of_circle (r := 1) one_pos ?_ (fun θ => ?_) h'
  · rintro p ⟨q, hq, rfl⟩ h0
    have h1 : (stdFlip false q).2 = 0 := h0
    rw [stdFlip_false] at h1
    have h2 : q.2 = 26 / 5 := (sub_eq_zero.1 h1).symm
    rw [mixedTree_carrier] at hq
    rcases hq with (⟨a, ha, rfl⟩ | hq) | hq
    · rw [stdFlip_false] at h2
      have h3 : a.2 = 0 := by
        have h5 : (26 / 5 : ℂ) - a.2 = 26 / 5 := h2
        linear_combination -h5
      have h4 : (1 / 2 : ℝ) ≤ ‖a.2‖ := ha.2
      rw [h3, norm_zero] at h4
      norm_num at h4
    · have h3 : q.2.re ≤ ‖q.2‖ := Complex.re_le_norm _
      have h4 : ‖q.2‖ ≤ 29 / 10 := hq.2.1
      have h5 : q.2.re = 26 / 5 := by
        rw [h2]
        norm_num
      linarith
    · have h3 : q.2.re ≤ 16 / 5 := hq.2.2.1
      rw [h2] at h3
      norm_num at h3
  · refine ⟨stdFlip false ((0 : ℝ), ((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)), ?_,
      stdFlip_stdFlip false _⟩
    rw [mixedTree_carrier]
    have hn : ‖((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ = 1 := by
      rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
    refine Or.inl (Or.inl ⟨_, ⟨⟨rfl, ?_, fun k => ?_⟩, ?_⟩, rfl⟩)
    · show ‖((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖ ≤ 29 / 10
      rw [hn]
      norm_num
    · show ((starRingEnd ℂ) (slotDir k) *
        (((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))).re ≤ 2
      have h1 : ‖(starRingEnd ℂ) (slotDir k) *
          (((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I))‖ = 1 := by
        rw [norm_mul, RCLike.norm_conj, norm_slotDir, hn, mul_one]
      have h2 := Complex.re_le_norm ((starRingEnd ℂ) (slotDir k) *
        (((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)))
      linarith
    · show 1 / 2 ≤ ‖((1 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [hn]
      norm_num

/-- The second example is a tree clasper, though its surface contains an annulus: only the
nodes and the edges are asked to form a simply connected set. -/
theorem isTree_mixedTree : mixedTree.IsTree := by
  refine ⟨isConnected_mixedTree_carrier, ?_⟩
  have h : (⋃ v, mixedTree.node v) ∪ ⋃ e, mixedTree.edge e = stdBand := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨v, -⟩ | ⟨e, he⟩)
      · exact v.elim0
      · exact he
    · exact fun h => Or.inr ⟨(0 : Fin 1), h⟩
  rw [h]
  have := convex_stdBand.contractibleSpace ⟨_, two_mem_stdBand⟩
  infer_instance

/-- The second example is admissible: its one component contains a disk-leaf. -/
theorem isAdmissible_mixedTree : mixedTree.IsAdmissible := by
  intro x hx
  refine ⟨(0 : Fin 1), ?_⟩
  rw [isConnected_mixedTree_carrier.isPreconnected.connectedComponentIn hx, mixedTree_carrier]
  exact fun p hp => Or.inl (Or.inr hp)

/-- The second example is admissible but not strict: it has a leaf. -/
theorem not_isStrict_mixedTree : ¬ mixedTree.IsStrict := fun h =>
  absurd h.2 (by show (1 : ℕ) ≠ 0; norm_num)

/-- The disk-leaf of the second example meets the line in its centre only, so the clasper is
simple. -/
theorem isSimple_mixedTree : mixedTree.IsSimple := by
  intro d
  refine ⟨((0 : ℝ), (0 : ℂ)), ?_⟩
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨zero_mem_stdDisc, rfl⟩

/-! ### The flat Y-clasper: a tree clasper with a node and three annular leaves -/

/-- Seen from any slot, a point of the half-plane `Re ζ ≤ 2` near the band at the slot `k` lies
on the inner side of the three chords of the standard disc. -/
theorem conj_slotDir_mul_slotDir_re_le (j k : Fin 3) {ζ : ℂ} (h0 : 0 ≤ ζ.re) (h2 : ζ.re ≤ 2)
    (hi : |ζ.im| ≤ 21 / 10) : ((starRingEnd ℂ) (slotDir j) * (slotDir k * ζ)).re ≤ 2 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3le : Real.sqrt 3 ≤ 7 / 4 := by nlinarith
  rw [abs_le] at hi
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, slotDir_zero, slotDir_one, slotDir_two,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, map_one, one_mul] <;>
    nlinarith

/-- The standard disc with the three bands that leave it is star-shaped about its centre. -/
theorem starConvex_stdDisc_union_bands :
    StarConvex ℝ ((0 : ℝ), (0 : ℂ)) (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand) := by
  have h00 : ((0 : ℝ), (0 : ℂ)) = 0 := rfl
  rw [h00, starConvex_zero_iff]
  rintro p (hp | hp) a ha0 ha1
  · exact Or.inl ((starConvex_zero_iff.1 (h00 ▸ convex_stdDisc.starConvex zero_mem_stdDisc)) hp
      ha0 ha1)
  · obtain ⟨k, q, ⟨hq1, hq2, hq3, hq4⟩, rfl⟩ := Set.mem_iUnion.1 hp
    have hsm : a • slotRot k q = slotRot k (a • q) := by
      refine Prod.ext rfl ?_
      show a • (slotDir k * q.2) = slotDir k * (a • q.2)
      rw [mul_smul_comm]
    have hre : (a • q).2.re = a * q.2.re := by simp
    have him : (a • q).2.im = a * q.2.im := by simp
    have hi' : |a * q.2.im| ≤ 21 / 10 := by
      rw [abs_mul, abs_of_nonneg ha0]
      calc a * |q.2.im| ≤ 1 * (21 / 10) := mul_le_mul ha1 hq4 (abs_nonneg _) zero_le_one
        _ = 21 / 10 := one_mul _
    rw [hsm]
    rcases le_or_gt 2 (a * q.2.re) with h | h
    · refine Or.inr (Set.mem_iUnion.2 ⟨k, a • q, ⟨?_, ?_, ?_, ?_⟩, rfl⟩)
      · show a • q.1 = 0
        rw [hq1, smul_zero]
      · rw [hre]; exact h
      · rw [hre]; nlinarith
      · rw [him]; exact hi'
    · refine Or.inl ⟨?_, ?_, fun j => ?_⟩
      · show a • q.1 = 0
        rw [hq1, smul_zero]
      · show ‖slotDir k * (a • q).2‖ ≤ 29 / 10
        rw [norm_mul, norm_slotDir, one_mul]
        have hsq : ‖(a • q).2‖ ^ 2 ≤ (29 / 10) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          have hy := abs_le.1 hi'
          have hx0 : 0 ≤ a * q.2.re := mul_nonneg ha0 (by linarith)
          nlinarith [mul_nonneg (sub_nonneg.2 hy.2) (neg_le_iff_add_nonneg'.1 hy.1),
            mul_nonneg hx0 (sub_nonneg.2 h.le), sub_nonneg.2 h.le]
        exact abs_le_of_sq_le_sq' hsq (by norm_num) |>.2
      · refine conj_slotDir_mul_slotDir_re_le j k ?_ ?_ ?_
        · rw [hre]; nlinarith
        · rw [hre]; exact h.le
        · rw [him]; exact hi'

section FlatY

variable {γ : Set (ℝ × ℂ)} {hl : ∀ k : Fin 3, ∀ p ∈ leafDomain, slotRot k (stdFlip false p) ∉ γ}
  {hn : ∀ p ∈ nodeDomain, p ∉ γ}

/-- The surface of the flat Y-clasper, a graph clasper with a node and three annular leaves: the
standard disc, the three bands that leave it and the three annuli at their far ends. -/
theorem carrier_flatY : (flatY γ hl hn).carrier =
    (⋃ k : Fin 3, (fun p => slotRot k (stdFlip false p)) '' stdAnnulus) ∪ stdDisc ∪
      ⋃ k : Fin 3, slotRot k '' stdBand :=
  flatY_carrier

/-- The flat Y-clasper is a tree clasper: its surface is connected, and its node with its three
edges is star-shaped.  Its surface, which contains annuli, is not simply connected. -/
theorem isTree_flatY : (flatY γ hl hn).IsTree := by
  refine ⟨isConnected_flatY_carrier, ?_⟩
  have h : (⋃ v, (flatY γ hl hn).node v) ∪ ⋃ e, (flatY γ hl hn).edge e =
      stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand := by
    have h2 : (⋃ v, (flatY γ hl hn).node v) = stdDisc := by
      ext p
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
    rw [h2]
    rfl
  rw [h]
  have := starConvex_stdDisc_union_bands.contractibleSpace ⟨_, Or.inl zero_mem_stdDisc⟩
  infer_instance

/-- The flat Y-clasper has no disk-leaf, so it is not admissible. -/
theorem not_isAdmissible_flatY : ¬ (flatY γ hl hn).IsAdmissible := by
  intro h
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ (flatY γ hl hn).carrier := by
    rw [flatY_carrier]
    exact Or.inl (Or.inr zero_mem_stdDisc)
  obtain ⟨d, -⟩ := h _ h0
  exact d.elim0

/-- The flat Y-clasper is a tree clasper which is not strict. -/
theorem not_isStrict_flatY : ¬ (flatY γ hl hn).IsStrict :=
  fun h => not_isAdmissible_flatY h.1

end FlatY

/-! ### The framing, the clasp and the Borromean rings in the tubes of a graph clasper -/

/-- A point of the box around the band at the slot of a place lies in the chart domain of the
constituent at that place. -/
theorem slotRot_mem_chartDomain_of_mem_stdOverlap {nl nd nn : ℕ}
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot (endSlot x) q ∈ chartDomain (endConstituent x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have hs : q ∈ stdStrip := ⟨h1, by linarith, h3, h4⟩
  rcases x with l | d | ⟨v, k⟩
  · show slotRot 0 q ∈ leafDomain
    rw [slotRot_zero]
    refine ⟨Or.inr hs, ?_⟩
    have := (le_abs_self q.2.re).trans (Complex.abs_re_le_norm q.2)
    linarith
  · show slotRot 0 q ∈ diskLeafDomain
    rw [slotRot_zero]
    exact Or.inr hs
  · show slotRot k q ∈ nodeDomain
    exact slotRot_mem_nodeDomain k (Or.inr hs)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- The tubes of an atlas, with the framing and the sense of the clasps and of the Borromean
rings.  If the maps
`κ` follow the standard solid tori in the charts of an atlas of the graph clasper `G`, then they
are tubes around its framed link, inside the union of the images of the chart domains.

* The framing: in the chart of the constituent at a place `x`, the core of the tube at `x` runs
  over the circle of radius `2` about the point `1` of the plane at the slot of `x`, and the
  parallel `t ↦ κ (ends x) (t, 1)` runs beside it at the same height, on the same ray from the
  point `1`, farther from it by the factor `41/40`.  So the parallel is the core pushed off
  along the surface and never passes over or under the core: the framing is that of the
  surface.
* The clasp: if `x` and `y` are the places of the two ends of an edge, then, in the chart at `x`,
  the core of the tube at `x` passes at the height `117/500` over the point `13/5 - 6/5 i` of the
  band at the slot of `x`, and the core of the tube at `y` passes under it, at the height
  `-117/500` over the same point.  By symmetry each of the two cores passes once over the other
  one and once under it.
* The Borromean rings: in the chart of a node, wherever the cores of the tubes at the slots `k`
  and `k + 1` lie over the same point of the plane, the core at the slot `k` is above. -/
theorem isSurgeryTube_of_isAtlas (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w)))) :
    G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ ∧
      (∀ x (t : ℝ), ∃ p : ℝ × ℂ, ‖p.2 - 1‖ = 2 ∧
        κ (ends x) (t, 0) = χ (endConstituent x) (slotRot (endSlot x) p) ∧
        κ (ends x) (t, 1) =
          χ (endConstituent x) (slotRot (endSlot x) (p.1, 1 + (41 / 40 : ℝ) • (p.2 - 1)))) ∧
      (∀ x y, x ≠ y → (ends x).1 = (ends y).1 → ∃ t s : ℝ,
        κ (ends x) (t, 0) =
          χ (endConstituent x) (slotRot (endSlot x) (117 / 500, ⟨13 / 5, -6 / 5⟩)) ∧
        κ (ends y) (s, 0) =
          χ (endConstituent x) (slotRot (endSlot x) (-117 / 500, ⟨13 / 5, -6 / 5⟩))) ∧
      ∀ (v : Fin G.numNodes) (k : Fin 3) (t s : ℝ), ∃ p ∈ nodeDomain, ∃ q ∈ nodeDomain,
        κ (ends (Sum.inr (Sum.inr (v, k)))) (t, 0) = χ (Sum.inr (Sum.inr v)) p ∧
        κ (ends (Sum.inr (Sum.inr (v, k + 1)))) (s, 0) = χ (Sum.inr (Sum.inr v)) q ∧
        (p.2 = q.2 → q.1 < p.1) := by
  refine ⟨⟨ends, twist, χ, hA, rfl, hκ⟩, fun x t => ?_, fun x y hxy he => ?_, fun v k t s => ?_⟩
  · refine ⟨stdTube (t, 0), (stdTube_parallel_norm t).1, hκ x t 0 (by simp), ?_⟩
    rw [hκ x t 1 (by simp)]
    have h : stdTube (t, 1) =
        ((stdTube (t, 0)).1, 1 + (41 / 40 : ℝ) • ((stdTube (t, 0)).2 - 1)) :=
      Prod.ext (stdTube_parallel t).1 (eq_add_of_sub_eq' (stdTube_parallel t).2)
    rw [h]
  · -- the parameter at which the core passes the point `13/5 + 6/5 i`
    have hc : Real.cos (Real.arccos (4 / 5)) = 4 / 5 :=
      Real.cos_arccos (by norm_num) (by norm_num)
    have hs : Real.sin (Real.arccos (4 / 5)) = 3 / 5 := by
      rw [Real.sin_arccos]
      have : (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    set t₀ := Real.arccos (4 / 5) with ht₀
    have hc' : Real.cos (-t₀) = 4 / 5 := by rw [Real.cos_neg, hc]
    have hs' : Real.sin (-t₀) = -3 / 5 := by rw [Real.sin_neg, hs]; ring
    set b := twist (ends x).1 with hb
    have hq : ((-117 / 500 : ℝ), (⟨13 / 5, -6 / 5⟩ : ℂ)) ∈ stdOverlap := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show |(-117 / 500 : ℝ)| < 1
        rw [abs_lt]; constructor <;> norm_num
      · show (17 / 10 : ℝ) < 13 / 5
        norm_num
      · show (13 / 5 : ℝ) < 7 / 2
        norm_num
      · show |(-6 / 5 : ℝ)| < 11 / 5
        rw [abs_lt]; constructor <;> norm_num
    have hflip := (stdFlip_stdTube_clasp b hc hs).1
    have hflip' : stdTube (if b then -t₀ else t₀, 0) =
        stdFlip b ((-117 / 500 : ℝ), (⟨13 / 5, -6 / 5⟩ : ℂ)) := by
      rw [← hflip, stdFlip_stdFlip]
    refine ⟨-t₀, if b then -t₀ else t₀, ?_, ?_⟩
    · rw [hκ x (-t₀) 0 (by simp), stdTube_clasp_out hc' hs']
    · rw [hκ y _ 0 (by simp), hflip']
      obtain ⟨-, -, -, -, -, -, hglue, -⟩ := hA
      refine ((hglue (endConstituent x) (endConstituent y) _ _
        (slotRot_mem_chartDomain_of_mem_stdOverlap x hq)
        (slotRot_mem_chartDomain_of_mem_stdOverlap y (stdFlip_mem_stdOverlap b hq))).2
        (Or.inr ⟨x, y, hxy, he, rfl, rfl, _, hq, rfl, rfl⟩)).symm
  · refine ⟨slotRot k (stdTube (t, 0)), ?_, slotRot (k + 1) (stdTube (s, 0)), ?_, ?_, ?_,
      slotRot_core_above k⟩
    · exact slotRot_stdTube_mem_chartDomain
        (Sum.inr (Sum.inr (v, k)) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)
        t (by simp)
    · exact slotRot_stdTube_mem_chartDomain
        (Sum.inr (Sum.inr (v, k + 1)) :
          Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3) s (by simp)
    · exact hκ _ t 0 (by simp)
    · exact hκ _ s 0 (by simp)

end GraphClasper

end

/-! ### The framed link does not depend on the sides of the surface -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- The framed link does not depend on the side of the surface that a star chart calls the upper
one.  Let `κ` be the tubes of an atlas of the graph clasper `G`, and let some of the constituents
be marked by `S`.  Reversing both coordinates of the tubes at the ends at the marked constituents
gives tubes of `G` again, in the same neighbourhood: the tubes of the atlas in which the star
charts of the marked constituents are turned over by the half turn `(h, ζ) ↦ (-h, conj ζ)`.  As
the core and the disc coordinate are reversed together, these are the same solid tori with the
same parallels, and the parametrisations still preserve orientation. -/
theorem isSurgeryTube_reverse_of_isAtlas (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (hA : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : ∀ x t w, ‖w‖ ≤ 1 →
      κ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    (S : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → Bool) :
    G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) (fun z p =>
      if S (endConstituent (ends.symm z)) then κ z (-p.1, (starRingEnd ℂ) p.2) else κ z p) := by
  have e : (fun z p => if S (endConstituent (ends.symm z)) then
      κ z (-p.1, (starRingEnd ℂ) p.2) else κ z p) =
      fun z p => κ z (turn (S (endConstituent (ends.symm z))) p) := by
    funext z p
    cases S (endConstituent (ends.symm z)) <;> rfl
  rw [e]
  exact hA.isSurgeryTube_turn G S hκ

/-- Turning the whole surface over: if both coordinates of every tube of a graph clasper are
reversed, the result is again a system of tubes of it, in the same neighbourhood. -/
theorem IsSurgeryTube.reverse {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    G.IsSurgeryTube N fun x p => κ x (-p.1, (starRingEnd ℂ) p.2) := by
  obtain ⟨ends, twist, χ, hA, rfl, hκ⟩ := h
  exact isSurgeryTube_reverse_of_isAtlas G hA hκ fun _ => true

end GraphClasper

end

/-! ### Surgery is not the identity -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- Surgery on a graph clasper with an edge is never realised by the identity map.  Near the core
of a component of the framed link a surgery map exchanges the two angular coordinates, so it
carries the meridian circles around a point of the core, however small, onto circles which run
once around the new solid torus; for the identity map the core would be a single point. -/
theorem not_isSurgeryMap_id [T2Space M] (G : GraphClasper o γ) (hG : 0 < G.numEdges) :
    ¬ G.IsSurgeryMap id := by
  rintro ⟨N, κ, ν, ⟨ends, twist, χ, hA, -, hκ⟩, -, -, -, -, -, hνs, -, -, -, -, hswap⟩
  set e : Fin G.numEdges := ⟨0, hG⟩
  set x := ends.symm (e, false) with hx
  have hex : ends x = (e, false) := Equiv.apply_symm_apply _ _
  obtain ⟨hχs, -, -, -, -, -, hglue, -⟩ := hA
  -- the core is a single point
  have hconst : ∀ t : ℝ, χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, 0))) =
      ν (e, false) (0, 0) := by
    intro t
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨le_rfl, zero_le_one⟩
    have hC : ContinuousOn
        (fun r : ℝ => χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, (r : ℂ)))))
        (Set.Icc (-1) 1) := by
      refine (hχs (endConstituent x)).continuousOn.comp ?_ ?_
      · have h1 : Continuous fun r : ℝ => slotRot (endSlot x) (stdTube (t, (r : ℂ))) := by
          have h2 : Continuous stdTube := by
            unfold stdTube
            fun_prop
          have h3 : Continuous (slotRot (endSlot x)) :=
            continuous_fst.prodMk (continuous_const.mul continuous_snd)
          exact h3.comp (h2.comp (continuous_const.prodMk Complex.continuous_ofReal))
        exact h1.continuousOn
      · intro r hr
        refine slotRot_stdTube_mem_chartDomain x t ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact hr
    have hG' : ContinuousOn
        (fun r : ℝ => ν (e, false) ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (Set.Ioo (-1) 1) := by
      refine (hνs (e, false)).continuousOn.comp ?_ ?_
      · have h1 : Continuous fun r : ℝ =>
            ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) :=
          continuous_const.prodMk (Complex.continuous_ofReal.mul continuous_const)
        exact h1.continuousOn
      · intro r hr
        refine ⟨Set.mem_univ _, ?_⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
          mul_one, Real.norm_eq_abs, abs_lt]
        exact hr
    have h1 := (hC.continuousWithinAt (x := 0) ⟨by norm_num, by norm_num⟩).mono
      (fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) => ⟨by linarith [hr.1], hr.2.le⟩ :
        Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (-1) 1)
    have h2 := (hG'.continuousWithinAt (x := 0) ⟨by norm_num, by norm_num⟩).mono
      (fun r (hr : r ∈ Set.Ioo (0 : ℝ) 1) => ⟨by linarith [hr.1], hr.2⟩ :
        Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo (-1) 1)
    have heq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, (r : ℂ)))) =
          ν (e, false) ((0 : ℝ), (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      intro r hr
      have h3 := hswap (e, false) t 0 r hr
      have h4 : κ (e, false) (t, (r : ℂ)) =
          χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, (r : ℂ)))) := by
        rw [← hex]
        refine hκ x t r ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hr.1], hr.2.le⟩
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, neg_zero, id] at h3
      rw [← h4, h3]
    have h5 := tendsto_nhds_unique_of_eventuallyEq h1 h2
      (Filter.eventually_of_mem self_mem_nhdsWithin heq)
    simpa using h5
  have h0 := hconst 0
  have hπ := hconst Real.pi
  have hcore0 : stdTube (0, 0) = (0, 3) := stdTube_zero
  have hcoreπ : stdTube (Real.pi, 0) = (0, -1) := by
    rw [stdTube_core]
    have h3 : Real.sin (3 * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi 3
      simpa using this
    refine Prod.ext (by simp [h3]) (Complex.ext ?_ ?_)
    · simp
      norm_num
    · simp
  rw [hcore0] at h0
  rw [hcoreπ] at hπ
  have hp : slotRot (endSlot x) ((0 : ℝ), (3 : ℂ)) ∈ chartDomain (endConstituent x) := by
    rw [← hcore0]
    exact slotRot_stdTube_mem_chartDomain x 0 (by simp)
  have hp' : slotRot (endSlot x) ((0 : ℝ), (-1 : ℂ)) ∈ chartDomain (endConstituent x) := by
    rw [← hcoreπ]
    exact slotRot_stdTube_mem_chartDomain x Real.pi (by simp)
  have hn' : ‖(slotRot (endSlot x) ((0 : ℝ), (-1 : ℂ))).2‖ = 1 := by
    show ‖slotDir (endSlot x) * (-1 : ℂ)‖ = 1
    rw [norm_mul, norm_slotDir, norm_neg, norm_one, mul_one]
  rcases (hglue _ _ _ _ hp hp').1 (h0.trans hπ.symm) with ⟨-, h⟩ | ⟨x', y', -, -, -, -, q, hq, -, h⟩
  · have hn : ‖(slotRot (endSlot x) ((0 : ℝ), (3 : ℂ))).2‖ = 3 := by
      show ‖slotDir (endSlot x) * (3 : ℂ)‖ = 3
      rw [norm_mul, norm_slotDir, one_mul]
      simp
    rw [h, hn'] at hn
    norm_num at hn
  · obtain ⟨-, h2, -, -⟩ := stdFlip_mem_stdOverlap (twist (ends x').1) hq
    have hn : ‖(slotRot (endSlot y') (stdFlip (twist (ends x').1) q)).2‖ =
        ‖(stdFlip (twist (ends x').1) q).2‖ := by
      show ‖slotDir (endSlot y') * _‖ = _
      rw [norm_mul, norm_slotDir, one_mul]
    rw [h, hn] at hn'
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (stdFlip (twist (ends x').1) q).2)
    linarith

end GraphClasper

end

/-- The identity map does not realise surgery on the standard tree clasper. -/
theorem not_isSurgeryMap_id_stdTree : ¬ stdTree.IsSurgeryMap id :=
  GraphClasper.not_isSurgeryMap_id stdTree (by show 0 < 1; norm_num)

/-! ### Surgery maps: links go to links, tameness in low degree, and the choices -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

/-- Surgery on a tame graph clasper transforms a link into a link.  The image under a map
realising the surgery of a closed link that lies in `γ` is a closed link with the same number of
components: its components are again smooth, periodic and immersed, and the image is embedded,
because the map is an injective local diffeomorphism off the framed link, which `γ` does not
meet. -/
theorem IsSurgeryMap.exists_link {G : GraphClasper o γ} {f : M → M} (hf : G.IsSurgeryMap f)
    {c : ℕ} (L : Knot.Link I M c) (hL : ∀ j s, L j s ∈ γ) :
    ∃ L' : Knot.Link I M c, ∀ j s, L' j s = f (L j s) :=
  hf.exists_knotLink L hL

end GraphClasper

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

namespace GraphClasper

omit [CompleteSpace E] in
/-- Strict tree claspers of every degree are tame (the source's Proposition 3.3 for trees without
leaves), in every oriented Hausdorff manifold, with or without boundary. -/
theorem IsTree.exists_isSurgeryMap {G : GraphClasper o γ} (hT : G.IsTree) (hS : G.IsStrict) :
    ∃ f : M → M, G.IsSurgeryMap f :=
  hT.exists_isSurgeryMap_of_isStrict hS

omit [CompleteSpace E] in
/-- For a strict tree clasper the tameness does not depend on the choice of the solid tori around
the framed link: for every system `κ` of solid tori, in the neighbourhood `N` covered by any
atlas of star charts, the surgery along `κ` is realised by a map which is the identity outside a
compact subset of `N`. -/
theorem IsSurgeryTube.exists_isFramedSurgery_of_isTree {G : GraphClasper o γ} (hT : G.IsTree)
    (hS : G.IsStrict) {N : Set M} {κ : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (hκ : G.IsSurgeryTube N κ) :
    ∃ (f : M → M) (ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsFramedSurgery o κ o f ν := by
  obtain ⟨f, ν, hK, hex⟩ := hκ.exists_isTubeExchange_of_isStrict hT hS
  exact ⟨f, ν, hK, hκ.isFramedTubes, hex⟩

end GraphClasper

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {γ : Set M}

namespace GraphClasper

/-- Through one system of solid tori the map realising the surgery is unique up to a
diffeomorphism supported near the clasper.  In a Hausdorff manifold without boundary, let `f`
and `f'` both realise the surgery along a system `κ` of solid tori of a graph clasper for `γ`,
each being the identity outside a compact subset of the neighbourhood `N` of the clasper.  Then
`f'` is `f` followed, on `γ`, by a diffeomorphism of the manifold which is the identity outside a
compact subset of `N`; so the two images of a link in `γ` correspond under a diffeomorphism that
moves only points near the clasper. -/
theorem IsSurgeryTube.exists_diffeomorph {G : GraphClasper o γ} {N : Set M}
    {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : IsFramedSurgery o κ o f ν) (h' : IsFramedSurgery o κ o f' ν') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p) :
    ∃ (g : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (C : Set M), IsCompact C ∧ C ⊆ N ∧
      (∀ p, p ∉ C → g p = p) ∧ ∀ p ∈ γ, g (f p) = f' p :=
  hκ.exists_diffeomorph_of_isTubeExchange h.2 h'.2 hK hKN hfK hK' hKN' hfK'

end GraphClasper

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}

namespace GraphClasper

/-- A tame clasper is tame in every neighbourhood of its surface, for instance in every union of
handlebodies with the clasper in its interior: given one map realising the surgery and an open
set `U` containing the surface, some map realising the surgery is the identity outside a compact
subset of `U`.  So tameness does not depend on the neighbourhood that an atlas happens to cover,
and a clasper tame in a neighbourhood is tame in every larger one. -/
theorem IsSurgeryMap.exists_supported_in {γ : Set M} {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) {U : Set M} (hU : IsOpen U) (hGU : G.carrier ⊆ U) :
    ∃ (f' : M → M) (K : Set M), G.IsSurgeryMap f' ∧ IsCompact K ∧ K ⊆ U ∧
      ∀ p, p ∉ K → f' p = p :=
  hf.exists_isSurgeryMap_subset hU hGU

omit [CompleteSpace E] in
/-- The map realising surgery is unique up to isotopy in its effect on links: two maps realising
surgery through one system of solid tori, each the identity outside a compact subset of the
neighbourhood of the clasper, carry a link to ambient isotopic links, in every Hausdorff
manifold, with or without boundary. -/
theorem IsSurgeryTube.equivalent {a c : ℕ} {P : Fin a × Bool → M} {L L₁ L₂ : Link I M P c}
    {G : GraphClasper o L.carrier} {N : Set M} {κ ν ν' : Fin G.numEdges × Bool → ℝ × ℂ → M}
    {f f' : M → M} (hκ : G.IsSurgeryTube N κ) (h : IsFramedSurgery o κ o f ν)
    (h' : IsFramedSurgery o κ o f' ν') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N) (hfK' : ∀ p, p ∉ K' → f' p = p)
    (h₁a : ∀ i t, L₁.arc i t = f (L.arc i t)) (h₁ : ∀ j s, L₁.toFun j s = f (L.toFun j s))
    (h₂a : ∀ i t, L₂.arc i t = f' (L.arc i t)) (h₂ : ∀ j s, L₂.toFun j s = f' (L.toFun j s)) :
    L₁.Equivalent L₂ :=
  Link.equivalent_of_isTubeRegluing hκ h.2 h'.2 hK hKN hfK hK' hKN' hfK' h₁a h₁ h₂a h₂

omit [CompleteSpace E] in
/-- The result depends on the framed link only up to its position in the complement of the link:
if a second system of solid tori of the clasper is the image of the first, up to numbering and
direction, under an orientation-preserving diffeomorphism supported in the neighbourhood of the
clasper which fixes the link, then maps realising surgery through the two systems, supported in
that neighbourhood, carry the link to ambient isotopic links. -/
theorem IsSurgeryTube.equivalent_of_diffeomorph {a c : ℕ} {P : Fin a × Bool → M}
    {L L₁ L₂ : Link I M P c} {G : GraphClasper o L.carrier} {N N' : Set M}
    {κ ν κ' ν' : Fin G.numEdges × Bool → ℝ × ℂ → M} {f f' : M → M}
    (hκ : G.IsSurgeryTube N κ) (hκ' : G.IsSurgeryTube N' κ') (hN' : N' ⊆ N)
    (h : IsFramedSurgery o κ o f ν) (h' : IsFramedSurgery o κ' o f' ν') {K K' : Set M}
    (hK : IsCompact K) (hKN : K ⊆ N) (hfK : ∀ p, p ∉ K → f p = p)
    (hK' : IsCompact K') (hKN' : K' ⊆ N') (hfK' : ∀ p, p ∉ K' → f' p = p)
    (Φ : M ≃ₘ⟮I, I⟯ M) (hor : o.Preserves o Φ) {C : Set M} (hC : IsCompact C) (hCN : C ⊆ N)
    (hΦC : ∀ p, p ∉ C → Φ p = p) (hΦL : ∀ p ∈ L.carrier, Φ p = p)
    (e : Fin G.numEdges × Bool ≃ Fin G.numEdges × Bool) (S : Fin G.numEdges × Bool → Bool)
    (hΦκ : ∀ z t (w : ℂ), ‖w‖ < 1 → Φ (κ z (t, w)) = κ' (e z) (turn (S z) (t, w)))
    (h₁a : ∀ i t, L₁.arc i t = f (L.arc i t)) (h₁ : ∀ j s, L₁.toFun j s = f (L.toFun j s))
    (h₂a : ∀ i t, L₂.arc i t = f' (L.arc i t)) (h₂ : ∀ j s, L₂.toFun j s = f' (L.toFun j s)) :
    L₁.Equivalent L₂ :=
  Link.equivalent_of_isTubeRegluing_of_diffeomorph hκ h.2 h'.2
    hκ'.isCompact_tubeCores.isClosed hK hKN hfK hK' (hKN'.trans hN') hfK' Φ hor hC hCN hΦC hΦL
    e S hΦκ h₁a h₁ h₂a h₂

omit [CompleteSpace E] in
/-- Surgery on a tame graph clasper for a link is well defined: the image of the link under a map
realising the surgery is a link with the same end points, and any two such maps, built on any
atlases of star charts, neighbourhoods and solid tori, give equivalent links.  So the choice of
the map in the predicate is harmless. -/
theorem IsSurgeryMap.exists_link_unique {a c : ℕ} {P : Fin a × Bool → M} {L : Link I M P c}
    {G : GraphClasper o L.carrier} {f : M → M} (hf : G.IsSurgeryMap f) :
    ∃ L₁ : Link I M P c, (∀ i t, L₁.arc i t = f (L.arc i t)) ∧
      (∀ j s, L₁.toFun j s = f (L.toFun j s)) ∧
      ∀ (f' : M → M) (L₂ : Link I M P c), G.IsSurgeryMap f' →
        (∀ i t, L₂.arc i t = f' (L.arc i t)) → (∀ j s, L₂.toFun j s = f' (L.toFun j s)) →
        L₁.Equivalent L₂ := by
  obtain ⟨L₁, h, ha, hc⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := L) hf
  exact ⟨L₁, ha, hc, fun f' L₂ hf' ha' hc' => h.equivalent ⟨f', hf', ha', hc'⟩⟩

end GraphClasper

end

/-! ### The framed link of the two discs joined by the standard band -/

/-- The framed link of the standard example: the tube around the first disk-leaf is the standard
solid torus, and the tube around the second is its image under the half turn of the band; both
lie in the union of the two chart domains. -/
theorem isSurgeryTube_stdTree :
    stdTree.IsSurgeryTube (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) :=
  isSurgeryTube_edgeTree _ _

/-- The two chart domains of the atlas with a half twist cover the same neighbourhood as those of
the atlas without it: the domain of a disk-leaf and its image under the half turn of the band. -/
theorem iUnion_twistChart_image :
    (⋃ c, twistChart c '' chartDomain c) = diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
  have h : stdFlip true '' diskLeafDomain = stdFlip false '' diskLeafDomain := by
    have e : stdFlip true = stdFlip false ∘ turn true :=
      funext fun q => turn_stdFlip true false true q
    rw [e, Set.image_comp, turn_image (fun _ hp => turnOver_mem_diskLeafDomain hp) true]
  rw [← h]
  ext p
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨l | d | v, hp⟩
    · exact l.elim0
    · fin_cases d
      · left
        have h : twistChart (Sum.inr (Sum.inl (0 : Fin 2))) '' chartDomain (nl := 0) (nn := 0)
            (Sum.inr (Sum.inl (0 : Fin 2))) = id '' diskLeafDomain := rfl
        simpa [h] using hp
      · right
        exact hp
    · exact v.elim0
  · rintro (h | h)
    · refine ⟨Sum.inr (Sum.inl 0), ?_⟩
      show p ∈ id '' diskLeafDomain
      rwa [Set.image_id]
    · exact ⟨Sum.inr (Sum.inl 1), h⟩

/-- The two atlases of the standard example give the same framed link.  The atlas with a half
twist in the band, `isAtlas_stdTree_twisted`, has the tubes `stdTube` and `stdFlip true ∘ stdTube`
in the same neighbourhood as the atlas without the twist, and `stdFlip true ∘ stdTube` is the
tube `stdFlip false ∘ stdTube` of the atlas without the twist with both coordinates reversed:
the same solid torus with the same parallels. -/
theorem isSurgeryTube_stdTree_twisted :
    stdTree.IsSurgeryTube (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)
        (fun x : Fin 1 × Bool => if x.2 then stdFlip true ∘ stdTube else stdTube) ∧
      ∀ (t : ℝ) (w : ℂ),
        (stdFlip true ∘ stdTube) (t, w) = (stdFlip false ∘ stdTube) (-t, (starRingEnd ℂ) w) := by
  refine ⟨⟨exEnds, fun _ => true, twistChart, isAtlas_stdTree_twisted,
    iUnion_twistChart_image.symm, ?_⟩, stdFlip_true_stdTube⟩
  rintro (l | d | ⟨v, k⟩) t w -
  · exact l.elim0
  · fin_cases d
    · show stdTube (t, w) = id (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero]
      rfl
    · show (stdFlip true ∘ stdTube) (t, w) = stdFlip true (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero]
      rfl
  · exact v.elim0

/-! ### The hexagonal ring: a strict graph clasper with a cycle -/

/-- The hexagonal ring has six nodes, six disk-leaves, no leaves and twelve edges. -/
theorem hexRing_counts : hexRing.numNodes = 6 ∧ hexRing.numDiskLeaves = 6 ∧
    hexRing.numLeaves = 0 ∧ hexRing.numEdges = 12 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The node `v` of the hexagonal ring is the standard disc turned by `60 v` degrees and centred
at the vertex `26/5 e^{iπv/3}` of a regular hexagon. -/
theorem hexRing_node_eq (v : Fin 6) : hexRing.node v =
    (fun p : ℝ × ℂ => (p.1, hexDir v * p.2 + 26 / 5 * hexDir v)) '' stdDisc := by
  have h : hexRing.node v = hexChart v (hexRe v) (hexIm v) '' stdDisc := rfl
  rw [h]
  exact Set.image_congr fun p _ => hexChart_hexRe_hexIm _ p

/-- The surface of the hexagonal ring is connected. -/
theorem isConnected_hexRing_carrier : IsConnected hexRing.carrier := by
  -- a node with its three edges, and a disk-leaf with its edge
  have hstar : IsPreconnected (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand) :=
    (starConvex_stdDisc_union_bands.isPathConnected
      (Or.inl zero_mem_stdDisc)).isConnected.isPreconnected
  have hleaf : IsPreconnected (stdDisc ∪ slotRot 0 '' stdBand) := by
    have h0 : slotRot 0 '' stdBand = stdBand := by
      rw [funext slotRot_zero, Set.image_id']
    rw [h0]
    exact IsPreconnected.union _ two_mem_stdDisc two_mem_stdBand convex_stdDisc.isPreconnected
      convex_stdBand.isPreconnected
  let S : Fin 6 → Set (ℝ × ℂ) := fun v =>
    hexChart v (hexRe v) (hexIm v) '' (stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand)
  let L : Fin 6 → Set (ℝ × ℂ) := fun v =>
    hexChart (v + 3) (2 * hexRe v) (2 * hexIm v) '' (stdDisc ∪ slotRot 0 '' stdBand)
  have hS : ∀ v, IsPreconnected (S v) := fun v =>
    hstar.image _ (continuous_rigidChart _ _).continuousOn
  have hL : ∀ v, IsPreconnected (L v) := fun v =>
    hleaf.image _ (continuous_rigidChart _ _).continuousOn
  -- the edges, seen from their ends
  have hedgeN : ∀ (v : Fin 6) (s : Fin 3), hexRing.edge (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 =
      hexChart v (hexRe v) (hexIm v) '' (slotRot s '' stdBand) := fun v s =>
    hexLatticeClasper_edge (Sum.inr (Sum.inr (v, s)))
  have hedgeD : ∀ v : Fin 6, hexRing.edge (hexRingEnds (Sum.inr (Sum.inl v))).1 =
      hexChart (v + 3) (2 * hexRe v) (2 * hexIm v) '' (slotRot 0 '' stdBand) := fun v =>
    hexLatticeClasper_edge (Sum.inr (Sum.inl v))
  have hedgeS : ∀ (v : Fin 6) (s : Fin 3),
      hexRing.edge (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 ⊆ S v := by
    intro v s
    rw [hedgeN]
    exact Set.image_mono fun q hq => Or.inr (Set.mem_iUnion.2 ⟨s, hq⟩)
  have hedgeL : ∀ v : Fin 6, hexRing.edge (hexRingEnds (Sum.inr (Sum.inl v))).1 ⊆ L v := by
    intro v
    rw [hedgeD]
    exact Set.image_mono Set.subset_union_right
  have hne : ∀ e, (hexRing.edge e).Nonempty := fun e =>
    (Set.Nonempty.image _ ⟨_, two_mem_stdBand⟩).image _
  -- the pieces are chained along the ring
  let T : Fin 6 → Set (ℝ × ℂ) := fun v => S v ∪ L v
  have hT : ∀ v, IsPreconnected (T v) := by
    intro v
    obtain ⟨p, hp⟩ := hne (hexRingEnds (Sum.inr (Sum.inr (v, 0)))).1
    have h1 : (hexRingEnds (Sum.inr (Sum.inr (v, 0)))).1 = (hexRingEnds (Sum.inr (Sum.inl v))).1 :=
      rfl
    exact IsPreconnected.union p (hedgeS v 0 hp) (hedgeL v (h1 ▸ hp)) (hS v) (hL v)
  have hlink : ∀ v : Fin 6, (T v ∩ T (v + 1)).Nonempty := by
    intro v
    obtain ⟨p, hp⟩ := hne (hexRingEnds (Sum.inr (Sum.inr (v, 1)))).1
    have h1 : ∀ v : Fin 6, (hexRingEnds (Sum.inr (Sum.inr (v, 1)))).1 =
        (hexRingEnds (Sum.inr (Sum.inr (v + 1, 2)))).1 := by decide
    exact ⟨p, Or.inl (hedgeS v 1 hp), Or.inl (hedgeS (v + 1) 2 (h1 v ▸ hp))⟩
  have hchain : ∀ i : Fin 6,
      Relation.ReflTransGen (fun i j : Fin 6 => (T i ∩ T j).Nonempty) 0 i := by
    intro i
    fin_cases i
    · exact .refl
    · exact .single (hlink 0)
    · exact (Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)
    · exact ((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)
    · exact (((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)).tail
        (hlink 3)
    · exact ((((Relation.ReflTransGen.single (hlink 0)).tail (hlink 1)).tail (hlink 2)).tail
        (hlink 3)).tail (hlink 4)
  have hchain' : ∀ i : Fin 6,
      Relation.ReflTransGen (fun i j : Fin 6 => (T i ∩ T j).Nonempty) i 0 := by
    intro i
    fin_cases i
    · exact .refl
    · exact ((((Relation.ReflTransGen.single (hlink 1)).tail (hlink 2)).tail (hlink 3)).tail
        (hlink 4)).tail (hlink 5)
    · exact (((Relation.ReflTransGen.single (hlink 2)).tail (hlink 3)).tail (hlink 4)).tail
        (hlink 5)
    · exact ((Relation.ReflTransGen.single (hlink 3)).tail (hlink 4)).tail (hlink 5)
    · exact (Relation.ReflTransGen.single (hlink 4)).tail (hlink 5)
    · exact .single (hlink 5)
  have hpre : IsPreconnected (⋃ v, T v) :=
    IsPreconnected.iUnion_of_reflTransGen hT fun i j => (hchain' i).trans (hchain j)
  -- the surface is the union of the pieces
  have hcar : hexRing.carrier = ⋃ v, T v := by
    apply Set.Subset.antisymm
    · rintro p (((hp | hp) | hp) | hp)
      · obtain ⟨l, -⟩ := Set.mem_iUnion.1 hp
        exact l.elim0
      · obtain ⟨d, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
        exact Set.mem_iUnion.2 ⟨d, Or.inr ⟨q, Or.inl hq, rfl⟩⟩
      · obtain ⟨v, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
        exact Set.mem_iUnion.2 ⟨v, Or.inl ⟨q, Or.inl hq, rfl⟩⟩
      · obtain ⟨e, he⟩ := Set.mem_iUnion.1 hp
        have h1 : ∀ e : Fin 12, ∃ v s, e = (hexRingEnds (Sum.inr (Sum.inr (v, s)))).1 := by decide
        obtain ⟨v, s, rfl⟩ := h1 e
        exact Set.mem_iUnion.2 ⟨v, Or.inl (hedgeS v s he)⟩
    · refine Set.iUnion_subset fun v => Set.union_subset ?_ ?_
      · rintro _ ⟨q, hq | hq, rfl⟩
        · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, q, hq, rfl⟩))
        · obtain ⟨s, hs⟩ := Set.mem_iUnion.1 hq
          refine Or.inr (Set.mem_iUnion.2 ⟨(hexRingEnds (Sum.inr (Sum.inr (v, s)))).1, ?_⟩)
          rw [hedgeN]
          exact ⟨q, hs, rfl⟩
      · rintro _ ⟨q, hq | hq, rfl⟩
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨v, q, hq, rfl⟩)))
        · refine Or.inr (Set.mem_iUnion.2 ⟨(hexRingEnds (Sum.inr (Sum.inl v))).1, ?_⟩)
          rw [hedgeD]
          exact ⟨q, hq, rfl⟩
  rw [hcar]
  exact ⟨⟨_, Set.mem_iUnion.2 ⟨0, Or.inl ⟨(0, 0), Or.inl zero_mem_stdDisc, rfl⟩⟩⟩, hpre⟩

/-- The hexagonal ring is strict: it is connected and has disk-leaves but no leaves. -/
theorem isStrict_hexRing : hexRing.IsStrict := by
  refine ⟨fun x hx => ⟨(0 : Fin 6), ?_⟩, rfl⟩
  rw [isConnected_hexRing_carrier.isPreconnected.connectedComponentIn hx]
  exact fun p hp => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(0 : Fin 6), hp⟩)))

/-- The hexagonal ring is not a tree clasper although its surface is connected: its six nodes
and the six edges between them form a closed ring around the vertical axis, so the union of its
nodes and edges is not simply connected. -/
theorem not_isTree_hexRing : ¬ hexRing.IsTree :=
  fun h => not_simplyConnectedSpace_hexRing h.2

/-- Example (a simple strict graph clasper with a cycle).  The hexagonal ring is a graph clasper
for the six vertical lines over the centres of its disk-leaves, one line through each.  Each
disk-leaf meets the lines in its centre only, so the clasper is simple; it is strict; and it is
not a tree clasper, its six nodes being joined in a ring. -/
theorem hexRingLines_spec :
    (∀ d : Fin 6, hexRingLines.diskLeaf d ∩ hexLines =
        {((0 : ℝ), (52 / 5 : ℂ) * hexDir ((d : ℕ) : ℤ))}) ∧
      hexRingLines.IsSimple ∧ hexRingLines.IsStrict ∧ ¬ hexRingLines.IsTree ∧
      hexRingLines.numNodes = 6 ∧ hexRingLines.numDiskLeaves = 6 := by
  have hleaf : ∀ d : Fin 6, hexRingLines.diskLeaf d ∩ hexLines =
      {((0 : ℝ), (52 / 5 : ℂ) * hexDir ((d : ℕ) : ℤ))} := by
    intro d
    have hd : hexRingLines.diskLeaf d =
        hexChart (hexRingDir (Sum.inr (Sum.inl d))) (hexRingRe (Sum.inr (Sum.inl d)))
          (hexRingIm (Sum.inr (Sum.inl d))) '' stdDisc := rfl
    have hzero : hexChart (hexRingDir (Sum.inr (Sum.inl d))) (hexRingRe (Sum.inr (Sum.inl d)))
        (hexRingIm (Sum.inr (Sum.inl d))) ((0 : ℝ), (0 : ℂ)) =
        ((0 : ℝ), (52 / 5 : ℂ) * hexDir ((d : ℕ) : ℤ)) := by
      show ((0 : ℝ), hexDir (hexRingDir (Sum.inr (Sum.inl d))) * (0 : ℂ) +
        hexPoint (2 * hexRe ((d : ℕ) : ℤ)) (2 * hexIm ((d : ℕ) : ℤ))) = _
      rw [mul_zero, zero_add, hexPoint_two_mul]
    rw [hd]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      have h0 := ((hexChart_hexRing_mem_hexLines_iff (Sum.inr (Sum.inl d))
        (stdDisc_subset_diskLeafDomain hp)).1 hx).2
      have hp0 : p = ((0 : ℝ), (0 : ℂ)) := Prod.ext hp.1 h0
      rw [hp0, hzero]
    · rintro rfl
      refine ⟨⟨_, zero_mem_stdDisc, hzero⟩, ?_⟩
      rw [← hzero]
      exact (hexChart_hexRing_mem_hexLines_iff (Sum.inr (Sum.inl d))
        (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 ⟨⟨d, rfl⟩, rfl⟩
  exact ⟨hleaf, fun d => ⟨_, hleaf d⟩, isStrict_hexRing,
    fun h => not_simplyConnectedSpace_hexRing h.2, rfl, rfl⟩

/-! ### Two components, one of them without a disk-leaf -/

/-- The incidences of the split pair: the edge `0` joins the disk-leaf with the leaf `0`, and the
edge `1` joins the leaves `1` and `2`. -/
def splitEnds : Fin 3 ⊕ Fin 1 ⊕ Fin 0 × Fin 3 ≃ Fin 2 × Bool where
  toFun := Sum.elim (fun l => if l = 0 then (0, true) else if l = 1 then (1, false) else (1, true))
    (Sum.elim (fun _ => (0, false)) (fun vs => vs.1.elim0))
  invFun eb := if eb.1 = 0 then (if eb.2 then Sum.inl 0 else Sum.inr (Sum.inl 0))
    else (if eb.2 then Sum.inl 2 else Sum.inl 1)
  left_inv := by decide
  right_inv := by decide

/-- The directions of the charts of the split pair: the disk-leaf and the leaf `1` look in the
direction `1`, the leaves `0` and `2` in the direction `-1`. -/
def splitDir : Fin 3 ⊕ Fin 1 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun l => if l = 1 then 0 else 3) (Sum.elim (fun _ => 0) (fun v => v.elim0))

/-- The first lattice coordinate of the centres of the charts of the split pair. -/
def splitRe : Fin 3 ⊕ Fin 1 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun l => if l = 1 then 0 else 2) (Sum.elim (fun _ => 0) (fun v => v.elim0))

/-- The second lattice coordinate of the centres of the charts of the split pair: `0` for the
disk-leaf and the leaf `0`, and `4` for the leaves `1` and `2`. -/
def splitIm : Fin 3 ⊕ Fin 1 ⊕ Fin 0 → ℤ :=
  Sum.elim (fun l => if l = 0 then 0 else 4) (Sum.elim (fun _ => 0) (fun v => v.elim0))

/-- The split pair: a flat graph clasper for the vertical line `stdAxis` in `ℝ × ℂ` with two
components.  The first is the standard disc, a disk-leaf which the line crosses once, joined by
the standard band to an annular leaf at `26/5`; the second, at the distance `52/5 √3` from the
first, is made of two annular leaves joined by a band. -/
noncomputable def splitPair : GraphClasper stdOr stdAxis :=
  hexLatticeClasper stdAxis splitEnds splitDir splitRe splitIm (by decide)
    (fun l p hp => by
      have h : ∀ l : Fin 3, 4 ≤ splitRe (Sum.inl l) ^ 2 + 3 * splitIm (Sum.inl l) ^ 2 := by decide
      exact hexChart_snd_ne_zero (h l)
        (norm_lt_of_mem_chartDomain (nd := 1) (nn := 0) (Sum.inl l) hp))
    (fun v => v.elim0)
    (fun _ => ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p _ => by
      rw [Finset.mem_singleton]
      show hexChart 0 0 0 p ∈ stdAxis ↔ p.2 = 0
      rw [hexChart_zero]
      rfl⟩)

/-- The split pair has a disk-leaf, three leaves and two edges. -/
theorem splitPair_counts : splitPair.numDiskLeaves = 1 ∧ splitPair.numLeaves = 3 ∧
    splitPair.numNodes = 0 ∧ splitPair.numEdges = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The disk-leaf of the split pair is the standard disc. -/
theorem splitPair_diskLeaf (d : Fin splitPair.numDiskLeaves) : splitPair.diskLeaf d = stdDisc := by
  show hexChart 0 0 0 '' stdDisc = stdDisc
  rw [hexChart_zero, Set.image_id]

/-- The split pair is simple: its disk-leaf meets the line in its centre only. -/
theorem isSimple_splitPair : splitPair.IsSimple := by
  intro d
  refine ⟨((0 : ℝ), (0 : ℂ)), ?_⟩
  rw [splitPair_diskLeaf]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact Prod.ext h1 h2
  · rintro rfl
    exact ⟨zero_mem_stdDisc, rfl⟩

/-- The component of the centre of the disk-leaf of the split pair contains the disk-leaf. -/
theorem splitPair_diskLeaf_subset (d : Fin splitPair.numDiskLeaves) :
    splitPair.diskLeaf d ⊆ connectedComponentIn splitPair.carrier (0, 0) := by
  have hsub : splitPair.diskLeaf d ⊆ splitPair.carrier := fun p hp =>
    Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨d, hp⟩)))
  rw [splitPair_diskLeaf] at hsub ⊢
  exact convex_stdDisc.isPreconnected.subset_connectedComponentIn zero_mem_stdDisc hsub

/-- The split pair is not admissible although it has a disk-leaf: the component made of the two
leaves `1` and `2` contains no disk-leaf. -/
theorem not_isAdmissible_splitPair : ¬ splitPair.IsAdmissible := by
  intro h
  obtain ⟨hr, hr2⟩ : 0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 :=
    ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩
  have hr3 : 17 / 10 < Real.sqrt 3 := by nlinarith
  -- the surface lies in two half-spaces
  have hcar : splitPair.carrier ⊆ {p : ℝ × ℂ | p.2.im < 8} ∪ {p : ℝ × ℂ | 8 < p.2.im} := by
    intro p hp
    obtain ⟨c, hc⟩ := exists_norm_sub_lt_of_mem_hexLatticeClasper hp
    have him : |(p.2 - hexPoint (splitRe c) (splitIm c)).im| < 21 / 5 :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hc
    rw [abs_lt, Complex.sub_im] at him
    have h04 : ∀ c, splitIm c = 0 ∨ splitIm c = 4 := by decide
    rcases h04 c with h0 | h4
    · left
      have e : (hexPoint (splitRe c) (splitIm c)).im = 0 := by simp [hexPoint, h0]
      rw [e] at him
      show p.2.im < 8
      linarith
    · right
      have e : (hexPoint (splitRe c) (splitIm c)).im = 13 / 5 * 4 * Real.sqrt 3 := by
        simp [hexPoint, h4]
      rw [e] at him
      show 8 < p.2.im
      nlinarith
  -- a point of the leaf `1`
  have h1 : ((0 : ℝ), (1 : ℂ)) ∈ stdAnnulus := by
    have := (real_mem_stdAnnulus_iff (r := 1) zero_le_one).2 ⟨by norm_num, by norm_num⟩
    simpa using this
  have hx : hexChart 0 0 4 (0, 1) ∈ splitPair.carrier :=
    Or.inl (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨(1 : Fin 3), (0, 1), h1, rfl⟩)))
  obtain ⟨d, hd⟩ := h _ hx
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ connectedComponentIn splitPair.carrier (hexChart 0 0 4 (0, 1)) :=
    hd (by rw [splitPair_diskLeaf]; exact zero_mem_stdDisc)
  have hV : hexChart 0 0 4 (0, 1) ∈ {p : ℝ × ℂ | 8 < p.2.im} := by
    show 8 < (hexDir 0 * 1 + hexPoint 0 4).im
    rw [hexDir_zero]
    simp [hexPoint]
    nlinarith
  have hsub := isPreconnected_connectedComponentIn.subset_right_of_subset_union
    (isOpen_lt (Complex.continuous_im.comp continuous_snd) continuous_const)
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
    (Set.disjoint_left.2 fun p (h1 : p.2.im < 8) (h2 : 8 < p.2.im) => lt_asymm h1 h2)
    ((connectedComponentIn_subset _ _).trans hcar)
    ⟨_, mem_connectedComponentIn hx, hV⟩
  have h8 : (8 : ℝ) < ((0 : ℝ), (0 : ℂ)).2.im := hsub h0
  norm_num at h8

/-! ### A tame tree clasper with a node -/

section YTree

variable {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- The Y-tree, with one node, three edges and three disk-leaves, is a strict tree clasper: its
surface is connected, its node with its three edges is star-shaped, and it has no leaves. -/
theorem isTree_yTree : (yTree γ hn hd).IsTree ∧ (yTree γ hn hd).IsStrict ∧
    (yTree γ hn hd).numNodes = 1 ∧ (yTree γ hn hd).numEdges = 3 ∧
    (yTree γ hn hd).numDiskLeaves = 3 := by
  have hc : IsConnected (yTree γ hn hd).carrier := isConnected_yTree_carrier
  refine ⟨⟨hc, ?_⟩, ⟨fun x hx => ⟨(0 : Fin 3), ?_⟩, rfl⟩, rfl, rfl, rfl⟩
  · have h : (⋃ v, (yTree γ hn hd).node v) ∪ ⋃ e, (yTree γ hn hd).edge e =
        stdDisc ∪ ⋃ k : Fin 3, slotRot k '' stdBand := by
      have h2 : (⋃ v, (yTree γ hn hd).node v) = stdDisc := by
        ext p
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨v, h⟩ => (yTree_node v).subset h,
          fun h => ⟨(0 : Fin 1), (yTree_node 0).superset h⟩⟩
      rw [h2]
      exact congrArg _ (Set.iUnion_congr fun e => yTree_edge e)
    rw [h]
    have := starConvex_stdDisc_union_bands.contractibleSpace ⟨_, Or.inl zero_mem_stdDisc⟩
    infer_instance
  · rw [hc.isPreconnected.connectedComponentIn hx]
    exact fun p hp => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨(0 : Fin 3), hp⟩)))

/-- A graph clasper with a node can be tame.  Surgery on the Y-tree is realised by a map of
`ℝ × ℂ`, which is not the identity: near the clasp of each of the three edges it is the surgery
map of that clasp.  At the node the framed link has three circles forming Borromean rings;
they lie in pairwise disjoint neighbourhoods of the three clasps. -/
theorem exists_isSurgeryMap_yTree_ne_id :
    ∃ f : ℝ × ℂ → ℝ × ℂ, (yTree γ hn hd).IsSurgeryMap f ∧ f ≠ id := by
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_yTree γ hn hd
  exact ⟨f, hf, fun h =>
    GraphClasper.not_isSurgeryMap_id (yTree γ hn hd) (by show 0 < 3; norm_num) (h ▸ hf)⟩

/-- The six solid tori of the Y-tree: at the node the standard solid tori at the three slots,
which are pairwise disjoint, and at each disk-leaf the image of the standard solid torus under
the chart of the disk-leaf, clasped with the solid torus at its slot. -/
theorem isSurgeryTube_yTree_slotTube :
    (yTree γ hn hd).IsSurgeryTube
      (nodeDomain ∪ ⋃ d : Fin 3, (fun p => slotRot d (stdFlip false p)) '' diskLeafDomain)
      (fun x p => slotRot x.1 (if x.2 then stdFlip false (stdTube p) else stdTube p)) :=
  isSurgeryTube_yTree

end YTree

/-! ### A tree clasper for a link in the 3-sphere -/

/-- The setting of the source: a graph clasper for a link in a compact, connected, oriented
3-manifold.  In the 3-sphere, `sphereEdge` is a graph clasper for the link `sphereLoops` of two
loops; it is the image of the two discs joined by the standard band, with one loop through each
disc.  It is a simple strict tree clasper with two disk-leaves and one edge, and it is tame. -/
theorem isTree_sphereEdge :
    sphereEdge.carrier = modelToSphere '' (stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand) ∧
      sphereEdge.IsTree ∧ sphereEdge.IsStrict ∧ sphereEdge.IsSimple ∧
      sphereEdge.numDiskLeaves = 2 ∧ sphereEdge.numEdges = 1 ∧
      ∃ f, sphereEdge.IsSurgeryMap f :=
  ⟨carrier_sphereEdge, sphereEdge_spec.1, sphereEdge_spec.2.1, sphereEdge_spec.2.2.1, rfl, rfl,
    exists_isSurgeryMap_sphereEdge⟩

/-! ### The link type of the framed link -/

/-- The framed link of the standard example is a Hopf link with the framings of the surface.  The
two components are the cores of the tubes `stdTube` and `stdFlip false ∘ stdTube`; their Gauss
linking integral `modelLinking` is `-4π`, so their linking number is `-1`.  The parallel
`t ↦ stdTube (t, 1)` of a component, which is its framing, has linking integral `0` with it: the
framing is the one of the flat surface.

The source shows the clasp in a figure only.  The signs that Cheptea, Habiro and Massuyeau print for
surgery along claspers belong to the linking number `1`, so the clasps here are probably the mirror
images of theirs. -/
theorem modelLinking_stdTree_tubes :
    stdTree.IsSurgeryTube (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)
        (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) ∧
      modelLinking (fun s => stdTube (s, 0)) (fun t => (stdFlip false ∘ stdTube) (t, 0)) =
        -(4 * Real.pi) ∧
      modelLinking (fun s => stdTube (s, 0)) (fun t => stdTube (t, 1)) = 0 := by
  refine ⟨isSurgeryTube_stdTree, modelLinking_stdTube_stdFlip, ?_⟩
  have h := modelLinking_stdTube_parallel (c := 1) one_pos
  rwa [Complex.ofReal_one] at h

section YTree

variable {γ : Set (ℝ × ℂ)} {hn : ∀ p ∈ nodeDomain, p ∉ γ}
  {hd : ∀ d : Fin 3, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, slotRot d (stdFlip false p) ∈ γ ↔ p.2 ∈ F}

/-- At the node of the Y-tree the framed link has the three components
`s ↦ slotRot k (stdTube (s, 0))`, the cores of the tubes at the three slots.  Any two of them
have linking integral `0`, as two components of Borromean rings have, although wherever two of
them cross in the projection to the plane the one at slot `k` lies above the one at slot
`k + 1`, by at least `1/4`. -/
theorem modelLinking_yTree_tubes {k k' : Fin 3} (h : k ≠ k') :
    (yTree γ hn hd).IsSurgeryTube
        (nodeDomain ∪ ⋃ d : Fin 3, (fun p => slotRot d (stdFlip false p)) '' diskLeafDomain)
        (fun x p => slotRot x.1 (if x.2 then stdFlip false (stdTube p) else stdTube p)) ∧
      modelLinking (fun s => slotRot k (stdTube (s, 0)))
        (fun t => slotRot k' (stdTube (t, 0))) = 0 ∧
      ∀ t t' : ℝ, (slotRot k (stdTube (t, 0))).2 = (slotRot (k + 1) (stdTube (t', 0))).2 →
        (stdTube (t', 0)).1 + 1 / 4 ≤ (stdTube (t, 0)).1 := by
  refine ⟨isSurgeryTube_yTree, modelLinking_slotRot_stdTube h, fun t t' ht => ?_⟩
  have hk : slotDir (k + 1) = slotDir k * ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
    rw [slotDir_succ, slotDir_one]
  have := slotRot_stdTube_core_height hk ht
  linarith [this.1, this.2]

end YTree

/-! ### Surgery on an edge clasps the strings through its ends -/

/-- The two discs joined by the standard band, as a graph clasper for the two loops
`Clasper.leafLoops`: one loop runs through each disk-leaf. -/
noncomputable def leafLoopsEdge : GraphClasper stdOr leafLoops.carrier :=
  edgeTree leafLoops.carrier (exChart_mem_iff_of_segments
    (fun _ hp => mem_carrier_leafLoops_iff hp) fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp)

/-- The standard annulus joined by the standard band to a disc, as a graph clasper for the two
loops `Clasper.leafLoops`: the first loop runs through the hole of the leaf, the second through
the disk-leaf. -/
noncomputable def leafLoopsLeafEdge : GraphClasper stdOr leafLoops.carrier :=
  leafEdge leafLoops.carrier
    (fun p hp h => by
      have h0 := (mem_carrier_leafLoops_iff hp.1).1 h
      have h1 : (2 / 5 : ℝ) < ‖p.2‖ := hp.2
      rw [h0, norm_zero] at h1
      norm_num at h1)
    ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ, norm_zero]; norm_num,
      fun p hp => by rw [stdFlip_mem_carrier_leafLoops_iff hp, Finset.mem_singleton]⟩

/-- Example (a clasp: the source's Remark 2.4, and its Proposition 2.2 for the edge from a leaf
to a disk-leaf).  The map `Clasper.claspSurgery`, which is given by formulas, realises surgery
on the two discs joined by the standard band, and on the annulus joined by the band to a disc,
for the two loops through the two ends of the edge.  It fixes the first loop and drags the
second, which runs through the second disk-leaf, along the edge and once around the first end:
the two loops have linking integral `0`, their images `4π`, so that the linking number goes
from `0` to `1`. -/
theorem isSurgeryMap_claspSurgery_loops :
    leafLoopsEdge.IsSurgeryMap claspSurgery ∧ leafLoopsLeafEdge.IsSurgeryMap claspSurgery ∧
      (∀ t, claspSurgery (leafLoops 0 t) = leafLoops 0 t) ∧
      modelLinking (leafLoops 0) (leafLoops 1) = 0 ∧
      modelLinking (fun t => claspSurgery (leafLoops 0 t))
        (fun t => claspSurgery (leafLoops 1 t)) = 4 * Real.pi :=
  ⟨.of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
      ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩,
    isSurgeryMap_leafEdge_claspSurgery _ _ _, claspSurgery_leafLoop, modelLinking_leafLoops,
    modelLinking_claspSurgery_leafLoops⟩

/-- The first loop meets the chart domain of the first disk-leaf of the standard edge in the
vertical segment over its centre, and it does not meet the chart domain of the second
disk-leaf. -/
theorem exChart_mem_range_leafLoop (d : Fin 2) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ Set.range leafLoop ↔ p.2 ∈ F := by
  fin_cases d
  · refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
    rw [Finset.mem_singleton]
    show p ∈ Set.range leafLoop ↔ _
    constructor
    · rintro ⟨t, rfl⟩
      exact leafLoop_snd_eq_zero_of_mem hp
    · intro h
      have h1 : |p.1| < 1 := by
        rcases hp with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · exact h1
      obtain ⟨t, ht⟩ := exists_leafLoop_eq h1
      exact ⟨t, ht.trans (Prod.ext rfl h.symm)⟩
  · refine ⟨∅, fun ζ hζ => absurd hζ (Finset.notMem_empty ζ), fun p hp => ?_⟩
    show stdFlip false p ∈ Set.range leafLoop ↔ _
    refine iff_of_false ?_ (Finset.notMem_empty _)
    rintro ⟨t, ht⟩
    apply stdFlip_leafLoop_notMem t
    rw [ht, stdFlip_stdFlip]
    exact hp

/-- The two discs joined by the standard band, as a graph clasper for the first loop alone: the
loop runs through the first disk-leaf, and no strand runs through the second. -/
noncomputable def leafLoopEdge : GraphClasper stdOr (Set.range leafLoop) :=
  edgeTree _ exChart_mem_range_leafLoop

/-- Example (a trivial disk-leaf: the source's Proposition 3.4 in an instance).  The second
disk-leaf of the clasper `leafLoopEdge` does not meet the loop, and surgery on the clasper leaves
the loop as it is: the map `Clasper.claspSurgery` realises the surgery and fixes every point of
the loop.  With a second loop through the second disk-leaf the same map clasps the two
(`isSurgeryMap_claspSurgery_loops`). -/
theorem isSurgeryMap_claspSurgery_trivial_diskLeaf :
    leafLoopEdge.IsSurgeryMap claspSurgery ∧
      leafLoopEdge.diskLeaf (1 : Fin 2) ∩ Set.range leafLoop = ∅ ∧
      ∀ t, claspSurgery (leafLoop t) = leafLoop t := by
  refine ⟨.of_isTubeRegluing (isSurgeryTube_edgeTree _ _)
    ⟨claspSurgery_spec.1, isTubeRegluing_of_t2 claspSurgery_spec.2⟩, ?_,
    claspSurgery_leafLoop⟩
  have h : leafLoopEdge.diskLeaf (1 : Fin 2) = stdFlip false '' stdDisc := rfl
  rw [h, Set.eq_empty_iff_forall_notMem]
  rintro p ⟨⟨q, hq, rfl⟩, t, ht⟩
  apply stdFlip_leafLoop_notMem t
  rw [ht, stdFlip_stdFlip]
  exact stdDisc_subset_diskLeafDomain hq

/-! ### The examples with their values -/

/-- The first example, with values.  There is a graph clasper for the two lines with a disk-leaf
that is the standard disc and an edge that is the standard band.  The disk-leaf contains the
centre `(0, 0)` and lies in the domain of a disk-leaf chart; the edge contains the midpoint
`(0, 13/5)` of the band and lies in the box around the band and in the box on which the charts
at its two ends overlap. -/
theorem exists_graphClasper_disc_band :
    ∃ (G : GraphClasper stdOr stdLines) (d : Fin G.numDiskLeaves) (e : Fin G.numEdges),
      G.diskLeaf d = stdDisc ∧ G.edge e = stdBand ∧
      ((0 : ℝ), (0 : ℂ)) ∈ G.diskLeaf d ∧ G.diskLeaf d ⊆ diskLeafDomain ∧
      ((0 : ℝ), (13 / 5 : ℂ)) ∈ G.edge e ∧ G.edge e ⊆ stdStrip ∧ G.edge e ⊆ stdOverlap := by
  have hd : stdTree.diskLeaf (0 : Fin 2) = stdDisc := Set.image_id _
  have he : stdTree.edge (0 : Fin 1) = stdBand := rfl
  refine ⟨stdTree, (0 : Fin 2), (0 : Fin 1), hd, he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd]
    exact zero_mem_stdDisc
  · rw [hd]
    exact stdDisc_subset_diskLeafDomain
  · rw [he, mem_stdBand_iff]
    have h1 : (13 / 5 : ℂ).re = 13 / 5 := by norm_num
    have h2 : (13 / 5 : ℂ).im = 0 := by norm_num
    refine ⟨rfl, ?_, ?_⟩
    · show (13 / 5 : ℂ).re ∈ Set.Icc (2 : ℝ) (16 / 5)
      rw [h1]
      constructor <;> norm_num
    · show (13 / 5 : ℂ).im ∈ Set.Icc (-(21 / 10) : ℝ) (21 / 10)
      rw [h2]
      constructor <;> norm_num
  · rw [he]
    exact stdBand_subset_stdStrip
  · rw [he]
    exact stdBand_subset_stdOverlap

/-- The second example, with values.  There is a graph clasper for the vertical line over `0`
with an annular leaf, the image of the standard annulus under the half turn of the band.  The
leaf contains the points at the distances `1/2` and `1` from the centre of its hole, but not the
point at the distance `2/5`, which lies in the hole; and it lies in the image of the domain of a
leaf chart. -/
theorem exists_graphClasper_annulus :
    ∃ (G : GraphClasper stdOr stdAxis) (l : Fin G.numLeaves),
      G.leaf l = stdFlip false '' stdAnnulus ∧
      stdFlip false ((0 : ℝ), (1 / 2 : ℂ)) ∈ G.leaf l ∧
      stdFlip false ((0 : ℝ), (1 : ℂ)) ∈ G.leaf l ∧
      stdFlip false ((0 : ℝ), (2 / 5 : ℂ)) ∉ G.leaf l ∧
      G.leaf l ⊆ stdFlip false '' leafDomain := by
  have hl : mixedTree.leaf (0 : Fin 1) = stdFlip false '' stdAnnulus := rfl
  have h1 : ((0 : ℝ), (1 : ℂ)) ∈ stdAnnulus := by
    have := (real_mem_stdAnnulus_iff (r := 1) zero_le_one).2 ⟨by norm_num, by norm_num⟩
    simpa using this
  have h2 : ((0 : ℝ), (2 / 5 : ℂ)) ∉ stdAnnulus := by
    intro h
    have e : ((2 / 5 : ℝ) : ℂ) = 2 / 5 := by push_cast; ring
    rw [← e] at h
    have := ((real_mem_stdAnnulus_iff (r := 2 / 5) (by norm_num)).1 h).1
    norm_num at this
  refine ⟨mixedTree, (0 : Fin 1), hl, ?_, ?_, ?_, ?_⟩
  · rw [hl]
    exact Set.mem_image_of_mem _ stdAnnulus_hole.1
  · rw [hl]
    exact Set.mem_image_of_mem _ h1
  · rw [hl]
    rintro ⟨q, hq, hqe⟩
    have := congrArg (stdFlip false) hqe
    rw [stdFlip_stdFlip, stdFlip_stdFlip] at this
    exact h2 (this ▸ hq)
  · rw [hl]
    exact Set.image_mono stdAnnulus_subset_leafDomain

/-- The third example, with values.  There is a graph clasper for the empty set with a node that
is the standard disc and an edge that is the standard band turned to slot `1`.  The node
contains the centre `(0, 0)` and lies in the domain of a node chart; the edge at slot `1` does
not pass through the point `(0, -5/2)`, which lies opposite to slot `0`. -/
theorem exists_graphClasper_node :
    ∃ (G : GraphClasper stdOr (∅ : Set (ℝ × ℂ))) (v : Fin G.numNodes) (e : Fin G.numEdges),
      G.node v = stdDisc ∧ G.edge e = slotRot 1 '' stdBand ∧
      ((0 : ℝ), (0 : ℂ)) ∈ G.node v ∧ G.node v ⊆ nodeDomain ∧
      ((0 : ℝ), (-(5 / 2) : ℂ)) ∉ G.edge e := by
  refine ⟨flatY ∅ (fun _ _ _ h => h) (fun _ _ h => h), (0 : Fin 1), (1 : Fin 3), rfl, rfl,
    zero_mem_stdDisc, stdDisc_subset_nodeDomain, ?_⟩
  rintro ⟨q, hq, hqe⟩
  have h2 : 2 ≤ q.2.re := hq.2.1
  have hz : slotDir 1 * q.2 = -(5 / 2) := congrArg Prod.snd hqe
  rw [slotDir_one] at hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im] at hre him
  have e1 : (5 / 2 : ℂ).re = 5 / 2 := by norm_num
  have e2 : (5 / 2 : ℂ).im = 0 := by norm_num
  rw [e1] at hre
  rw [e2] at him
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hy : q.2.im = Real.sqrt 3 * q.2.re := by linarith
  have h3 : Real.sqrt 3 / 2 * q.2.im = 3 / 2 * q.2.re := by
    rw [hy]
    linear_combination (q.2.re / 2) * hs
  linarith

/-! ### Surgery on the two discs joined by the standard band -/

/-- In the chart of the first disk-leaf of the standard example, which is the identity, the core
of the solid torus at that disk-leaf crosses the band at the point `3` and the disk-leaf at the
point `-1`. -/
theorem stdTube_mem_stdTree : (∀ e, stdTube (0, 0) ∈ stdTree.edge e) ∧
    stdTube (Real.pi, 0) ∈ stdTree.diskLeaf (0 : Fin 2) := by
  constructor
  · intro e
    show stdTube (0, 0) ∈ stdBand
    rw [stdTube_zero, mem_stdBand_iff]
    norm_num
  · show stdTube (Real.pi, 0) ∈ id '' stdDisc
    rw [Set.image_id, stdTube_core]
    have h3 : Real.sin (3 * Real.pi) = 0 := by
      have := Real.sin_nat_mul_pi 3
      simpa using this
    rw [h3, Real.cos_pi, Real.sin_pi]
    have : ((-(0 / 4) : ℝ), (⟨1 + 2 * -1, 2 * 0⟩ : ℂ)) = ((0 : ℝ), ((-1 : ℝ) : ℂ)) := by
      refine Prod.ext (by simp) (Complex.ext ?_ ?_)
      · show (1 + 2 * -1 : ℝ) = ((-1 : ℝ) : ℂ).re
        rw [Complex.ofReal_re]
        norm_num
      · show (2 * 0 : ℝ) = ((-1 : ℝ) : ℂ).im
        rw [Complex.ofReal_im]
        norm_num
    rw [this]
    exact mem_stdDisc_of_norm_le_two (by simp)

/-- The standard tree clasper for the two lines is tame, and a map which realises surgery on it
is not the identity. -/
theorem exists_isSurgeryMap_stdTree : ∃ f : ℝ × ℂ → ℝ × ℂ, stdTree.IsSurgeryMap f ∧ f ≠ id := by
  obtain ⟨f, hf, -⟩ := exists_isSurgeryMap_edgeTree stdLines exChart_mem_stdLines
  exact ⟨f, hf, fun h => not_isSurgeryMap_id_stdTree (h ▸ hf)⟩

/-! ### The framing in the standard example -/

/-- Where the core of the standard solid torus crosses the surface of the standard example, the
framing parallel `t ↦ stdTube (t, 1)` crosses it too, next to the core: at the parameter `π/3`,
where the core enters the band, the parallel lies in the band, and at the parameter `π`, where
the core crosses the first disk-leaf at the point `-1`, the parallel crosses it at the point
`-21/20`.  So the framing is that of the surface. -/
theorem stdTube_parallel_stdTree : (∀ e, stdTube (Real.pi / 3, 1) ∈ stdTree.edge e) ∧
    stdTube (Real.pi, 1) = (0, -(21 / 20)) ∧
    stdTube (Real.pi, 1) ∈ stdTree.diskLeaf (0 : Fin 2) := by
  have h3 : Real.sin (3 * Real.pi) = 0 := by
    have := Real.sin_nat_mul_pi 3
    simpa using this
  have hval : stdTube (Real.pi, 1) = (0, -(21 / 20)) := by
    rw [stdTube_apply, h3, Real.cos_pi, Real.sin_pi]
    refine Prod.ext (by simp) (Complex.ext ?_ ?_)
    · simp
      norm_num
    · simp
  refine ⟨fun e => ?_, hval, ?_⟩
  · show stdTube (Real.pi / 3, 1) ∈ stdBand
    have hs : Real.sin (3 * (Real.pi / 3)) = 0 := by
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.sin_pi]
    have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have h3ub : Real.sqrt 3 < 2 := by nlinarith
    rw [stdTube_apply, hs, Real.cos_pi_div_three, Real.sin_pi_div_three, mem_stdBand_iff]
    simp only [Complex.one_re, Complex.one_im, Set.mem_Icc]
    refine ⟨by simp, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · norm_num
    · norm_num
    · nlinarith
    · nlinarith
  · show stdTube (Real.pi, 1) ∈ id '' stdDisc
    rw [Set.image_id, hval]
    refine mem_stdDisc_of_norm_le_two ?_
    rw [norm_neg]
    have e : ((21 / 20 : ℝ) : ℂ) = 21 / 20 := by
      push_cast
      ring
    rw [← e, Complex.norm_real]
    norm_num

/-! ### The folded clasper: a node joined with itself by a half-twisted band -/

/-- The folded clasper has one node, one disk-leaf, no leaf and two edges. -/
theorem moebiusLoop_counts : moebiusLoop.numNodes = 1 ∧ moebiusLoop.numDiskLeaves = 1 ∧
    moebiusLoop.numLeaves = 0 ∧ moebiusLoop.numEdges = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The fold carries the centre of the standard disc to the point `133/10` of height `0`, and
the points over it to the points over that one, at the same heights. -/
theorem moebiusFold_axis (h : ℝ) : moebiusFold (h, 0) = (h, 133 / 10) := by
  unfold moebiusFold
  refine Prod.ext (by simp) ?_
  simp
  norm_num

/-- The node of the folded clasper is the image of the standard disc under the fold, and its
edge `1` is the image of the band at slot `1` of the standard disc, and also of the band at
slot `2`: the fold carries the point `slotRot 1 q` and the point `slotRot 2 (stdFlip true q)`,
which lies at the opposite height, to the same point.  So this edge joins the node with itself
and its band is half-twisted. -/
theorem moebiusLoop_node_edge : moebiusLoop.node (0 : Fin 1) = moebiusFold '' stdDisc ∧
    moebiusLoop.edge (1 : Fin 2) = moebiusFold '' (slotRot 1 '' stdBand) ∧
    moebiusLoop.edge (1 : Fin 2) = moebiusFold '' (slotRot 2 '' stdBand) ∧
    ∀ q, moebiusFold (slotRot 1 q) = moebiusFold (slotRot 2 (stdFlip true q)) :=
  ⟨rfl, rfl, moebiusFold_image_slotRot_two.symm, fun q => by
    rw [← moebiusDeck_two_slotRot, moebiusFold_moebiusDeck]⟩

/-- The folded clasper is not a tree clasper: its node and the edge from the node to itself
form a closed band around the vertical axis, so the union of its node and edges is not simply
connected. -/
theorem not_isTree_moebiusLoop : ¬ moebiusLoop.IsTree :=
  fun h => not_simplyConnectedSpace_moebiusLoop h.2

/-- In every atlas of the folded clasper some edge has both its ends at the node and a
half-twisted band, and the star chart of the node is not injective on its domain.  So an edge of
a graph clasper may join a node with itself, and the half twist of its band does not depend on
the choice of the atlas: the node and this band form a Möbius band. -/
theorem moebiusLoop_atlas {ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool}
    {twist : Fin 2 → Bool} {χ : Fin 0 ⊕ Fin 1 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas stdOr (∅ : Set (ℝ × ℂ)) moebiusLoop.leaf moebiusLoop.diskLeaf moebiusLoop.node
      moebiusLoop.edge ends twist χ) :
    (∃ e, (∀ b, endConstituent (ends.symm (e, b)) = Sum.inr (Sum.inr 0)) ∧ twist e = true) ∧
      ¬ Set.InjOn (χ (Sum.inr (Sum.inr 0))) nodeDomain :=
  ⟨moebiusLoop_twist h, moebiusLoop_not_injOn h⟩

/-- There is a graph clasper for the empty link in `ℝ × ℂ` with one node, one disk-leaf and two
edges, not a tree clasper, such that in every atlas of it some edge has both its ends at the
same constituent and its band is half-twisted. -/
theorem exists_graphClasper_loop : ∃ G : GraphClasper stdOr (∅ : Set (ℝ × ℂ)),
    G.numNodes = 1 ∧ G.numDiskLeaves = 1 ∧ G.numLeaves = 0 ∧ G.numEdges = 2 ∧ ¬ G.IsTree ∧
    ∀ ends twist χ, IsAtlas stdOr ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ →
      ∃ e, endConstituent (ends.symm (e, false)) = endConstituent (ends.symm (e, true)) ∧
        twist e = true :=
  ⟨moebiusLoop, rfl, rfl, rfl, rfl, not_isTree_moebiusLoop, fun ends twist χ h => by
    obtain ⟨e, he, ht⟩ := moebiusLoop_twist h
    exact ⟨e, (he false).trans (he true).symm, ht⟩⟩

/-! ### Admissible and simple graph claspers: further values -/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A connected graph clasper is admissible exactly when it has a disk-leaf: its surface is its
only component.  The surface need not be a tree. -/
theorem GraphClasper.isAdmissible_iff_of_isConnected {G : GraphClasper o γ}
    (hc : IsConnected G.carrier) : G.IsAdmissible ↔ 0 < G.numDiskLeaves := by
  obtain ⟨x, hx⟩ := hc.nonempty
  constructor
  · intro h
    obtain ⟨d, -⟩ := h x hx
    exact d.pos
  · intro h y hy
    refine ⟨⟨0, h⟩, ?_⟩
    rw [hc.isPreconnected.connectedComponentIn hy]
    intro p hp
    exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨_, hp⟩)))

/-- The empty graph clasper is admissible, having no components, and simple, having no
disk-leaves. -/
theorem GraphClasper.isAdmissible_emptyClasper :
    (emptyClasper o γ).IsAdmissible ∧ (emptyClasper o γ).IsSimple :=
  ⟨isStrict_emptyClasper.1, fun d => d.elim0⟩

end

/-- The standard example, two disk-leaves joined by an edge, is admissible: its one component
contains both disk-leaves. -/
theorem isAdmissible_stdTree : stdTree.IsAdmissible :=
  (GraphClasper.isAdmissible_iff_of_isConnected isConnected_stdTree_carrier).2
    (by show 0 < 2; norm_num)

/-- The hexagonal ring is admissible although it is not a tree clasper: admissibility asks for a
disk-leaf in each component of the surface, not for a tree. -/
theorem isAdmissible_hexRing : hexRing.IsAdmissible ∧ ¬ hexRing.IsTree :=
  ⟨(GraphClasper.isAdmissible_iff_of_isConnected isConnected_hexRing_carrier).2
    (by show 0 < 6; norm_num), not_isTree_hexRing⟩

/-- The two discs joined by the standard band, as a graph clasper for the empty link, are
admissible but not simple: admissibility does not depend on the link, simplicity does. -/
theorem isAdmissible_trivialTree : trivialTree.IsAdmissible ∧ ¬ trivialTree.IsSimple := by
  have hc : IsConnected trivialTree.carrier := isConnected_stdTree_carrier
  exact ⟨(GraphClasper.isAdmissible_iff_of_isConnected hc).2 (by show 0 < 2; norm_num),
    not_isSimple_trivialTree⟩

/-- The annulus joined by the standard band to a disc, for the two loops, is admissible, its one
component containing the disk-leaf, but it is not strict: it has a leaf. -/
theorem isAdmissible_leafLoopsLeafEdge :
    leafLoopsLeafEdge.IsAdmissible ∧ ¬ leafLoopsLeafEdge.IsStrict :=
  ⟨isAdmissible_leafEdge, fun h => absurd h.2 (by show (1 : ℕ) ≠ 0; norm_num)⟩

/-- The two discs joined by the standard band form a simple graph clasper for the two loops:
each loop runs once through its disk-leaf. -/
theorem isSimple_leafLoopsEdge : leafLoopsEdge.IsSimple :=
  isSimple_edgeTree (fun _ hp => mem_carrier_leafLoops_iff hp)
    fun _ hp => stdFlip_mem_carrier_leafLoops_iff hp

/-- The annulus joined by the standard band to a disc is a simple graph clasper for the two
loops: the loop through the hole of the leaf does not count, and the disk-leaf meets the other
loop in the one point `(0, 26/5)`. -/
theorem isSimple_leafLoopsLeafEdge : leafLoopsLeafEdge.IsSimple := by
  intro d
  refine ⟨(0, 26 / 5), ?_⟩
  have h : leafLoopsLeafEdge.diskLeaf d = stdFlip false '' stdDisc := leafEdge_diskLeaf d
  rw [h]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hpγ⟩
    have hq2 : q.2 = 0 :=
      (stdFlip_mem_carrier_leafLoops_iff (stdDisc_subset_diskLeafDomain hq)).1 hpγ
    rw [stdFlip_false]
    exact Prod.ext hq.1 (by simp [hq2])
  · rintro rfl
    refine ⟨⟨(0, 0), zero_mem_stdDisc, ?_⟩, ?_⟩
    · rw [stdFlip_false]
      simp
    · have h0 := (stdFlip_mem_carrier_leafLoops_iff
        (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 rfl
      rw [stdFlip_false] at h0
      simpa using h0

end Clasper
