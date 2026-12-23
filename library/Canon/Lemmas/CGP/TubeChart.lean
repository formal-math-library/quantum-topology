/-
The chart of the tubes around the vertical segments of a cylinder over a decorated surface.
-/
import Canon.Lemmas.CGP.CylinderPoint
import Canon.Lemmas.CGP.MarkDiscs
import Canon.RibbonGraph.Boundary

/-!
# Tubes around the vertical segments of a cylinder

Let `S` be a decorated surface with numbered marked points and a disc around each of them
(`CGP.MarkDiscs`).  In the cube, the `i`-th of the `n` marked points is drawn at the position
`CGP.tubeCentre n i` of the square, and the open square `CGP.tube n i` around this position is
sent into the disc of the point by the rescaling `D.planeCoord i`.  Together with the height
this gives the map `D.chart` from the tubes over these squares into the cylinder over `S`,
which is a product over every tube.

## Main definitions

* `CGP.tubeCentre`, `CGP.tube`: the positions of `n` points in the square and disjoint open
  squares around them.
* `CGP.MarkDiscs.planeCoord`, `CGP.MarkDiscs.planeMap`: the rescaling of a square onto a part
  of a disc, and the resulting map from the union of the squares to the surface.
* `CGP.MarkDiscs.chart`, `CGP.MarkDiscs.nhd`: the map into the cylinder and its domain.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Metric

noncomputable section

namespace CGP

/-- The plane `ℝ × ℝ` as the Euclidean plane: `(x, y) ↦ !₂[x, y]`. -/
def planeEuclid : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).symm

/-- The first coordinate of the point of the Euclidean plane over `(x, y)` is `x`. -/
@[simp]
theorem planeEuclid_apply_zero (v : ℝ × ℝ) : planeEuclid v 0 = v.1 := by
  simp [planeEuclid]

/-- The second coordinate of the point of the Euclidean plane over `(x, y)` is `y`. -/
@[simp]
theorem planeEuclid_apply_one (v : ℝ × ℝ) : planeEuclid v 1 = v.2 := by
  simp [planeEuclid]

/-- The point of the Euclidean plane over `(x, y)` is `!₂[x, y]`. -/
theorem planeEuclid_apply (v : ℝ × ℝ) : planeEuclid v = !₂[v.1, v.2] := by
  ext i
  fin_cases i <;> simp

/-- The square of the norm of a point of the Euclidean plane. -/
theorem norm_planeEuclid_sq (v : ℝ × ℝ) : ‖planeEuclid v‖ ^ 2 = v.1 ^ 2 + v.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The position in the open square of the `i`-th of `n` points: they are spread on the
horizontal line at the middle of the square. -/
def tubeCentre (n : ℕ) (i : Fin n) : ℝ × ℝ :=
  (((i : ℕ) + 1 : ℝ) / (n + 1), 1 / 2)

/-- The half-width of the squares around `n` points of the square. -/
def tubeWidth (n : ℕ) : ℝ :=
  1 / (2 * (n + 1))

/-- The half-width of the squares around the points is positive. -/
theorem tubeWidth_pos (n : ℕ) : 0 < tubeWidth n := by
  unfold tubeWidth
  positivity

/-- The open square around the position of the `i`-th of `n` points. -/
def tube (n : ℕ) (i : Fin n) : Set (ℝ × ℝ) :=
  {q | |q.1 - (tubeCentre n i).1| < tubeWidth n ∧ |q.2 - (tubeCentre n i).2| < tubeWidth n}

/-- The open square around the position of a point is open. -/
theorem isOpen_tube (n : ℕ) (i : Fin n) : IsOpen (tube n i) := by
  exact (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const))
    continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)

/-- The position of the `i`-th point lies in the open square around it. -/
theorem tubeCentre_mem_tube (n : ℕ) (i : Fin n) : tubeCentre n i ∈ tube n i := by
  simp [tube, tubeWidth_pos]

/-- A point at a distance less than the half-width from the `i`-th position, in both
coordinates, lies in the square around this position. -/
theorem add_mem_tube {n : ℕ} (i : Fin n) {a b : ℝ} (ha : |a| < tubeWidth n)
    (hb : |b| < tubeWidth n) :
    ((tubeCentre n i).1 + a, (tubeCentre n i).2 + b) ∈ tube n i := by
  constructor
  · show |(tubeCentre n i).1 + a - (tubeCentre n i).1| < tubeWidth n
    rwa [add_sub_cancel_left]
  · show |(tubeCentre n i).2 + b - (tubeCentre n i).2| < tubeWidth n
    rwa [add_sub_cancel_left]

/-- The positions lie in the open square. -/
theorem tubeCentre_mem_openSquare (n : ℕ) (i : Fin n) :
    tubeCentre n i ∈ RibbonGraphB.openSquare := by
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⟨by unfold tubeCentre; positivity, ?_⟩, by norm_num [tubeCentre],
    by norm_num [tubeCentre]⟩
  show ((i : ℕ) + 1 : ℝ) / (n + 1) < 1
  rw [div_lt_one hn]
  linarith

/-- The squares around distinct positions are disjoint. -/
theorem eq_of_mem_tube {n : ℕ} {i j : Fin n} {q : ℝ × ℝ} (hi : q ∈ tube n i)
    (hj : q ∈ tube n j) : i = j := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := abs_lt.1 hi.1
  have h2 := abs_lt.1 hj.1
  have hw : tubeWidth n * (n + 1) = 1 / 2 := by
    unfold tubeWidth
    field_simp
  have key : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| < 1 := by
    have e1 : (tubeCentre n i).1 * (n + 1) = (i : ℕ) + 1 := by
      unfold tubeCentre
      field_simp
    have e2 : (tubeCentre n j).1 * (n + 1) = (j : ℕ) + 1 := by
      unfold tubeCentre
      field_simp
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  apply Fin.ext
  have h3 : |(((i : ℕ) : ℤ) : ℝ) - (((j : ℕ) : ℤ) : ℝ)| < 1 := by exact_mod_cast key
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff,
    sub_eq_zero] at h3
  exact_mod_cast h3

namespace MarkDiscs

variable {r : ℕ} {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The factor by which the squares of the cube are rescaled into the discs. -/
def scale : ℝ :=
  D.radius * (n + 1)

/-- The factor by which the squares are rescaled into the discs is positive. -/
theorem scale_pos : 0 < D.scale := by
  unfold scale
  have := D.radius_pos
  positivity

/-- The rescaling of the plane which sends the position of the `i`-th point to the origin and
the square around it into the disc of radius `D.radius`. -/
def planeCoord (i : Fin n) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeEuclid (D.scale • (q - tubeCentre n i))

/-- The rescaling of the plane sends the position of the `i`-th point to the origin. -/
@[simp]
theorem planeCoord_tubeCentre (i : Fin n) : D.planeCoord i (tubeCentre n i) = 0 := by
  simp [planeCoord]

/-- The rescaling of the plane around the `i`-th position is injective. -/
theorem planeCoord_injective (i : Fin n) : Function.Injective (D.planeCoord i) := by
  intro q q' h
  have h1 := planeEuclid.injective h
  have h2 := smul_right_injective (ℝ × ℝ) D.scale_pos.ne' h1
  exact sub_left_injective h2

/-- The rescaling of the plane around the `i`-th position is smooth. -/
theorem contDiff_planeCoord (i : Fin n) : ContDiff ℝ ∞ (D.planeCoord i) := by
  unfold planeCoord
  exact planeEuclid.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul D.scale)

/-- The rescaling sends the square around the `i`-th position into the open disc of radius
`D.radius`. -/
theorem norm_planeCoord_lt {i : Fin n} {q : ℝ × ℝ} (hq : q ∈ tube n i) :
    ‖D.planeCoord i q‖ < D.radius := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hδ := D.radius_pos
  have hw : tubeWidth n * (n + 1) = 1 / 2 := by
    unfold tubeWidth
    field_simp
  have hsq : ‖D.planeCoord i q‖ ^ 2 < D.radius ^ 2 := by
    rw [planeCoord, norm_planeEuclid_sq]
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, scale]
    have hpos : 0 < D.radius * ((n : ℝ) + 1) := by positivity
    have hhalf : D.radius * ((n : ℝ) + 1) * tubeWidth n = D.radius / 2 := by
      rw [mul_assoc, mul_comm ((n : ℝ) + 1), hw]
      ring
    have b1 : |D.radius * (↑n + 1) * (q.1 - (tubeCentre n i).1)| < D.radius / 2 := by
      rw [abs_mul, abs_of_pos hpos, ← hhalf]
      exact mul_lt_mul_of_pos_left hq.1 hpos
    have b2 : |D.radius * (↑n + 1) * (q.2 - (tubeCentre n i).2)| < D.radius / 2 := by
      rw [abs_mul, abs_of_pos hpos, ← hhalf]
      exact mul_lt_mul_of_pos_left hq.2 hpos
    have c1 := sq_lt_sq' (abs_lt.1 b1).1 (abs_lt.1 b1).2
    have c2 := sq_lt_sq' (abs_lt.1 b2).1 (abs_lt.1 b2).2
    nlinarith [sq_nonneg D.radius]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq

variable [Nonempty S.surface.carrier]

/-- The map from the plane to the surface which, on the square around the position of each
marked point, is the rescaling followed by the disc of the point. -/
def planeMap (q : ℝ × ℝ) : S.surface.carrier :=
  open Classical in
  if h : ∃ i, q ∈ tube n i then D.disc h.choose (D.planeCoord h.choose q)
  else Classical.arbitrary _

/-- On the square around the `i`-th position the map from the plane to the surface is the
rescaling followed by the disc of the `i`-th marked point. -/
theorem planeMap_of_mem {i : Fin n} {q : ℝ × ℝ} (hq : q ∈ tube n i) :
    D.planeMap q = D.disc i (D.planeCoord i q) := by
  have h : ∃ i, q ∈ tube n i := ⟨i, hq⟩
  rw [planeMap, dif_pos h, eq_of_mem_tube h.choose_spec hq]

/-- The map from the tubes of the cube into the cylinder over the surface: the point at the
height `t` over the image of the point of the square. -/
def chart (p : ℝ × ℝ × ℝ) : (BordismB.cylinder S.surface).carrier :=
  cylinderPoint S.surface p.2.2 (D.planeMap (p.1, p.2.1))

/-- The domain of the chart: the open tubes over the squares, at the heights strictly between
`0` and `1`. -/
def nhd (_D : MarkDiscs S n) : Set (ℝ × ℝ × ℝ) :=
  {p | (∃ i, (p.1, p.2.1) ∈ tube n i) ∧ p.2.2 ∈ Ioo (0 : ℝ) 1}

/-- Over the square around the `i`-th position the chart is the point of the cylinder at the
height `t` over the point of the disc of the `i`-th marked point. -/
theorem chart_of_mem {i : Fin n} {p : ℝ × ℝ × ℝ} (hp : (p.1, p.2.1) ∈ tube n i) :
    D.chart p = cylinderPoint S.surface p.2.2 (D.disc i (D.planeCoord i (p.1, p.2.1))) := by
  rw [chart, D.planeMap_of_mem hp]

omit [Nonempty S.surface.carrier] in
/-- The domain of the chart is open. -/
theorem isOpen_nhd : IsOpen D.nhd := by
  have h1 : IsOpen {p : ℝ × ℝ × ℝ | ∃ i, (p.1, p.2.1) ∈ tube n i} := by
    have : {p : ℝ × ℝ × ℝ | ∃ i, (p.1, p.2.1) ∈ tube n i} =
        ⋃ i, (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' tube n i := by
      ext p
      simp
    rw [this]
    exact isOpen_iUnion fun i => (isOpen_tube n i).preimage (by fun_prop)
  exact h1.inter (isOpen_Ioo.preimage (by fun_prop))

/-- The chart is injective on its domain. -/
theorem injOn_chart : InjOn D.chart D.nhd := by
  rintro p ⟨⟨i, hi⟩, hp⟩ p' ⟨⟨j, hj⟩, hp'⟩ h
  rw [D.chart_of_mem hi, D.chart_of_mem hj] at h
  obtain ⟨h1, h2⟩ := cylinderPoint_inj S.surface (Ioo_subset_Icc_self hp)
    (Ioo_subset_Icc_self hp') h
  obtain ⟨rfl, h3⟩ := D.eq_of_disc_eq (D.norm_planeCoord_lt hi) (D.norm_planeCoord_lt hj) h2
  have h4 := D.planeCoord_injective i h3
  rw [Prod.mk.injEq] at h4
  exact Prod.ext h4.1 (Prod.ext h4.2 h1)

/-- On its domain, the chart is smooth. -/
theorem contMDiffOn_chart : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ D.chart D.nhd := by
  rintro p ⟨⟨i, hi⟩, hp⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hev : D.chart =ᶠ[𝓝 p] fun p : ℝ × ℝ × ℝ =>
      cylinderPoint S.surface p.2.2 (D.disc i (D.planeCoord i (p.1, p.2.1))) := by
    have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' tube n i) :=
      (isOpen_tube n i).preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hi] with p' hp'
    exact D.chart_of_mem hp'
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun p : ℝ × ℝ × ℝ => (p.2.2, D.disc i (D.planeCoord i (p.1, p.2.1)))) p := by
    refine ContMDiffAt.prodMk ?_ ?_
    · exact (contDiff_snd.snd).contMDiff.contMDiffAt
    · refine (D.contMDiff_disc i).contMDiffAt.comp p ?_
      exact ((D.contDiff_planeCoord i).comp
        (contDiff_fst.prodMk contDiff_snd.fst)).contMDiff.contMDiffAt
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun z : ℝ × S.surface.carrier => cylinderPoint S.surface z.1 z.2)
      (p.2.2, D.disc i (D.planeCoord i (p.1, p.2.1))) :=
    (contMDiffOn_cylinderPoint S.surface).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
  have h3 := ContMDiffAt.comp p h2 h1
  exact h3

end MarkDiscs

end CGP
