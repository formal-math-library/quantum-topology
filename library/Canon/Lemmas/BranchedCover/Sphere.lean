/-
The double covering of the 3-sphere by itself branched along a great circle.
-/
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.BranchedCover.Models
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The 3-sphere as a double covering of itself branched along a great circle

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`, with the complex coordinates `z₁`, `z₂` of
`Canon/Lemmas/Knot/OpenBook.lean`.  The map

`(z₁, z₂) ↦ (z₁ √(1 + |z₂|²), z₂²)`

carries the sphere onto itself.  Its fibres are the orbits of the rotation `(z₁, z₂) ↦ (z₁, -z₂)`
by a half turn about the great circle `z₂ = 0`; off that circle it is a covering with two sheets,
and near a point of the circle it is `(z, t) ↦ (z², t)` in suitable coordinates.
-/

open Metric Set Topology Knot.OpenBook

noncomputable section

namespace BranchedCover

/-- Two points of the 3-sphere with the same complex coordinates are equal. -/
theorem sphere_ext {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h₁ : z₁ (x : EuclideanSpace ℝ (Fin 4)) = z₁ (y : EuclideanSpace ℝ (Fin 4)))
    (h₂ : z₂ (x : EuclideanSpace ℝ (Fin 4)) = z₂ (y : EuclideanSpace ℝ (Fin 4))) : x = y := by
  apply Subtype.ext
  rw [← pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)), ← pt_z₁_z₂ (y : EuclideanSpace ℝ (Fin 4)), h₁, h₂]

/-- The factor `√(1 + |w|²)`. -/
def stretch (w : ℂ) : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)

/-- The factor `√(1 + |w|²)` is positive. -/
theorem stretch_pos (w : ℂ) : 0 < stretch w := Real.sqrt_pos.2 (by positivity)

/-- The square of the factor `√(1 + |w|²)`. -/
theorem stretch_sq (w : ℂ) : stretch w ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)

/-- The factor `√(1 + |w|²)` depends continuously on `w`. -/
theorem continuous_stretch : Continuous stretch := by
  unfold stretch
  fun_prop

/-- The factor `√(1 + |w|²)` depends only on `|w|`. -/
theorem stretch_neg (w : ℂ) : stretch (-w) = stretch w := by
  simp [stretch]

/-- The map `(z₁, z₂) ↦ (z₁ √(1 + |z₂|²), z₂²)` of the 3-sphere to itself. -/
def sphereSq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt (z₁ (x : EuclideanSpace ℝ (Fin 4)) * (stretch (z₂ (x : EuclideanSpace ℝ (Fin 4))) : ℂ))
      (z₂ (x : EuclideanSpace ℝ (Fin 4)) ^ 2),
    pt_mem_sphere (by
      have h := sq_add_sq_of_mem_sphere x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (stretch_pos _).le, mul_pow,
        stretch_sq, norm_pow]
      nlinarith)⟩

/-- The first complex coordinate of `sphereSq x`. -/
@[simp] theorem z₁_sphereSq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₁ (sphereSq x : EuclideanSpace ℝ (Fin 4)) =
      z₁ (x : EuclideanSpace ℝ (Fin 4)) * (stretch (z₂ (x : EuclideanSpace ℝ (Fin 4))) : ℂ) :=
  z₁_pt _ _

/-- The second complex coordinate of `sphereSq x`. -/
@[simp] theorem z₂_sphereSq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₂ (sphereSq x : EuclideanSpace ℝ (Fin 4)) = z₂ (x : EuclideanSpace ℝ (Fin 4)) ^ 2 :=
  z₂_pt _ _

/-- The map `sphereSq` is continuous. -/
theorem continuous_sphereSq : Continuous sphereSq := by
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · exact (continuous_z₁.comp continuous_subtype_val).mul (Complex.continuous_ofReal.comp
      (continuous_stretch.comp (continuous_z₂.comp continuous_subtype_val)))
  · exact (continuous_z₂.comp continuous_subtype_val).pow 2

/-- The rotation `(z₁, z₂) ↦ (z₁, -z₂)` of the 3-sphere by a half turn about the great circle
`z₂ = 0`. -/
def sphereFlip (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt (z₁ (x : EuclideanSpace ℝ (Fin 4))) (-z₂ (x : EuclideanSpace ℝ (Fin 4))),
    pt_mem_sphere (by simpa using sq_add_sq_of_mem_sphere x)⟩

/-- The first complex coordinate of `sphereFlip x`. -/
@[simp] theorem z₁_sphereFlip (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₁ (sphereFlip x : EuclideanSpace ℝ (Fin 4)) = z₁ (x : EuclideanSpace ℝ (Fin 4)) :=
  z₁_pt _ _

/-- The second complex coordinate of `sphereFlip x`. -/
@[simp] theorem z₂_sphereFlip (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₂ (sphereFlip x : EuclideanSpace ℝ (Fin 4)) = -z₂ (x : EuclideanSpace ℝ (Fin 4)) :=
  z₂_pt _ _

/-- The half turn `sphereFlip` is continuous. -/
theorem continuous_sphereFlip : Continuous sphereFlip := by
  refine Continuous.subtype_mk (continuous_pt.comp (Continuous.prodMk ?_ ?_)) _
  · exact continuous_z₁.comp continuous_subtype_val
  · exact (continuous_z₂.comp continuous_subtype_val).neg

/-- The half turn `sphereFlip` is an involution. -/
theorem sphereFlip_sphereFlip (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereFlip (sphereFlip x) = x :=
  sphere_ext (by simp) (by simp)

/-- The half turn `sphereFlip` fixes exactly the points of the great circle `z₂ = 0`. -/
theorem sphereFlip_eq_self_iff (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereFlip x = x ↔ z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  constructor
  · intro h
    have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      z₂ (y : EuclideanSpace ℝ (Fin 4))) h
    simp only [z₂_sphereFlip] at h2
    exact self_eq_neg.1 h2.symm
  · intro h
    exact sphere_ext (by simp) (by simp [h])

/-- The fibres of `sphereSq` are the orbits of the half turn `sphereFlip`. -/
theorem sphereSq_eq_iff (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphereSq x = sphereSq y ↔ y = x ∨ y = sphereFlip x := by
  constructor
  · intro h
    have h1 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      z₁ (y : EuclideanSpace ℝ (Fin 4))) h
    have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      z₂ (y : EuclideanSpace ℝ (Fin 4))) h
    simp only [z₁_sphereSq, z₂_sphereSq] at h1 h2
    have hs : stretch (z₂ (x : EuclideanSpace ℝ (Fin 4))) =
        stretch (z₂ (y : EuclideanSpace ℝ (Fin 4))) := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · rw [h3]
      · rw [h3, stretch_neg]
    rw [hs] at h1
    have h4 : z₁ (x : EuclideanSpace ℝ (Fin 4)) = z₁ (y : EuclideanSpace ℝ (Fin 4)) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.2 (stretch_pos _).ne') h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact Or.inl (sphere_ext h4.symm h3.symm)
    · exact Or.inr (sphere_ext (by simp [h4]) (by simp [h3]))
  · rintro (rfl | rfl)
    · rfl
    · exact sphere_ext (by simp [stretch_neg]) (by simp)

/-- The map `sphereSq` is surjective. -/
theorem sphereSq_surjective : Function.Surjective sphereSq := by
  intro y
  obtain ⟨w, hw⟩ := sq_surjective (z₂ (y : EuclideanSpace ℝ (Fin 4)))
  simp only at hw
  have h := sq_add_sq_of_mem_sphere y
  have hs := stretch_sq w
  have hs0 := stretch_pos w
  have hmem : ‖z₁ (y : EuclideanSpace ℝ (Fin 4)) / (stretch w : ℂ)‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_pow, hs]
    rw [← hw, norm_pow] at h
    have h5 : ‖z₁ (y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 + ‖w‖ ^ 2) := by
      nlinarith
    rw [h5]
    field_simp
    ring
  refine ⟨⟨pt (z₁ (y : EuclideanSpace ℝ (Fin 4)) / (stretch w : ℂ)) w, pt_mem_sphere hmem⟩, ?_⟩
  refine sphere_ext ?_ ?_
  · rw [z₁_sphereSq]
    simp only [z₁_pt, z₂_pt]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hs0.ne')
  · rw [z₂_sphereSq]
    simp only [z₂_pt]
    exact hw

/-- The map `sphereSq` is a quotient map. -/
theorem isQuotientMap_sphereSq : IsQuotientMap sphereSq :=
  continuous_sphereSq.isClosedMap.isQuotientMap continuous_sphereSq sphereSq_surjective

/-- Every point of the 3-sphere off the great circle `z₂ = 0` is evenly covered, with two sheets,
by `sphereSq`. -/
theorem isEvenlyCovered_sphereSq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : z₂ (x : EuclideanSpace ℝ (Fin 4)) ≠ 0) : IsEvenlyCovered sphereSq x (Fin 2) := by
  obtain ⟨y, rfl⟩ := sphereSq_surjective x
  have hy : z₂ (y : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro h
    exact hx (by rw [z₂_sphereSq, h]; simp)
  exact isEvenlyCovered_fin_two_of_involution isQuotientMap_sphereSq continuous_sphereFlip
    sphereFlip_sphereFlip sphereSq_eq_iff (fun h => hy ((sphereFlip_eq_self_iff y).1 h))

/-- The point of `ℝ⁴` with complex coordinates `(u (√(1 - |w|² - t²) + i t), w)`, for a complex
number `u` and a point `(w, t)` of `ℂ × ℝ`. -/
def axisPt (u : ℂ) (q : ℂ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  pt (u * ((Real.sqrt (1 - ‖q.1‖ ^ 2 - q.2 ^ 2) : ℂ) + (q.2 : ℂ) * Complex.I)) q.1

/-- The point `axisPt u q` depends continuously on `q`. -/
theorem continuous_axisPt (u : ℂ) : Continuous (axisPt u) := by
  unfold axisPt
  refine continuous_pt.comp (Continuous.prodMk ?_ continuous_fst)
  fun_prop

/-- For `|u| = 1` and `|w|² + t² < 1` the point `axisPt u (w, t)` lies on the unit sphere. -/
theorem axisPt_mem_sphere {u : ℂ} (hu : ‖u‖ = 1) {q : ℂ × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1) :
    axisPt u q ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  refine pt_mem_sphere ?_
  rw [norm_mul, hu, one_mul, Complex.sq_norm, Complex.normSq_add_mul_I,
    Real.sq_sqrt (by linarith)]
  ring

/-- For `|u| = 1`, the product of the conjugate of `u` with `u` is one. -/
theorem conj_mul_self_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : starRingEnd ℂ u * u = 1 := by
  rw [Complex.conj_mul', hu]
  simp

/-- A chart of the 3-sphere adapted to the great circle `z₂ = 0`, around the point `(u, 0)` of
that circle, `|u| = 1`: on the open half of the sphere where the real part of `ū z₁` is positive,
a point goes to `(z₂, Im (ū z₁))`, a point of the open unit ball `|w|² + t² < 1` of `ℂ × ℝ`.  The
great circle is carried to the axis `w = 0`. -/
def axisChart (u : ℂ) (hu : ‖u‖ = 1) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ) where
  toFun x := (z₂ (x : EuclideanSpace ℝ (Fin 4)),
    (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).im)
  invFun q := if h : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 then ⟨axisPt u q, axisPt_mem_sphere hu h⟩
    else ⟨pt u 0, pt_mem_sphere (by simp [hu])⟩
  source := {x | 0 < (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).re}
  target := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1}
  map_source' x hx := by
    have h := sq_add_sq_of_mem_sphere x
    have h1 : ‖starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, hu, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    have hx' : 0 < (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).re := hx
    change ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).im ^ 2 < 1
    nlinarith
  map_target' q hq := by
    have hq' : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 := hq
    rw [dif_pos hq']
    change 0 < (starRingEnd ℂ u * z₁ (axisPt u q)).re
    rw [axisPt, z₁_pt, ← mul_assoc, conj_mul_self_of_norm_eq_one hu, one_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact Real.sqrt_pos.2 (by linarith)
  left_inv' x hx := by
    have h := sq_add_sq_of_mem_sphere x
    have h1 : ‖starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 =
        ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, hu, one_mul]
    rw [Complex.sq_norm, Complex.normSq_apply] at h1
    have hx' : 0 < (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).re := hx
    have hlt : ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
        (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).im ^ 2 < 1 := by
      nlinarith
    rw [dif_pos hlt]
    have hsqrt : Real.sqrt (1 - ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 -
        (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).im ^ 2) =
        (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).re := by
      rw [← Real.sqrt_sq hx'.le]
      congr 1
      nlinarith
    refine sphere_ext ?_ ?_
    · change z₁ (axisPt u _) = _
      rw [axisPt, z₁_pt]
      simp only
      rw [hsqrt, Complex.re_add_im, ← mul_assoc, mul_comm u, conj_mul_self_of_norm_eq_one hu,
        one_mul]
    · change z₂ (axisPt u _) = _
      rw [axisPt, z₂_pt]
  right_inv' q hq := by
    have hq' : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 := hq
    rw [dif_pos hq']
    refine Prod.ext ?_ ?_
    · change z₂ (axisPt u q) = q.1
      rw [axisPt, z₂_pt]
    · change (starRingEnd ℂ u * z₁ (axisPt u q)).im = q.2
      rw [axisPt, z₁_pt, ← mul_assoc, conj_mul_self_of_norm_eq_one hu, one_mul]
      simp
  open_source := isOpen_lt continuous_const (Complex.continuous_re.comp
    (continuous_const.mul (continuous_z₁.comp continuous_subtype_val)))
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := Continuous.continuousOn (Continuous.prodMk
    (continuous_z₂.comp continuous_subtype_val) (Complex.continuous_im.comp
      (continuous_const.mul (continuous_z₁.comp continuous_subtype_val))))
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (continuous_axisPt u).continuousOn.congr fun q hq => ?_
    have hq' : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 := hq
    simp only [Function.comp_apply]
    rw [dif_pos hq']

/-- The chart `axisChart u` at a point `x`. -/
theorem axisChart_apply (u : ℂ) (hu : ‖u‖ = 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    axisChart u hu x = (z₂ (x : EuclideanSpace ℝ (Fin 4)),
      (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).im) := rfl

/-- The domain of the chart `axisChart u`. -/
theorem axisChart_source (u : ℂ) (hu : ‖u‖ = 1) : (axisChart u hu).source =
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      0 < (starRingEnd ℂ u * z₁ (x : EuclideanSpace ℝ (Fin 4))).re} := rfl

/-- The image of the chart `axisChart u` is the open unit ball of `ℂ × ℝ`. -/
theorem axisChart_target (u : ℂ) (hu : ‖u‖ = 1) : (axisChart u hu).target =
    {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1} := rfl

/-- The homeomorphism `(w, t) ↦ (w, t √(1 + |w|²))` of `ℂ × ℝ`. -/
def stretchHomeomorph : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun q := (q.1, q.2 * stretch q.1)
  invFun q := (q.1, q.2 / stretch q.1)
  left_inv q := by
    simp [(stretch_pos q.1).ne']
  right_inv q := by
    simp [(stretch_pos q.1).ne']
  continuous_toFun := continuous_fst.prodMk (continuous_snd.mul (continuous_stretch.comp
    continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.div (continuous_stretch.comp
    continuous_fst) fun q => (stretch_pos q.1).ne')

/-- Near a point `b` of the great circle `z₂ = 0`, the map `sphereSq` is `(z, t) ↦ (z², t)` in
suitable charts of the 3-sphere that carry the great circle to the axis `z = 0`: there are a
chart `e` defined on the whole preimage of the domain of a chart `e'` around `b`, with
`e' ∘ sphereSq = (z, t) ↦ (z², t) ∘ e` there, the image of `e` being the whole preimage of the
image of `e'`. -/
theorem exists_charts_sphereSq {b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hb : z₂ (b : EuclideanSpace ℝ (Fin 4)) = 0) :
    ∃ (e e' : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ)),
      b ∈ e'.source ∧ e.source = sphereSq ⁻¹' e'.source ∧
      e.target = (fun q : ℂ × ℝ => (q.1 ^ 2, q.2)) ⁻¹' e'.target ∧
      (∀ y ∈ e.source, e' (sphereSq y) = ((e y).1 ^ 2, (e y).2)) ∧
      ∀ x ∈ e'.source, z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 ↔ (e' x).1 = 0 := by
  have hu : ‖z₁ (b : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
    have h := sq_add_sq_of_mem_sphere b
    rw [hb, norm_zero] at h
    nlinarith [norm_nonneg (z₁ (b : EuclideanSpace ℝ (Fin 4)))]
  refine ⟨(axisChart _ hu).trans stretchHomeomorph.toOpenPartialHomeomorph, axisChart _ hu,
    ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < (starRingEnd ℂ (z₁ (b : EuclideanSpace ℝ (Fin 4))) *
      z₁ (b : EuclideanSpace ℝ (Fin 4))).re
    rw [conj_mul_self_of_norm_eq_one hu]
    simp
  · ext y
    simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, mem_preimage]
    change 0 < (starRingEnd ℂ (z₁ (b : EuclideanSpace ℝ (Fin 4))) *
        z₁ (y : EuclideanSpace ℝ (Fin 4))).re ↔
      0 < (starRingEnd ℂ (z₁ (b : EuclideanSpace ℝ (Fin 4))) *
        z₁ (sphereSq y : EuclideanSpace ℝ (Fin 4))).re
    rw [z₁_sphereSq, ← mul_assoc, Complex.re_mul_ofReal]
    exact (mul_pos_iff_of_pos_right (stretch_pos _)).symm
  · ext q
    simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
      univ_inter, mem_preimage]
    change ‖q.1‖ ^ 2 + (q.2 / stretch q.1) ^ 2 < 1 ↔ ‖q.1 ^ 2‖ ^ 2 + q.2 ^ 2 < 1
    have h1 : (0 : ℝ) < 1 + ‖q.1‖ ^ 2 := by positivity
    have key : ‖q.1‖ ^ 2 + q.2 ^ 2 / (1 + ‖q.1‖ ^ 2) < 1 ↔
        q.2 ^ 2 < (1 - ‖q.1‖ ^ 2) * (1 + ‖q.1‖ ^ 2) := by
      rw [← lt_sub_iff_add_lt', div_lt_iff₀ h1]
    rw [div_pow, stretch_sq, norm_pow, key]
    constructor <;> intro h <;> nlinarith
  · intro y _
    rw [axisChart_apply, z₁_sphereSq, z₂_sphereSq, ← mul_assoc, Complex.im_mul_ofReal]
    rfl
  · intro x _
    rfl

end BranchedCover
