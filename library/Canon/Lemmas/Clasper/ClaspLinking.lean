/-
The linking integral of the two loops through the disk-leaves of the standard edge, before and
after surgery on the edge: the surgery map of the clasp clasps the two loops.
-/
import Canon.Lemmas.Clasper.HopfClasp
import Canon.Lemmas.Clasper.LeafLoops
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Knot.LinkingHomology

/-!
# Surgery on the standard edge clasps the two loops

The link `Clasper.leafLoops` has two components, one through each disk-leaf of the standard tree
clasper with one edge.  This file computes the Gauss linking integral of the two components
before and after surgery on the edge, the surgery being realised by the map
`Clasper.claspSurgery`: it is `0` before and `4π` after, so that the linking number changes from
`0` to `1`.  Surgery on a strict tree clasper of degree `1` is thus a clasp between the strands
through its two disk-leaves, and not an equivalence of links.

## Main definitions and results

* `Clasper.modelLinking`: the Gauss linking integral of two closed curves of the model space
  `ℝ × ℂ`, in the linear coordinates `Clasper.modelToEuclidean`.
* `Clasper.modelLinking_leafLoop_stdFlip`: the two loops have linking integral `0`.
* `Clasper.modelLinking_leafLoop_claspSurgery`: the first loop and the image of the second loop
  under the surgery map have linking integral `4π`.
* `Clasper.Link.Equivalent.modelLinking_eq`: the linking integral of two circle components of a
  link in the model space is invariant under equivalence of links.
* `Clasper.Link.not_equivalent_of_eq_claspSurgery`: a link whose circles are the images of the
  two loops under the surgery map is not equivalent to the link of the two loops.

## The computation

The surgery map fixes the first loop.  Everything else happens in the plane `Im ζ = 0`, which
contains the two loops and meets each of the two cores of the clasp in two points.  The second
loop is moved, in this plane and away from the cores and the first loop, onto a small meridian
circle of the second core (`Clasper.loopHomotopy`); the surgery map carries this circle to a
parallel of the first core (`Clasper.claspSurgery_stdFlip_stdTube`), which is pushed onto the
first core.  The first loop, in turn, is moved in the plane onto a meridian circle of the first
core, and a meridian circle links the core once (`Knot.linkingIntegral_core_meridian`).  The
linking integral does not change along these moves (`Knot.linkingIntegral_eq_of_contDiff_family`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The linking integral in the model space -/

/-- The Gauss linking integral of two closed curves of period `2π` in the model space `ℝ × ℂ`,
taken in the linear coordinates `modelToEuclidean`. -/
def modelLinking (α β : ℝ → ℝ × ℂ) : ℝ :=
  Knot.linkingIntegral (fun s => modelToEuclidean (α s)) (fun t => modelToEuclidean (β t))

/-- The linking integral is constant along a twice continuously differentiable family of pairs
of disjoint closed curves of the model space. -/
theorem modelLinking_eq_of_family {g₁ g₂ : ℝ → ℝ → ℝ × ℂ}
    (h₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (h₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₂ p.1 p.2)
    (hp₁ : ∀ u, Function.Periodic (g₁ u) (2 * Real.pi))
    (hp₂ : ∀ u, Function.Periodic (g₂ u) (2 * Real.pi))
    (hne : ∀ u s t, g₁ u s ≠ g₂ u t) (u u' : ℝ) :
    modelLinking (g₁ u) (g₂ u) = modelLinking (g₁ u') (g₂ u') :=
  Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun u s => modelToEuclidean (g₁ u s)) (g₂ := fun u t => modelToEuclidean (g₂ u t))
    (modelToEuclidean.contDiff.comp h₁) (modelToEuclidean.contDiff.comp h₂)
    (fun u s => congrArg modelToEuclidean (hp₁ u s))
    (fun u t => congrArg modelToEuclidean (hp₂ u t))
    (fun u s t h => hne u s t (modelToEuclidean.injective h)) u u'

/-- The linking integral of two disjoint closed curves of the model space is symmetric. -/
theorem modelLinking_symm {α β : ℝ → ℝ × ℂ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hne : ∀ s t, α s ≠ β t) : modelLinking α β = modelLinking β α :=
  Knot.linkingIntegral_symm (modelToEuclidean.contDiff.comp hα)
    (modelToEuclidean.contDiff.comp hβ) fun s t h => hne s t (modelToEuclidean.injective h)

/-- The linking integral of a curve with a constant curve vanishes. -/
theorem modelLinking_const_right (α : ℝ → ℝ × ℂ) (x : ℝ × ℂ) :
    modelLinking α (fun _ => x) = 0 :=
  Knot.linkingIntegral_const_right _ _

/-- The linear coordinates of the model space are the height and the two coordinates of the
plane. -/
theorem coords3_modelToEuclidean (p : ℝ × ℂ) :
    Knot.coords3 (modelToEuclidean p) = (p.1, p.2.re, p.2.im) := by
  have h : ∀ i, modelToEuclidean p i = Manifold3.realComplexBasis.repr p i := by
    intro i
    conv_lhs => rw [← Manifold3.realComplexBasis.sum_repr p]
    rw [map_sum]
    simp only [map_smul, modelToEuclidean_basis, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    fin_cases i <;> simp [Fin.sum_univ_three]
  rw [Knot.coords3_apply, h, h, h, Manifold3.realComplexBasis_repr_zero,
    Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]

/-! ### The loop through the first disk-leaf is a meridian of the first core

The loop `leafLoop` lies in the plane `Im ζ = 0`, which the first core crosses in the points
`-1` and `3` of height `0`.  The loop runs around the point `-1`: seen from this point it is
never opposite to the circle `t ↦ (sin t, cos t)`, so that it can be moved onto a small circle
about the point along straight lines. -/

/-- The value `exp (-2)` of `expNegInvGlue` at `1/2` lies between `1/10` and `7/50`. -/
theorem exp_neg_two_bounds : 1 / 10 < Real.exp (-2) ∧ Real.exp (-2) < 7 / 50 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h4 : Real.exp (-2) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]
    simp
  have h5 : 0 < Real.exp (-2) := Real.exp_pos _
  have h6 : 7 < Real.exp 2 := by
    rw [h3]
    nlinarith
  have h7 : Real.exp 2 < 10 := by
    rw [h3]
    nlinarith
  constructor
  · by_contra h
    nlinarith [not_lt.1 h]
  · by_contra h
    nlinarith [not_lt.1 h]

/-- Seen from the point `-1`, the loop `leafLoop` is never opposite to the circle
`t ↦ (sin t, cos t)`. -/
theorem leafLoop_inner_pos (t : ℝ) :
    0 < 2 * Real.sin t ^ 2 +
      (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) * Real.cos t := by
  have e1 := Real.sin_sq_add_cos_sq t
  rcases le_or_gt (1 / 2) (Real.cos t) with hc | hc
  · rw [expNegInvGlue.zero_of_nonpos (by linarith)]
    nlinarith [sq_nonneg (Real.sin t)]
  · have hx : 0 < 1 / 2 - Real.cos t := by linarith
    have hE : expNegInvGlue (1 / 2 - Real.cos t) = Real.exp (-(1 / 2 - Real.cos t)⁻¹) := by
      rw [expNegInvGlue, if_neg (not_le.2 hx)]
    rcases le_or_gt 0 (Real.cos t) with h0 | h0
    · have h2 : Real.exp (-(1 / 2 - Real.cos t)⁻¹) ≤ Real.exp (-2) := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [le_inv_comm₀ (by norm_num) hx]
        linarith
      have h3 := exp_neg_two_bounds.2
      have h4 := Real.exp_pos (-(1 / 2 - Real.cos t)⁻¹)
      rw [hE]
      nlinarith
    · have h2 : Real.exp (-2) < Real.exp (-(1 / 2 - Real.cos t)⁻¹) := by
        refine Real.exp_lt_exp.2 (neg_lt_neg ?_)
        rw [inv_lt_comm₀ hx (by norm_num)]
        linarith
      have h3 := exp_neg_two_bounds.1
      rw [hE]
      nlinarith [sq_nonneg (Real.sin t)]

/-- The straight-line homotopy in the plane `Im ζ = 0` from the loop `leafLoop` (for `b = 0`)
to the circle of radius `ρ` about the point `-1` (for `b = 1`). -/
def loopHomotopy (b ρ t : ℝ) : ℝ × ℂ :=
  ((1 - b) * (2 * Real.sin t) + b * (ρ * Real.sin t),
    ((-1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) +
      b * (ρ * Real.cos t) : ℝ) : ℂ))

theorem loopHomotopy_fst (b ρ t : ℝ) :
    (loopHomotopy b ρ t).1 = (1 - b) * (2 * Real.sin t) + b * (ρ * Real.sin t) := rfl

theorem loopHomotopy_snd_re (b ρ t : ℝ) :
    (loopHomotopy b ρ t).2.re = -1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) +
      b * (ρ * Real.cos t) := Complex.ofReal_re _

theorem loopHomotopy_snd_im (b ρ t : ℝ) : (loopHomotopy b ρ t).2.im = 0 := Complex.ofReal_im _

theorem loopHomotopy_zero (ρ t : ℝ) : loopHomotopy 0 ρ t = leafLoop t := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · rw [loopHomotopy_fst, leafLoop_fst]
    ring
  · rw [loopHomotopy_snd_re, leafLoop_snd_re]
    ring
  · rw [loopHomotopy_snd_im, leafLoop_snd_im]

/-- At the end of the homotopy the loop is a meridian circle of the first core. -/
theorem loopHomotopy_one (ρ t : ℝ) :
    loopHomotopy 1 ρ t =
      stdTube (Real.pi, -(((20 * ρ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) := by
  obtain ⟨a1, a2, a3⟩ := stdTube_coords Real.pi
    (-(((20 * ρ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
  have h3 : Real.sin (3 * Real.pi) = 0 := by
    have := Real.sin_nat_mul_pi 3
    simpa using this
  have hre : (-(((20 * ρ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).re =
      -(20 * ρ * Real.cos t) := by
    rw [Complex.neg_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (-(((20 * ρ : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I))).im =
      -(20 * ρ * Real.sin t) := by
    rw [Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · rw [a1, loopHomotopy_fst, h3, him]
    ring
  · rw [a2, loopHomotopy_snd_re, hre, Real.cos_pi]
    ring
  · rw [a3, loopHomotopy_snd_im, Real.sin_pi, mul_zero]

theorem loopHomotopy_periodic (b ρ : ℝ) : Function.Periodic (loopHomotopy b ρ) (2 * Real.pi) := by
  intro t
  simp only [loopHomotopy, Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- Along the homotopy the loop stays on the side of the point `-1` on which it starts. -/
theorem loopHomotopy_inner_pos {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ) (t : ℝ) :
    0 < (loopHomotopy b ρ t).1 * Real.sin t + ((loopHomotopy b ρ t).2.re + 1) * Real.cos t := by
  have e1 := Real.sin_sq_add_cos_sq t
  have h := leafLoop_inner_pos t
  rw [loopHomotopy_fst, loopHomotopy_snd_re]
  have key : ((1 - b) * (2 * Real.sin t) + b * (ρ * Real.sin t)) * Real.sin t +
      (-1 + (1 - b) * (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) + b * (ρ * Real.cos t) + 1) *
        Real.cos t = (1 - b) * (2 * Real.sin t ^ 2 +
          (1 - 10 * expNegInvGlue (1 / 2 - Real.cos t)) * Real.cos t) +
        b * ρ * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
    ring
  rw [key, e1, mul_one]
  rcases eq_or_lt_of_le hb0 with h0 | h0
  · rw [← h0]
    simpa using h
  · have := mul_pos h0 hρ
    have := mul_nonneg (sub_nonneg.2 hb1) h.le
    linarith

/-- Along the homotopy the loop stays in the half plane `Re ζ ≤ 0`. -/
theorem loopHomotopy_snd_re_nonpos {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (t : ℝ) : (loopHomotopy b ρ t).2.re ≤ 0 := by
  rw [loopHomotopy_snd_re]
  have h1 := expNegInvGlue.nonneg (1 / 2 - Real.cos t)
  have h2 := Real.cos_le_one t
  have h3 : ρ * Real.cos t ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hb1) h1, mul_le_mul_of_nonneg_left h3 hb0]

/-- The homotopy does not cross the first core. -/
theorem stdTube_zero_ne_loopHomotopy {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (s t : ℝ) : stdTube (s, 0) ≠ loopHomotopy b ρ t := by
  intro h
  obtain ⟨a1, a2, a3⟩ := stdTube_coords s 0
  rw [h] at a1 a2 a3
  simp only [Complex.zero_re, Complex.zero_im, zero_div, add_zero, sub_zero] at a1 a2 a3
  rw [loopHomotopy_snd_im] at a3
  have hs : Real.sin s = 0 := by linarith
  have e1 := Real.sin_sq_add_cos_sq s
  have hle := loopHomotopy_snd_re_nonpos hb0 hb1 hρ hρ1 t
  have hc : Real.cos s = -1 := by
    have h1 : Real.cos s ^ 2 = 1 := by rw [hs] at e1; linarith
    have h2 : Real.cos s ≤ -(1 / 2) := by linarith
    nlinarith
  have h3 : Real.sin (3 * s) = 0 := by
    rw [Real.sin_three_mul, hs]
    ring
  have hpos := loopHomotopy_inner_pos hb0 hb1 hρ t
  rw [a1, a2, h3, hc] at hpos
  norm_num at hpos

/-! ### The surgery map of the clasp on the loops -/

/-- The standard solid torus does not meet the loop `leafLoop`. -/
theorem stdTube_ne_leafLoop (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) (t : ℝ) :
    stdTube (s, w) ≠ leafLoop t := by
  intro h
  obtain ⟨h1, h2⟩ := stdTube_mem_leafDomain_of_norm_le_two s hw
  rw [h] at h1 h2
  rw [leafLoop_snd_eq_zero_of_mem h1.1, norm_zero] at h2
  norm_num at h2

/-- The surgery map of the clasp fixes the loop through the first disk-leaf. -/
theorem claspSurgery_leafLoop (t : ℝ) : claspSurgery (leafLoop t) = leafLoop t :=
  claspSurgery_of_re_le
    (by rw [leafLoop_snd_re]; linarith [expNegInvGlue.nonneg (1 / 2 - Real.cos t)])
    fun s w hw => stdTube_ne_leafLoop s (by linarith) t

/-- The image under the half turn of the homotopy `loopHomotopy` lies in the half space
`26/5 ≤ Re ζ`. -/
theorem le_stdFlip_loopHomotopy_snd_re {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (t : ℝ) : 26 / 5 ≤ (stdFlip false (loopHomotopy b ρ t)).2.re := by
  have h := loopHomotopy_snd_re_nonpos hb0 hb1 hρ hρ1 t
  rw [stdFlip_false_apply]
  show 26 / 5 ≤ (26 / 5 - (loopHomotopy b ρ t).2 : ℂ).re
  rw [Complex.sub_re]
  norm_num
  linarith

/-- The image under the half turn of the homotopy `loopHomotopy` does not meet the two cores
of the clasp. -/
theorem stdFlip_loopHomotopy_notMem_claspCores {b ρ : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (t : ℝ) : stdFlip false (loopHomotopy b ρ t) ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · have h := le_stdFlip_loopHomotopy_snd_re hb0 hb1 hρ hρ1 t
    rw [← hs, (stdTube_coords s 0).2.1] at h
    simp only [Complex.zero_re, zero_div, add_zero] at h
    linarith [Real.cos_le_one s]
  · have h := congrArg (stdFlip false) hs
    rw [stdFlip_false_involutive, stdFlip_false_involutive] at h
    exact stdTube_zero_ne_loopHomotopy hb0 hb1 hρ hρ1 s t h

/-- The loop `leafLoop` does not meet the two cores of the clasp. -/
theorem leafLoop_notMem_claspCores (t : ℝ) : leafLoop t ∉ claspCores := by
  rw [mem_claspCores]
  rintro (⟨s, hs⟩ | ⟨s, hs⟩)
  · exact stdTube_ne_leafLoop s (by simp) t hs
  · have h : (stdFlip false (stdTube (s, 0))).2.re = (leafLoop t).2.re := by rw [hs]
    rw [stdFlip_false_apply, leafLoop_snd_re] at h
    have h' : (26 / 5 - (stdTube (s, 0)).2 : ℂ).re =
        -(10 * expNegInvGlue (1 / 2 - Real.cos t)) := h
    rw [Complex.sub_re, (stdTube_coords s 0).2.1] at h'
    simp only [Complex.zero_re, zero_div, add_zero] at h'
    norm_num at h'
    linarith [Real.cos_le_one s, expNegInvGlue.nonneg (1 / 2 - Real.cos t)]

/-- The homotopy `loopHomotopy` is smooth in all its variables. -/
theorem contDiff_loopHomotopy {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (ρ : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => loopHomotopy (b p) ρ p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.sin p.2 := Real.contDiff_sin.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
  have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => expNegInvGlue (1 / 2 - Real.cos p.2) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub hc)
  refine ContDiff.prodMk ?_ (Complex.ofRealCLM.contDiff.comp ?_)
  · exact ((contDiff_const.sub hb).mul (contDiff_const.mul hs)).add
      (hb.mul (contDiff_const.mul hs))
  · exact (contDiff_const.add ((contDiff_const.sub hb).mul
      (contDiff_const.sub (contDiff_const.mul he)))).add (hb.mul (contDiff_const.mul hc))

/-- The smooth step in the parameter of a family of curves. -/
theorem contDiff_smoothTransition_fst :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
  Real.smoothTransition.contDiff.comp contDiff_fst

/-- The half turn of the standard edge is smooth. -/
theorem contDiff_stdFlip_false : ContDiff ℝ ∞ (stdFlip false) := by
  have h : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) :=
    funext stdFlip_false_apply
  rw [h]
  exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)

/-- The parallel of the first core of the clasp at the real value `c` of the disc coordinate,
starting from the far point of the core. -/
def claspParallel (c t : ℝ) : ℝ × ℂ := stdTube (t + Real.pi, (c : ℂ))

theorem claspParallel_periodic (c : ℝ) : Function.Periodic (claspParallel c) (2 * Real.pi) := by
  intro t
  unfold claspParallel
  rw [show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring, stdTube_add_two_pi]

theorem contDiff_claspParallel {c : ℝ × ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => claspParallel (c p) p.2 :=
  contDiff_stdTube.comp ((contDiff_snd.add contDiff_const).prodMk
    (Complex.ofRealCLM.contDiff.comp hc))

/-! ### The linking integrals -/

/-- The two loops through the disk-leaves of the standard edge have linking integral `0`: the
second loop shrinks to a point in the half space `26/5 ≤ Re ζ`, which the first loop does not
meet. -/
theorem modelLinking_leafLoop_stdFlip :
    modelLinking leafLoop (fun t => stdFlip false (leafLoop t)) = 0 := by
  have key := modelLinking_eq_of_family (g₁ := fun _ s => leafLoop s)
    (g₂ := fun u t => stdFlip false ((1 - Real.smoothTransition u) • leafLoop t))
    ((contDiff_leafLoop.comp contDiff_snd).of_le (by norm_cast))
    ((contDiff_stdFlip_false.comp ((contDiff_const.sub contDiff_smoothTransition_fst).smul
      (contDiff_leafLoop.comp contDiff_snd))).of_le (by norm_cast))
    (fun _ => leafLoop_periodic)
    (fun u t => by
      show stdFlip false ((1 - Real.smoothTransition u) • leafLoop (t + 2 * Real.pi)) = _
      rw [leafLoop_periodic t])
    (fun u s t h => by
      have h1 : (leafLoop s).2.re = (stdFlip false ((1 - Real.smoothTransition u) •
          leafLoop t)).2.re := by rw [← h]
      rw [stdFlip_false_apply, leafLoop_snd_re] at h1
      have h2 : -(10 * expNegInvGlue (1 / 2 - Real.cos s)) =
          (26 / 5 - ((1 - Real.smoothTransition u) • leafLoop t).2 : ℂ).re := h1
      rw [Complex.sub_re, Prod.smul_snd, Complex.smul_re, leafLoop_snd_re] at h2
      have h3 := expNegInvGlue.nonneg (1 / 2 - Real.cos s)
      have h4 := expNegInvGlue.nonneg (1 / 2 - Real.cos t)
      have h5 := Real.smoothTransition.le_one u
      norm_num at h2
      nlinarith [mul_nonneg (sub_nonneg.2 h5) h4]) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_smul, sub_self,
    zero_smul] at key
  rw [key]
  exact modelLinking_const_right _ _

/-- Under the surgery map of the clasp, the small meridian circle of the second core at the end
of the homotopy `loopHomotopy` becomes a parallel of the first core. -/
theorem claspSurgery_stdFlip_loopHomotopy_one (t : ℝ) :
    claspSurgery (stdFlip false (loopHomotopy 1 (1 / 8000) t)) = claspParallel (1 / 80) t := by
  have h1 : loopHomotopy 1 (1 / 8000) t = stdTube (Real.pi,
      (((1 / 400 : ℝ) : ℝ) : ℂ) * Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I)) := by
    rw [loopHomotopy_one]
    congr 2
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [h1, claspSurgery_stdFlip_stdTube (by norm_num) (by norm_num)]
  unfold claspParallel
  congr 2
  rw [Complex.exp_neg, Complex.exp_pi_mul_I]
  push_cast
  ring

/-- The image of the second loop under the surgery map of the clasp has the same linking
integral with the first loop as a parallel of the first core: the second loop is moved onto a
small meridian circle of the second core, away from the first loop and the cores, and the
surgery map carries the meridians of the second core to parallels of the first. -/
theorem modelLinking_claspSurgery_eq :
    modelLinking leafLoop (fun t => claspSurgery (stdFlip false (leafLoop t))) =
      modelLinking leafLoop (claspParallel (1 / 80)) := by
  have hσ : ∀ u, 0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hin : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      stdFlip false (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2) :=
    contDiff_stdFlip_false.comp (contDiff_loopHomotopy contDiff_smoothTransition_fst _)
  have key := modelLinking_eq_of_family (g₁ := fun _ s => leafLoop s)
    (g₂ := fun u t =>
      claspSurgery (stdFlip false (loopHomotopy (Real.smoothTransition u) (1 / 8000) t)))
    ((contDiff_leafLoop.comp contDiff_snd).of_le (by norm_cast))
    (by
      refine contDiff_iff_contDiffAt.2 fun p => ?_
      have h1 := (smoothPosAt_claspSurgery (stdFlip_loopHomotopy_notMem_claspCores
        (ρ := 1 / 8000) (hσ p.1).1 (hσ p.1).2 (by norm_num) (by norm_num) p.2)).1
      have h2 := ContDiffAt.comp (g := claspSurgery) (f := fun p : ℝ × ℝ => stdFlip false
        (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2)) p h1 hin.contDiffAt
      have h3 : ContDiffAt ℝ 2 (claspSurgery ∘ fun p : ℝ × ℝ => stdFlip false
          (loopHomotopy (Real.smoothTransition p.1) (1 / 8000) p.2)) p :=
        h2.of_le (by norm_cast)
      exact h3)
    (fun _ => leafLoop_periodic)
    (fun u t => by
      show claspSurgery (stdFlip false (loopHomotopy _ _ (t + 2 * Real.pi))) = _
      rw [loopHomotopy_periodic _ _ t])
    (fun u s t h => by
      rw [← claspSurgery_leafLoop s] at h
      have h1 := injOn_claspSurgery (leafLoop_notMem_claspCores s)
        (stdFlip_loopHomotopy_notMem_claspCores (hσ u).1 (hσ u).2 (by norm_num) (by norm_num) t) h
      have h2 := le_stdFlip_loopHomotopy_snd_re (hσ u).1 (hσ u).2 (by norm_num : (0 : ℝ) < 1 / 8000)
        (by norm_num) t
      rw [← h1, leafLoop_snd_re] at h2
      linarith [expNegInvGlue.nonneg (1 / 2 - Real.cos s)]) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, loopHomotopy_zero,
    claspSurgery_stdFlip_loopHomotopy_one] at key
  exact key

/-- A parallel of the first core has the same linking integral with the first loop as the core
itself. -/
theorem modelLinking_claspParallel :
    modelLinking leafLoop (claspParallel (1 / 80)) = modelLinking leafLoop (claspParallel 0) := by
  have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      claspParallel ((1 - Real.smoothTransition p.1) / 80) p.2 :=
    (contDiff_claspParallel (c := fun p => (1 - Real.smoothTransition p.1) / 80)
      ((contDiff_const.sub contDiff_smoothTransition_fst).div_const _)).of_le (by norm_cast)
  have hne : ∀ u s t : ℝ, leafLoop s ≠ claspParallel ((1 - Real.smoothTransition u) / 80) t := by
    intro u s t h
    refine stdTube_ne_leafLoop (t + Real.pi) ?_ s h.symm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := Real.smoothTransition.nonneg u
    have h2 := Real.smoothTransition.le_one u
    constructor <;> linarith
  have key := modelLinking_eq_of_family (g₁ := fun _ s => leafLoop s)
    (g₂ := fun u t => claspParallel ((1 - Real.smoothTransition u) / 80) t)
    ((contDiff_leafLoop.comp contDiff_snd).of_le (by norm_cast)) h2
    (fun _ => leafLoop_periodic) (fun u => claspParallel_periodic _) hne 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, sub_self,
    zero_div] at key
  exact key

/-- The first core has the same linking integral with the first loop as with its own meridian
circle in the plane `Im ζ = 0`. -/
theorem modelLinking_claspParallel_zero :
    modelLinking leafLoop (claspParallel 0) = modelLinking (claspParallel 0)
      (fun t => stdTube (Real.pi, -Complex.exp ((t : ℂ) * Complex.I))) := by
  have hne : ∀ (b : ℝ), 0 ≤ b → b ≤ 1 → ∀ s t : ℝ,
      claspParallel 0 s ≠ loopHomotopy b (1 / 20) t := fun b hb0 hb1 s t =>
    stdTube_zero_ne_loopHomotopy hb0 hb1 (by norm_num) (by norm_num) (s + Real.pi) t
  have hpar : ContDiff ℝ ∞ fun p : ℝ × ℝ => claspParallel 0 p.2 :=
    contDiff_claspParallel contDiff_const
  have hpar' : ContDiff ℝ ∞ (claspParallel 0) :=
    contDiff_stdTube.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const)
  rw [modelLinking_symm (contDiff_leafLoop.of_le (by norm_cast)) (hpar'.of_le (by norm_cast))
    fun s t h => hne 0 le_rfl zero_le_one t s (by rw [loopHomotopy_zero]; exact h.symm)]
  have key := modelLinking_eq_of_family (g₁ := fun _ s => claspParallel 0 s)
    (g₂ := fun u t => loopHomotopy (Real.smoothTransition u) (1 / 20) t)
    (hpar.of_le (by norm_cast))
    ((contDiff_loopHomotopy contDiff_smoothTransition_fst _).of_le (by norm_cast))
    (fun _ => claspParallel_periodic 0) (fun u => loopHomotopy_periodic _ _)
    (fun u s t => hne _ (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u) s t)
    0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, loopHomotopy_zero,
    loopHomotopy_one] at key
  rw [key]
  congr 1
  funext t
  norm_num

/-- The meridian circle of the first core in the plane `Im ζ = 0` links the core once: the
linking integral is `4π`. -/
theorem modelLinking_claspParallel_meridian :
    modelLinking (claspParallel 0)
      (fun t => stdTube (Real.pi, -Complex.exp ((t : ℂ) * Complex.I))) = 4 * Real.pi := by
  set F : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun x =>
    modelToEuclidean (stdTube (x.1 + Real.pi, discCompress (-x.2))) with hF
  have hFc : ContDiff ℝ ∞ F :=
    modelToEuclidean.contDiff.comp (contDiff_stdTube.comp
      ((contDiff_fst.add contDiff_const).prodMk (contDiff_discCompress.comp contDiff_snd.neg)))
  have hper : ∀ (t : ℝ) (w : ℂ), F (t + 2 * Real.pi, w) = F (t, w) := by
    intro t w
    simp only [hF]
    rw [show t + 2 * Real.pi + Real.pi = t + Real.pi + 2 * Real.pi by ring, stdTube_add_two_pi]
  have hinj : ∀ (s t : ℝ) (w w' : ℂ), F (s, w) = F (t, w') →
      w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t w w' h
    have h1 := modelToEuclidean.injective h
    have hb : ∀ z : ℂ, -40 < (discCompress z).re := fun z => by
      have h2 := norm_discCompress_le_two z
      have h3 := abs_le.1 (Complex.abs_re_le_norm (discCompress z))
      linarith [h3.1]
    obtain ⟨e1, m, hm⟩ := exists_int_of_stdTube_eq (hb _) (hb _) h1
    refine ⟨neg_injective (discCompress_injective e1), -m, ?_⟩
    push_cast
    linarith
  have hco : ∀ (s : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Knot.coords3 (F (s, w)) =
      (-(Real.sin (3 * (s + Real.pi)) / 4) + w.im / 20,
        1 + (2 - w.re / 20) * Real.cos (s + Real.pi),
        (2 - w.re / 20) * Real.sin (s + Real.pi)) := by
    intro s w hw
    obtain ⟨a1, a2, a3⟩ := stdTube_coords (s + Real.pi) (-w)
    simp only [hF]
    rw [discCompress_of_norm_le_one (by rwa [norm_neg]), coords3_modelToEuclidean, a1, a2, a3,
      Complex.neg_re, Complex.neg_im]
    simp only [Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  -- the derivative of the tube along a curve through the origin
  have hFd : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) :=
    (hFc.differentiable (by simp) _).hasFDerivAt
  have key : ∀ (γ : ℝ → ℝ × ℂ) (v : ℝ × ℂ), HasDerivAt γ v 0 → γ 0 = (0, 0) →
      HasDerivAt (fun a => Knot.coords3 (F (γ a))) (Knot.coords3 (fderiv ℝ F (0, 0) v)) 0 := by
    intro γ v h h0
    have hFd' : HasFDerivAt F (fderiv ℝ F (0, 0)) (γ 0) := by rw [h0]; exact hFd
    exact Knot.coords3.hasFDerivAt.comp_hasDerivAt 0 (hFd'.comp_hasDerivAt 0 h)
  have c3 : Real.cos (3 * (0 + Real.pi)) = -1 := by
    rw [show 3 * (0 + Real.pi) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  have s3 : Real.sin (3 * (0 + Real.pi)) = 0 := by
    rw [show 3 * (0 + Real.pi) = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi]
  -- along the core
  have d1 : Knot.coords3 (fderiv ℝ F (0, 0) (1, 0)) = (3 / 4, 0, -2) := by
    have hγ : HasDerivAt (fun a : ℝ => ((a, 0) : ℝ × ℂ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℂ))
    have h1 := key _ _ hγ rfl
    have hshift : HasDerivAt (fun a : ℝ => a + Real.pi) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).add_const Real.pi
    have e1 : HasDerivAt (fun a : ℝ => -(Real.sin (3 * (a + Real.pi)) / 4) + (0 : ℂ).im / 20)
        (3 / 4) 0 := by
      have := (((hshift.const_mul 3).sin.div_const 4).neg).add_const ((0 : ℂ).im / 20)
      refine this.congr_deriv ?_
      rw [c3]
      norm_num
    have e2 : HasDerivAt (fun a : ℝ => 1 + (2 - (0 : ℂ).re / 20) * Real.cos (a + Real.pi))
        0 0 := by
      have := (hshift.cos.const_mul (2 - (0 : ℂ).re / 20)).const_add 1
      refine this.congr_deriv ?_
      simp
    have e3 : HasDerivAt (fun a : ℝ => (2 - (0 : ℂ).re / 20) * Real.sin (a + Real.pi))
        (-2) 0 := by
      have := hshift.sin.const_mul (2 - (0 : ℂ).re / 20)
      refine this.congr_deriv ?_
      simp
    have h2 := e1.prodMk (e2.prodMk e3)
    have h3 : (fun a : ℝ => Knot.coords3 (F ((a, 0) : ℝ × ℂ))) = fun a : ℝ =>
        (-(Real.sin (3 * (a + Real.pi)) / 4) + (0 : ℂ).im / 20,
          1 + (2 - (0 : ℂ).re / 20) * Real.cos (a + Real.pi),
          (2 - (0 : ℂ).re / 20) * Real.sin (a + Real.pi)) :=
      funext fun a => hco a 0 (by simp)
    rw [h3] at h1
    exact h1.unique h2
  -- across the core, in the plane
  have d2 : Knot.coords3 (fderiv ℝ F (0, 0) (0, 1)) = (0, 1 / 20, 0) := by
    have hγ : HasDerivAt (fun a : ℝ => (((0 : ℝ), (a : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h1 := key _ _ hγ (by simp)
    have e1 : HasDerivAt (fun a : ℝ => ((0 : ℝ), -1 + a / 20, (0 : ℝ))) (0, 1 / 20, 0) 0 := by
      have e := ((hasDerivAt_id (0 : ℝ)).div_const 20).const_add (-1)
      exact (hasDerivAt_const 0 (0 : ℝ)).prodMk (e.prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have h3 : (fun a : ℝ => Knot.coords3 (F (((0 : ℝ), (a : ℂ)) : ℝ × ℂ))) =ᶠ[𝓝 0]
        fun a : ℝ => ((0 : ℝ), -1 + a / 20, (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha
      rw [hco 0 (a : ℂ) (by rw [Complex.norm_real, Real.norm_eq_abs]; exact ha.le), s3,
        Complex.ofReal_re, Complex.ofReal_im, zero_add, Real.cos_pi, Real.sin_pi]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      ring
    exact (h1.congr_of_eventuallyEq h3.symm).unique e1
  -- across the core, vertically
  have d3 : Knot.coords3 (fderiv ℝ F (0, 0) (0, Complex.I)) = (1 / 20, 0, 0) := by
    have hγ : HasDerivAt (fun a : ℝ => (((0 : ℝ), (a : ℂ) * Complex.I) : ℝ × ℂ))
        (0, Complex.I) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I
      simp only [Complex.ofReal_one, one_mul] at this
      exact (hasDerivAt_const 0 (0 : ℝ)).prodMk this
    have h1 := key _ _ hγ (by simp)
    have e1 : HasDerivAt (fun a : ℝ => (a / 20, (-1 : ℝ), (0 : ℝ))) (1 / 20, 0, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const 20).prodMk
        ((hasDerivAt_const 0 (-1 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
    have h3 : (fun a : ℝ => Knot.coords3 (F (((0 : ℝ), (a : ℂ) * Complex.I) : ℝ × ℂ))) =ᶠ[𝓝 0]
        fun a : ℝ => (a / 20, (-1 : ℝ), (0 : ℝ)) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha
      rw [hco 0 ((a : ℂ) * Complex.I) (by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact ha.le), s3, zero_add, Real.cos_pi, Real.sin_pi]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
      ring
    exact (h1.congr_of_eventuallyEq h3.symm).unique e1
  have hdet : GaussLinking.det3 (Knot.coords3 (fderiv ℝ F (0, 0) (1, 0)))
      (Knot.coords3 (fderiv ℝ F (0, 0) (0, 1))) (Knot.coords3 (fderiv ℝ F (0, 0) (0, Complex.I))) =
      1 / 200 := by
    rw [d1, d2, d3]
    norm_num [GaussLinking.det3]
  have hmer := Knot.linkingIntegral_core_meridian (hFc.of_le (by norm_cast)) hper hinj
    (by rw [hdet]; norm_num)
  rw [hdet, Real.sign_of_pos (by norm_num), mul_one] at hmer
  rw [← hmer]
  unfold modelLinking
  congr 1
  · funext s
    simp only [hF, claspParallel]
    rw [neg_zero, discCompress_of_norm_le_one (by simp)]
    simp
  · funext θ
    simp only [hF]
    rw [zero_add, discCompress_of_norm_le_one (by
      rw [norm_neg, Complex.norm_exp_ofReal_mul_I])]

/-- **The surgery map of the clasp clasps the two loops.**  The loop through the first
disk-leaf of the standard edge and the image under the surgery map of the loop through the
second disk-leaf have linking integral `4π`, that is, linking number `1`; before the surgery
the linking integral of the two loops is `0` (`Clasper.modelLinking_leafLoop_stdFlip`). -/
theorem modelLinking_leafLoop_claspSurgery :
    modelLinking leafLoop (fun t => claspSurgery (stdFlip false (leafLoop t))) = 4 * Real.pi := by
  rw [modelLinking_claspSurgery_eq, modelLinking_claspParallel, modelLinking_claspParallel_zero,
    modelLinking_claspParallel_meridian]

/-! ### The two loops before and after the surgery -/

/-- The two components of the link `leafLoops` have linking integral `0`. -/
theorem modelLinking_leafLoops : modelLinking (leafLoops 0) (leafLoops 1) = 0 :=
  modelLinking_leafLoop_stdFlip

/-- The images of the two components of the link `leafLoops` under the surgery map of the clasp
have linking integral `4π`: surgery on the standard edge clasps the two loops. -/
theorem modelLinking_claspSurgery_leafLoops :
    modelLinking (fun t => claspSurgery (leafLoops 0 t)) (fun t => claspSurgery (leafLoops 1 t)) =
      4 * Real.pi := by
  simp only [leafLoops_zero, leafLoops_one, claspSurgery_leafLoop]
  exact modelLinking_leafLoop_claspSurgery

/-- The linking integral of two different circle components of a link in the model space does
not change under equivalence of links. -/
theorem Link.Equivalent.modelLinking_eq {a c : ℕ} {P : Fin a × Bool → ℝ × ℂ}
    {γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P c} (h : γ.Equivalent γ') {i j : Fin c} (hij : i ≠ j) :
    modelLinking (γ.toFun i) (γ.toFun j) = modelLinking (γ'.toFun i) (γ'.toFun j) := by
  obtain ⟨F, hF, h0, h1⟩ := h.isotopic_toLink
  have key := Knot.linkingIntegral_eq_of_contMDiff_family
    (F := fun u k t => modelToEuclidean (F u k t))
    (fun k => modelToEuclidean.contDiff.contMDiff.comp (hF k))
    (fun u k t => congrArg modelToEuclidean ((F u).periodic k t))
    (fun u k l s t h => ((F u).injective (modelToEuclidean.injective h)).1) hij 0 1
  rw [h0, h1] at key
  exact key

/-- A link whose circle components are the images of the two loops `leafLoops` under the surgery
map of the clasp is not equivalent to a link whose circle components are the two loops. -/
theorem Link.not_equivalent_of_eq_claspSurgery {a : ℕ} {P : Fin a × Bool → ℝ × ℂ}
    {γ γ' : Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) P 2} (hγ : ∀ j s, γ.toFun j s = leafLoops j s)
    (hγ' : ∀ j s, γ'.toFun j s = claspSurgery (γ.toFun j s)) : ¬ γ'.Equivalent γ := by
  intro h
  have h1 := h.modelLinking_eq (i := 0) (j := 1) (by decide)
  have e0 : γ.toFun 0 = leafLoops 0 := funext (hγ 0)
  have e1 : γ.toFun 1 = leafLoops 1 := funext (hγ 1)
  have e0' : γ'.toFun 0 = fun t => claspSurgery (leafLoops 0 t) :=
    funext fun s => by rw [hγ' 0 s, hγ 0 s]
  have e1' : γ'.toFun 1 = fun t => claspSurgery (leafLoops 1 t) :=
    funext fun s => by rw [hγ' 1 s, hγ 1 s]
  rw [e0, e1, e0', e1', modelLinking_claspSurgery_leafLoops, modelLinking_leafLoops] at h1
  linarith [Real.pi_pos]

end Clasper
