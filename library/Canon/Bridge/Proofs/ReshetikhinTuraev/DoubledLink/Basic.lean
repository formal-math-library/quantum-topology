/-
Doubled links: unknots cut by a plane and links on its two sides.
-/
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ReflectedProjection
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink

/-!
# Doubled links

The plane `y = 0` cuts circles about the first axis, in planes across it, into halves.  The
reflection in this plane, with every component run backwards, keeps
these circles and their framings.  A doubled link consists of these circles, a link in the half
space `y > 0` off them and the reflected image of another such link.

## Main definitions

* `Canon.SpatialFramedLink.cutMirror`: the reflected framed link, run backwards.
* `Canon.cutCircles`: the circles, framed in their planes.
* `Canon.SpatialFramedLink.IsHalfLink`: a link in the upper half space off the circles.
* `Canon.doubledLink`: the doubled link.
-/

noncomputable section

open Real
open scoped ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The reflection in the plane that cuts the circles. -/
def cutReflection (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z 0, -z 1, z 2]

/-- The reflection twice. -/
@[simp] theorem cutReflection_cutReflection (z : E) : cutReflection (cutReflection z) = z := by
  ext i
  fin_cases i <;> simp [cutReflection]

namespace SpatialFramedLink

/-- The framed link reflected in the plane `y = 0`, every component run backwards with the
reflected framing vectors. -/
def cutMirror (F : SpatialFramedLink) : SpatialFramedLink :=
  (F.mirrorImage.stage (rotationIsotopy π) 1).reverseComponents fun _ => true

/-- The curves of the reflected link. -/
theorem cutMirror_curve (F : SpatialFramedLink) (i : Fin F.numComponents) (t : ℝ) :
    F.cutMirror.curve i t = cutReflection (F.curve i (-t)) := by
  show (rotationIsotopy π).toFun 1 (Link.zReflection (F.curve i (-t))) = _
  rw [rotationIsotopy_one]
  ext j
  fin_cases j <;> simp [rotateFirstAxis, Link.zReflection, cutReflection]

/-- The framings of the reflected link. -/
theorem cutMirror_framing (F : SpatialFramedLink) (i : Fin F.numComponents) (t : ℝ) :
    F.cutMirror.framing i t = cutReflection (F.framing i (-t)) := by
  let A : E →L[ℝ] E := LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z 0, -z 1, -z 2]
      map_add' := fun v w => by
        ext j; fin_cases j <;> simp <;> ring
      map_smul' := fun a v => by
        ext j; fin_cases j <;> simp }
  have hA : (rotationIsotopy π).toFun 1 = A := funext fun z => by
    rw [rotationIsotopy_one]
    ext j
    fin_cases j <;> simp [rotateFirstAxis, A]
  show fderiv ℝ ((rotationIsotopy π).toFun 1) _ (Link.zReflection (F.framing i (-t))) = _
  rw [hA, A.fderiv]
  ext j
  fin_cases j <;> simp [A, Link.zReflection, cutReflection]

end SpatialFramedLink

/-- The circle of radius `r` in the plane `x = a` about `(a,0,0)`. -/
def cutCircle (a r t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a, -(r * sin (2 * π * t)), -(r * cos (2 * π * t))]

/-- The circles are smooth. -/
theorem contDiff_cutCircle (a r : ℝ) : ContDiff ℝ ∞ (cutCircle a r) :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [cutCircle] <;> fun_prop

/-- The velocity of the circle. -/
theorem deriv_cutCircle (a r t : ℝ) :
    deriv (cutCircle a r) t =
      !₂[0, -(r * (2 * π) * cos (2 * π * t)), r * (2 * π) * sin (2 * π * t)] := by
  have hl : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  ext j
  refine ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_cutCircle a r).differentiable (by simp) t).hasDerivAt).unique ?_
  fin_cases j
  · simpa [cutCircle, Function.comp_def] using hasDerivAt_const t a
  · have h : HasDerivAt (fun u => -(r * sin (2 * π * u)))
        (-(r * (2 * π) * cos (2 * π * t))) t :=
      (hl.sin.const_mul r).neg.congr_deriv (by ring)
    simpa [cutCircle, Function.comp_def] using h
  · have h : HasDerivAt (fun u => -(r * cos (2 * π * u)))
        (r * (2 * π) * sin (2 * π * t)) t :=
      (hl.cos.const_mul r).neg.congr_deriv (by ring)
    simpa [cutCircle, Function.comp_def] using h

/-- Places and radii of circles in parallel planes about one axis. -/
structure CutAxis (g : ℕ) where
  /-- The places of the planes on the axis. -/
  centre : Fin g → ℝ
  /-- The radii of the circles. -/
  radius : Fin g → ℝ
  strictMono : StrictMono centre
  radius_pos : ∀ i, 0 < radius i

variable {g : ℕ}

/-- The circles in the planes `x = c i` about the first axis, framed in their planes away from the
axis. -/
def cutCircles (U : CutAxis g) : SpatialFramedLink where
  numComponents := g
  curve i := cutCircle (U.centre i) (U.radius i)
  smooth i := contDiff_cutCircle _ _
  periodic i t := by
    ext j; fin_cases j <;> simp [cutCircle, mul_add, cos_add_two_pi, sin_add_two_pi]
  deriv_ne_zero i t h := by
    rw [deriv_cutCircle] at h
    have h1 := congrArg (fun p : E => p 1) h
    have h2 := congrArg (fun p : E => p 2) h
    simp [pi_ne_zero, (U.radius_pos i).ne'] at h1 h2
    have := sin_sq_add_cos_sq (2 * π * t)
    simp [h1, h2] at this
  eq_imp i j s t h := by
    have h0 := congrArg (fun p : E => p 0) h
    have h1 := congrArg (fun p : E => p 1) h
    have h2 := congrArg (fun p : E => p 2) h
    simp [cutCircle] at h0 h1 h2
    obtain rfl : i = j := U.strictMono.injective h0
    have hr := (U.radius_pos i).ne'
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hr h2) (mul_left_cancel₀ hr h1) :
      ((2 * π * s : ℝ) : Real.Angle) = ((2 * π * t : ℝ) : Real.Angle))
    refine ⟨rfl, -k, mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) ?_⟩
    push_cast
    linear_combination -hk
  framing _ t := !₂[0, -sin (2 * π * t), -cos (2 * π * t)]
  isFraming i :=
    { smooth := contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop
      periodic := fun t => by
        ext j; fin_cases j <;> simp [mul_add, cos_add_two_pi, sin_add_two_pi]
      ne_smul_deriv := fun t c h => by
        rw [deriv_cutCircle] at h
        have h1 := congrArg (fun p : E => p 1) h
        have h2 := congrArg (fun p : E => p 2) h
        simp at h1 h2
        have := sin_sq_add_cos_sq (2 * π * t)
        have : (1 : ℝ) = 0 := by
          linear_combination sin (2 * π * t) * h1 - cos (2 * π * t) * h2 - this
        norm_num at this }

/-- Reflection and reversal keep the circles. -/
theorem cutReflection_cutCircle (a r t : ℝ) :
    cutReflection (cutCircle a r (-t)) = cutCircle a r t := by
  ext j
  fin_cases j <;> simp [cutReflection, cutCircle]

/-- A link in the upper half space that misses the circles. -/
structure SpatialFramedLink.IsHalfLink (U : CutAxis g) (L : SpatialFramedLink) : Prop where
  /-- The link lies above the plane. -/
  pos : ∀ i t, 0 < L.curve i t 1
  /-- The link misses the circles. -/
  apart : (cutCircles U).IsApart L

namespace SpatialFramedLink.IsHalfLink

variable {U : CutAxis g} {L L' : SpatialFramedLink}

/-- A half link misses the reflected image of another. -/
theorem isApart_cutMirror (h : L.IsHalfLink U) (h' : L'.IsHalfLink U) :
    L.IsApart L'.cutMirror := by
  intro i j s t e
  change Fin L'.numComponents at j
  rw [SpatialFramedLink.cutMirror_curve] at e
  have := congrArg (fun p : E => p 1) e
  simp [cutReflection] at this
  linarith [h.pos i s, h'.pos j (-t)]

/-- The circles miss both halves. -/
theorem isApart_join (h : L.IsHalfLink U) (h' : L'.IsHalfLink U) :
    (cutCircles U).IsApart (L.join L'.cutMirror (h.isApart_cutMirror h')) := by
  intro i j s t
  induction j using Fin.addCases with
  | left j => simpa using h.apart i j s t
  | right j =>
    intro e
    rw [SpatialFramedLink.join_curve_right] at e
    change Fin L'.numComponents at j
    replace e : (cutCircles U).curve i s = cutReflection (L'.curve j (-t)) :=
      e.trans (L'.cutMirror_curve j t)
    refine h'.apart i j (-s) (-t) ?_
    have := congrArg cutReflection e
    rw [cutReflection_cutReflection] at this
    rw [← this]
    show cutCircle (U.centre i) (U.radius i) (-s) =
      cutReflection (cutCircle (U.centre i) (U.radius i) s)
    conv_rhs => rw [← neg_neg s,
      ← cutReflection_cutReflection (cutCircle (U.centre i) (U.radius i) (-(-s)))]
    rw [cutReflection_cutCircle, cutReflection_cutReflection]

end SpatialFramedLink.IsHalfLink

/-- The circles with a half link above the plane and the reflected image of another below. -/
def doubledLink {U : CutAxis g} {L L' : SpatialFramedLink} (h : L.IsHalfLink U)
    (h' : L'.IsHalfLink U) :
    SpatialFramedLink :=
  (cutCircles U).join (L.join L'.cutMirror (h.isApart_cutMirror h')) (h.isApart_join h')

end Canon

end
