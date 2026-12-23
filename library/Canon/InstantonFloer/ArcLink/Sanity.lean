/-
Tests for links with an arc.
-/
import Canon.InstantonFloer.ArcLink
import Canon.InstantonFloer.Meridian
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Canon.Knot.Standard
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.InstantonFloer.ArcLink
import Canon.Lemmas.InstantonFloer.ArcLinkSphere
import Canon.Lemmas.InstantonFloer.HopfBall
import Canon.Lemmas.Knot.SingularCurves
import Canon.Lemmas.Knot.SplitExamples
import Canon.Lemmas.Knot.Stereographic

/-!
# Tests for `SingularInstanton.ArcLink`

* An example: the Hopf link of `ℝ³` with the segment from `(1, 0, 0)` on its first circle to
  `(2, 0, 0)` on its second circle, and its image in the 3-sphere.  This is the link `U♮` of the
  unknot `U`: the second circle is the boundary of the disk of radius `1` around the point
  `(1, 0, 0)` of `U` in the plane `y = 0`, which is normal to `U` there, and the segment is a
  radius of the disk.
* An example with three components: the Hopf link with a distant circle and the same segment,
  which is the link `K♯ = K ⊔ H` of the distant circle `K`.
* The two families of the source: the link `K♮ = K ⊔ L` of a meridian disk with its radius, and
  the link `K♯ = K ⊔ H` of a ball away from `K` with the arc between the two circles of `H`, are
  links with an arc.
* What fails: a link with an arc has at least two components, since the arc joins two different
  ones; so there is no arc on a knot.  A path from the first circle of the Hopf link to the
  second one that crosses itself is no arc, and neither is the segment of the example run
  through with a stop, nor a path that leaves the first circle or reaches the second one along
  the circle, nor a segment that crosses the link between its ends.
* Properties: the arc is embedded and immersed; it meets the link exactly at its two ends, its
  ends are different points on different components, each of which contains exactly one end,
  so that some component contains an odd number of ends; at an end the arc is not tangent to
  the link, whatever parameter of the link is used for the end.
* The directions and the order of the components of the link are not used: reversing or
  permuting components gives a link with an arc again, with the same arc.
* The description by the image: an embedded immersed arc that meets the link exactly in its two
  ends, on different components and independently of the velocity of the link there, is the arc
  of a link with an arc, and every link with an arc is of this form.  The arc may be run through
  backwards.
* The general decoration: as subsets, the link and the arc of a link with an arc are a smooth
  link and a curve that ends on it perpendicularly in charts of the smooth structure; if the link
  has a tube they satisfy the non-integral condition, and so in the 3-sphere they always form an
  object of `InstantonFloer.LinkWithCurve`, the triples `(Y, K, ω)` with `ω` any such curve.
* The 3-sphere: a closed connected oriented 3-manifold, in which the example lies; the unit quaternions, with `i j = k`; the link and the arc are sets of unit
  quaternions, and their complement together with them is the whole sphere.
-/

namespace SingularInstanton

namespace ArcLinkSanity

open scoped Manifold ContDiff Quaternion
open Metric

noncomputable section

/-! ### The Hopf link with a segment -/

/-- The segment `s ↦ (1 + s, 0, 0)` of the `x`-axis. -/
def segment (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + s, 0, 0]

/-- The segment has constant velocity `(1, 0, 0)`. -/
theorem hasDerivAt_segment (s : ℝ) :
    HasDerivAt segment (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hasDerivAt_id s).const_add 1
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)

/-- The segment is a smooth curve. -/
theorem contDiff_segment : ContDiff ℝ ∞ segment := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.add contDiff_id
  · exact contDiff_const
  · exact contDiff_const

/-- The velocity of the segment as a curve of the manifold `ℝ³`. -/
theorem mfderiv_segment (s : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) segment s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      !₂[1, 0, 0] :=
  (Knot.mfderiv_apply_one_eq_deriv segment s).trans (hasDerivAt_segment s).deriv

/-- The velocity of the first circle of the Hopf link at the parameter `0` is `(0, 1, 0)`. -/
theorem mfderiv_hopfLink_zero :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfLink 0) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      !₂[0, 1, 0] := by
  have h : HasDerivAt (Knot.hopfLink 0) (!₂[-Real.sin 0, Real.cos 0, 0] :
      EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (Knot.hopfLink 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = Knot.unknotCurve :=
      Knot.hopfCurve_zero
    rw [e]
    exact Knot.hasDerivAt_unknotCurve 0
  rw [Real.sin_zero, Real.cos_zero, neg_zero] at h
  exact (Knot.mfderiv_apply_one_eq_deriv _ 0).trans h.deriv

/-- The velocity of the second circle of the Hopf link at the parameter `0` is `(0, 0, 1)`. -/
theorem mfderiv_hopfLink_one :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfLink 1) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      !₂[0, 0, 1] := by
  have h : HasDerivAt (Knot.hopfLink 1) (!₂[-Real.sin 0, 0, Real.cos 0] :
      EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (Knot.hopfLink 1 : ℝ → EuclideanSpace ℝ (Fin 3)) = Knot.xzCircle 1 :=
      Knot.hopfCurve_one
    rw [e]
    exact Knot.hasDerivAt_xzCircle 1 0
  rw [Real.sin_zero, Real.cos_zero, neg_zero] at h
  exact (Knot.mfderiv_apply_one_eq_deriv _ 0).trans h.deriv

/-- An example of a link with an arc: the Hopf link of `ℝ³`, the circles `t ↦ (cos t, sin t, 0)`
and `t ↦ (1 + cos t, 0, sin t)`, with the segment from `(1, 0, 0)` on the first circle to
`(2, 0, 0)` on the second one.  The second circle is the boundary of the disk of radius `1`
around the point `(1, 0, 0)` of the first circle in the plane `y = 0`, and the segment is a
radius of this disk: the example is the link `U♮` of the unknot `U`, the first circle. -/
def hopfArc : ArcLink (EuclideanSpace ℝ (Fin 3)) 2 where
  link := Knot.hopfLink
  arc := segment
  contMDiff_arc := contDiff_segment.contMDiff
  mfderiv_arc_ne_zero s _ h := by
    have h1 := mfderiv_segment s
    rw [h] at h1
    have h2 : (0 : ℝ) = 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h1
    norm_num at h2
  injOn_arc s _ s' _ h := by
    have h0 : 1 + s = 1 + s' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    linarith
  arc_ne_link s hs i t h := by
    rw [Knot.hopfLink_apply] at h
    fin_cases i
    · have h0 : 1 + s = Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      linarith [Real.cos_le_one t, hs.1]
    · have h0 : 1 + s = 1 + Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h2 : (0 : ℝ) = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      have h3 := Real.sin_sq_add_cos_sq t
      rw [← h2] at h3
      have h4 : s ^ 2 = 1 := by
        have : s = Real.cos t := by linarith
        rw [this]
        linarith
      nlinarith [hs.1, hs.2]
  exists_ends := by
    refine ⟨0, 1, 0, 0, by decide, ?_, ?_, fun c e => ?_, fun c e => ?_⟩
    · rw [Knot.hopfLink_apply]
      ext j
      fin_cases j <;> simp [segment, Knot.hopfCurve]
    · rw [Knot.hopfLink_apply]
      ext j
      fin_cases j <;> simp [segment, Knot.hopfCurve]
    · rw [mfderiv_segment, mfderiv_hopfLink_zero] at e
      have h0 : (1 : ℝ) = c * 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      norm_num at h0
    · rw [mfderiv_segment, mfderiv_hopfLink_one] at e
      have h0 : (1 : ℝ) = c * 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      norm_num at h0

/-- The link of the example is the Hopf link. -/
theorem hopfArc_link : hopfArc.link = Knot.hopfLink := rfl

/-- The arc of the example is the segment `s ↦ (1 + s, 0, 0)`. -/
theorem hopfArc_arc (s : ℝ) : hopfArc.arc s = !₂[1 + s, 0, 0] := rfl

/-- The velocities at the parameter `0` of the first two circles of the Hopf link with a
distant circle are `(0, 1, 0)` and `(0, 0, 1)`. -/
theorem mfderiv_hopfWithCircle :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfWithCircle 0) 0 :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = !₂[0, 1, 0] ∧
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.hopfWithCircle 1) 0 :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = !₂[0, 0, 1] := by
  have h0 : HasDerivAt (Knot.hopfWithCircle 0) (!₂[-Real.sin 0, Real.cos 0, 0] :
      EuclideanSpace ℝ (Fin 3)) 0 := Knot.hasDerivAt_xyCircle 0 0
  have h1 : HasDerivAt (Knot.hopfWithCircle 1) (!₂[-Real.sin 0, 0, Real.cos 0] :
      EuclideanSpace ℝ (Fin 3)) 0 := Knot.hasDerivAt_xzCircle 1 0
  rw [Real.sin_zero, Real.cos_zero, neg_zero] at h0 h1
  exact ⟨(Knot.mfderiv_apply_one_eq_deriv _ 0).trans h0.deriv,
    (Knot.mfderiv_apply_one_eq_deriv _ 0).trans h1.deriv⟩

/-- An example with a component that the arc does not touch: the Hopf link with the distant
circle `t ↦ (10 + cos t, sin t, 0)`, and the segment from `(1, 0, 0)` to `(2, 0, 0)` between the
two circles of the Hopf link.  This is the link `K♯ = K ⊔ H` of the distant circle `K`. -/
def hopfCircleArc : ArcLink (EuclideanSpace ℝ (Fin 3)) 3 where
  link := Knot.hopfWithCircle
  arc := segment
  contMDiff_arc := contDiff_segment.contMDiff
  mfderiv_arc_ne_zero s _ h := by
    have h1 := mfderiv_segment s
    rw [h] at h1
    have h2 : (0 : ℝ) = 1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h1
    norm_num at h2
  injOn_arc s _ s' _ h := by
    have h0 : 1 + s = 1 + s' := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
    linarith
  arc_ne_link s hs i t h := by
    rw [Knot.hopfWithCircle_apply] at h
    fin_cases i
    · have h0 : 1 + s = 0 + Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      linarith [Real.cos_le_one t, hs.1]
    · have h0 : 1 + s = 1 + Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      have h2 : (0 : ℝ) = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
      have h3 := Real.sin_sq_add_cos_sq t
      rw [← h2] at h3
      have h4 : s ^ 2 = 1 := by
        have : s = Real.cos t := by linarith
        rw [this]
        linarith
      nlinarith [hs.1, hs.2]
    · have h0 : 1 + s = 10 + Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
      linarith [Real.neg_one_le_cos t, hs.2]
  exists_ends := by
    refine ⟨0, 1, 0, 0, by decide, ?_, ?_, fun c e => ?_, fun c e => ?_⟩
    · rw [Knot.hopfWithCircle_apply]
      ext j
      fin_cases j <;> simp [segment, Knot.hopfWithCircleCurve, Knot.xyCircle]
    · rw [Knot.hopfWithCircle_apply]
      ext j
      fin_cases j <;> simp [segment, Knot.hopfWithCircleCurve, Knot.xzCircle]
    · rw [mfderiv_segment, mfderiv_hopfWithCircle.1] at e
      have h0 : (1 : ℝ) = c * 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      norm_num at h0
    · rw [mfderiv_segment, mfderiv_hopfWithCircle.2] at e
      have h0 : (1 : ℝ) = c * 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      norm_num at h0

/-- The link of the example is the Hopf link with a distant circle; the third component is the
distant circle, and the first two form the Hopf link. -/
theorem hopfCircleArc_link :
    hopfCircleArc.link = Knot.hopfWithCircle ∧
      hopfCircleArc.link.sublink (Fin.castLEEmb (by norm_num : 2 ≤ 3)) = Knot.hopfLink :=
  ⟨rfl, Knot.hopfWithCircle_sublink⟩

/-- The distant circle contains no point of the arc. -/
theorem hopfCircleArc_arc_ne (s t : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    hopfCircleArc.arc s ≠ hopfCircleArc.link 2 t := by
  intro h
  have h0 : 1 + s = 10 + Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  linarith [Real.neg_one_le_cos t, hs.2]

/-! ### Properties of every link with an arc -/

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- The two ends of the arc are different points. -/
theorem arc_zero_ne_arc_one (Γ : ArcLink M n) : Γ.arc 0 ≠ Γ.arc 1 := fun h =>
  zero_ne_one (Γ.injOn_arc (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) h)

/-- The two ends of the arc lie on different components of the link: whenever the arc starts on
the component `i` and ends on the component `j`, then `i ≠ j`. -/
theorem ends_on_different_components (Γ : ArcLink M n) {i j : Fin n} {s t : ℝ}
    (h0 : Γ.arc 0 = Γ.link i s) (h1 : Γ.arc 1 = Γ.link j t) : i ≠ j := by
  obtain ⟨i', j', s', t', hij, e0, e1, -, -⟩ := Γ.exists_ends
  rw [(Γ.link.injective (h0.symm.trans e0)).1, (Γ.link.injective (h1.symm.trans e1)).1]
  exact hij

/-- A link with an arc has at least two components. -/
theorem two_le (Γ : ArcLink M n) : 2 ≤ n := by
  obtain ⟨i, j, -, -, hij, -⟩ := Γ.exists_ends
  by_contra hn
  refine hij (Fin.ext ?_)
  have hi := i.2
  have hj := j.2
  omega

/-- There is no arc on a knot: the arc must join two different components. -/
theorem isEmpty_arcLink_one : IsEmpty (ArcLink M 1) :=
  ⟨fun Γ => absurd (two_le Γ) (by norm_num)⟩

/-- There is no arc on the empty link. -/
theorem isEmpty_arcLink_zero : IsEmpty (ArcLink M 0) :=
  ⟨fun Γ => absurd (two_le Γ) (by norm_num)⟩

/-- In particular the unknot of `ℝ³` carries no arc. -/
theorem not_exists_arcLink_unknot :
    ¬ ∃ Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) 1, Γ.link = Knot.unknot := fun ⟨Γ, _⟩ =>
  isEmpty_arcLink_one.false Γ

/-- The arc meets the link exactly at its two ends. -/
theorem arc_mem_carrier_iff (Γ : ArcLink M n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Γ.arc s ∈ Γ.link.carrier ↔ s = 0 ∨ s = 1 := by
  obtain ⟨i, j, s', t', -, e0, e1, -, -⟩ := Γ.exists_ends
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h
    obtain ⟨t, ht⟩ := hk
    exact Γ.arc_ne_link s ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩ k t
      ht.symm
  · rintro (rfl | rfl)
    · exact Set.mem_iUnion.2 ⟨i, s', e0.symm⟩
    · exact Set.mem_iUnion.2 ⟨j, t', e1.symm⟩

/-- The arc is embedded: in a Hausdorff 3-manifold the curve maps `[0, 1]` homeomorphically onto
its image, a closed set. -/
theorem isClosedEmbedding_arc [T2Space M] (Γ : ArcLink M n) :
    Topology.IsClosedEmbedding (fun s : Set.Icc (0 : ℝ) 1 => Γ.arc s) :=
  (Γ.contMDiff_arc.continuous.comp continuous_subtype_val).isClosedEmbedding
    fun s t h => Subtype.ext (Γ.injOn_arc s.2 t.2 h)

/-- The arc is immersed: at every point of `[0, 1]` its differential is injective. -/
theorem mfderiv_arc_injective (Γ : ArcLink M n) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc s) := by
  have key : ∀ φ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), φ ≠ 0 → Function.Injective φ := by
    intro φ hφ a b hab
    by_contra hne
    refine hφ (ContinuousLinearMap.ext_ring ?_)
    have h1 : (a - b) • φ 1 = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hne)
  exact key _ (Γ.mfderiv_arc_ne_zero s hs)

/-- The velocity of a component of a link has the period of the component. -/
theorem mfderiv_link_add_int_mul (L : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ) (k : ℤ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (t + k * (2 * Real.pi)) :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
  have hc : HasDerivAt (fun x : ℝ => x + k * (2 * Real.pi)) 1 t := (hasDerivAt_id t).add_const _
  have h1 := Knot.Link.mfderiv_comp_curve_apply_one (I := 𝓡 3) (f := L i)
    (((L.contMDiff i).mdifferentiable (by simp)) _) hc
  have h2 : (fun x : ℝ => L i (x + k * (2 * Real.pi))) = L i :=
    funext fun x => (L.periodic i).int_mul k x
  rw [h2] at h1
  exact h1.symm

/-- At its start the arc is not tangent to the link, at whichever parameter the link passes
through the start; in particular the arc starts with non-zero velocity. -/
theorem not_tangent_at_start (Γ : ArcLink M n) {i : Fin n} {s : ℝ} (h0 : Γ.arc 0 = Γ.link i s)
    (c : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link i) s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
  obtain ⟨i', j', s', t', -, e0, -, ht0, -⟩ := Γ.exists_ends
  obtain ⟨rfl, k, hk⟩ := Γ.link.injective (h0.symm.trans e0)
  have hs : s = s' + k * (2 * Real.pi) := by linarith
  rw [hs, mfderiv_link_add_int_mul]
  exact ht0 c

/-- At its end the arc is not tangent to the link, at whichever parameter the link passes
through the end. -/
theorem not_tangent_at_end (Γ : ArcLink M n) {j : Fin n} {t : ℝ} (h1 : Γ.arc 1 = Γ.link j t)
    (c : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc 1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) ≠
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link j) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
  obtain ⟨i', j', s', t', -, -, e1, -, ht1⟩ := Γ.exists_ends
  obtain ⟨rfl, k, hk⟩ := Γ.link.injective (h1.symm.trans e1)
  have ht : t = t' + k * (2 * Real.pi) := by linarith
  rw [ht, mfderiv_link_add_int_mul]
  exact ht1 c

/-- The two ends of the arc lie on two different components `i` and `j` of the link, each of
which contains exactly one of them; no other component contains an end. -/
theorem exists_components_of_ends (Γ : ArcLink M n) :
    ∃ i j : Fin n, i ≠ j ∧ ∀ k : Fin n,
      (Γ.arc 0 ∈ Set.range (Γ.link k) ↔ k = i) ∧ (Γ.arc 1 ∈ Set.range (Γ.link k) ↔ k = j) := by
  obtain ⟨i, j, s, t, hij, e0, e1, -, -⟩ := Γ.exists_ends
  refine ⟨i, j, hij, fun k => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨u, hu⟩
    exact (Γ.link.injective (hu.trans e0)).1
  · rintro rfl
    exact ⟨s, e0.symm⟩
  · rintro ⟨u, hu⟩
    exact (Γ.link.injective (hu.trans e1)).1
  · rintro rfl
    exact ⟨t, e1.symm⟩

/-- Some component of the link contains an odd number of ends of the arc: the condition under
which the source's non-integral condition holds for links in the 3-sphere. -/
theorem exists_odd_ends (Γ : ArcLink M n) :
    ∃ k : Fin n, Odd (Set.ncard {e : ℝ | (e = 0 ∨ e = 1) ∧ Γ.arc e ∈ Set.range (Γ.link k)}) := by
  obtain ⟨i, j, hij, h⟩ := exists_components_of_ends Γ
  refine ⟨i, ?_⟩
  have hs : {e : ℝ | (e = 0 ∨ e = 1) ∧ Γ.arc e ∈ Set.range (Γ.link i)} = {0} := by
    ext e
    constructor
    · rintro ⟨rfl | rfl, he⟩
      · rfl
      · exact absurd ((h i).2.1 he) hij
    · rintro rfl
      exact ⟨Or.inl rfl, (h i).1.2 rfl⟩
  rw [hs, Set.ncard_singleton]
  exact odd_one

/-- The source's first family of examples: for a meridian disk `D` of a link `K`, the link
`K♮ = K ⊔ L`, where `L` is the boundary circle of the disk, with the radius of the disk as its
arc, is a link with an arc. -/
theorem exists_arcLink_of_meridianDisk {K : Knot.Link (𝓡 3) M n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) :
    ∃ Γ : ArcLink M (n + 1), (∀ j s, Γ.link j.castSucc s = K j s) ∧
      (∀ θ : ℝ, Γ.link (Fin.last n) θ = D (Complex.exp (θ * Complex.I))) ∧
      ∀ s : ℝ, Γ.arc s = D (s : ℂ) :=
  ⟨D.arcLink, fun j s => congrFun (MeridianDisk.arcLink_link_castSucc D j) s,
    fun θ => congrFun (MeridianDisk.arcLink_link_last D) θ, fun _ => rfl⟩

/-- The source's second family of examples: for a ball `B` away from a link `K`, the link
`K♯ = K ⊔ H`, where `H` is the Hopf link of the two standard circles of the ball, with the
standard arc between them, is a link with an arc. -/
theorem exists_arcLink_of_hopfBall {K : Knot.Link (𝓡 3) M n} (B : HopfBall K) :
    ∃ Γ : ArcLink M (n + 2), (∀ j s, Γ.link j.castSucc.castSucc s = K j s) ∧
      (∀ θ : ℝ, Γ.link (Fin.last n).castSucc θ = B !₂[Real.cos θ / 4, Real.sin θ / 4, 0]) ∧
      (∀ θ : ℝ, Γ.link (Fin.last (n + 1)) θ =
        B !₂[(1 + Real.cos θ) / 4, 0, -Real.sin θ / 4]) ∧
      ∀ s : ℝ, Γ.arc s = B !₂[(1 + s) / 4, 0, 0] := by
  refine ⟨B.arcLink, HopfBall.arcLink_link_castSucc_castSucc B,
    HopfBall.arcLink_link_castSucc_last B, fun θ => ?_, fun s => ?_⟩
  · rw [HopfBall.arcLink_link_last, ballDisk_exp]
  · rw [HopfBall.arcLink_arc]
    congr 1
    ext k
    fin_cases k <;> simp [ballDisk]

/-- The velocity of a component of a link run through backwards is the opposite of its
velocity, and run through forwards it is its velocity. -/
theorem mfderiv_link_flip (L : Knot.Link (𝓡 3) M n) (i : Fin n) (b : Bool) (u : ℝ) {s : ℝ}
    (hs : Knot.Link.flip b u = s) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => L i (Knot.Link.flip b t)) u :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (bif b then (-1 : ℝ) else 1) •
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
  subst hs
  cases b
  · exact (one_smul ℝ _).symm
  · have hc : HasDerivAt (Knot.Link.flip true) (-1 : ℝ) u := by
      have h : Knot.Link.flip true = fun t : ℝ => -t := rfl
      rw [h]
      exact (hasDerivAt_id u).neg
    have h1 := Knot.Link.mfderiv_comp_curve_apply_one (I := 𝓡 3) (f := L i)
      (((L.contMDiff i).mdifferentiable (by simp)) _) hc
    refine h1.trans ?_
    have h2 : (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ) := by simp
    exact (congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) (Knot.Link.flip true u) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) x) h2).trans (map_smul _ _ _)

/-- The directions in which the components of the link are run through play no role: reversing
any components of the link of a link with an arc gives a link with an arc again, with the same
arc. -/
theorem exists_arcLink_reorient (Γ : ArcLink M n) (ε : Fin n → Bool) :
    ∃ Γ' : ArcLink M n, Γ'.link = Γ.link.reorient ε ∧ Γ'.arc = Γ.arc := by
  obtain ⟨i, j, s, t, hij, e0, e1, h0, h1⟩ := Γ.exists_ends
  refine ⟨{ link := Γ.link.reorient ε
            arc := Γ.arc
            contMDiff_arc := Γ.contMDiff_arc
            mfderiv_arc_ne_zero := Γ.mfderiv_arc_ne_zero
            injOn_arc := Γ.injOn_arc
            arc_ne_link := fun u hu k r => Γ.arc_ne_link u hu k (Knot.Link.flip (ε k) r)
            exists_ends := ?_ }, rfl, rfl⟩
  have hs : Knot.Link.flip (ε i) (Knot.Link.flip (ε i) s) = s := Knot.Link.flip_flip _ _
  have ht : Knot.Link.flip (ε j) (Knot.Link.flip (ε j) t) = t := Knot.Link.flip_flip _ _
  refine ⟨i, j, Knot.Link.flip (ε i) s, Knot.Link.flip (ε j) t, hij, ?_, ?_, fun c e => ?_,
    fun c e => ?_⟩
  · exact e0.trans (congrArg (Γ.link i) hs.symm)
  · exact e1.trans (congrArg (Γ.link j) ht.symm)
  · refine h0 (c * bif ε i then (-1 : ℝ) else 1) ?_
    rw [mul_smul]
    exact e.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => c • x)
      (mfderiv_link_flip Γ.link i (ε i) _ hs))
  · refine h1 (c * bif ε j then (-1 : ℝ) else 1) ?_
    rw [mul_smul]
    exact e.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => c • x)
      (mfderiv_link_flip Γ.link j (ε j) _ ht))

/-- The order of the components of the link plays no role: permuting the components of the link
of a link with an arc gives a link with an arc again, with the same arc. -/
theorem exists_arcLink_reindex (Γ : ArcLink M n) (σ : Equiv.Perm (Fin n)) :
    ∃ Γ' : ArcLink M n, Γ'.link = Γ.link.reindex σ ∧ Γ'.arc = Γ.arc := by
  obtain ⟨i, j, s, t, hij, e0, e1, h0, h1⟩ := Γ.exists_ends
  refine ⟨{ link := Γ.link.reindex σ
            arc := Γ.arc
            contMDiff_arc := Γ.contMDiff_arc
            mfderiv_arc_ne_zero := Γ.mfderiv_arc_ne_zero
            injOn_arc := Γ.injOn_arc
            arc_ne_link := fun u hu k r => Γ.arc_ne_link u hu (σ k) r
            exists_ends := ?_ }, rfl, rfl⟩
  obtain ⟨i', rfl⟩ := σ.surjective i
  obtain ⟨j', rfl⟩ := σ.surjective j
  exact ⟨i', j', s, t, fun h => hij (congrArg σ h), e0, e1, h0, h1⟩

/-- The arc `ω`, as a subset, meets the link exactly in its boundary, its two ends. -/
theorem image_arc_inter_carrier (Γ : ArcLink M n) :
    Γ.arc '' Set.Icc 0 1 ∩ Γ.link.carrier = {Γ.arc 0, Γ.arc 1} := by
  ext p
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hp⟩
    rcases (arc_mem_carrier_iff Γ hs).1 hp with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, Set.left_mem_Icc.2 zero_le_one, rfl⟩,
        (arc_mem_carrier_iff Γ (Set.left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)⟩
    · exact ⟨⟨1, Set.right_mem_Icc.2 zero_le_one, rfl⟩,
        (arc_mem_carrier_iff Γ (Set.right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩

/-- The arc is transverse to the link at its ends: there the velocities of the arc and of the
link are linearly independent. -/
theorem linearIndependent_at_ends (Γ : ArcLink M n) :
    ∃ (i j : Fin n) (s t : ℝ), i ≠ j ∧ Γ.arc 0 = Γ.link i s ∧ Γ.arc 1 = Γ.link j t ∧
      LinearIndependent ℝ
        (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link i) s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin 3)) ∧
      LinearIndependent ℝ
        (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link j) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc 1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
          Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨i, j, s, t, hij, e0, e1, h0, h1⟩ := Γ.exists_ends
  have key : ∀ (k : Fin n) (r : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Γ.link k) r : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) ≠ 0 :=
    fun k r h => Γ.link.mfderiv_ne_zero k r (ContinuousLinearMap.ext_ring h)
  exact ⟨i, j, s, t, hij, e0, e1,
    (LinearIndependent.pair_iff' (key i s)).2 fun c e => h0 c e.symm,
    (LinearIndependent.pair_iff' (key j t)).2 fun c e => h1 c e.symm⟩

/-- The source's description gives a link with an arc: a link, an embedded and immersed arc
whose intersection with the link consists of its two ends, these on two different components,
and velocities of arc and link at the ends that are linearly independent. -/
theorem exists_arcLink_of_embedded_arc (L : Knot.Link (𝓡 3) M n) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (himm : ∀ s ∈ Set.Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s ≠ 0)
    (hinj : Set.InjOn γ (Set.Icc 0 1))
    (hinter : γ '' Set.Icc 0 1 ∩ L.carrier = {γ 0, γ 1})
    {i j : Fin n} (hij : i ≠ j) {s t : ℝ} (h0 : γ 0 = L i s) (h1 : γ 1 = L j t)
    (hs : LinearIndependent ℝ
      (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
        Fin 2 → EuclideanSpace ℝ (Fin 3)))
    (ht : LinearIndependent ℝ
      (![(mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L j) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)] :
        Fin 2 → EuclideanSpace ℝ (Fin 3))) :
    ∃ Γ : ArcLink M n, Γ.link = L ∧ Γ.arc = γ := by
  refine ⟨{ link := L
            arc := γ
            contMDiff_arc := hγ
            mfderiv_arc_ne_zero := himm
            injOn_arc := hinj
            arc_ne_link := ?_
            exists_ends := ⟨i, j, s, t, hij, h0, h1, fun c e => ?_, fun c e => ?_⟩ }, rfl, rfl⟩
  · intro u hu k r e
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hu
    have hm : γ u ∈ γ '' Set.Icc 0 1 ∩ L.carrier :=
      ⟨⟨u, hu', rfl⟩, Set.mem_iUnion.2 ⟨k, r, e.symm⟩⟩
    rw [hinter] at hm
    rcases hm with hm | hm
    · exact hu.1.ne' (hinj hu' (Set.left_mem_Icc.2 zero_le_one) hm)
    · exact hu.2.ne (hinj hu' (Set.right_mem_Icc.2 zero_le_one) hm)
  · exact (LinearIndependent.pair_iff'
      (fun h => L.mfderiv_ne_zero i s (ContinuousLinearMap.ext_ring h))).1 hs c e.symm
  · exact (LinearIndependent.pair_iff'
      (fun h => L.mfderiv_ne_zero j t (ContinuousLinearMap.ext_ring h))).1 ht c e.symm

/-- The direction of the arc plays no role: with the arc run through backwards a link with an
arc is a link with an arc again. -/
theorem exists_arcLink_reverse (Γ : ArcLink M n) :
    ∃ Γ' : ArcLink M n, Γ'.link = Γ.link ∧ ∀ s, Γ'.arc s = Γ.arc (1 - s) := by
  obtain ⟨i, j, s, t, hij, e0, e1, h0, h1⟩ := Γ.exists_ends
  have hv : ∀ u v : ℝ, 1 - u = v →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => Γ.arc (1 - x)) u : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (1 : ℝ) =
        (-1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (1 : ℝ) := by
    rintro u v rfl
    have hc : HasDerivAt (fun x : ℝ => 1 - x) (-1 : ℝ) u := (hasDerivAt_id u).const_sub 1
    have e := Knot.Link.mfderiv_comp_curve_apply_one (I := 𝓡 3) (f := Γ.arc)
      ((Γ.contMDiff_arc.mdifferentiable (by simp)) _) hc
    refine e.trans ?_
    exact (congrArg (fun x : ℝ => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc (1 - u) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) x) (by simp : (-1 : ℝ) = (-1 : ℝ) • (1 : ℝ))).trans
        (map_smul _ _ _)
  have hflip : ∀ (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)),
      (-1 : ℝ) • x = c • y → x = (-c) • y := by
    intro c x y e
    rw [neg_smul, ← e]
    module
  refine ⟨{ link := Γ.link
            arc := fun x => Γ.arc (1 - x)
            contMDiff_arc :=
              Γ.contMDiff_arc.comp (contDiff_const.sub contDiff_id).contMDiff
            mfderiv_arc_ne_zero := fun u hu h => ?_
            injOn_arc := fun u hu v hv e => ?_
            arc_ne_link := fun u hu k r => Γ.arc_ne_link (1 - u)
              ⟨by linarith [hu.2], by linarith [hu.1]⟩ k r
            exists_ends := ⟨j, i, t, s, hij.symm, by simpa using e1, by simpa using e0,
              fun c e => ?_, fun c e => ?_⟩ }, rfl, fun _ => rfl⟩
  · refine Γ.mfderiv_arc_ne_zero (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      (ContinuousLinearMap.ext_ring ?_)
    have e := hv u (1 - u) rfl
    rw [h] at e
    have e0 : (-1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) Γ.arc (1 - u) :
        ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) = 0 := e.symm.trans rfl
    exact (smul_eq_zero.1 e0).resolve_left (by norm_num)
  · have := Γ.injOn_arc ⟨by linarith [hu.2], by linarith [hu.1]⟩
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ e
    linarith
  · exact h1 (-c) (hflip c _ _ ((hv 0 1 (by norm_num)).symm.trans e))
  · exact h0 (-c) (hflip c _ _ ((hv 1 0 (by norm_num)).symm.trans e))

end General

/-! ### Paths that are no arcs -/

/-- A path in the plane `y = 0` from the point `(1, 0, 0)` of the first circle of the Hopf link
to the point `(1, 0, 1)` of the second circle that crosses itself: with `u = 4 s - 2` it is the
nodal cubic `s ↦ (1 + (u² - 4) / 12, 0, (u³ - u + 6) / 12)`. -/
def nodal (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + ((4 * s - 2) ^ 2 - 4) / 12, 0, ((4 * s - 2) ^ 3 - (4 * s - 2) + 6) / 12]

/-- The self-crossing path starts on the first circle of the Hopf link. -/
theorem nodal_zero : nodal 0 = Knot.hopfLink 0 0 := by
  rw [Knot.hopfLink_apply]
  ext j
  fin_cases j <;> simp [nodal, Knot.hopfCurve] <;> norm_num

/-- The self-crossing path ends on the second circle of the Hopf link. -/
theorem nodal_one : nodal 1 = Knot.hopfLink 1 (Real.pi / 2) := by
  rw [Knot.hopfLink_apply]
  ext j
  fin_cases j <;> simp [nodal, Knot.hopfCurve] <;> norm_num

/-- The self-crossing path passes through the point `(3/4, 0, 1/2)` twice. -/
theorem nodal_quarter :
    nodal (1 / 4) = !₂[3 / 4, 0, 1 / 2] ∧ nodal (3 / 4) = !₂[3 / 4, 0, 1 / 2] := by
  constructor <;>
  · ext j
    fin_cases j <;> simp [nodal] <;> norm_num

/-- A path that crosses itself is not the arc of a link with an arc. -/
theorem arc_ne_nodal {n : ℕ} (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) n) : Γ.arc ≠ nodal := by
  intro h
  have h1 : Γ.arc (1 / 4) = Γ.arc (3 / 4) := by
    rw [h, nodal_quarter.1, nodal_quarter.2]
  have h2 := (isClosedEmbedding_arc Γ).injective
    (a₁ := ⟨1 / 4, by norm_num, by norm_num⟩) (a₂ := ⟨3 / 4, by norm_num, by norm_num⟩) h1
  have h3 : (1 / 4 : ℝ) = 3 / 4 := congrArg Subtype.val h2
  norm_num at h3

/-- The segment from `(1, 0, 0)` to `(2, 0, 0)` run through with a stop:
`s ↦ (3/2 + 4 (s - 1/2)³, 0, 0)`, whose velocity `(12 (s - 1/2)², 0, 0)` vanishes for `s = 1/2`. -/
def stall (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[3 / 2 + 4 * (s - 1 / 2) ^ 3, 0, 0]

/-- The velocity of the segment with a stop. -/
theorem hasDerivAt_stall (s : ℝ) :
    HasDerivAt stall (!₂[12 * (s - 1 / 2) ^ 2, 0, 0] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · have h1 : HasDerivAt (fun x : ℝ => (x - 1 / 2) ^ 3) (3 * (s - 1 / 2) ^ 2) s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).fun_pow 3
    have h2 := (h1.const_mul (4 : ℝ)).const_add (3 / 2)
    have e : 4 * (3 * (s - 1 / 2) ^ 2) = 12 * (s - 1 / 2) ^ 2 := by ring
    rw [e] at h2
    exact h2
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hasDerivAt_const s (0 : ℝ)

/-- The segment with a stop has the ends of the segment of the example. -/
theorem stall_zero_one : stall 0 = hopfArc.arc 0 ∧ stall 1 = hopfArc.arc 1 := by
  constructor <;>
  · rw [hopfArc_arc]
    ext j
    fin_cases j <;> simp [stall]
    norm_num

/-- A path that stops on its way is not the arc of a link with an arc. -/
theorem arc_ne_stall {n : ℕ} (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) n) : Γ.arc ≠ stall := by
  have key : ∀ c : ℝ → EuclideanSpace ℝ (Fin 3), c = stall →
      ¬ Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (1 / 2)) := by
    rintro c rfl hinj
    have h0 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) stall (1 / 2) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 3)) := by
      refine (Knot.mfderiv_apply_one_eq_deriv stall (1 / 2)).trans
        ((hasDerivAt_stall (1 / 2)).deriv.trans ?_)
      ext j
      fin_cases j <;> simp
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) stall (1 / 2) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (1 : ℝ) = (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) stall (1 / 2) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (0 : ℝ) := h0.trans (map_zero _).symm
    exact one_ne_zero (α := ℝ) (hinj h1)
  exact fun h => key Γ.arc h (mfderiv_arc_injective Γ (s := 1 / 2) ⟨by norm_num, by norm_num⟩)

/-- A path from `(1, 0, 0)` to `(2, 0, 0)` of class `C¹` only:
`s ↦ (1 + s, t |t| - t / 2, 0)` with `t = s - 1 / 2`. -/
def wiggle (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 + s, (s - 1 / 2) * |s - 1 / 2| - (s - 1 / 2) / 2, 0]

/-- A path that is only once continuously differentiable is not an arc: the arc is smooth. -/
theorem arc_ne_wiggle {n : ℕ} (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) n) : Γ.arc ≠ wiggle := by
  intro h
  have h1 : ContDiff ℝ ∞ wiggle := contMDiff_iff_contDiff.1 (h ▸ Γ.contMDiff_arc)
  have h2 : ContDiff ℝ ∞ fun x : ℝ => wiggle (x + 1 / 2) 1 + x / 2 :=
    ((contDiff_euclidean.1 h1 1).comp (contDiff_id.add contDiff_const)).add
      (contDiff_id.div_const 2)
  refine Real.not_contDiff_two_mul_abs ?_
  have h3 : ContDiff ℝ 2 fun x : ℝ => wiggle (x + 1 / 2) 1 + x / 2 :=
    h2.of_le (WithTop.coe_le_coe.2 le_top)
  convert h3 using 1
  funext x
  simp [wiggle]

/-- A path from the point `(1, 0, 0)` of the first circle of the Hopf link to the point
`(2, 0, 0)` of the second one that starts along the first circle: `s ↦ (1 + s², s - s², 0)`
leaves `(1, 0, 0)` with the velocity `(0, 1, 0)` of the first circle there. -/
def bend (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + s ^ 2, s - s ^ 2, 0]

/-- The velocity of the path that starts along the first circle. -/
theorem hasDerivAt_bend (s : ℝ) :
    HasDerivAt bend (!₂[2 * s, 1 - 2 * s, 0] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    have h1 := hasDerivAt_pow 2 s
    have h2 : ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s := by norm_num
    rw [h2] at h1
    exact h1
  fin_cases i
  · exact hp.const_add 1
  · exact (hasDerivAt_id s).sub hp
  · exact hasDerivAt_const s (0 : ℝ)

/-- A path that leaves the link along the link is not the arc of a link with an arc: the Hopf
link has no arc that is the path `s ↦ (1 + s², s - s², 0)`. -/
theorem arc_ne_bend (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) 2) (h : Γ.link = Knot.hopfLink) :
    Γ.arc ≠ bend := by
  intro ha
  have h0 : Γ.arc 0 = Γ.link 0 0 := by
    rw [ha, h, Knot.hopfLink_apply]
    ext j
    fin_cases j <;> simp [bend, Knot.hopfCurve]
  have key : ∀ (a : ℝ → EuclideanSpace ℝ (Fin 3))
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2), a = bend → L = Knot.hopfLink →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
        (1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (1 : ℝ) := by
    rintro a L rfl rfl
    have e1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) bend 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
        !₂[2 * 0, 1 - 2 * 0, 0] :=
      (Knot.mfderiv_apply_one_eq_deriv bend 0).trans (hasDerivAt_bend 0).deriv
    have e3 : (!₂[2 * 0, 1 - 2 * 0, 0] : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) • !₂[0, 1, 0] := by
      ext j
      fin_cases j <;> simp
    exact e1.trans (e3.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) • u)
      mfderiv_hopfLink_zero.symm))
  exact not_tangent_at_start Γ h0 1 (key Γ.arc Γ.link ha h)

/-- A path from the point `(1, 0, 0)` of the first circle of the Hopf link to the point
`(2, 0, 0)` of the second one that ends along the second circle: `s ↦ (1 + 2 s - s², 0, s² - s)`
arrives at `(2, 0, 0)` with the velocity `(0, 0, 1)` of the second circle there. -/
def land (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1 + 2 * s - s ^ 2, 0, s ^ 2 - s]

/-- The velocity of the path that ends along the second circle. -/
theorem hasDerivAt_land (s : ℝ) :
    HasDerivAt land (!₂[2 - 2 * s, 0, 2 * s - 1] : EuclideanSpace ℝ (Fin 3)) s := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    have h1 := hasDerivAt_pow 2 s
    have h2 : ((2 : ℕ) : ℝ) * s ^ (2 - 1) = 2 * s := by norm_num
    rw [h2] at h1
    exact h1
  have hl : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  fin_cases i
  · exact (hl.const_add 1).sub hp
  · exact hasDerivAt_const s (0 : ℝ)
  · exact hp.sub (hasDerivAt_id s)

/-- A path that arrives at the link along the link is not the arc of a link with an arc: the
Hopf link has no arc that is the path `s ↦ (1 + 2 s - s², 0, s² - s)`. -/
theorem arc_ne_land (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) 2) (h : Γ.link = Knot.hopfLink) :
    Γ.arc ≠ land := by
  intro ha
  have h1 : Γ.arc 1 = Γ.link 1 0 := by
    rw [ha, h, Knot.hopfLink_apply]
    ext j
    fin_cases j <;> simp [land, Knot.hopfCurve]
    norm_num
  have key : ∀ (a : ℝ → EuclideanSpace ℝ (Fin 3))
      (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2), a = land → L = Knot.hopfLink →
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) a 1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
        (1 : ℝ) • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 1) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (1 : ℝ) := by
    rintro a L rfl rfl
    have e1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) land 1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
        !₂[2 - 2 * 1, 0, 2 * 1 - 1] :=
      (Knot.mfderiv_apply_one_eq_deriv land 1).trans (hasDerivAt_land 1).deriv
    have e3 : (!₂[2 - 2 * 1, 0, 2 * 1 - 1] : EuclideanSpace ℝ (Fin 3)) =
        (1 : ℝ) • !₂[0, 0, 1] := by
      ext j
      fin_cases j <;> simp
      norm_num
    exact e1.trans (e3.trans (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (1 : ℝ) • u)
      mfderiv_hopfLink_one.symm))
  exact not_tangent_at_end Γ h1 1 (key Γ.arc Γ.link ha h)

/-- A path from the point `(-1, 0, 0)` of the first circle of the Hopf link to the point
`(2, 0, 0)` of the second one that crosses the link on its way: the segment
`s ↦ (-1 + 3 s, 0, 0)` meets the second circle at the origin, for `s = 1/3`. -/
def long (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-1 + 3 * s, 0, 0]

/-- A path that crosses the link between its ends is not the arc of a link with an arc: the
Hopf link has no arc that is the segment `s ↦ (-1 + 3 s, 0, 0)`. -/
theorem arc_ne_long (Γ : ArcLink (EuclideanSpace ℝ (Fin 3)) 2) (h : Γ.link = Knot.hopfLink) :
    Γ.arc ≠ long := by
  intro ha
  refine Γ.arc_ne_link (1 / 3) ⟨by norm_num, by norm_num⟩ 1 Real.pi ?_
  rw [ha, h, Knot.hopfLink_apply]
  ext j
  fin_cases j <;> simp [long, Knot.hopfCurve]

/-! ### The 3-sphere of unit quaternions -/

/-- The point `(1, 0, 0, 0)` is the quaternion `1`. -/
theorem toQuaternion_one : toQuaternion !₂[1, 0, 0, 0] = 1 := by
  ext <;> simp [toQuaternion]

/-- The points `(0, 1, 0, 0)`, `(0, 0, 1, 0)` and `(0, 0, 0, 1)` are the quaternions `i`, `j`
and `k`: the product of the first two is the third. -/
theorem toQuaternion_mul :
    toQuaternion !₂[0, 1, 0, 0] * toQuaternion !₂[0, 0, 1, 0] = toQuaternion !₂[0, 0, 0, 1] := by
  ext
  · rw [Quaternion.re_mul]
    simp [toQuaternion]
  · rw [Quaternion.imI_mul]
    simp [toQuaternion]
  · rw [Quaternion.imJ_mul]
    simp [toQuaternion]
  · rw [Quaternion.imK_mul]
    simp [toQuaternion]

/-- The identification of `ℝ⁴` with the quaternions keeps norms, so that the unit sphere is the
set of quaternions of norm one. -/
theorem norm_toQuaternion (x : EuclideanSpace ℝ (Fin 4)) : ‖toQuaternion x‖ = ‖x‖ := by
  have h1 : ‖toQuaternion x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [toQuaternion]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- Different points of `ℝ⁴` are different quaternions. -/
theorem toQuaternion_injective : Function.Injective toQuaternion := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.re h
  · exact congrArg QuaternionAlgebra.imI h
  · exact congrArg QuaternionAlgebra.imJ h
  · exact congrArg QuaternionAlgebra.imK h

section Sphere

variable {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The link and the arc consist of quaternions of norm one. -/
theorem norm_eq_one_of_mem_singularSet {q : ℍ[ℝ]} (hq : q ∈ Γ.singularSet) : ‖q‖ = 1 := by
  rcases hq with ⟨i, t, rfl⟩ | ⟨s, -, rfl⟩
  · rw [norm_toQuaternion]
    exact mem_sphere_zero_iff_norm.1 (Γ.link i t).2
  · rw [norm_toQuaternion]
    exact mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s)

/-- The complement of the link and the arc, together with them, is the whole sphere of unit
quaternions. -/
theorem complement_union_singularSet : Γ.complement ∪ Γ.singularSet = {q | ‖q‖ = 1} := by
  ext q
  constructor
  · rintro (h | h)
    · exact h.1
    · exact norm_eq_one_of_mem_singularSet Γ h
  · intro h
    by_cases hq : q ∈ Γ.singularSet
    · exact Or.inr hq
    · exact Or.inl ⟨h, hq⟩

/-- The complement does not meet the link or the arc. -/
theorem disjoint_complement_singularSet : Disjoint Γ.complement Γ.singularSet :=
  Set.disjoint_left.2 fun _ h => h.2

/-- Both ends of the arc, as quaternions, lie on the link, so that the arc adds to the link
only its interior. -/
theorem exists_toQuaternion_arcCoe_eq :
    ∃ (i j : Fin n) (s t : ℝ), i ≠ j ∧ toQuaternion (Γ.arcCoe 0) = toQuaternion (Γ.link i s) ∧
      toQuaternion (Γ.arcCoe 1) = toQuaternion (Γ.link j t) := by
  obtain ⟨i, j, s, t, hij, e0, e1, -, -⟩ := Γ.exists_ends
  exact ⟨i, j, s, t, hij, congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    toQuaternion p) e0, congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    toQuaternion p) e1⟩

end Sphere

/-- Only the part of the arc over `[0, 1]` is used: two links with an arc in the 3-sphere that
have the same link, and whose arcs agree on `[0, 1]`, have the same singular set and the same
complement. -/
theorem singularSet_eq_of_eqOn {n : ℕ}
    (Γ Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hl : Γ.link = Γ'.link) (ha : Set.EqOn Γ.arc Γ'.arc (Set.Icc 0 1)) :
    Γ.singularSet = Γ'.singularSet ∧ Γ.complement = Γ'.complement := by
  have h : Γ.singularSet = Γ'.singularSet := by
    ext q
    simp only [ArcLink.singularSet, Set.mem_ofPred_eq, hl]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion p) (ha hs)⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        toQuaternion p) (ha hs).symm⟩
  refine ⟨h, ?_⟩
  ext q
  simp only [ArcLink.complement, Set.mem_ofPred_eq, h]

/-- The example in the 3-sphere: the image of the Hopf link with its segment under the inverse
stereographic projection. -/
def hopfArcSphere : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  hopfArc.map Knot.stereoInv Knot.contMDiff_stereoInv Knot.stereoInv_injective
    Knot.mfderiv_stereoInv_injective

/-- The link of the example in the 3-sphere is the Hopf link of the 3-sphere. -/
theorem hopfArcSphere_link : hopfArcSphere.link = Knot.hopfLink.toSphere := rfl

/-- The arc of the example in the 3-sphere, as a curve in `ℝ⁴`. -/
theorem hopfArcSphere_arcCoe (s : ℝ) :
    hopfArcSphere.arcCoe s = Knot.stereoInv !₂[1 + s, 0, 0] := rfl

/-- The example in the 3-sphere lies in the setting of the source: a closed, that is compact
without boundary, and connected 3-manifold, which is oriented. -/
theorem exists_arcLink_closed_connected_oriented :
    (∃ Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
        Γ.link = Knot.hopfLink.toSphere) ∧
      CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      BoundarylessManifold (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
      Manifold.IsOrientableB (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨⟨hopfArcSphere, rfl⟩, inferInstance, Subtype.connectedSpace ?_, inferInstance,
    ⟨Manifold.sphereOrientation 3⟩⟩
  refine isConnected_sphere ?_ 0 zero_le_one
  rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 4))]
  simp

/-- The quaternion `1` is the start of the arc of the example: the point `(1, 0, 0)` of the first
circle of the Hopf link lies on the unit sphere of `ℝ³`, which the projection fixes. -/
theorem one_mem_singularSet_hopfArcSphere : (1 : ℍ[ℝ]) ∈ hopfArcSphere.singularSet := by
  refine Or.inr ⟨0, Set.left_mem_Icc.2 zero_le_one, ?_⟩
  rw [hopfArcSphere_arcCoe, ← toQuaternion_one]
  congr 1
  have h1 : ‖(!₂[1 + 0, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have h2 : ‖(!₂[1 + 0, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [Knot.norm_sq_eq_sum_three]
      show ((1 : ℝ) + 0) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1
      norm_num
    have h3 : ‖(!₂[1 + 0, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 ^ 2 := by
      rw [h2, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h3
  refine Eq.symm ((Knot.stereoInv_of_norm_eq_one h1).trans ?_)
  ext j
  fin_cases j <;> simp

/-- The quaternion `k`, the pole `(0, 0, 0, 1)` of the projection, lies in the complement of the
example. -/
theorem k_mem_complement_hopfArcSphere :
    toQuaternion !₂[0, 0, 0, 1] ∈ hopfArcSphere.complement := by
  have hpole : ∀ x : EuclideanSpace ℝ (Fin 3),
      toQuaternion !₂[0, 0, 0, 1] ≠ toQuaternion (Knot.stereoInv x) := by
    intro x h
    have h3 : (1 : ℝ) = (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 3 :=
      congrArg QuaternionAlgebra.imK h
    exact Knot.stereoInv_apply_three_ne_one x h3.symm
  refine ⟨?_, ?_⟩
  · rw [norm_toQuaternion, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp
  · rintro (⟨i, t, h⟩ | ⟨s, -, h⟩)
    · exact hpole _ h
    · exact hpole _ h

/-! ### The triples `(Y, K, ω)` with a general curve -/

section Triples

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {n : ℕ}

/-- As subsets, the link is a smooth link and the arc is a closed one-manifold whose boundary is
its intersection with the link, at right angles to it in charts of the smooth structure: normal
at the ends may be read as not tangent. -/
theorem isSmoothLink_and_isLinkLocus (Γ : ArcLink Y n) :
    InstantonFloer.IsSmoothLink Γ.link.carrier ∧
      InstantonFloer.IsLinkLocus Γ.link.carrier (Γ.arc '' Set.Icc 0 1) :=
  ⟨Γ.isSmoothLink_carrier, Γ.isLinkLocus_arc⟩

/-- Where the link has a tubular neighbourhood, the link and the arc satisfy the non-integral
condition: a torus around one component misses the link and crosses the arc once. -/
theorem isLinkCurve_of_tube (Γ : ArcLink Y n) (N : Knot.Tube Γ.link) :
    InstantonFloer.IsLinkCurve Γ.link.carrier (Γ.arc '' Set.Icc 0 1) :=
  Γ.isLinkCurve_of_tube N

end Triples

/-- In the 3-sphere every link with an arc satisfies the non-integral condition, with no
hypothesis left. -/
theorem isLinkCurve_of_sphere {n : ℕ}
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    InstantonFloer.IsLinkCurve Γ.link.carrier (Γ.arc '' Set.Icc 0 1) :=
  Γ.isLinkCurve_sphere

/-- Every link with an arc in the 3-sphere is a closed connected oriented 3-manifold with an
unoriented link and a curve subject to the non-integral condition: the link and the curve are
the images of `K` and of the arc. -/
theorem toLinkWithCurve_spec {n : ℕ}
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Γ.toLinkWithCurve.toOrientedThreeManifold = InstantonFloer.ThreeSphere.manifold ∧
      Γ.toLinkWithCurve.link = Γ.link.carrier ∧
      Γ.toLinkWithCurve.curve = Γ.arc '' Set.Icc 0 1 :=
  ⟨rfl, rfl, rfl⟩

/-- The example `U♮` in the 3-sphere is such a triple: the Hopf link with the segment between its
components satisfies the non-integral condition. -/
theorem isLinkCurve_hopfArcSphere :
    InstantonFloer.IsLinkCurve Knot.hopfLink.toSphere.carrier
      (hopfArcSphere.arc '' Set.Icc 0 1) :=
  hopfArcSphere.isLinkCurve_sphere

end

end ArcLinkSanity

end SingularInstanton
