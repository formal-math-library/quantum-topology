/-
Tests for the framing of a 3-manifold which a framed Heegaard diagram presents.
-/
import Canon.Kuperberg.Presentation
import Canon.Kuperberg.FramedDiagram.Sanity
import Canon.Kuperberg.Presentation.Witnesses.LeftRightFrames
import Canon.Lemmas.Kuperberg.FanSaddle
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.Kuperberg.FramedSphere
import Canon.Lemmas.Kuperberg.MeanMembers
import Canon.Lemmas.Kuperberg.PresentedDiffeomorph
import Canon.Lemmas.Kuperberg.PresentedDisc
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.Kuperberg.PresentedSphere
import Canon.Lemmas.Kuperberg.RightFrame
import Canon.Lemmas.Kuperberg.RightPartnerSphere
import Canon.Lemmas.Kuperberg.RightPartnerUnique
import Canon.Lemmas.Kuperberg.SphereCircle.Code
import Canon.Lemmas.Kuperberg.TorusFan
import Canon.Lemmas.Manifold.FramingHomotopy
import Canon.Lemmas.Manifold.FramingHomotopyDiffeomorph

/-!
# Tests for `Kuperberg.IsPresentedFraming`

The presented means of two framings:

* on the 3-sphere of unit quaternions the framed diagram of genus zero presents the mean of the
  left-invariant frame and of the right-invariant one, up to a homotopy of the latter; these two
  framings are not homotopic; the right-invariant frame gives this diagram a framing too, but is not
  the first framing of such a mean;
* on the product of the 2-sphere and the circle the diagram of genus one, with a framing, presents
  the mean of two framings;
* the first framing of a mean determines the second one up to homotopy; no framing alone is
  presented: the two framings of a mean are different, but they agree on the circles;
* the first framing has a second one as soon as it frames the diagram and is in the position of
  `Kuperberg.Integrals.IsFramedValue.IsPresented`;
* both framings of a presented mean are framings, and the diagram is a Heegaard diagram of the
  manifold; the opposite orientation has none with the same frame field;
* an orientation-preserving diffeomorphism carries a presented mean and its diagram to a presented
  mean and its diagram, also up to homotopy of the two framings.

The parts of the definition:

* the model field has the length `|v|² + 1/4`, so no zeros; on the plane it is `-(w² + 1/4)`
  in a complex coordinate `w`, normal to the plane exactly at `(0, ± 1/2, 0)`, where it points
  to the side of the sign; it is the left-invariant vector field `p ↦ p i` of the 3-sphere in
  the chart `Kuperberg.equatorChart`;
* the second model field is the right-invariant vector field `p ↦ -i p` in the same chart; the two
  are opposite on the circle `v₀ = 0`, `|v| = 1/2` only;
* the inversion is an involution which inverts lengths and preserves the two half spaces;
* in a half space of `ℝ³` with a constant frame the vertical lines are a fan exactly when the
  first vector of the frame does not point along them away from the boundary plane; a fan
  leaves its point, and the interior of a handlebody with a fan lies in a compact set;
* at a base point the two outward-pointing vectors of the combing are tangent to the circle: for
  the vertical lines beside a half plane of `ℝ³` and the vector field `(-s x, s y, 1)` the condition
  `Kuperberg.IsPresentedFraming.IsFanNear` says that `s > 0`;
* the discs along which a handlebody is cut are transverse to the surface: of the half planes in a
  half space of `ℝ³` which are bounded by one line, only the boundary plane is not allowed;
  and they are smooth up to the boundary: a curve with a corner is the circle of no fan;
* close to a base point the first vector of the frame can be joined to the fan, also when this is
  turned towards the disc;
* no ball holds the singularity of the combing if `b₁` is normal to the plane in a half space;
* in genus one: the solid torus of revolution in `ℝ³`, cut along a meridian disc, with the
  constant frame whose first vector is the direction of the axis, satisfies the conditions of a
  fan with the map `Kuperberg.torusFan`, whose lines go around the axis (no chart at infinity);
  not so for a constant frame whose first vector is tangent to one of these lines; and the
  outer equator of the solid torus, which bounds no disc in it, is the circle of no fan;
* the standard diagram of genus one of the 3-sphere with a circle along the core of its solid
  torus presents no framing, for no orientation and no frame field;
* the 3-sphere with the quaternion frame is presented by its diagram of genus zero, with the
  fans `Kuperberg.sphereFan`; a presented framing has handlebodies with interior points whose
  interiors lie in compact sets, so the two half spaces of `ℝ³` present nothing; its lower
  circles bound discs in the lower handlebody and its upper circles in the upper one.
-/

namespace Kuperberg

open Set Filter Metric IsPresentedFraming
open scoped Manifold ContDiff Topology

/-! ### The model field -/

/-- Value. The model field has the length `|v|² + 1/4`. -/
theorem norm_modelCombing (v : EuclideanSpace ℝ (Fin 3)) :
    ‖modelCombing v‖ = ‖v‖ ^ 2 + 1 / 4 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, modelCombing]
  simp
  ring

/-- Property. The model field has no zeros. -/
theorem modelCombing_ne_zero (v : EuclideanSpace ℝ (Fin 3)) : modelCombing v ≠ 0 := by
  rw [← norm_pos_iff, norm_modelCombing]
  positivity

/-- Value. On the plane `v₂ = 0`, with the complex coordinate `w = x + i y`, the tangential
part of the model field is `-(w² + 1/4)`: it has two simple zeros and turns twice around a
large circle. -/
theorem modelCombing_plane (x y : ℝ) :
    ((modelCombing !₂[x, y, 0] 0 : ℝ) : ℂ) + (modelCombing !₂[x, y, 0] 1 : ℝ) * Complex.I =
      -(((x : ℂ) + y * Complex.I) ^ 2 + 1 / 4) := by
  apply Complex.ext <;> simp [modelCombing, pow_two] <;> ring

/-- Value. On the plane `v₂ = 0` the model field is normal to the plane at the two points
`(0, ± 1/2, 0)` only. -/
theorem modelCombing_tangent_zero_iff (v : EuclideanSpace ℝ (Fin 3)) (hv : v 2 = 0) :
    modelCombing v 0 = 0 ∧ modelCombing v 1 = 0 ↔
      v = !₂[0, 1 / 2, 0] ∨ v = !₂[0, -(1 / 2), 0] := by
  have e0 : modelCombing v 0 = v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4 := rfl
  have e1 : modelCombing v 1 = -v 2 - 2 * v 0 * v 1 := rfl
  rw [e0, e1, hv]
  constructor
  · rintro ⟨h0, h1⟩
    have hv0 : v 0 = 0 := by
      by_contra hne
      have : v 1 = 0 := by
        have h : v 0 * v 1 = 0 := by linarith
        exact (mul_eq_zero.1 h).resolve_left hne
      rw [this] at h0
      nlinarith [sq_nonneg (v 0)]
    rw [hv0] at h0
    have h : (v 1 - 1 / 2) * (v 1 + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · left
      ext i
      fin_cases i
      · simpa using hv0
      · simp only [Fin.mk_one, Fin.isValue]
        change v 1 = 1 / 2
        linarith
      · simpa using hv
    · right
      ext i
      fin_cases i
      · simpa using hv0
      · simp only [Fin.mk_one, Fin.isValue]
        change v 1 = -(1 / 2)
        linarith
      · simpa using hv
  · rintro (rfl | rfl) <;> constructor <;> norm_num

/-- Value. At the point `(0, 1/2, 0)` the model field points to the side `v₂ > 0`. -/
theorem modelCombing_upper_zero : modelCombing !₂[0, 1 / 2, 0] = !₂[0, 0, 1 / 2] := by
  ext i
  fin_cases i <;> simp [modelCombing]
  norm_num

/-- Value. At the point `(0, -1/2, 0)` the model field points to the side `v₂ < 0`. -/
theorem modelCombing_lower_zero : modelCombing !₂[0, -(1 / 2), 0] = !₂[0, 0, -(1 / 2)] := by
  ext i
  fin_cases i <;> simp [modelCombing]
  norm_num

/-- Property. Around either of the points `(0, ± 1/2, 0)` the tangential part of the model field
makes one full positive turn: each of the two zeros has index `1`, of opposite types by the
values above. -/
theorem modelCombing_zero_index {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * Real.pi) = a s + (1 : ℤ)) ∧
      ∀ s, IsAngle (modelCombing !₂[r * Real.cos s, σ / 2 + r * Real.sin s, 0] 0)
        (modelCombing !₂[r * Real.cos s, σ / 2 + r * Real.sin s, 0] 1) (a s) := by
  let g : ℝ → ℂ := fun s => ⟨1 + σ * r * Real.sin s, -(σ * r * Real.cos s)⟩
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hre : ∀ s, 0 < (g s).re := by
    intro s
    show 0 < 1 + σ * r * Real.sin s
    have h1 := Real.neg_one_le_sin s
    have h2 := Real.sin_le_one s
    rcases hσ with rfl | rfl <;> nlinarith
  have hg : Continuous g := by
    have : g = fun s => ((1 + σ * r * Real.sin s : ℝ) : ℂ) +
        ((-(σ * r * Real.cos s) : ℝ) : ℂ) * Complex.I := by
      funext s
      apply Complex.ext <;>
        simp only [g, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
    rw [this]
    fun_prop
  refine ⟨fun s => (s - σ * (Real.pi / 2) + Complex.arg (g s)) / (2 * Real.pi), ?_, fun s => ?_,
    fun s => ?_⟩
  · refine ((continuous_id.sub continuous_const).add ?_).div_const _
    exact continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Or.inl (hre s))).comp hg.continuousAt
  · have h : g (s + 2 * Real.pi) = g s := by simp [g]
    simp only [h]
    push_cast
    field_simp
    ring
  · have hpi : 2 * Real.pi * ((s - σ * (Real.pi / 2) + Complex.arg (g s)) / (2 * Real.pi)) =
        s - σ * (Real.pi / 2) + Complex.arg (g s) := by
      field_simp
    have hc := Complex.norm_mul_cos_arg (g s)
    have hs := Complex.norm_mul_sin_arg (g s)
    have hn : 0 < ‖g s‖ := norm_pos_iff.2 fun h => by
      have := hre s
      rw [h] at this
      simp at this
    have hcq : Real.cos (σ * (Real.pi / 2)) = 0 ∧ Real.sin (σ * (Real.pi / 2)) = σ := by
      rcases hσ with rfl | rfl <;> simp
    replace hc : ‖g s‖ * Real.cos (Complex.arg (g s)) = 1 + σ * r * Real.sin s := hc
    replace hs : ‖g s‖ * Real.sin (Complex.arg (g s)) = -(σ * r * Real.cos s) := hs
    have hx : modelCombing !₂[r * Real.cos s, σ / 2 + r * Real.sin s, 0] 0 =
        r * ‖g s‖ * Real.cos (s - σ * (Real.pi / 2) + Complex.arg (g s)) := by
      rw [Real.cos_add, Real.cos_sub, Real.sin_sub, hcq.1, hcq.2]
      show (σ / 2 + r * Real.sin s) ^ 2 + (0 : ℝ) ^ 2 - (r * Real.cos s) ^ 2 - 1 / 4 = _
      linear_combination (-(r * σ * Real.sin s)) * hc - r * σ * Real.cos s * hs +
        (1 / 4 + r ^ 2 * Real.cos s ^ 2 - r ^ 2 * Real.sin s ^ 2) * hσ2
    have hy : modelCombing !₂[r * Real.cos s, σ / 2 + r * Real.sin s, 0] 1 =
        r * ‖g s‖ * Real.sin (s - σ * (Real.pi / 2) + Complex.arg (g s)) := by
      rw [Real.sin_add, Real.cos_sub, Real.sin_sub, hcq.1, hcq.2]
      show -(0 : ℝ) - 2 * (r * Real.cos s) * (σ / 2 + r * Real.sin s) = _
      linear_combination (r * σ * Real.cos s) * hc - r * σ * Real.sin s * hs +
        2 * r ^ 2 * Real.sin s * Real.cos s * hσ2
    rw [IsAngle, hpi, hx, hy]
    refine ⟨by ring, ?_⟩
    have h1 := Real.sin_sq_add_cos_sq (s - σ * (Real.pi / 2) + Complex.arg (g s))
    nlinarith [mul_pos hr0 hn]

/-- Property. Around the boundary of the unit disc, and around every larger circle of the plane
`v₂ = 0`, the tangential part of the model field makes two full positive turns: seen from
outside the ball the two zeros are the one singularity of index `2` of a diagram combing. -/
theorem modelCombing_outer_index {R : ℝ} (hR : 1 ≤ R) :
    ∃ a : ℝ → ℝ, Continuous a ∧ (∀ s, a (s + 2 * Real.pi) = a s + (2 : ℤ)) ∧
      ∀ s, IsAngle (modelCombing !₂[R * Real.cos s, R * Real.sin s, 0] 0)
        (modelCombing !₂[R * Real.cos s, R * Real.sin s, 0] 1) (a s) := by
  -- `-(w² + 1/4) = -w² (1 + 1/(4 w²))`, and the second factor has a positive real part
  let g : ℝ → ℂ := fun s =>
    ((1 + 1 / (4 * R ^ 2) * Real.cos (2 * s) : ℝ) : ℂ) +
      ((-(1 / (4 * R ^ 2) * Real.sin (2 * s)) : ℝ) : ℂ) * Complex.I
  have hR0 : 0 < R := by linarith
  have hgre : ∀ s, (g s).re = 1 + 1 / (4 * R ^ 2) * Real.cos (2 * s) := fun s => by
    simp only [g, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hgim : ∀ s, (g s).im = -(1 / (4 * R ^ 2) * Real.sin (2 * s)) := fun s => by
    simp only [g, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hre : ∀ s, 0 < (g s).re := fun s => by
    rw [hgre]
    have h1 : 1 / (4 * R ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : 0 ≤ 1 / (4 * R ^ 2) := by positivity
    nlinarith [Real.neg_one_le_cos (2 * s), Real.cos_le_one (2 * s)]
  refine ⟨fun s => (Real.pi + 2 * s + Complex.arg (g s)) / (2 * Real.pi), ?_, fun s => ?_,
    fun s => ?_⟩
  · refine (((continuous_const.add (continuous_const.mul continuous_id)).add ?_)).div_const _
    exact continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Or.inl (hre s))).comp
        (show Continuous g by fun_prop).continuousAt
  · have h : g (s + 2 * Real.pi) = g s := by
      have e : 2 * (s + 2 * Real.pi) = 2 * s + 2 * Real.pi + 2 * Real.pi := by ring
      simp only [g, e, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [h]
    push_cast
    field_simp
    ring
  · have hpi : 2 * Real.pi * ((Real.pi + 2 * s + Complex.arg (g s)) / (2 * Real.pi)) =
        Real.pi + 2 * s + Complex.arg (g s) := by
      field_simp
    have hc := Complex.norm_mul_cos_arg (g s)
    have hs := Complex.norm_mul_sin_arg (g s)
    rw [hgre] at hc
    rw [hgim] at hs
    have hn : 0 < ‖g s‖ := norm_pos_iff.2 fun h => by simpa [h] using hre s
    have h1 := Real.sin_sq_add_cos_sq s
    have h4 : R ^ 2 * (1 / (4 * R ^ 2)) = 1 / 4 := by field_simp
    have hx : modelCombing !₂[R * Real.cos s, R * Real.sin s, 0] 0 =
        R ^ 2 * ‖g s‖ * Real.cos (Real.pi + 2 * s + Complex.arg (g s)) := by
      rw [Real.cos_add, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
      show (R * Real.sin s) ^ 2 + (0 : ℝ) ^ 2 - (R * Real.cos s) ^ 2 - 1 / 4 = _
      simp only [Real.cos_two_mul', Real.sin_two_mul] at hc hs ⊢
      linear_combination (R ^ 2 * (Real.cos s ^ 2 - Real.sin s ^ 2)) * hc -
        R ^ 2 * (2 * Real.sin s * Real.cos s) * hs +
        ((Real.cos s ^ 2 - Real.sin s ^ 2) ^ 2 + (2 * Real.sin s * Real.cos s) ^ 2) * h4 +
        (1 / 4 * (Real.sin s ^ 2 + Real.cos s ^ 2 + 1)) * h1
    have hy : modelCombing !₂[R * Real.cos s, R * Real.sin s, 0] 1 =
        R ^ 2 * ‖g s‖ * Real.sin (Real.pi + 2 * s + Complex.arg (g s)) := by
      rw [Real.sin_add, Real.cos_add, Real.sin_add, Real.cos_pi, Real.sin_pi]
      show -(0 : ℝ) - 2 * (R * Real.cos s) * (R * Real.sin s) = _
      simp only [Real.cos_two_mul', Real.sin_two_mul] at hc hs ⊢
      linear_combination (R ^ 2 * (2 * Real.sin s * Real.cos s)) * hc +
        R ^ 2 * (Real.cos s ^ 2 - Real.sin s ^ 2) * hs
    rw [IsAngle, hpi, hx, hy]
    refine ⟨by ring, ?_⟩
    have h2 := Real.sin_sq_add_cos_sq (Real.pi + 2 * s + Complex.arg (g s))
    nlinarith [mul_pos (pow_pos hR0 2) hn]

/-- Property. The model field is the left-invariant vector field `p ↦ p i` of the 3-sphere of
unit quaternions, seen in the chart `Kuperberg.equatorChart`. -/
theorem modelCombing_eq_quatFrame (v : EuclideanSpace ℝ (Fin 3)) :
    Manifold.quatFrame (equatorChart v) (EuclideanSpace.single 0 1) =
      mfderiv (𝓡 3) (𝓡 3) equatorChart v (modelCombing v) :=
  quatFrame_equatorChart_single_zero v

/-! ### The second model field -/

/-- Property. The second model field is the right-invariant vector field `p ↦ -i p` of the 3-sphere
of unit quaternions, seen in the chart `Kuperberg.equatorChart`. -/
theorem rightCombing_eq_rightQuatFrame (v : EuclideanSpace ℝ (Fin 3)) :
    -rightQuatFrame (equatorChart v) (EuclideanSpace.single 0 1) =
      mfderiv (𝓡 3) (𝓡 3) equatorChart v (rightCombing v) := by
  have hD := (equatorChartDen_pos v).ne'
  have hw : rightCombing v =
      (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4) • EuclideanSpace.single 0 (1 : ℝ) +
        (v 2 - 2 * v 0 * v 1) • EuclideanSpace.single 1 (1 : ℝ) +
        (-v 1 - 2 * v 0 * v 2) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [rightCombing]
  rw [← map_neg]
  refine ((LinearEquiv.eq_symm_apply _).1 ?_)
  ext i
  rw [rightQuatFrame_symm_apply, mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, hw,
    map_add, map_add, map_smul, map_smul, map_smul, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one, fderiv_equatorChartMap_single_two]
  fin_cases i <;>
  · simp [PiLp.inner_apply, Fin.sum_univ_four, quatMulLeft, equatorChartMap_apply_zero,
      equatorChartMap_apply_one, equatorChartMap_apply_two, equatorChartMap_apply_three]
    field_simp
    ring

/-- Property. The two model fields point in opposite directions on the circle `v₀ = 0`, `|v| = 1/2`
only. So they are nowhere opposite on the unit sphere and outside of it. -/
theorem modelCombing_eq_neg_smul_rightCombing_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (∃ c : ℝ, 0 ≤ c ∧ modelCombing v = -c • rightCombing v) ↔ v 0 = 0 ∧ ‖v‖ = 1 / 2 := by
  have hv : ‖v‖ = 1 / 2 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 / 4 := by
    rw [← Fin.sum_univ_three (fun i => v i ^ 2), ← EuclideanSpace.real_norm_sq_eq,
      ← sq_eq_sq₀ (norm_nonneg v) (by norm_num)]
    norm_num
  rw [hv]
  constructor
  · rintro ⟨c, hc, h⟩
    have h0 : v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4 = -c * (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4) :=
      congrArg (· 0) h
    have h1 : -v 2 - 2 * v 0 * v 1 = -c * (v 2 - 2 * v 0 * v 1) := congrArg (· 1) h
    have h2 : v 1 - 2 * v 0 * v 2 = -c * (-v 1 - 2 * v 0 * v 2) := congrArg (· 2) h
    have hA : v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4 = 0 := by
      have : (1 + c) * (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2 - 1 / 4) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    have hp : 0 < v 1 ^ 2 + v 2 ^ 2 := by nlinarith [sq_nonneg (v 0)]
    have hc1 : c = 1 := by
      have : (1 - c) * (v 1 ^ 2 + v 2 ^ 2) = 0 := by linear_combination v 1 * h2 - v 2 * h1
      linarith [(mul_eq_zero.1 this).resolve_right hp.ne']
    subst hc1
    have h3 : v 0 * (v 1 ^ 2 + v 2 ^ 2) = 0 := by linear_combination -(v 1 * h1) / 4 - v 2 * h2 / 4
    have h4 : v 0 = 0 := (mul_eq_zero.1 h3).resolve_right hp.ne'
    refine ⟨h4, ?_⟩
    rw [h4] at hA ⊢
    linarith
  · rintro ⟨h0, h⟩
    refine ⟨1, zero_le_one, ?_⟩
    rw [h0] at h
    ext i
    fin_cases i <;> simp [modelCombing, rightCombing, h0]
    linarith

/-! ### The inversion -/

/-- Property. The inversion takes a vector of length `r` to one of length `1 / r`. -/
theorem norm_fanInversion (v : EuclideanSpace ℝ (Fin 3)) : ‖fanInversion v‖ = ‖v‖⁻¹ := by
  have h : ‖(!₂[-v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 3))‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  rw [fanInversion, norm_smul, norm_inv, norm_pow, norm_norm, h]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    field_simp

/-- Property. The inversion is an involution. -/
theorem fanInversion_fanInversion (v : EuclideanSpace ℝ (Fin 3)) :
    fanInversion (fanInversion v) = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · ext i
    fin_cases i <;> simp [fanInversion]
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h := norm_fanInversion v
    have e : fanInversion (fanInversion v) =
        (‖fanInversion v‖ ^ 2)⁻¹ • !₂[-fanInversion v 0, fanInversion v 1, fanInversion v 2] := rfl
    rw [e, h]
    ext i
    fin_cases i <;> simp [fanInversion] <;> field_simp

/-- Property. The inversion preserves the two open half spaces. -/
theorem fanInversion_apply_two_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < fanInversion v 2 ↔ 0 < v 2 := by
  have e : fanInversion v 2 = (‖v‖ ^ 2)⁻¹ * v 2 := by simp [fanInversion]
  rw [e]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    exact mul_pos_iff_of_pos_left (by positivity)

/-- Value. The inversion reflects the first coordinate axis. -/
theorem fanInversion_single_zero :
    fanInversion (EuclideanSpace.single 0 1) = -EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [fanInversion]

/-- Value. The inversion takes `(0, 0, 2)` to `(0, 0, 1/2)`. -/
theorem fanInversion_single_two :
    fanInversion (EuclideanSpace.single 2 2) = EuclideanSpace.single 2 (1 / 2) := by
  ext i
  fin_cases i <;> simp [fanInversion]
  norm_num

/-! ### Fans -/

/-- Property. Only the values of `Θ` on the closed half space enter the condition on a fan near a
base point. -/
theorem isFanNear_congr {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {H S : Set M} {s : ℝ} {Θ Θ' : EuclideanSpace ℝ (Fin 3) → M} {p : M}
    (h : IsFanNear F H S s Θ p) (hΘ : ∀ v, 0 ≤ s * v 2 → Θ' v = Θ v) :
    IsFanNear F H S s Θ' p := by
  obtain ⟨f, hf, hf', hd, hv⟩ := h
  have hΘ' : ∀ v, 0 < s * v 2 → Θ' v = Θ v := fun v hv => hΘ v hv.le
  refine ⟨f, hf, hf', (image_congr hΘ' : Θ' '' {v | 0 < s * v 2} = _) ▸ hd, fun x hx hxp => ?_⟩
  filter_upwards [hv x hx ((hΘ x (by simp [hx])).symm.trans hxp), self_mem_nhdsWithin]
    with v hv hv'
  have hev : Θ' =ᶠ[𝓝 v] Θ := eventuallyEq_of_mem ((isOpen_lt continuous_const
    (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 3) => s * v 2)).mem_nhds hv') hΘ'
  rwa [fanVelocity, hev.mfderiv_eq, hΘ' v hv']

/-- Property. Only the values of `Θ` on the closed half space enter the conditions on a fan. -/
theorem isFan_congr {B : Type*} [TopologicalSpace B]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} {M : Type*} [TopologicalSpace M]
    [ChartedSpace B M] {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ}
    {H S : Set M} {γ : Fin g → Circle → M} {s : ℝ} {e Θ Θ' : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFan F H S γ s e Θ) (hΘ : ∀ v, 0 ≤ s * v 2 → Θ' v = Θ v) :
    IsFan F H S γ s e Θ' := by
  obtain ⟨h1, h2, h3, h4, ⟨d, hd, hdd, him, hpl⟩, h6, h7, h8, h9⟩ := h
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < s * v 2} :=
    isOpen_lt continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hΘ' : ∀ v, 0 < s * v 2 → Θ' v = Θ v := fun v hv => hΘ v hv.le
  have hev : ∀ v, 0 < s * v 2 → Θ' =ᶠ[𝓝 v] Θ := fun v hv =>
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hv) hΘ'
  have hvel : ∀ v, 0 < s * v 2 → IsPresentedFraming.fanVelocity F Θ' v =
      IsPresentedFraming.fanVelocity F Θ v := fun v hv => by
    simp only [IsPresentedFraming.fanVelocity]
    rw [(hev v hv).mfderiv_eq, hΘ' v hv]
  have himg : Θ' '' {v | 0 < s * v 2} = Θ '' {v | 0 < s * v 2} := image_congr hΘ'
  refine ⟨h1.congr hΘ, h2.congr hΘ', ?_, fun v hv => ?_, ⟨d, hd, hdd, himg.trans him, ?_⟩,
    fun v hv hn => (hΘ v hv).trans (h6 v hv hn), fun v hv => ?_, fun x hx hγ => ?_, fun j => ?_⟩
  · intro v hv w hw hvw
    rw [hΘ' v hv, hΘ' w hw] at hvw
    exact h3 hv hw hvw
  · rw [(hev v hv).mfderiv_eq]
    exact h4 v hv
  · have hplane : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0}, Θ' v = Θ v := fun v hv => by
      have hv' : v 2 = 0 := hv
      exact hΘ v (by simp [hv'])
    rw [image_congr hplane]
    exact hpl
  · rw [hvel v hv]
    exact h7 v hv
  · have hx' : Θ' x = Θ x := hΘ x (by simp [hx])
    obtain ⟨ν, hν, hν0, hcv, hdisc⟩ := h8 x hx fun j => by rw [← hx']; exact hγ j
    have hp : (fun p : EuclideanSpace ℝ (Fin 2) => Θ' !₂[p 0, p 1, 0]) =
        fun p => Θ !₂[p 0, p 1, 0] := funext fun p => hΘ _ (by simp)
    refine ⟨ν, hν.congr' ?_, hν0, fun c hc hm hc0 => ?_, fun hS => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hvel v hv]
    · rw [hx'] at hc0 ⊢
      exact hcv c hc hm hc0
    · rw [hx'] at hS
      obtain ⟨hC, hT⟩ := hdisc hS
      refine ⟨by rw [hp]; exact hC, fun w r hw => hT w r ?_⟩
      rw [← hw]
      unfold IsPresentedFraming.planeVelocity
      rw [hx', hp]
      rfl
  · exact isFanNear_congr (h9 j) hΘ

/-- Value. In a half space of `ℝ³` with a constant frame `A`, the vertical lines, run towards
the boundary plane, are a fan exactly when the first vector of the frame is not a positive
multiple of the vertical vector which points away from the boundary plane and this vector is
orthogonal to the plane in the metric in which the frame is orthonormal. The map may be
anything on the other side of the plane. -/
theorem isFan_id_iff (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (s : ℝ)
    (hs : s ^ 2 = 1) (γ : Fin 0 → Circle → EuclideanSpace ℝ (Fin 3))
    (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hΘ : ∀ v, 0 ≤ s * v 2 → Θ v = v) :
    IsFan (I := 𝓡 3) (fun _ : EuclideanSpace ℝ (Fin 3) => A) {v | 0 ≤ s * v 2}
        {v | s * v 2 ≤ 0} γ s fanInversion Θ ↔
      s * A.symm (EuclideanSpace.single 2 1) 0 < ‖A.symm (EuclideanSpace.single 2 1)‖ ∧
        inner ℝ (A.symm (EuclideanSpace.single 2 1)) (A.symm (EuclideanSpace.single 0 1)) = 0 ∧
        inner ℝ (A.symm (EuclideanSpace.single 2 1)) (A.symm (EuclideanSpace.single 1 1)) = 0 := by
  set a := A.symm (EuclideanSpace.single 2 (1 : ℝ)) with ha_def
  have ha : 0 < ‖a‖ := by
    rw [norm_pos_iff, ha_def]
    simp
  have hvel : ∀ v : EuclideanSpace ℝ (Fin 3), IsPresentedFraming.fanVelocity (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => A) id v = a := fun v => by
    simp only [IsPresentedFraming.fanVelocity, mfderiv_id]
    rfl
  constructor
  · intro h
    obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := isFan_congr h (Θ' := id) (fun v hv => (hΘ v hv).symm)
    have hopen := h7 (EuclideanSpace.single 2 s) (by
      simp only [PiLp.single_apply, if_true]
      nlinarith)
    rw [hvel] at hopen
    obtain ⟨ν, hν, -, hcv, -⟩ := h8 0 (by simp) fun j => j.elim0
    simp only [hvel] at hν
    have : (𝓝[{v : EuclideanSpace ℝ (Fin 3) | 0 < s * v 2}] 0).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun r hr => ?_)
      refine ⟨EuclideanSpace.single 2 (s * (r / 2)), ?_, ?_⟩
      · show 0 < s * (EuclideanSpace.single 2 (s * (r / 2)) : EuclideanSpace ℝ (Fin 3)) 2
        simp only [PiLp.single_apply, if_true]
        nlinarith
      · rw [dist_zero_left, PiLp.norm_single, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (half_pos hr)]
        rcases sq_eq_one_iff.1 hs with rfl | rfl <;> norm_num <;> linarith
    have hν' : ν = ‖a‖⁻¹ • a := tendsto_nhds_unique hν tendsto_const_nhds
    have key : ∀ i : Fin 3, i ≠ 2 → inner ℝ a (A.symm (EuclideanSpace.single i 1)) = 0 := by
      intro i hi
      have hcd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
          (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ)) :=
        contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const)
      have h0 := hcv _ hcd (fun t => by
        constructor <;> simp [Ne.symm hi]) (zero_smul ℝ _)
      have hd : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      rw [mfderiv_eq_fderiv, hν', inner_smul_left] at h0
      have e : inner ℝ a (A.symm
          (fderiv ℝ (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ)) 0 1)) = 0 :=
        (mul_eq_zero.1 h0).resolve_left (by simp [ha.ne'])
      rwa [fderiv_apply_one_eq_deriv, hd.deriv] at e
    exact ⟨hopen, key 0 (by decide), key 1 (by decide)⟩
  · rintro ⟨h, h0, h1⟩
    refine isFan_congr (Θ := id) ?_ hΘ
    refine ⟨continuousOn_id, contMDiffOn_id, injOn_id _, fun v _ => ?_,
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_, ?_⟩,
      fun v _ _ => (fanInversion_fanInversion v).symm, fun v _ => ?_, fun x hx _ => ?_,
      fun j => j.elim0⟩
    · rw [mfderiv_id]
      exact Function.bijective_id
    · rw [image_id, iUnion_of_empty, sdiff_empty]
      ext v
      constructor
      · intro hv
        have hv' : 0 < s * v 2 := hv
        exact ⟨le_of_lt hv', not_le.2 hv'⟩
      · intro hv
        have hv' : ¬s * v 2 ≤ 0 := hv.2
        exact not_le.1 hv'
    · rw [image_id]
      intro v hv
      have hv' : v 2 = 0 := hv
      exact Or.inl ⟨by simp [hv'], by simp [hv']⟩
    · rw [hvel]
      exact h
    · refine ⟨‖a‖⁻¹ • a, by simp only [hvel]; exact tendsto_const_nhds, ?_,
        fun c hc hm hc0 => ?_, fun hS => absurd (by simp [hx]) hS⟩
      · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← div_eq_inv_mul, div_lt_one ha]
        exact h
      · have hcd : DifferentiableAt ℝ c 0 :=
          (contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0
        have hc2 : fderiv ℝ c 0 1 2 = 0 := by
          have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp 0 hcd.hasFDerivAt
          have h3 : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ c) = fun _ => (0 : ℝ) := by
            funext t
            exact (mul_eq_zero.1 (le_antisymm (hm t).2 (hm t).1)).resolve_left
              (fun hs0 => by simp [hs0] at hs)
          rw [h3] at h2
          exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h2.unique (hasFDerivAt_const (0 : ℝ) 0))
        have he : fderiv ℝ c 0 1 = fderiv ℝ c 0 1 0 • EuclideanSpace.single 0 1 +
            fderiv ℝ c 0 1 1 • EuclideanSpace.single 1 1 := by
          rw [fderiv_apply_one_eq_deriv] at hc2 ⊢
          ext i
          fin_cases i <;> simp [hc2]
        rw [mfderiv_eq_fderiv]
        show inner ℝ (‖a‖⁻¹ • a) (A.symm (fderiv ℝ c 0 1)) = 0
        rw [he, map_add, map_smul, map_smul, inner_smul_left, inner_add_right, inner_smul_right,
          inner_smul_right, h0, h1]
        simp

/-- Example. In the upper half space of `ℝ³` with the standard frame, whose first vector is
horizontal, the vertical lines are a fan. -/
theorem isFan_id_refl (γ : Fin 0 → Circle → EuclideanSpace ℝ (Fin 3)) :
    IsFan (I := 𝓡 3)
      (fun _ : EuclideanSpace ℝ (Fin 3) => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      {v | 0 ≤ 1 * v 2} {v | 1 * v 2 ≤ 0} γ 1 fanInversion id := by
  rw [isFan_id_iff _ 1 (by norm_num) γ id fun _ _ => rfl]
  simp [EuclideanSpace.inner_single_left]

/-- Fails. A frame whose first vector points upwards is with the fan of the lower half space
and against the fan of the upper half space, where the vertical lines are no fan. -/
theorem isFan_id_swap (γ : Fin 0 → Circle → EuclideanSpace ℝ (Fin 3)) :
    IsFan (I := 𝓡 3) (fun _ : EuclideanSpace ℝ (Fin 3) =>
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toLinearEquiv)
      {v | 0 ≤ -1 * v 2} {v | -1 * v 2 ≤ 0} γ (-1) fanInversion id ∧
    ¬IsFan (I := 𝓡 3) (fun _ : EuclideanSpace ℝ (Fin 3) =>
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toLinearEquiv)
      {v | 0 ≤ 1 * v 2} {v | 1 * v 2 ≤ 0} γ 1 fanInversion id := by
  have e : (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 2)).toLinearEquiv.symm
      (EuclideanSpace.single 2 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [LinearIsometryEquiv.piLpCongrLeft_symm]
  rw [isFan_id_iff _ (-1) (by norm_num) γ id fun _ _ => rfl,
    isFan_id_iff _ 1 (by norm_num) γ id fun _ _ => rfl, e]
  simp [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.inner_single_left,
    Equiv.swap_apply_of_ne_of_ne]

/-- The frame of `ℝ³` whose third vector is the vertical vector tilted towards the plane. -/
noncomputable def obliqueFrame : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun w := !₂[w 0, w 1 - w 2, w 2]
  invFun w := !₂[w 0, w 1 + w 2, w 2]
  map_add' v w := by ext i; fin_cases i <;> simp; ring
  map_smul' c w := by ext i; fin_cases i <;> simp; ring
  left_inv w := by ext i; fin_cases i <;> simp
  right_inv w := by ext i; fin_cases i <;> simp

/-- Fails. For the frame `obliqueFrame`, whose first vector is horizontal, the first vector
nowhere points against the vertical lines, but these lines meet the plane obliquely in the
metric of the frame and are no fan: the fan has to arrive along the normal. -/
theorem not_isFan_id_oblique (γ : Fin 0 → Circle → EuclideanSpace ℝ (Fin 3)) :
    obliqueFrame.symm (EuclideanSpace.single 2 1) 0 <
        ‖obliqueFrame.symm (EuclideanSpace.single 2 1)‖ ∧
      ¬IsFan (I := 𝓡 3) (fun _ : EuclideanSpace ℝ (Fin 3) => obliqueFrame)
        {v | 0 ≤ 1 * v 2} {v | 1 * v 2 ≤ 0} γ 1 fanInversion id := by
  have e2 : obliqueFrame.symm (EuclideanSpace.single 2 1) = !₂[0, 1, 1] := by
    ext i; fin_cases i <;> simp [obliqueFrame]
  have e1 : obliqueFrame.symm (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [obliqueFrame]
  refine ⟨?_, ?_⟩
  · rw [e2]
    simp only [Matrix.cons_val_zero]
    exact norm_pos_iff.2 fun h =>
      one_ne_zero (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h)
  · rw [isFan_id_iff _ 1 (by norm_num) γ id fun _ _ => rfl, e2, e1]
    simp [EuclideanSpace.inner_single_right]

/-- Value. The upper half space of `ℝ³` is cut along the half plane `x = 0`, as along the disc of a
circle which runs through the origin along the second axis, and the fan runs vertically down beside
the half plane (`Kuperberg.besidePlane`). For the frame field with the first vector `(-s x, s y, 1)`
(`Kuperberg.saddleFrame`) the condition at the base point holds exactly for `s > 0`. So the two
outward-pointing vectors of the singularity of index `-1` have to be tangent to the circle, as the
source asks (p. 10), and for `s < 0`, where they are normal to the disc, there is no fan. -/
theorem isFanNear_saddle {s : ℝ} : IsFanNear (saddleFrame s)
    {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 2} {v | v 2 ≤ 0} 1 besidePlane 0 ↔ 0 < s :=
  isFanNear_saddleFrame_iff

/-- Value. A half plane of the upper half space of `ℝ³` which is bounded by the second axis
satisfies the condition on the discs of a fan (`Kuperberg.IsPresentedFraming.IsNeatAt`) at the
origin exactly if it does not lie in the boundary plane: the discs are transverse to the surface. -/
theorem isNeatAt_halfPlane {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsNeatAt (𝓡 3) {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 2} {v | v 2 ≤ 0}
      {v | a * v 0 + b * v 2 = 0} 0 ↔ a ≠ 0 := by
  constructor
  · rintro ⟨f, -, -, hf, hc⟩ rfl
    obtain ⟨c, hc, hcs, hc0, hd⟩ := hc (by simp)
    refine hd (EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_ |>.trans (deriv_const _ _))
    have ht : Tendsto c (𝓝 0) (𝓝 0) := hc0 ▸ hc.continuous.tendsto 0
    filter_upwards [ht.eventually hf] with t hft
    have h2 : c t 2 = 0 := le_antisymm (hcs t).2 (hcs t).1
    exact (hft (hcs t).1).1 (by simp [h2])
  · intro ha
    let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      a • EuclideanSpace.proj 0 + b • EuclideanSpace.proj 2
    have hπ : π (EuclideanSpace.single 0 1) = a := by simp [π]
    refine ⟨π, π.contMDiff.contMDiffAt, fun h => ha ?_, .of_forall fun q _ => Iff.rfl, fun _ =>
      ⟨fun t => t • EuclideanSpace.single 0 1, ?_, fun t => by simp, by simp, ?_⟩⟩
    · rw [mfderiv_eq_fderiv, π.fderiv] at h
      exact hπ.symm.trans (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h)
    · exact (contDiff_id.smul contDiff_const).contMDiff
    · have h : HasDerivAt (π ∘ fun t : ℝ => t • EuclideanSpace.single 0 1) a 0 := by
        have h1 : (π ∘ fun t : ℝ => t • EuclideanSpace.single 0 1) = fun t => t * a :=
          funext fun t => by simp [hπ]
        rw [h1]
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
      rwa [h.deriv]

/-- Value. A circle with a corner is no circle of a fan: the discs are smooth up to their boundary.
Here the circle runs along two half axes of the boundary plane of a half space of `ℝ³`. -/
theorem not_isFan_corner
    {F : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {g : ℕ} {γ : Fin g → Circle → EuclideanSpace ℝ (Fin 3)} {j : Fin g}
    (h : ∀ i : Fin 3, i ≠ 2 → ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      t • EuclideanSpace.single i (1 : ℝ) ∈ range (γ j))
    {s : ℝ} {e Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    ¬IsFan F {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 2} {v | v 2 ≤ 0} γ s e Θ := by
  rintro ⟨-, -, -, -, ⟨d, hd, -⟩, -⟩
  obtain ⟨-, -, -, hbd, hneat⟩ := hd j
  have hmem : ∀ u : Circle, γ j u ∈ range (d j) := fun u =>
    ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, hbd _ u rfl⟩
  obtain ⟨z, hz⟩ : (0 : EuclideanSpace ℝ (Fin 3)) ∈ range (d j) := by
    obtain ⟨u, hu⟩ := (h 0 (by decide)).self_of_nhdsWithin self_mem_Ici
    rw [zero_smul] at hu
    exact hu ▸ hmem u
  obtain ⟨f, hf, -, hfD, hc⟩ := hneat z
  rw [hz] at hf hfD hc
  obtain ⟨c, hc, hcm, hc0, hcd⟩ := hc (by simp)
  have hf' : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((contMDiffAt_iff_contDiffAt.1 hf).differentiableAt (by simp)).hasFDerivAt
  have hfi : ∀ i : Fin 3, i ≠ 2 → fderiv ℝ f 0 (EuclideanSpace.single i 1) = 0 := fun i hi => by
    have h1 : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    have h2 : HasDerivWithinAt (fun t : ℝ => f (t • EuclideanSpace.single i 1))
        (fderiv ℝ f 0 (EuclideanSpace.single i 1)) (Ici 0) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hf') h1).hasDerivWithinAt
    have h3 : Tendsto (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ)) (𝓝[≥] 0) (𝓝 0) := by
      have h4 := h1.continuousAt.tendsto
      rw [zero_smul] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    have h5 : (fun t : ℝ => f (t • EuclideanSpace.single i 1)) =ᶠ[𝓝[≥] 0] fun _ => 0 := by
      filter_upwards [h i hi, h3.eventually hfD] with t ⟨u, hu⟩ ht
      exact (ht (by simp [hi.symm])).1 (hu ▸ hmem u)
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h2
      ((hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr_of_eventuallyEq h5
        (h5.self_of_nhdsWithin self_mem_Ici))
  have hc' : HasDerivAt c (deriv c 0) 0 :=
    ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) 0).hasDerivAt
  have hc2 : deriv c 0 2 = 0 := by
    have h1 : HasDerivAt (fun t => c t 2) (deriv c 0 2) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt 0 hc'
    have h2 : (fun t => c t 2) = fun _ => 0 :=
      funext fun t => le_antisymm (hcm t).2 (hcm t).1
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)
  refine hcd (HasDerivAt.deriv ?_)
  have h1 : HasDerivAt (f ∘ c) (fderiv ℝ f 0 (deriv c 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rwa [hc0]) hc'
  have h2 : deriv c 0 = deriv c 0 0 • EuclideanSpace.single 0 1 +
      deriv c 0 1 • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [hc2]
  rw [h2, map_add, map_smul, map_smul, hfi 0 (by decide), hfi 1 (by decide)] at h1
  simpa using h1

/-- Value. In a half space of `ℝ³` with a constant frame whose first vector is normal to the boundary
plane and whose others are tangent to it, the projection of `b₁` to the plane vanishes everywhere,
so no ball holds the singularity. -/
theorem not_isSingularBall_normal (A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h1 : A (EuclideanSpace.single 1 1) 2 = 0) (h2 : A (EuclideanSpace.single 2 1) 2 = 0)
    (α β : Fin 0 → Circle → EuclideanSpace ℝ (Fin 3))
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : Continuous χ) :
    ¬IsSingularBall (I := 𝓡 3) (fun _ => A) {v | v 2 ≤ 0} {v | 0 ≤ v 2} α β χ := by
  rintro ⟨h, hh, hH₁, hH₂, -, hball⟩
  have hh0 : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → h v = 0 := fun v hv =>
    le_antisymm (hH₁ ▸ (show v ∈ {v : EuclideanSpace ℝ (Fin 3) | v 2 ≤ 0} from hv.le) :
      v ∈ {p | h p ≤ 0}) (hH₂ ▸ (show v ∈ {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ v 2} from hv.ge) :
      v ∈ {p | 0 ≤ h p})
  have hd : ∀ v w : EuclideanSpace ℝ (Fin 3), v 2 = 0 → w 2 = 0 → fderiv ℝ h v w = 0 :=
    fun v w hv hw => by
    have h3 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have h4 : HasDerivAt (fun t : ℝ => h (v + t • w)) (fderiv ℝ h v w) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by
        simpa using ((contMDiff_iff_contDiff.1 hh).differentiable (by simp) v).hasFDerivAt) h3
    have h5 : (fun t : ℝ => h (v + t • w)) = fun _ => 0 :=
      funext fun t => hh0 _ (by simp [hv, hw])
    rw [h5] at h4
    exact h4.unique (hasDerivAt_const _ _)
  have hsub : {v : EuclideanSpace ℝ (Fin 3) | v 2 = 0} ⊆ χ '' closedBall 0 1 := fun v hv => by
    have hz : IsCombingZero (I := 𝓡 3) (fun _ => A) h v := by
      simp only [IsCombingZero, frameGradient, mfderiv_eq_fderiv]
      exact ⟨hd v _ hv h1, hd v _ hv h2⟩
    rcases hball v (hh0 v hv) hz with ⟨i, -⟩ | ⟨i, -⟩ | h
    exacts [i.elim0, i.elim0, h]
  obtain ⟨R, hR⟩ := (((isCompact_closedBall _ _).image hχ).isBounded.subset hsub).exists_norm_le
  have h3 := hR (EuclideanSpace.single 0 (|R| + 1)) (by simp)
  rw [PiLp.norm_single, Real.norm_eq_abs] at h3
  linarith [le_abs_self R, le_abs_self (|R| + 1)]

section General

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ}

omit [IsManifold I ∞ M] in
/-- Property. A fan leaves the point `e 0`: the images of the points of the half space tend to
it at infinity, when the chart `e` is continuous at the origin. -/
theorem isFan_tendsto {H S : Set M} {γ : Fin g → Circle → M} {s : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ s e Θ) (he : ContinuousAt e 0) :
    Tendsto Θ (Bornology.cobounded (EuclideanSpace ℝ (Fin 3)) ⊓ 𝓟 {v | 0 ≤ s * v 2})
      (𝓝 (e 0)) := by
  obtain ⟨-, -, -, -, -, hfar, -⟩ := h
  have h0 : Tendsto fanInversion (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_fanInversion]
    exact tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have h1 : Tendsto (fun v => e (fanInversion v))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3)) ⊓ 𝓟 {v | 0 ≤ s * v 2}) (𝓝 (e 0)) :=
    (he.tendsto.comp h0).mono_left inf_le_left
  refine h1.congr' ?_
  have h2 : ∀ᶠ v in Bornology.cobounded (EuclideanSpace ℝ (Fin 3)), 2 ≤ ‖v‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop 2
  filter_upwards [h2.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)]
    with v hv hv'
  exact (hfar v hv' hv).symm

omit [IsManifold I ∞ M] in
/-- Property (interpolation, source p. 10). Inside the handlebody the first vector of the frame
can be joined to the fan: the straight segment from the vector `b₁` to the direction of the fan,
`-s` times the image of the vertical vector, read in the frame, never passes through zero. -/
theorem isFan_interpolation {H S : Set M} {γ : Fin g → Circle → M} {s : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ s e Θ) (hs : s ^ 2 = 1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : 0 < s * v 2) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    let u := (F (Θ v)).symm (mfderiv (𝓡 3) I Θ v (EuclideanSpace.single 2 1))
    a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + ((1 - a) * -s) • u ≠ 0 := by
  intro u h0
  obtain ⟨-, -, -, hbij, -, -, hang, -⟩ := h
  have hle : s * u 0 < ‖u‖ := hang v hv
  have hu : u ≠ 0 := by
    intro hu
    have h1 := (LinearEquiv.map_eq_zero_iff (F (Θ v)).symm).1 hu
    have h2 := (hbij v hv).1 (h1.trans (map_zero _).symm)
    have h3 : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ =
        ‖(0 : EuclideanSpace ℝ (Fin 3))‖ := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) h2
    simp at h3
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hz : ∀ i, a * (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) i + (1 - a) * -s * u i = 0 :=
    fun i => by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) h0
    simpa using this
  have h00 : a + (1 - a) * -s * u 0 = 0 := by simpa using hz 0
  have h11 := hz 1
  have h22 := hz 2
  rw [PiLp.single_apply, if_neg (by decide), mul_zero, zero_add] at h11 h22
  rcases eq_or_lt_of_le ha1 with rfl | ha
  · simp at h00
  · have ha' : (1 - a) * -s ≠ 0 := by
      rcases sq_eq_one_iff.1 hs with rfl | rfl <;>
        exact mul_ne_zero (by linarith) (by norm_num)
    have u1 : u 1 = 0 := (mul_eq_zero.1 h11).resolve_left ha'
    have u2 : u 2 = 0 := (mul_eq_zero.1 h22).resolve_left ha'
    have hnorm : ‖u‖ ^ 2 = (s * u 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, u1, u2, mul_pow, hs]
      simp [sq_abs]
    have hpos : 0 ≤ s * u 0 := by
      have : (1 - a) * (s * u 0) = a := by linarith
      nlinarith
    have heq : s * u 0 = ‖u‖ := by nlinarith
    nlinarith

omit [IsManifold I ∞ M] in
/-- Property (interpolation at the base points, source p. 10). Close to the base point of a circle
the first vector of the frame can be joined to the fan also when the fan is turned towards the disc
of the circle: the straight segment from `b₁` to the direction of the fan minus a non-negative
multiple of the gradient of `f²`, where the disc lies on the surface `f = 0`, never passes through
zero. -/
theorem isFan_interpolation_base {H S : Set M} {γ : Fin g → Circle → M} {s : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ s e Θ) (hs : s ^ 2 = 1) (j : Fin g) :
    ∃ f : M → ℝ, mfderiv I 𝓘(ℝ, ℝ) f (γ j 1) ≠ 0 ∧
      (∀ᶠ q in 𝓝 (γ j 1), q ∈ H \ S → q ∉ Θ '' {v | 0 < s * v 2} → f q = 0) ∧
      ∀ x, x 2 = 0 → Θ x = γ j 1 → ∀ᶠ v in 𝓝[{v | 0 < s * v 2}] x, ∀ a b : ℝ, 0 ≤ a → a ≤ 1 →
        0 ≤ b → a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + (1 - a) • (-s • fanVelocity F Θ v -
          b • WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v))) ≠ 0 := by
  obtain ⟨-, -, -, hbij, -, -, -, -, hnear⟩ := h
  obtain ⟨f, -, hf, hd, hv⟩ := hnear j
  refine ⟨f, hf, hd, fun x hx hxp => ?_⟩
  filter_upwards [hv x hx hxp, self_mem_nhdsWithin] with v ⟨hdec, hcone⟩ hv' a b ha ha1 hb h0
  set u := fanVelocity F Θ v with hu_def
  set G : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (frameGradient F (f ^ 2) (Θ v))
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  rcases ha.eq_or_lt with rfl | ha
  · have h1 : s • u = -(b • G) := by
      rw [zero_smul, zero_add, sub_zero, one_smul, neg_smul] at h0
      rw [← neg_eq_iff_eq_neg]
      exact sub_eq_zero.1 h0
    have h2 : inner ℝ G (s • u) = s * inner ℝ G u := inner_smul_right _ _ _
    rw [h1, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have h3 : b • G = 0 := by
      rcases hb.eq_or_lt with rfl | hb
      · exact zero_smul _ _
      · have h4 : b * ‖G‖ ^ 2 ≤ 0 := by linarith
        have h5 : ‖G‖ ^ 2 ≤ 0 := by nlinarith
        rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))),
          smul_zero]
    rw [h3, neg_zero, smul_eq_zero] at h1
    have hu : u = 0 := h1.resolve_left hs0
    have h6 := (LinearEquiv.map_eq_zero_iff (F (Θ v)).symm).1 hu
    have h7 := (hbij v hv').1 (h6.trans (map_zero _).symm)
    have h8 : ‖(EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))‖ =
        ‖(0 : EuclideanSpace ℝ (Fin 3))‖ := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => ‖w‖) h7
    simp at h8
  · refine hcone ((1 - a) / a) ((1 - a) / a * b) (div_nonneg (by linarith) ha.le)
      (mul_nonneg (div_nonneg (by linarith) ha.le) hb) ?_
    have h1 : a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = (1 - a) • (s • u + b • G) := by
      rw [← sub_eq_zero, ← h0]
      module
    rw [← inv_smul_smul₀ ha.ne' (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)), h1]
    module

omit [IsManifold I ∞ M] in
/-- Property. The interior of a handlebody with a fan lies in a compact set: the image of a
half ball, a neighbourhood of the point which the fan leaves, and the discs. -/
theorem isFan_subset_isCompact {H S : Set M} {γ : Fin g → Circle → M} {s : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F H S γ s e Θ) (he : Continuous e) :
    ∃ K, IsCompact K ∧ H \ S ⊆ K := by
  obtain ⟨hΘ, -, -, -, ⟨d, hd, -, himage, -⟩, hfar, -⟩ := h
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hclosed : IsClosed {v : EuclideanSpace ℝ (Fin 3) | 0 ≤ s * v 2} :=
    isClosed_le continuous_const
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  refine ⟨Θ '' (closedBall 0 2 ∩ {v | 0 ≤ s * v 2}) ∪ e '' closedBall 0 (1 / 2) ∪
    ⋃ j, range (d j), ?_, ?_⟩
  · exact ((((isCompact_closedBall _ _).inter_right hclosed).image_of_continuousOn
      (hΘ.mono inter_subset_right)).union ((isCompact_closedBall _ _).image he)).union
      (isCompact_iUnion fun j => isCompact_range (hd j).1.continuous)
  · intro x hx
    by_cases hxd : x ∈ ⋃ j, range (d j)
    · exact Or.inr hxd
    · have hx' : x ∈ Θ '' {v | 0 < s * v 2} := by
        rw [himage]
        exact ⟨hx, hxd⟩
      obtain ⟨v, hv, rfl⟩ := hx'
      have hv' : 0 < s * v 2 := hv
      rcases le_total ‖v‖ 2 with hn | hn
      · exact Or.inl (Or.inl ⟨v, ⟨by simpa using hn, hv'.le⟩, rfl⟩)
      · refine Or.inl (Or.inr ⟨fanInversion v, ?_, (hfar v hv'.le hn).symm⟩)
        rw [mem_closedBall, dist_zero_right, norm_fanInversion]
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        norm_num
        exact hn

variable {o : Manifold.Orientation I M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- Property. The interiors of the two handlebodies of a presented framing lie in compact
sets. -/
theorem isPresentedIn_subset_isCompact (h : IsPresentedIn o F H₁ H₂ α β χ) :
    ∃ K, IsCompact K ∧ (H₁ \ H₂) ∪ (H₂ \ H₁) ⊆ K := by
  obtain ⟨hχ, -, -, -, -, -, ⟨Θ₂, h₂⟩, Θ₁, h₁⟩ := h
  obtain ⟨K₂, hK₂, hs₂⟩ := isFan_subset_isCompact h₂
    (hχ.continuous.comp (continuous_const.add continuous_id))
  obtain ⟨K₁, hK₁, hs₁⟩ := isFan_subset_isCompact h₁
    (hχ.continuous.comp (continuous_const.add continuous_id))
  exact ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset_union hs₁ hs₂⟩

/-- Property. The two handlebodies of a presented framing have interior points, and they
meet. -/
theorem isPresentedIn_nonempty (h : IsPresentedIn o F H₁ H₂ α β χ) :
    (H₁ \ H₂).Nonempty ∧ (H₂ \ H₁).Nonempty ∧ (H₁ ∩ H₂).Nonempty := by
  obtain ⟨-, -, -, hχ, -⟩ := h
  refine ⟨⟨χ (EuclideanSpace.single 2 (-1)), (hχ _).1.2 (by simp), fun h => ?_⟩,
    ⟨χ (EuclideanSpace.single 2 1), (hχ _).2.2 (by simp), fun h => ?_⟩,
    ⟨χ 0, (hχ 0).1.2 (by simp), (hχ 0).2.2 (by simp)⟩⟩
  · have := (hχ _).2.1 h
    norm_num at this
  · have := (hχ _).1.1 h
    norm_num at this

/-- Property. In a presented framing every lower circle bounds a disc in the lower handlebody
and every upper circle a disc in the upper handlebody, which meets the other handlebody in the
circle only: the discs along which the handlebodies are cut for their fans. -/
theorem isPresentedIn_exists_disc (h : IsPresentedIn o F H₁ H₂ α β χ) :
    (∀ i, ∃ d : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d ∧ range d ⊆ H₁ ∧
      (∀ z : closedBall (0 : ℂ) 1, d z ∈ H₂ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d z = α i u) ∧
    ∀ j, ∃ d : closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding d ∧ range d ⊆ H₂ ∧
      (∀ z : closedBall (0 : ℂ) 1, d z ∈ H₁ ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → d z = β j u := by
  obtain ⟨-, -, -, -, -, -, ⟨Θ₂, h₂⟩, Θ₁, h₁⟩ := h
  obtain ⟨-, -, -, -, ⟨d₂, hd₂, -⟩, -⟩ := h₂
  obtain ⟨-, -, -, -, ⟨d₁, hd₁, -⟩, -⟩ := h₁
  exact ⟨fun i => ⟨d₁ i, (hd₁ i).1, (hd₁ i).2.1, (hd₁ i).2.2.1, (hd₁ i).2.2.2.1⟩,
    fun j => ⟨d₂ j, (hd₂ j).1, (hd₂ j).2.1, (hd₂ j).2.2.1, (hd₂ j).2.2.2.1⟩⟩

end General

/-- Fails. The two half spaces of `ℝ³` carry no presented framing: their interiors are not
bounded. -/
theorem not_isPresentedIn_halfSpace
    (F : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    {g : ℕ} (α β : Fin g → Circle → EuclideanSpace ℝ (Fin 3))
    (χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬IsPresentedIn (Manifold.Orientation.euclidean 3) F {v | v 2 ≤ 0} {v | 0 ≤ v 2} α β χ := by
  intro h
  obtain ⟨K, hK, hs⟩ := isPresentedIn_subset_isCompact h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hK.isBounded.subset hs)
  have h1 := hC (EuclideanSpace.single 2 (|C| + 1)) (Or.inr ⟨by
    change (0 : ℝ) ≤ (EuclideanSpace.single 2 (|C| + 1) : EuclideanSpace ℝ (Fin 3)) 2
    simp only [PiLp.single_apply, if_true]
    positivity, by
    change ¬(EuclideanSpace.single 2 (|C| + 1) : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0
    simp only [PiLp.single_apply, if_true, not_le]
    positivity⟩)
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
  linarith [le_abs_self C]

/-! ### A solid torus -/

/-- Example, genus one. The solid torus of revolution about the third axis of `ℝ³`, with the one
circle `Kuperberg.meridianCircle` which bounds a meridian disc, satisfies the conditions of a fan
for the constant frame whose first vector is the direction of the axis
(`Kuperberg.axisFrame_single_zero`): the map `Kuperberg.torusFan` takes the open half space onto
the interior of the solid torus without the disc, the boundary plane into the disc, and the
vertical lines of the half space to arcs around the axis, to which the first vector of the frame
is orthogonal. These arcs run from one side of the disc to the other and leave no point of the
surface: the map `torusFan ∘ fanInversion` only stands in the place of the chart, which
`Kuperberg.Integrals.IsFramedValue.IsPresented` supplies; so this tests the conditions on the
discs and on the direction of `b₁`, not a presented framing of genus one. -/
theorem isFan_solidTorus :
    IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (fun _ => axisFrame) solidTorus
      solidTorusExterior (fun _ : Fin 1 => meridianCircle) 1
      (fun w => torusFan (fanInversion w)) torusFan :=
  isFan_torusFan

/-- Fails, genus one. The same map is not a fan for the constant frame whose first vector is the
second vector of the standard basis (`Kuperberg.tangentFrame_single_zero`): at the point
`(0, 0, 1)` of the half space the arc has the direction of this vector, up to the factor `π`,
so that the first vector of the frame points along the vertical line away from the boundary
plane. -/
theorem not_isFan_solidTorus_tangentFrame
    (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) (fun _ => tangentFrame) solidTorus
      solidTorusExterior (fun _ : Fin 1 => meridianCircle) 1 e torusFan :=
  not_isFan_torusFan_tangentFrame e

/-- Fails, genus one. The outer equator `u ↦ (3 u, 0)` of the solid torus of revolution is the
circle of no fan of the solid torus, for no frame field, sign, chart and map: it runs once
around the axis, so it bounds no disc in the solid torus, and a handlebody is cut for its fan
along discs bounded by its circles. -/
theorem not_isFan_solidTorus_equator
    (F : (p : EuclideanSpace ℝ (Fin 3)) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (s : ℝ) (e Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ¬IsFan (I := 𝓡 3) (M := EuclideanSpace ℝ (Fin 3)) F solidTorus solidTorusExterior
      (fun (_ : Fin 1) (u : Circle) =>
        (!₂[3 * (u : ℂ).re, 3 * (u : ℂ).im, 0] : EuclideanSpace ℝ (Fin 3))) s e Θ := by
  intro h
  refine h.not_forall_apply_eq_mul
    (r := fun p : EuclideanSpace ℝ (Fin 3) => ((p 0 : ℝ) : ℂ) + ((p 1 : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (fun p hp h0 => ?_) 0 (c := 3) (by norm_num) fun u => ?_
  · have h1 : p 0 = 0 := by simpa using congrArg Complex.re h0
    have h2 : p 1 = 0 := by simpa using congrArg Complex.im h0
    have h3 : (√(p 0 ^ 2 + p 1 ^ 2) - 2) ^ 2 + p 2 ^ 2 ≤ 1 := hp
    rw [h1, h2] at h3
    norm_num at h3
    nlinarith [sq_nonneg (p 2)]
  · apply Complex.ext <;> simp

/-! ### The Clifford torus -/

/-- Fails, genus one. The standard Heegaard diagram of genus one of the 3-sphere with its two
circles exchanged presents no framing, for no orientation and no frame field: the circle
`u ↦ (-1, u) / √2` runs along the core of the lower solid torus `x₀² + x₁² ≤ x₂² + x₃²`, so
it bounds no disc there. -/
theorem not_isPresentedIn_clifford_exchanged
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (χ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬IsPresentedIn o F cliffordLowerTorus cliffordUpperTorus
        (fun _ : Fin 1 => cliffordUpperCircle) (fun _ => cliffordLowerCircle) χ := fun h =>
  Integrals.IsFramedValue.not_isPresented_sphere_of_lower_longitude (fun _ hx => hx) 0
    (c := √2) (by positivity) (fun _ => ⟨rfl, rfl⟩) ⟨χ, h⟩

/-- Fails, genus one. The same for the upper solid torus alone: with the lower circle of the
standard diagram in the place of the upper circle, no framing is presented, whatever the lower
circle is. -/
theorem not_isPresentedIn_clifford_upper_longitude
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (α : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (χ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬IsPresentedIn o F cliffordLowerTorus cliffordUpperTorus α (fun _ => cliffordLowerCircle) χ :=
  fun h => Integrals.IsFramedValue.not_isPresented_sphere_of_upper_longitude (fun _ hx => hx) 0
    (c := √2) (by positivity) (fun _ => ⟨rfl, rfl⟩) ⟨χ, h⟩

/-! ### The 3-sphere -/

/-- Example. The fan `Kuperberg.sphereFan s`, for a sign `s`, is a fan of the hemisphere
`s x₀ ≤ 0` of the 3-sphere for the quaternion frame, which leaves the point `(0, s, 0, 0)`. -/
theorem isFan_sphere {s : ℝ} (hs : s ^ 2 = 1)
    (γ : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsFan (I := 𝓡 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | s * (x : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ s * (x : EuclideanSpace ℝ (Fin 4)) 0}
      γ s (fun q => equatorChart (!₂[0, s / 2, 0] + q)) (sphereFan s) :=
  isFan_sphereFan hs γ

/-- Example. The quaternion frame of the 3-sphere of unit quaternions is presented by the
Heegaard diagram of genus zero on the hemispheres `x₀ ≥ 0` (lower) and `x₀ ≤ 0` (upper), with the
left-invariant vector field in the unit ball of the chart `Kuperberg.equatorChart`. -/
theorem isPresentedIn_quatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsPresentedIn (Manifold.sphereOrientation 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β equatorChart :=
  isPresentedIn_sphere α β

/-- Example. The ball of the chart `Kuperberg.equatorChart` holds the singularity of index `2` of
the combing which the quaternion frame gives to the diagram of genus zero on the hemispheres. -/
theorem isSingularBall_quatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsSingularBall (I := 𝓡 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β equatorChart :=
  isSingularBall_of_isPresentedIn
    (isFramedHeegaardCode_sphere α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0)
    (isPresentedIn_sphere α β)

/-! ### Presented means of two framings -/

/-- Example and value, genus zero. On the 3-sphere of unit quaternions let `F` be the left-invariant
frame, with the vectors `p i`, `p j`, `p k` at the point `p`, and `R` the right-invariant frame,
with the vectors `i p`, `j p`, `k p`. The framed Heegaard diagram without circles on the hemispheres
`p₀ ≥ 0` (lower) and `p₀ ≤ 0` (upper) presents the mean of `F` and of a framing `G` which is
homotopic to `R`. The two framings of this mean are not homotopic. -/
theorem isPresentedFraming_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ F G R : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ p a, Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
          (F p a)) =
        Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) *
          ⟨0, a 0, a 1, a 2⟩) ∧
      (∀ p a, Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
          (R p a)) =
        ⟨0, a 0, a 1, a 2⟩ *
          Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4))) ∧
      Manifold.FramingHomotopic (Manifold.sphereOrientation 3) G R ∧
      ¬Manifold.FramingHomotopic (Manifold.sphereOrientation 3) F G ∧
      IsPresentedFraming (Manifold.sphereOrientation 3) F G
        {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
        α β := by
  obtain ⟨G, h, hG⟩ := exists_isPresentedFraming_quatFrame α β
  refine ⟨Manifold.quatFrame, G, rightQuatFrame, quaternion_quatFrame, quaternion_rightQuatFrame, h,
    fun h' => not_framingHomotopic_quatFrame_rightQuatFrame (h'.trans h), ?_⟩
  simpa [EuclideanSpace.inner_single_right] using hG

namespace PresentationSanity

/-- Example, genus zero. On the 3-sphere of unit quaternions the diagram of genus zero on the
hemispheres presents a mean whose first framing is the left-invariant frame. This needs each
condition on the position of the frame: the model field in the ball, the side of each handlebody,
and the two fans with their signs and starting points. -/
theorem exists_isPresentedFraming_quatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ G, IsPresentedFraming (Manifold.sphereOrientation 3) Manifold.quatFrame G
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β :=
  (Kuperberg.exists_isPresentedFraming_quatFrame α β).imp fun _ h => h.2

end PresentationSanity

/-- Value. Every partner of the left-invariant frame of the 3-sphere, with the right-invariant
vector field in the ball of the chart `Kuperberg.equatorChart`, is homotopic to the right-invariant
frame. -/
theorem isPartner_quatFrame_framingHomotopic
    {G : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : IsPartner (Manifold.sphereOrientation 3) Manifold.quatFrame G equatorChart) :
    Manifold.FramingHomotopic (Manifold.sphereOrientation 3) G rightQuatFrame :=
  framingHomotopic_rightQuatFrame h.1 h.2.1 h.2.2

/-- Fails. The left-invariant frame of the 3-sphere is not its own partner: in the ball of the chart
`Kuperberg.equatorChart` its first vector is opposite to the right-invariant one at the point `i`.
-/
theorem not_isPartner_quatFrame_self :
    ¬IsPartner (Manifold.sphereOrientation 3) Manifold.quatFrame Manifold.quatFrame
      equatorChart := by
  rintro ⟨-, -, h⟩
  have hv : ‖(!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
    norm_num [Matrix.cons_val_two]
  have e : modelCombing !₂[0, 1 / 2, 0] = (-1 : ℝ) • rightCombing !₂[0, 1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [modelCombing, rightCombing]
    norm_num
  refine h _ hv 1 zero_le_one ((modelCombing_eq_quatFrame _).trans ?_)
  rw [e]
  exact map_smul (mfderiv (𝓡 3) (𝓡 3) equatorChart _) _ _

/-- Fails, genus zero. The right-invariant frame `R` of the 3-sphere, with the vectors `i p`, `j p`,
`k p` at the point `p`, is a framing, and the diagram without circles on the hemispheres, framed by
it, is a framed Heegaard diagram. But this diagram presents no mean with `R` as the first framing:
in the ball around the singularity of index `2` it has the right-invariant vector field in the place
of the left-invariant one. -/
theorem not_isPresentedFraming_rightInvariant
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ R : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
      (∀ p a, Quaternion.linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
          (R p a)) =
        ⟨0, a 0, a 1, a 2⟩ *
          Quaternion.linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4))) ∧
      (∃ (c : ℕ) (lower upper : Fin 0 → ℝ × List (Fin c)) (n t : Fin c → ℤ),
        IsFramedHeegaardCode (Manifold.sphereOrientation 3) R
          {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 0}
          {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
          α β lower upper n t) ∧
      ∀ G, ¬IsPresentedFraming (Manifold.sphereOrientation 3) R G
        {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ (p : EuclideanSpace ℝ (Fin 4)) 0}
        {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0}
        α β := by
  refine ⟨rightQuatFrame, quaternion_rightQuatFrame,
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩, fun G h => ?_⟩
  · simpa [EuclideanSpace.inner_single_right] using isFramedHeegaardCode_rightQuatFrame α β
      (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
  · refine not_isPresented_rightQuatFrame α β (isPresentedFraming_iff.1 ⟨G, ?_⟩).2
    simpa [EuclideanSpace.inner_single_right] using h

/-- Example, genus one. On the product of the 2-sphere and the circle let the lower and the upper
handlebody be the solid tori over the closed hemispheres `z ≤ 0` and `z ≥ 0`. Let the lower and the
upper circle be the equators over two different points `w₁` and `w₂` of the circle factor. This
diagram presents a mean of two framings. The circles bound discs, which the two fans avoid. -/
theorem isPresentedFraming_sphereCircle :
    ∃ (o : Manifold.Orientation SphereCircle.model
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)) (F G : _)
        (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (w₁ w₂ : Circle),
      w₁ ≠ w₂ ∧
      (∀ i (u : Circle), ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0] ∧
        (α i u).2 = w₁) ∧
      (∀ i (u : Circle), ((β i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[-(u : ℂ).re, -(u : ℂ).im, 0] ∧
        (β i u).2 = w₂) ∧
      IsPresentedFraming o F G {p | (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
        {p | 0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β := by
  obtain ⟨G, hG⟩ := isPresentedFraming_iff.2 ⟨⟨0, _, _, Fin.elim0, Fin.elim0,
    SphereCircle.isFramedHeegaardCode Fin.elim0 Fin.elim0⟩, SphereCircle.isPresented⟩
  have h₁ (u : Circle) := SphereCircle.circleAt_eq (R := 7) (ρ := 1) (by norm_num) (by norm_num) u
  have h₂ (u : Circle) :=
    SphereCircle.circleAt_eq (R := 8) (ρ := -1) (by norm_num) (by norm_num) u
  refine ⟨SphereCircle.orientation, SphereCircle.frame, G, SphereCircle.lowerCircle,
    SphereCircle.upperCircle, Circle.exp (Real.log 7 / SphereCircle.logRate),
    Circle.exp (Real.log 8 / SphereCircle.logRate), fun h => ?_,
    fun _ u => ⟨(h₁ u).1.trans ?_, (h₁ u).2⟩, fun _ u => ⟨(h₂ u).1.trans ?_, (h₂ u).2⟩, hG⟩
  · refine SphereCircle.lowerCircle_ne_upperCircle 0 0 1 (-1) (Prod.ext (Subtype.ext
      ((h₁ 1).1.trans (Eq.trans ?_ (h₂ (-1)).1.symm))) ((h₁ 1).2.trans (h.trans (h₂ (-1)).2.symm)))
    simp [SphereCircle.equator]
  · simp [SphereCircle.equator]
  · simp [SphereCircle.equator]

section Properties

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- Property. The second framing of a presented mean exists: a diagram presents a mean with the
first framing `F` if and only if `F` frames the diagram and is in the position of
`Kuperberg.Integrals.IsFramedValue.IsPresented`. -/
theorem exists_isPresentedFraming_iff :
    (∃ G, IsPresentedFraming o F G H₁ H₂ α β) ↔
      (∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ),
        IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t) ∧
      Integrals.IsFramedValue.IsPresented o F H₁ H₂ α β :=
  isPresentedFraming_iff

/-- Property. Both framings of a presented mean are framings for the orientation, and the diagram
which presents it is a Heegaard diagram of the manifold. -/
theorem isPresentedFraming_isHeegaardDiagram (h : IsPresentedFraming o F G H₁ H₂ α β) :
    Manifold.IsFraming o F ∧ Manifold.IsFraming o G ∧
      Manifold3.IsHeegaardDiagram g H₁ H₂ α β :=
  let ⟨hF, hG, ⟨_, _, _, _, _, _, h', _⟩, _⟩ := h
  ⟨hF, hG, h'⟩

/-- Property. The two framings of a presented mean agree on the circles of the diagram: the ball in
which they differ meets no circle. -/
theorem isPresentedFraming_eq_on_circles (h : IsPresentedFraming o F G H₁ H₂ α β) (i : Fin g)
    (z : Circle) : G (α i z) = F (α i z) ∧ G (β i z) = F (β i z) := by
  obtain ⟨-, -, -, χ, -, ⟨-, -, -, -, hc, -⟩, -, hG, -⟩ := h
  refine ⟨hG _ ?_, hG _ ?_⟩ <;> rintro ⟨v, hv, e⟩
  exacts [(hc v (mem_ball_zero_iff.1 hv).le i z).1 e, (hc v (mem_ball_zero_iff.1 hv).le i z).2 e]

/-- Property (the ball and the singularity of index `2`). The ball in which the first framing of a
presented mean has the left-invariant field, and the second one the right-invariant field, is a ball
around the singularity of index `2` of the framed diagram, for every diagram: whenever `F` frames
the diagram and its first vector field is the extension of the combing, the combing has no zeros
outside the ball but the base points of the circles. -/
theorem isSingularBall_of_isFramedHeegaardCode {c : ℕ} {lower upper : Fin g → ℝ × List (Fin c)}
    {n t : Fin c → ℤ} {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hc : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hF : IsPresentedIn o F H₁ H₂ α β χ) : IsSingularBall F H₁ H₂ α β χ :=
  isSingularBall_of_isPresentedIn hc hF

/-- Property. In a presented mean the first framing determines the second one up to homotopy: two
framings which agree with `F` outside the ball of a chart, and whose first vectors nowhere point
against the right-invariant field in the ball, are homotopic. -/
theorem isPartner_framingHomotopic {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F G G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ)
    (hi : Function.Injective χ) (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (h : IsPartner o F G χ) (h' : IsPartner o F G' χ) : Manifold.FramingHomotopic o G G' := by
  refine framingHomotopic_of_forall_ne h'.1 h.1 hχ hi ho
    (fun p hp => (h.2.1 p hp).trans (h'.2.1 p hp).symm) (r := rightCombing) ?_ (fun v _ h0 => ?_)
    h'.2.2 h.2.2
  · have h (i : Fin 3) : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h0
    have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h0
    have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h0
    simp [rightCombing] at e0 e1 e2
    nlinarith

/-- Property (p. 12). The two framings of a presented mean determine each other up to homotopy. Let
one diagram present the mean of `F` and `G`, and another one the mean of `F'` and `G'`. Then `F` and
`F'` are homotopic if and only if `G` and `G'` are. -/
theorem isPresentedFraming_framingHomotopic_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {F F' G G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g g' : ℕ}
    {H₁ H₂ K₁ K₂ : Set M} {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}
    (h : IsPresentedFraming o F G H₁ H₂ α β) (h' : IsPresentedFraming o F' G' K₁ K₂ α' β') :
    Manifold.FramingHomotopic o F F' ↔ Manifold.FramingHomotopic o G G' :=
  h.framingHomotopic_iff h'

/-- Fails. No framing alone is presented, for no diagram: the two framings of a presented mean are
different, because the left-invariant and the right-invariant field of the 3-sphere are opposite at
some points of the ball. -/
theorem not_isPresentedFraming_self (H₁ H₂ : Set M) (α β : Fin g → Circle → M) :
    ¬IsPresentedFraming o F F H₁ H₂ α β := by
  rintro ⟨-, -, -, χ, -, ⟨-, -, -, -, -, h, -⟩, -, -, h'⟩
  have hv : ‖(!₂[0, 1 / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_le_one]
    norm_num [Matrix.cons_val_two]
  obtain ⟨c, hc, e⟩ := h _ hv
  have e₀ : modelCombing !₂[0, 1 / 2, 0] = -rightCombing !₂[0, 1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [modelCombing, rightCombing]
    norm_num
  have e₁ : mfderiv (𝓡 3) I χ !₂[0, 1 / 2, 0] (modelCombing !₂[0, 1 / 2, 0]) =
      -mfderiv (𝓡 3) I χ !₂[0, 1 / 2, 0] (rightCombing !₂[0, 1 / 2, 0]) := by
    rw [e₀]
    exact map_neg _ _
  exact h' _ hv c hc.le (e.trans (by rw [e₁, smul_neg, neg_smul]))

/-- Fails. If some diagram presents a mean with the first framing `F`, then none does for the
opposite orientation. -/
theorem not_isPresentedFraming_neg [Nonempty M] (h : IsPresentedFraming o F G H₁ H₂ α β) {g' : ℕ}
    (K₁ K₂ : Set M) (α' β' : Fin g' → Circle → M) (G') :
    ¬IsPresentedFraming (-o) F G' K₁ K₂ α' β' :=
  fun h' => (isPresentedFraming_isHeegaardDiagram h).1.not_neg
    (isPresentedFraming_isHeegaardDiagram h').1

/-- Property (diffeomorphisms). If a diffeomorphism `φ` preserves orientation and carries the frame
fields `F` and `G` to the frame fields `F'` and `G'`, that is, `F' (φ p) = dφ_p ∘ F p` at every
point `p` and likewise for `G'`, then it carries a diagram which presents the mean of `F` and `G` to
one which presents the mean of `F'` and `G'`. -/
theorem isPresentedFraming_map_diffeomorph {B' : Type*} [TopologicalSpace B']
    {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'} {M' : Type*} [TopologicalSpace M']
    [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M'] (φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {o' : Manifold.Orientation I' M'} (hφ : o.Preserves o' φ)
    {F' G' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v))
    (hG : ∀ p v, G' (φ p) v = mfderiv I I' φ p (G p v)) (h : IsPresentedFraming o F G H₁ H₂ α β) :
    IsPresentedFraming o' F' G' (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z))
      fun i z => φ (β i z) := by
  let ⟨_, _, ⟨_, _, _, _, _, hcode⟩, _, _, hp, hG'⟩ := h
  exact isPresentedFraming_of_isPartner (hcode.map_diffeomorph φ hφ hF)
    (hp.map_diffeomorph φ hφ hF) (hG'.map_diffeomorph φ hφ hF hG hp.1)

/-- Property (diffeomorphisms, up to homotopy). The homotopy classes of the two framings are carried
along as well: if a diagram presents the mean of two framings which are homotopic to `F` and to `G`,
then its image under `φ` presents the mean of two framings which are homotopic to `F'` and to `G'`.
-/
theorem exists_isPresentedFraming_framingHomotopic_map_diffeomorph {B' : Type*}
    [TopologicalSpace B'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'} {M' : Type*}
    [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
    (φ : M ≃ₘ^∞⟮I, I'⟯ M') {o' : Manifold.Orientation I' M'} (hφ : o.Preserves o' φ)
    {F' G' : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hF : ∀ p v, F' (φ p) v = mfderiv I I' φ p (F p v))
    (hG : ∀ p v, G' (φ p) v = mfderiv I I' φ p (G p v))
    (h : ∃ F₀ G₀, IsPresentedFraming o F₀ G₀ H₁ H₂ α β ∧ Manifold.FramingHomotopic o F₀ F ∧
      Manifold.FramingHomotopic o G₀ G) :
    ∃ F₀ G₀, IsPresentedFraming o' F₀ G₀ (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z))
        (fun i z => φ (β i z)) ∧ Manifold.FramingHomotopic o' F₀ F' ∧
      Manifold.FramingHomotopic o' G₀ G' := by
  obtain ⟨F₀, G₀, hp, hF₀, hG₀⟩ := h
  obtain ⟨F₁, hF₁⟩ := Manifold.exists_frame_map_diffeomorph φ F₀
  obtain ⟨G₁, hG₁⟩ := Manifold.exists_frame_map_diffeomorph φ G₀
  exact ⟨F₁, G₁, isPresentedFraming_map_diffeomorph φ hφ hF₁ hG₁ hp,
    hF₀.map_diffeomorph φ hφ hF₁ hF, hG₀.map_diffeomorph φ hφ hG₁ hG⟩

end Properties

end Kuperberg
