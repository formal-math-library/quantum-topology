/-
Tests for Morse links.
-/
import Canon.Knot.Morse
import Canon.Knot.BridgeNumber
import Canon.Knot.Standard
import Canon.Manifold.Morse
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Knot.DividingPlane
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Lemmas.Knot.Morse
import Canon.Lemmas.Knot.Rotation
import Canon.Lemmas.Knot.StrictMorse
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Manifold.Morse

/-!
# Tests for `Knot.Link.IsMorse`

Examples are given with their coordinates.

* The height: it is the third coordinate of the curve, its critical points are the points with
  horizontal tangent, and its values on the standard knots.
* Examples: the vertical round circle `(cos t, 0, sin t)`, a trefoil and its
  mirror image, the hump, the tilted plane circles `(cos t, sin t, a cos t + b sin t)` with
  `(a, b) ≠ (0, 0)`.
* Non-examples: the plane circle (the height is constant) and every link with a horizontal
  component, such as the Hopf link; the circle `(cos t, sin t, sin³ t)`, on which
  the height has an inflection point.
* Properties: every link is isotopic to a Morse link; on a Morse link the height has finitely many
  critical points, its local maxima are the critical points with negative second derivative, and
  there are as many of them as local minima; critical values may coincide (the trefoil), and
  every Morse knot is isotopic to one with as many maxima and distinct critical values, and to
  one with as many maxima that are all above all the minima (bridge position); a Morse knot with
  `n` maxima has bridge number at most `n`;
  the condition only depends on the heights, it is independent of the parametrization, of the
  labelling and of the orientations of the components, it is preserved by mirror images and by
  rotations about the vertical axis, and it holds for a link exactly when it holds for each
  component; the critical points of the height are then non-degenerate in the sense of
  `Manifold.IsNondegenerateCriticalPointB`.
-/

namespace Knot

namespace MorseSanity

open scoped Manifold ContDiff

variable {n : ℕ}

/-! ### The height -/

/-- The height along a component is a smooth function of the parameter. -/
theorem contDiff_height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : ContDiff ℝ ∞ (L.height i) :=
  L.contDiff_height i

/-- The derivative of the height is the third coordinate of the velocity, so the critical points
of the height on the link are the points where the tangent line is horizontal. -/
theorem deriv_height (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : deriv (L.height i) t = deriv (L i) t 2 :=
  L.deriv_height i t

/-- Value. The height vanishes along the plane circle `(cos t, sin t, 0)`. -/
theorem height_unknot : unknot.height 0 = fun _ => 0 := rfl

/-- Value. The height along the trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is
`sin 3t`. -/
theorem height_leftTrefoil : leftTrefoil.height 0 = fun t => Real.sin (3 * t) := rfl

/-- Value. The height vanishes along the first circle `(cos t, sin t, 0)` of the Hopf link. -/
theorem height_hopfLink_zero : hopfLink.height 0 = fun _ => 0 := rfl

/-- Value. The height along the second circle `(1 + cos t, 0, sin t)` of the Hopf link is
`sin t`. -/
theorem height_hopfLink_one : hopfLink.height 1 = fun t => Real.sin t := rfl

/-- Value. The quarter turn about the first axis takes the plane circle to the vertical circle
`(cos t, 0, sin t)`, along which the height is `sin t`. -/
theorem height_rotX_unknot :
    (unknot.mapEquiv (rotX (Real.pi / 2))).height 0 = fun t => Real.sin t :=
  _root_.Knot.height_rotX_unknot

/-- Value. The height along the circle `(cos t, sin t, sin³ t)` is `sin³ t`. -/
theorem height_cubicCircle : cubicCircle.height 0 = fun t => Real.sin t ^ 3 := rfl

/-! ### Examples and non-examples -/

/-- Example. The vertical round circle `(cos t, 0, sin t)`, a trivial knot, is a Morse knot: the
critical points of its height `sin t` are non-degenerate. -/
theorem exists_isMorse_verticalCircle :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, C 0 t = !₂[Real.cos t, 0, Real.sin t]) ∧ unknot.IsotopicB C ∧ C.IsMorse :=
  ⟨unknot.mapEquiv (rotX (Real.pi / 2)), mapEquiv_rotX_unknot_apply,
    Link.isotopic_mapEquiv_rotX unknot _, _root_.Knot.isMorse_rotX_unknot⟩

/-- Non-example. The plane circle `(cos t, sin t, 0)` is not a Morse knot: the
height is constant on it, so every point is a degenerate critical point. -/
theorem not_isMorse_unknot :
    (∀ t, unknot 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧ ¬ unknot.IsMorse :=
  ⟨fun _ => rfl, _root_.Knot.not_isMorse_unknot⟩

/-- Non-example. A link with a horizontal component, one on which the height is constant, is not
a Morse link. -/
theorem not_isMorse_of_height_const
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (i : Fin n) (c : ℝ)
    (h : ∀ t, L i t 2 = c) : ¬ L.IsMorse := by
  intro hL
  have e : L.height i = fun _ => c := funext h
  have h0 := hL i 0
  rw [e] at h0
  simp at h0

/-- Example. The trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)` is
a Morse knot: at the critical points of its height `sin 3t` one has `cos 3t = 0`, so
`sin 3t = ± 1` and the second derivative `-9 sin 3t` is not zero. -/
theorem isMorse_leftTrefoil :
    (∀ t, leftTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), Real.sin (3 * t)]) ∧ leftTrefoil.IsMorse :=
  ⟨fun _ => rfl, _root_.Knot.isMorse_leftTrefoil⟩

/-- Non-example. The Hopf link made of the circles `(cos t, sin t, 0)` and
`(1 + cos t, 0, sin t)`, is not a Morse link: its second circle is vertical, but the height is
constant on its first circle.  The condition bears on every component. -/
theorem not_isMorse_hopfLink :
    (∀ t, hopfLink 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      (∀ t, hopfLink 1 t = !₂[1 + Real.cos t, 0, Real.sin t]) ∧ ¬ hopfLink.IsMorse := by
  refine ⟨fun t => ?_, fun t => ?_, not_isMorse_of_height_const 0 0 fun t => rfl⟩
  · change hopfCurve 0 t = _
    simp [hopfCurve]
  · change hopfCurve 1 t = _
    simp [hopfCurve]

/-- Example. The second circle of the Hopf link alone, the vertical circle `(1 + cos t, 0, sin t)`,
is a Morse knot. -/
theorem isMorse_component_hopfLink : (hopfLink.component 1).IsMorse := by
  intro i t
  exact sin_nondegenerate t

/-- Example. The hump `(cos t, 0, sin t + cos² t - 1/2)`, a trivial knot on which the height has
four critical points, is a Morse knot. -/
theorem exists_isMorse_hump :
    ∃ H : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, H 0 t = !₂[Real.cos t, 0, Real.sin t + Real.cos t ^ 2 - 1 / 2]) ∧
        unknot.IsotopicB H ∧ H.IsMorse := by
  obtain ⟨H, h1, h2, h3, -⟩ := exists_hump
  refine ⟨H, h1, h2, fun i t => ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  exact h3 t

/-- The Morse condition is not the strict Morse condition: the trefoil is a Morse knot on which
the points of parameters `π / 6` and `5π / 6` are two distinct critical points of the height
with the same critical value. -/
theorem leftTrefoil_critical_values_coincide :
    leftTrefoil.IsMorse ∧ deriv (leftTrefoil.height 0) (Real.pi / 6) = 0 ∧
      deriv (leftTrefoil.height 0) (5 * Real.pi / 6) = 0 ∧
      leftTrefoil.height 0 (Real.pi / 6) = leftTrefoil.height 0 (5 * Real.pi / 6) ∧
      leftTrefoil 0 (Real.pi / 6) ≠ leftTrefoil 0 (5 * Real.pi / 6) := by
  refine ⟨_root_.Knot.isMorse_leftTrefoil, ?_, ?_, ?_, leftTrefoil_pi_div_six_ne⟩
  · rw [height_leftTrefoil]
    exact deriv_sin_three_pi_div_six
  · rw [height_leftTrefoil]
    exact deriv_sin_three_five_pi_div_six
  · change Real.sin (3 * (Real.pi / 6)) = Real.sin (3 * (5 * Real.pi / 6))
    rw [sin_three_pi_div_six, sin_three_five_pi_div_six]

/-- Non-example. The circle `(cos t, sin t, sin³ t)` is not a Morse knot, although the critical
points of the height on it are isolated: the height `sin³ t` has an inflection point at `t = 0`,
a degenerate critical point. -/
theorem not_isMorse_cubicCircle :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, C 0 t = !₂[Real.cos t, Real.sin t, Real.sin t ^ 3]) ∧ ¬ C.IsMorse := by
  refine ⟨cubicCircle, fun _ => rfl, fun h => ?_⟩
  have h0 := h 0 0
  have e : cubicCircle.height 0 = fun t => Real.sin t ^ 3 := rfl
  rw [e, deriv_deriv_sin_cube, deriv_sin_cube] at h0
  simp at h0

/-- Edge case. The link without components is a Morse link. -/
theorem isMorse_of_zero (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.IsMorse :=
  fun i => i.elim0

/-- Values. The tilted plane circle `(cos t, sin t, a cos t + b sin t)`, a trivial knot, is a
Morse knot exactly when the tilt is not zero. -/
theorem exists_tiltedCircle_isMorse_iff (a b : ℝ) :
    ∃ C : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, C 0 t = !₂[Real.cos t, Real.sin t, a * Real.cos t + b * Real.sin t]) ∧
        unknot.IsotopicB C ∧ (C.IsMorse ↔ a ≠ 0 ∨ b ≠ 0) := by
  have hC : ∀ t, unknot.shear a b 0 t =
      !₂[Real.cos t, Real.sin t, a * Real.cos t + b * Real.sin t] := by
    intro t
    rw [Link.shear_apply]
    change shearMap a b (unknotCurve t) = _
    ext j
    fin_cases j <;> simp [unknotCurve]
  refine ⟨unknot.shear a b, hC, unknot.isotopic_shear a b, ?_⟩
  have hh : (unknot.shear a b).height 0 = fun t => a * Real.cos t + b * Real.sin t := by
    funext t
    change (unknot.shear a b 0 t) 2 = _
    rw [hC t]
    rfl
  have h1 : deriv (fun t => a * Real.cos t + b * Real.sin t) =
      fun t => -(a * Real.sin t) + b * Real.cos t := by
    funext t
    have hd : HasDerivAt (fun t => a * Real.cos t + b * Real.sin t)
        (a * -Real.sin t + b * Real.cos t) t :=
      ((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b)
    rw [hd.deriv]
    ring
  have h2 : ∀ t, deriv (fun t => -(a * Real.sin t) + b * Real.cos t) t =
      -(a * Real.cos t) - b * Real.sin t := by
    intro t
    have hd : HasDerivAt (fun t => -(a * Real.sin t) + b * Real.cos t)
        (-(a * Real.cos t) + b * -Real.sin t) t :=
      (((Real.hasDerivAt_sin t).const_mul a).neg).add ((Real.hasDerivAt_cos t).const_mul b)
    rw [hd.deriv]
    ring
  constructor
  · intro h
    by_contra hab
    rw [not_or, not_not, not_not] at hab
    have h0 := h 0 0
    rw [hh, h1, h2, hab.1, hab.2] at h0
    simp at h0
  · intro hab i t
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [hh, h1, h2]
    intro h3 h4
    have hs := Real.sin_sq_add_cos_sq t
    have ha : a = 0 := by
      have : a * (Real.sin t ^ 2 + Real.cos t ^ 2) = 0 := by
        linear_combination (-Real.sin t) * h3 - Real.cos t * h4
      rw [hs, mul_one] at this
      exact this
    have hb : b = 0 := by
      have : b * (Real.sin t ^ 2 + Real.cos t ^ 2) = 0 := by
        linear_combination Real.cos t * h3 - Real.sin t * h4
      rw [hs, mul_one] at this
      exact this
    rcases hab with h | h
    · exact h ha
    · exact h hb

/-! ### Properties -/

/-- Every link in `ℝ³` is isotopic to a Morse link: the Morse links represent all isotopy
classes. -/
theorem exists_isotopic_isMorse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse :=
  L.exists_isotopic_nondegenerate

/-- On a Morse link the height has finitely many critical points on each component: finitely many
critical parameters in a period. -/
theorem finite_critical {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (i : Fin n) :
    {t ∈ Set.Icc 0 (2 * Real.pi) | deriv (L.height i) t = 0}.Finite :=
  hL.finite_critical i

/-- On a Morse link the local maxima of the height are the critical points with negative second
derivative. -/
theorem isLocalMax_iff {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (i : Fin n) (t : ℝ) :
    IsLocalMax (L.height i) t ↔
      deriv (L.height i) t = 0 ∧ deriv (deriv (L.height i)) t < 0 :=
  hL.isLocalMax_iff i t

/-- A link is a Morse link if and only if each of its components is a Morse knot. -/
theorem isMorse_iff_component
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsMorse ↔ ∀ i, (L.component i).IsMorse :=
  L.isMorse_iff_component

/-- Relabelling the components does not affect the Morse condition. -/
theorem isMorse_reindex (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).IsMorse ↔ L.IsMorse :=
  L.isMorse_reindex σ

/-- Reversing the orientation of all components does not affect the Morse condition. -/
theorem isMorse_reverse (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.IsMorse ↔ L.IsMorse :=
  L.isMorse_reverse

/-- The mirror image of a Morse link is a Morse link, and conversely. -/
theorem isMorse_mirror (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.IsMorse ↔ L.IsMorse :=
  L.isMorse_mirror

/-- Example. The right trefoil `((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, -sin 3t)` the mirror image of the left one, is a Morse knot. -/
theorem isMorse_rightTrefoil :
    (∀ t, rightTrefoil 0 t = !₂[(2 + Real.cos (3 * t)) * Real.cos (2 * t),
      (2 + Real.cos (3 * t)) * Real.sin (2 * t), -Real.sin (3 * t)]) ∧ rightTrefoil.IsMorse :=
  ⟨fun _ => rfl, (isMorse_mirror leftTrefoil).2 isMorse_leftTrefoil.2⟩

/-- The Morse condition only depends on the heights: two links whose components have the same
third coordinates are Morse links together. -/
theorem isMorse_congr_height
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∀ i t, L i t 2 = L' i t 2) : L.IsMorse ↔ L'.IsMorse := by
  have e : L.height = L'.height := funext fun i => funext fun t => h i t
  unfold Link.IsMorse
  rw [e]

/-- Rotating a link about the vertical axis does not affect the Morse condition. -/
theorem isMorse_rotZ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (θ : ℝ) : (L.rotZ θ).IsMorse ↔ L.IsMorse :=
  Iff.rfl

/-- The Morse condition does not depend on the parametrization: reparametrizing the components of
a Morse link by lifts of orientation-preserving diffeomorphisms of the circle gives a Morse
link. -/
theorem isMorse_reparam {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsMorse) (φ : Fin n → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    (L.reparam φ hφ hpos hper).IsMorse :=
  hL.reparam φ hφ hpos hper

/-- On each component of a Morse link the height has as many local maxima as local minima, in a
period of the parameter: `n` maxima and `n` minima. -/
theorem encard_isLocalMax_eq_encard_isLocalMin
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (hL : L.IsMorse)
    (i : Fin n) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax (L.height i) t}.encard =
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMin (L.height i) t}.encard := by
  have h := NondegenerateCritical.encard_isLocalMax_eq_encard_isLocalMin
    ((L.contDiff_height i).of_le (by norm_cast)) (hL i) (L.periodic_height i) Real.two_pi_pos 0
  rw [zero_add] at h
  exact h

/-- A Morse knot on which the height has `n` maxima has bridge number at most `n`. -/
theorem bridgeNumber_le_of_isMorse
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    {m : ℕ} (h : (heightMaxima K).encard = m) : bridgeNumber K ≤ m :=
  Nat.sInf_le ⟨K, Link.IsotopicB.refl K, hK, h⟩

/-- Every Morse knot is isotopic to a Morse knot with as many maxima on which no two critical
points are at the same height: two critical parameters at the same height are parameters of one
point of the knot. -/
theorem exists_isotopic_isMorse_distinct_critical_values
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧
      (∀ s t, deriv (K'.height 0) s = 0 → deriv (K'.height 0) t = 0 →
        K'.height 0 s = K'.height 0 t → K' 0 s = K' 0 t) ∧
      (heightMaxima K').encard = (heightMaxima K).encard :=
  K.exists_isotopic_isMorse_distinct_critical_values hK

/-- Bridge position.  The maxima of a Morse knot can be raised above its minima: every Morse knot
is isotopic to a Morse knot with as many maxima for which a horizontal plane, at the height `c`,
has all the maxima of the height above it and all the minima below it. -/
theorem exists_isotopic_isMorse_bridgePosition
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    ∃ K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' ∧ K'.IsMorse ∧ (heightMaxima K').encard = (heightMaxima K).encard ∧
      ∃ c, (∀ t, IsLocalMax (K'.height 0) t → c < K'.height 0 t) ∧
        ∀ t, IsLocalMin (K'.height 0) t → K'.height 0 t < c :=
  hK.exists_isotopic_bridgePosition

/-- The link with critical points of functions on manifolds: a link is a Morse link exactly when
every critical point of the height along each component, a real function on the parameter line, is
a non-degenerate critical point in the sense of `Manifold.IsNondegenerateCriticalPointB`. -/
theorem isMorse_iff_forall_isNondegenerateCriticalPoint
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.IsMorse ↔ ∀ i t, Manifold.IsCriticalPoint 𝓘(ℝ, ℝ) (L.height i) t →
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ) (L.height i) t := by
  have hd : ∀ i t, DifferentiableAt ℝ (L.height i) t := fun i t =>
    (L.contDiff_height i).differentiable (by simp) t
  have h1 : ∀ i t, fderiv ℝ (L.height i) t = 0 ↔ deriv (L.height i) t = 0 := by
    intro i t
    constructor
    · intro h; simp [← fderiv_apply_one_eq_deriv, h]
    · intro h; ext; simp [fderiv_eq_smul_deriv, h]
  have h2 : ∀ i t, (∀ u : ℝ, u ≠ 0 → ∃ v : ℝ, fderiv ℝ (fderiv ℝ (L.height i)) t u v ≠ 0) ↔
      deriv (deriv (L.height i)) t ≠ 0 := by
    intro i t
    constructor
    · intro h
      obtain ⟨v, hv⟩ := h 1 one_ne_zero
      rw [SecondDerivative.fderiv_fderiv_real] at hv
      exact fun h0 => hv (by rw [h0, mul_zero])
    · intro h u hu
      exact ⟨1, by rw [SecondDerivative.fderiv_fderiv_real]; simp [hu, h]⟩
  simp only [Link.IsMorse, Manifold.isCriticalPoint_iff_fderiv,
    Manifold.isNondegenerateCriticalPoint_iff_fderiv, h1, h2, hd, true_and]
  exact ⟨fun h i t ht => ⟨ht, h i t ht⟩, fun h i t ht => (h i t ht).2⟩

end MorseSanity

end Knot
