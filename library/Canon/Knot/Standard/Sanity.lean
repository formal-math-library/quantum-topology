/-
Tests for `Canon.Knot.Standard`: the standard knots and links of Euclidean 3-space and mirror
images.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.TrefoilCrossings
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.OnceAround
import Canon.Lemmas.Knot.TrefoilGroup
import Canon.Lemmas.Knot.GaussLinking
import Canon.Lemmas.Knot.FigureEightTwist
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.TrivialLink

namespace Knot

namespace Standard

namespace Sanity

open Real
open scoped Manifold ContDiff

/-! ### The unknot -/

/-- The unknot is the plane circle `x = cos t`, `y = sin t`, `z = 0`. -/
theorem unknot_apply (t : ℝ) : unknot 0 t = !₂[cos t, sin t, 0] := rfl

/-- After a quarter of a turn the unknot has gone from `(1, 0, 0)` to `(0, 1, 0)`: the circle is
run counterclockwise. -/
theorem unknot_apply_pi_div_two : unknot 0 0 = !₂[1, 0, 0] ∧ unknot 0 (π / 2) = !₂[0, 1, 0] := by
  constructor
  · rw [unknot_apply, cos_zero, sin_zero]
  · rw [unknot_apply, cos_pi_div_two, sin_pi_div_two]

/-- The velocity of the unknot at the parameter `t` is `(-sin t, cos t, 0)`. -/
theorem hasDerivAt_unknot (t : ℝ) :
    HasDerivAt (unknot 0) (!₂[-sin t, cos t, 0] : EuclideanSpace ℝ (Fin 3)) t :=
  hasDerivAt_unknotCurve t

/-- The unknot runs counterclockwise, as the boundary of the unit disc of the plane `z = 0`: its
position followed by its velocity is a positively oriented pair of directions of the plane. -/
theorem unknot_boundary_orientation (t : ℝ) :
    unknot 0 t 0 * deriv (unknot 0) t 1 - unknot 0 t 1 * deriv (unknot 0) t 0 = 1 := by
  rw [(hasDerivAt_unknot t).deriv]
  show cos t * cos t - sin t * (-sin t) = 1
  nlinarith [sin_sq_add_cos_sq t]

/-- The image of the unknot is the unit circle of the plane `z = 0`. -/
theorem carrier_unknot : unknot.carrier = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} := by
  ext p
  rw [Link.mem_carrier]
  have h := Set.ext_iff.1 (range_xyCircle 0) p
  rw [← unknotCurve_eq_xyCircle] at h
  simp only [sub_zero] at h
  constructor
  · rintro ⟨i, t, rfl⟩
    exact h.1 ⟨t, rfl⟩
  · intro hp
    obtain ⟨t, ht⟩ := h.2 hp
    exact ⟨0, t, ht⟩

/-- The unknot is its own mirror image, as a parametrized knot. -/
theorem mirror_unknot : unknot.mirror = unknot := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

/-- The reverse of the unknot is the same circle run clockwise. -/
theorem reverse_unknot_apply (t : ℝ) : unknot.reverse 0 t = !₂[cos t, -sin t, 0] := by
  show unknotCurve (-t) = _
  rw [unknotCurve, cos_neg, sin_neg]

/-- The unknot is invertible: the half turn about the first axis carries it to its reverse. -/
theorem reverse_unknot_isotopic : unknot.reverse.IsotopicB unknot := by
  refine Link.isotopic_of_halfTurn_first_axis fun i t => ?_
  show unknotCurve t = !₂[unknotCurve (-t) 0, -(unknotCurve (-t) 1), -(unknotCurve (-t) 2)]
  ext j
  fin_cases j <;> simp [unknotCurve]

/-! ### The trivial link -/

/-- The `i`-th component of the trivial link is the circle of diameter `1/2` of the plane `z = 0`
with centre the lattice point `(i, 0, 0)`, run counterclockwise. -/
theorem trivialLink_apply (n : ℕ) (i : Fin n) (t : ℝ) :
    trivialLink n i t = !₂[(i : ℝ) + cos t / 4, sin t / 4, 0] := rfl

/-- The circle `i` of the trivial link starts at `(i + 1/4, 0, 0)` and after a quarter of a turn is
at `(i, 1/4, 0)`: it passes through points at distance `1/4` from `(i, 0, 0)`, counterclockwise. -/
theorem trivialLink_apply_pi_div_two (n : ℕ) (i : Fin n) :
    trivialLink n i 0 = !₂[(i : ℝ) + 1 / 4, 0, 0] ∧
      trivialLink n i (π / 2) = !₂[(i : ℝ), 1 / 4, 0] := by
  constructor
  · rw [trivialLink_apply, cos_zero, sin_zero, zero_div]
  · rw [trivialLink_apply, cos_pi_div_two, sin_pi_div_two, zero_div, add_zero]

/-- The trivial link with one component is the unknot shrunk four times: the circle of diameter
`1/2` about the origin. -/
theorem trivialLink_one_apply (t : ℝ) : trivialLink 1 0 t = (1 / 4 : ℝ) • unknot 0 t := by
  ext j
  fin_cases j
  · show ((0 : Fin 1) : ℝ) + cos t / 4 = 1 / 4 * cos t
    simp
    ring
  · show sin t / 4 = 1 / 4 * sin t
    ring
  · show (0 : ℝ) = 1 / 4 * 0
    ring

/-- The trivial link with one component is an unknot. -/
theorem isUnknot_trivialLink_one : (trivialLink 1).IsUnknot :=
  trivialLink_one_isotopic_unknot

/-- The first `m` components of the trivial link with `n` components form the trivial link with
`m` components. -/
theorem sublink_trivialLink {m n : ℕ} (h : m ≤ n) :
    (trivialLink n).sublink (Fin.castLEEmb h) = trivialLink m := by
  ext i t
  rfl

/-- The image of the trivial link with `n` components is the union of the `n` circles of radius
`1/4` of the plane `z = 0` with centres `(i, 0, 0)`, `i = 0, …, n - 1`. -/
theorem carrier_trivialLink (n : ℕ) :
    (trivialLink n).carrier =
      {p | ∃ i : Fin n, (p 0 - (i : ℝ)) ^ 2 + p 1 ^ 2 = 1 / 16 ∧ p 2 = 0} := by
  ext p
  rw [Link.mem_carrier]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, ?_, rfl⟩
    show ((i : ℝ) + cos t / 4 - (i : ℝ)) ^ 2 + (sin t / 4) ^ 2 = 1 / 16
    nlinarith [sin_sq_add_cos_sq t]
  · rintro ⟨i, h1, h2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq
      (x := 4 * (p 0 - (i : ℝ))) (y := 4 * p 1) (by nlinarith)
    refine ⟨i, t, ?_⟩
    ext j
    fin_cases j
    · show (i : ℝ) + cos t / 4 = p 0
      rw [hc]
      ring
    · show sin t / 4 = p 1
      rw [hs]
      ring
    · exact h2.symm

/-- The trivial link without components is empty. -/
theorem carrier_trivialLink_zero : (trivialLink 0).carrier = ∅ :=
  Link.carrier_eq_empty _

/-- No component of the trivial link meets the flat disc spanned by another component: the
circles are unlinked. -/
theorem trivialLink_not_mem_disc (n : ℕ) {i j : Fin n} (h : i ≠ j) (t : ℝ) :
    1 / 16 < (trivialLink n j t 0 - (i : ℝ)) ^ 2 + trivialLink n j t 1 ^ 2 := by
  show 1 / 16 < ((j : ℝ) + cos t / 4 - (i : ℝ)) ^ 2 + (sin t / 4) ^ 2
  have hij : (i : ℤ) ≠ (j : ℤ) := fun h' => h (Fin.ext (by exact_mod_cast h'))
  have hd : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |(j : ℤ) - (i : ℤ)| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hij))
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|(j : ℤ) - (i : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa using h2
  have hc := abs_cos_le_one t
  have hs := sin_sq_add_cos_sq t
  rcases le_abs.1 hd with h1 | h1
  · nlinarith [abs_le.1 hc]
  · nlinarith [abs_le.1 hc]

/-- Each circle of the trivial link is oriented as the boundary of the disc that it bounds in the
plane `z = 0`: the vector from the centre to a point of the circle followed by the velocity at
that point is a positively oriented pair of directions of the plane. -/
theorem trivialLink_boundary_orientation (n : ℕ) (i : Fin n) (t : ℝ) :
    (trivialLink n i t 0 - (i : ℝ)) * deriv (trivialLink n i) t 1
      - trivialLink n i t 1 * deriv (trivialLink n i) t 0 = 1 / 16 := by
  have hd : deriv (trivialLink n i) t = (1 / 4 : ℝ) • !₂[-sin t, cos t, 0] :=
    (hasDerivAt_latticeCircle _ t).deriv
  rw [hd]
  show ((i : ℝ) + cos t / 4 - (i : ℝ)) * (1 / 4 * cos t) - sin t / 4 * (1 / 4 * -sin t) = 1 / 16
  nlinarith [sin_sq_add_cos_sq t]

/-- The trivial link is its own mirror image, as a parametrized link. -/
theorem mirror_trivialLink (n : ℕ) : (trivialLink n).mirror = trivialLink n := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(0 : ℝ) = 0
    exact neg_zero

/-- Any `n` unit circles of the plane `z = 0` centred on the first axis and run counterclockwise
form a trivial link, whatever their centres and their order: they can be moved to the centres
`(3 i, 0, 0)`, and then each circle is shrunk to the radius `1/4` while its centre moves to
`(i, 0, 0)`. -/
theorem isotopic_trivialLink_of_circles {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (c : Fin n → ℝ)
    (hL : ∀ i t, L i t = !₂[c i + cos t, sin t, 0]) : L.IsotopicB (trivialLink n) :=
  (Link.isotopic_of_xyCircle L (unlink n) c (fun i => 3 * (i : ℝ)) hL fun _ _ => rfl).trans
    (unlink_isotopic_trivialLink n)

/-- The link `Knot.unlink n` of the unit circles with centres `(3 i, 0, 0)`, on which the explicit
constructions of the library are built, is a trivial link, and its `i`-th circle is the circle
`t ↦ (3 i + cos t, sin t, 0)`. -/
theorem unlink_isotopic_trivialLink_apply (n : ℕ) :
    (unlink n).IsotopicB (trivialLink n) ∧
      ∀ (i : Fin n) (t : ℝ), unlink n i t = !₂[3 * (i : ℝ) + cos t, sin t, 0] :=
  ⟨unlink_isotopic_trivialLink n, fun _ _ => rfl⟩

/-- Relabelling the components of the trivial link gives an isotopic link. -/
theorem reindex_trivialLink_isotopic (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((trivialLink n).reindex σ).IsotopicB (trivialLink n) :=
  ((trivialLink_isotopic_unlink n).reindex σ).trans
    (isotopic_trivialLink_of_circles _ (fun i => 3 * ((σ i : ℕ) : ℝ)) fun _ _ => rfl)

/-- Reversing some of the components of the trivial link gives an isotopic link. -/
theorem reorient_trivialLink_isotopic (n : ℕ) (ε : Fin n → Bool) :
    ((trivialLink n).reorient ε).IsotopicB (trivialLink n) :=
  ((trivialLink_isotopic_unlink n).reorient ε).trans
    ((Link.reorient_isotopic_of_xyCircle (unlink n) (fun i => 3 * (i : ℝ)) (fun _ _ => rfl) ε).trans
      (unlink_isotopic_trivialLink n))

/-- A link is trivial as an unoriented link, that is up to relabelling and reversing components,
exactly when it is isotopic to the trivial link as a parametrized link. -/
theorem unorientedEquivalent_trivialLink_iff {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.UnorientedEquivalent (trivialLink n) ↔ L.IsotopicB (trivialLink n) := by
  constructor
  · rintro ⟨σ, ε, h⟩
    have h1 : (L.reindex σ).IsotopicB ((trivialLink n).reorient ε) := by
      have := h.reorient ε
      rwa [Link.reorient_reorient_self] at this
    have h2 : (L.reindex σ).IsotopicB (trivialLink n) :=
      h1.trans (reorient_trivialLink_isotopic n ε)
    have h3 : ((L.reindex σ).reindex σ⁻¹).IsotopicB ((trivialLink n).reindex σ⁻¹) :=
      h2.reindex σ⁻¹
    rw [Link.reindex_reindex] at h3
    have h4 : L.reindex (σ * σ⁻¹) = L := by rw [mul_inv_cancel, Link.reindex_one]
    rw [h4] at h3
    exact h3.trans (reindex_trivialLink_isotopic n σ⁻¹)
  · intro h
    exact h.equivalent.unorientedEquivalent

/-- Every sublink of the trivial link is trivial: the `m` circles chosen by `f`, in the order in
which `f` lists them, form a link isotopic to the trivial link with `m` components. -/
theorem sublink_trivialLink_isotopic {m n : ℕ} (f : Fin m ↪ Fin n) :
    ((trivialLink n).sublink f).IsotopicB (trivialLink m) :=
  ((trivialLink_isotopic_unlink n).sublink f).trans
    (isotopic_trivialLink_of_circles _ (fun i => 3 * ((f i : ℕ) : ℝ)) fun _ _ => rfl)

/-- Any two circles of the trivial link have Gauss linking integral `0`: their linking number
vanishes. -/
theorem linkingIntegral_trivialLink (n : ℕ) (i j : Fin n) :
    linkingIntegral (trivialLink n i) (trivialLink n j) = 0 :=
  GaussLinking.gaussLinking_eq_zero_of_coplanar (k := 0) (fun _ => rfl) (fun _ => rfl)

/-! ### The Hopf link -/

/-- The two components of the Hopf link: the unit circle of the plane `z = 0` with centre the
origin, and the unit circle of the plane `y = 0` with centre `(1, 0, 0)`. -/
theorem hopfLink_apply (t : ℝ) :
    hopfLink 0 t = !₂[cos t, sin t, 0] ∧ hopfLink 1 t = !₂[1 + cos t, 0, sin t] := by
  constructor
  · show hopfCurve 0 t = _
    rw [hopfCurve_zero]
    rfl
  · show hopfCurve 1 t = _
    rw [hopfCurve_one]
    rfl

/-- The first component of the Hopf link is the unknot. -/
theorem component_hopfLink_zero : hopfLink.component 0 = unknot := by
  refine Link.ext fun i t => ?_
  show hopfCurve 0 t = unknotCurve t
  rw [hopfCurve_zero]

/-- Each circle of the Hopf link passes through the centre of the other: the first through
`(1, 0, 0)`, the second through the origin. -/
theorem hopfLink_through_centres : hopfLink 0 0 = !₂[1, 0, 0] ∧ hopfLink 1 π = 0 := by
  constructor
  · rw [(hopfLink_apply 0).1, cos_zero, sin_zero]
  · rw [(hopfLink_apply π).2, cos_pi, sin_pi]
    ext j
    fin_cases j
    · show (1 : ℝ) + -1 = 0
      norm_num
    · rfl
    · rfl

/-- The image of the Hopf link is the union of the two circles. -/
theorem carrier_hopfLink :
    hopfLink.carrier = {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ p 2 = 0} ∪
      {p | (p 0 - 1) ^ 2 + p 2 ^ 2 = 1 ∧ p 1 = 0} := by
  ext p
  rw [Link.mem_carrier]
  have h0 := Set.ext_iff.1 (range_xyCircle 0) p
  rw [← unknotCurve_eq_xyCircle, ← hopfCurve_zero] at h0
  simp only [sub_zero] at h0
  have h1 := Set.ext_iff.1 (range_xzCircle 1) p
  rw [← hopfCurve_one] at h1
  constructor
  · rintro ⟨i, t, rfl⟩
    fin_cases i
    · exact Or.inl (h0.1 ⟨t, rfl⟩)
    · exact Or.inr (h1.1 ⟨t, rfl⟩)
  · rintro (hp | hp)
    · obtain ⟨t, ht⟩ := h0.2 hp
      exact ⟨0, t, ht⟩
    · obtain ⟨t, ht⟩ := h1.2 hp
      exact ⟨1, t, ht⟩

/-- The mirror image of the Hopf link is the Hopf link with the second circle reversed. -/
theorem mirror_hopfLink : hopfLink.mirror = hopfLink.reorient ![false, true] := by
  ext i t j
  fin_cases i
  · show mirrorMap (hopfCurve 0 t) j = hopfCurve 0 t j
    rw [hopfCurve_zero]
    fin_cases j
    · rfl
    · rfl
    · show -(0 : ℝ) = 0
      exact neg_zero
  · show mirrorMap (hopfCurve 1 t) j = hopfCurve 1 (-t) j
    rw [hopfCurve_one]
    fin_cases j
    · show 1 + cos t = 1 + cos (-t)
      rw [cos_neg]
    · rfl
    · show -sin t = sin (-t)
      rw [sin_neg]

/-- At the centre of the first circle the second circle of the Hopf link runs downwards. -/
theorem hasDerivAt_hopfLink_one_pi :
    HasDerivAt (hopfLink 1) (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) π := by
  have h : hopfLink 1 = xzCircle 1 := hopfCurve_one
  rw [h]
  have h' := hasDerivAt_xzCircle 1 π
  rwa [sin_pi, cos_pi, neg_zero] at h'

/-- Both circles of the Hopf link are unknots: the first is the plane circle, and a quarter turn
about the first axis and a translation carry the second to it. -/
theorem isUnknot_component_hopfLink (i : Fin 2) : (hopfLink.component i).IsUnknot := by
  fin_cases i
  · exact Link.IsotopicB.of_eq component_hopfLink_zero
  refine Link.isotopic_of_rotation_first_axis_add (-(π / 2)) (!₂[-1, 0, 0]) fun i t => ?_
  show unknotCurve t = !₂[hopfCurve 1 t 0, hopfCurve 1 t 1 * cos (-(π / 2))
    - hopfCurve 1 t 2 * sin (-(π / 2)), hopfCurve 1 t 1 * sin (-(π / 2))
    + hopfCurve 1 t 2 * cos (-(π / 2))] + !₂[-1, 0, 0]
  rw [hopfCurve_one, cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two]
  ext j
  fin_cases j <;> simp [unknotCurve, xzCircle]

/-- The Hopf link is invertible: the half turn about the first axis reverses both circles. -/
theorem reverse_hopfLink_isotopic : hopfLink.reverse.IsotopicB hopfLink := by
  refine Link.isotopic_of_halfTurn_first_axis fun i t => ?_
  show hopfCurve i t = !₂[hopfCurve i (-t) 0, -(hopfCurve i (-t) 1), -(hopfCurve i (-t) 2)]
  fin_cases i
  · show hopfCurve 0 t = !₂[hopfCurve 0 (-t) 0, -(hopfCurve 0 (-t) 1), -(hopfCurve 0 (-t) 2)]
    rw [hopfCurve_zero]
    ext j
    fin_cases j <;> simp [unknotCurve]
  · show hopfCurve 1 t = !₂[hopfCurve 1 (-t) 0, -(hopfCurve 1 (-t) 1), -(hopfCurve 1 (-t) 2)]
    rw [hopfCurve_one]
    ext j
    fin_cases j <;> simp [xzCircle]

/-- The Hopf link is symmetric: exchanging its two circles gives an isotopic link.  A quarter
turn about the first axis, a half turn about the third axis and a translation exchange the two
circles and reverse both. -/
theorem reindex_hopfLink_isotopic : (hopfLink.reindex (Equiv.swap 0 1)).IsotopicB hopfLink := by
  have h0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h1 : ‖(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h2 : ‖(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have h01 : inner ℝ (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  have h12 : inner ℝ (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by simp [EuclideanSpace.inner_single_left]
  have i₁ := Link.isotopic_of_planeRotation_add (L := hopfLink)
    (L' := hopfLink.mapAffine _
      (InnerProductGeometry.planeRotationEquiv _ _ h1 h2 h12 (π / 2)).injective 0)
    h1 h2 h12 (π / 2) 0 fun _ _ => rfl
  have i₂ := Link.isotopic_of_planeRotation_add
    (L := hopfLink.mapAffine _
      (InnerProductGeometry.planeRotationEquiv _ _ h1 h2 h12 (π / 2)).injective 0)
    (L' := (hopfLink.mapAffine _
      (InnerProductGeometry.planeRotationEquiv _ _ h1 h2 h12 (π / 2)).injective 0).mapAffine _
      (InnerProductGeometry.planeRotationEquiv _ _ h0 h1 h01 π).injective !₂[1, 0, 0])
    h0 h1 h01 π !₂[1, 0, 0] fun _ _ => rfl
  have i₃ : ((hopfLink.reindex (Equiv.swap 0 1)).reverse).IsotopicB
      ((hopfLink.mapAffine _
        (InnerProductGeometry.planeRotationEquiv _ _ h1 h2 h12 (π / 2)).injective 0).mapAffine _
        (InnerProductGeometry.planeRotationEquiv _ _ h0 h1 h01 π).injective !₂[1, 0, 0]) := by
    have hA : ∀ t : ℝ, InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 1 (1 : ℝ)) π
        (InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
          (EuclideanSpace.single 2 (1 : ℝ)) (π / 2) (hopfCurve 0 t) + 0) + !₂[1, 0, 0]
        = hopfCurve 1 (-(t + -π)) := by
      intro t
      have e : -(t + -π) = π - t := by ring
      rw [add_zero, planeRotation_single_one_two, planeRotation_single_zero_one, cos_pi, sin_pi,
        cos_pi_div_two, sin_pi_div_two, e, hopfCurve_zero, hopfCurve_one]
      ext j
      fin_cases j <;> simp [unknotCurve, xzCircle, cos_pi_sub, sin_pi_sub]
      ring
    have hB : ∀ t : ℝ, InnerProductGeometry.planeRotation (EuclideanSpace.single 0 (1 : ℝ))
        (EuclideanSpace.single 1 (1 : ℝ)) π
        (InnerProductGeometry.planeRotation (EuclideanSpace.single 1 (1 : ℝ))
          (EuclideanSpace.single 2 (1 : ℝ)) (π / 2) (hopfCurve 1 t) + 0) + !₂[1, 0, 0]
        = hopfCurve 0 (-(t + -π)) := by
      intro t
      have e : -(t + -π) = π - t := by ring
      rw [add_zero, planeRotation_single_one_two, planeRotation_single_zero_one, cos_pi, sin_pi,
        cos_pi_div_two, sin_pi_div_two, e, hopfCurve_zero, hopfCurve_one]
      ext j
      fin_cases j <;> simp [unknotCurve, xzCircle, cos_pi_sub, sin_pi_sub]
    refine Link.isotopic_shift (fun _ => -π) fun i t => ?_
    fin_cases i
    · exact hA t
    · exact hB t
  have i₄ : hopfLink.reverse.IsotopicB (hopfLink.reindex (Equiv.swap 0 1)) := by
    have := ((i₁.trans i₂).trans i₃.symm).reverse
    rwa [Link.reverse_reverse] at this
  exact (reverse_hopfLink_isotopic.symm.trans i₄).symm

/-- Reversing the first circle of the Hopf link instead of the second also gives its mirror image,
up to isotopy. -/
theorem reorient_hopfLink_isotopic_mirror :
    (hopfLink.reorient ![true, false]).IsotopicB hopfLink.mirror := by
  have h : hopfLink.reorient ![true, false] = hopfLink.reverse.reorient ![false, true] := by
    refine Link.ext fun i t => ?_
    fin_cases i
    · rfl
    · show hopfCurve 1 t = hopfCurve 1 (- -t)
      rw [neg_neg]
  rw [h, mirror_hopfLink]
  exact reverse_hopfLink_isotopic.reorient _

/-- The Gauss linking integral of the two circles of the Hopf link is `-4π`: with the chosen
orientations their linking number is `-1`. -/
theorem linkingIntegral_hopfLink : linkingIntegral (hopfLink 0) (hopfLink 1) = -(4 * π) :=
  linkingIntegral_hopfCurve (by decide)

/-- The Hopf link is not trivial: it is not isotopic to the trivial link with two components,
because the Gauss linking integral does not change along an isotopy. -/
theorem hopfLink_not_isotopic_trivialLink : ¬ hopfLink.IsotopicB (trivialLink 2) := by
  rintro ⟨F, hF, h0, h1⟩
  have h := linkingIntegral_eq_of_contMDiff_family (F := fun u i t => F u i t) hF
    (fun u i => (F u).periodic i) (fun u i j s t h => ((F u).injective h).1)
    (i := 0) (j := 1) (by decide) 0 1
  rw [h0, h1, linkingIntegral_hopfLink, linkingIntegral_trivialLink] at h
  linarith [pi_pos]

/-! ### Mirror images -/

section Mirror

variable {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The mirror image changes the sign of the third coordinate of every point. -/
theorem mirror_apply (i : Fin n) (t : ℝ) :
    L.mirror i t = !₂[L i t 0, L i t 1, -(L i t 2)] := rfl

/-- The components of the mirror image are the reflections of the components in the plane
`z = 0`, the orthogonal complement of the third basis vector. -/
theorem mirror_apply_eq_reflection (i : Fin n) (t : ℝ) :
    L.mirror i t = (ℝ ∙ (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection
      (L i t) := by
  rw [InnerProductGeometry.reflection_orthogonal_single_two]
  rfl

/-- Taking the mirror image is an involution. -/
theorem mirror_mirror : L.mirror.mirror = L := by
  ext i t j
  fin_cases j
  · rfl
  · rfl
  · show -(-(L i t 2)) = L i t 2
    exact neg_neg _

/-- Taking the mirror image commutes with reversing the orientation. -/
theorem mirror_reverse : L.mirror.reverse = L.reverse.mirror := rfl

/-- The mirror image of a link is the set of reflected points. -/
theorem carrier_mirror :
    L.mirror.carrier = {p | !₂[p 0, p 1, -p 2] ∈ L.carrier} := by
  ext p
  simp only [Link.mem_carrier, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    refine ⟨i, t, ?_⟩
    ext j
    fin_cases j
    · rfl
    · rfl
    · show L i t 2 = -(-(L i t 2))
      exact (neg_neg _).symm
  · rintro ⟨i, t, h⟩
    refine ⟨i, t, ?_⟩
    rw [mirror_apply, h]
    ext j
    fin_cases j
    · rfl
    · rfl
    · show -(-(p 2)) = p 2
      exact neg_neg _

/-- Mirror images of isotopic links are isotopic. -/
theorem mirror_isotopic_iff
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    L.mirror.IsotopicB L'.mirror ↔ L.IsotopicB L' := by
  constructor
  · intro h
    have h' : L.mirror.mirror.IsotopicB L'.mirror.mirror := h.map _ _ _ _
    rwa [mirror_mirror, mirror_mirror] at h'
  · intro h
    exact h.map _ _ _ _

/-- The mirror image moves no distance: the reflection is an isometry. -/
theorem dist_mirror (i j : Fin n) (s t : ℝ) :
    dist (L.mirror i s) (L.mirror j t) = dist (L i s) (L j t) := by
  rw [mirror_apply_eq_reflection, mirror_apply_eq_reflection, LinearIsometryEquiv.dist_map]

/-- The reflection in any other plane gives an isotopic link: if `L'` is the image of `L` under
the reflection in the plane through the point `p` orthogonal to the unit vector `v`, then `L'` is
isotopic to the mirror image of `L`. -/
theorem mirror_isotopic_of_reflection
    (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (p v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1)
    (h : ∀ i t, L' i t = EuclideanGeometry.reflection (AffineSubspace.mk' p (ℝ ∙ v)ᗮ) (L i t)) :
    L.mirror.IsotopicB L' := by
  refine Link.isotopic_of_reflections L L.mirror L'
    (v₀ := (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (v₁ := v) (by simp) hv
    0 p (fun i t => ?_) (fun i t => ?_)
  · rw [sub_zero, ← InnerProductGeometry.reflection_orthogonal_singleton_apply (by simp)]
    exact mirror_apply_eq_reflection L i t
  · rw [h, InnerProductGeometry.reflection_mk'_orthogonal_singleton_apply hv]

/-- The mirror image changes the sign of the Gauss linking integral of any two components: linking
numbers change sign. -/
theorem linkingIntegral_mirror (i j : Fin n) :
    linkingIntegral (L.mirror i) (L.mirror j) = -linkingIntegral (L i) (L j) :=
  Knot.linkingIntegral_mirror (L i) (L j)

/-- The Hopf link, with its two circles ordered and oriented, is not isotopic to its mirror
image: the linking numbers are `-1` and `1`. -/
theorem mirror_hopfLink_not_isotopic : ¬ hopfLink.mirror.IsotopicB hopfLink := by
  rintro ⟨F, hF, h0, h1⟩
  have h := linkingIntegral_eq_of_contMDiff_family (F := fun u i t => F u i t) hF
    (fun u i => (F u).periodic i) (fun u i j s t h => ((F u).injective h).1)
    (i := 0) (j := 1) (by decide) 0 1
  rw [h0, h1, linkingIntegral_mirror, linkingIntegral_hopfLink] at h
  linarith [pi_pos]

/-- A knot can be isotopic to its mirror image: the figure eight knot
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` is a knot, and it is isotopic to its
mirror image, by the isotopy that turns the cross-sections of a solid torus around the third axis
by half a turn. -/
theorem exists_figureEight_isotopic_mirror :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = !₂[(2 + cos (2 * t)) * cos (3 * t), (2 + cos (2 * t)) * sin (3 * t),
        sin (4 * t)]) ∧ K.IsotopicB K.mirror := by
  refine ⟨Link.ofContDiff (fun _ => figureEightCurve) (fun _ => contDiff_figureEightCurve)
    (fun _ => periodic_figureEightCurve) (fun _ => deriv_figureEightCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, figureEightCurve_injective h⟩), fun _ => rfl, ?_⟩
  refine Link.isotopic_of_curveFamily _ _ (fun u _ => figureEightTwist u)
    (fun _ => contDiff_figureEightTwist) (fun u _ _ => periodic_figureEightTwist u)
    (fun u _ _ t => deriv_figureEightTwist_ne_zero u t)
    (fun u _ i j s t h => ⟨Subsingleton.elim i j, figureEightTwist_injective u h⟩)
    (fun i t => ?_) (fun i t => ?_)
  · rw [figureEightTwist_zero]
    rfl
  · rw [figureEightTwist_one]
    rfl

end Mirror

/-! ### The trefoil knots -/

/-- The left trefoil is the curve `x = (2 + cos 3t) cos 2t`, `y = (2 + cos 3t) sin 2t`,
`z = sin 3t`. -/
theorem leftTrefoil_apply (t : ℝ) :
    leftTrefoil 0 t
      = !₂[(2 + cos (3 * t)) * cos (2 * t), (2 + cos (3 * t)) * sin (2 * t), sin (3 * t)] := rfl

/-- The left trefoil lies on the standard torus: the points at distance `1` from the circle of
radius `2` in the plane `z = 0`. -/
theorem leftTrefoil_mem_torus (t : ℝ) :
    (√(leftTrefoil 0 t 0 ^ 2 + leftTrefoil 0 t 1 ^ 2) - 2) ^ 2 + leftTrefoil 0 t 2 ^ 2 = 1 :=
  trefoilCurve_mem_torus t

/-- The left trefoil has a crossing over the point `(1, √3)` of the plane `z = 0`: it passes
through `(1, √3, 1)` and through `(1, √3, -1)`. -/
theorem leftTrefoil_crossing :
    leftTrefoil 0 (π / 6) = !₂[1, √3, 1] ∧ leftTrefoil 0 (7 * π / 6) = !₂[1, √3, -1] :=
  ⟨trefoilCurve_pi_div_six, trefoilCurve_seven_pi_div_six⟩

/-- Every crossing of the left trefoil, seen from above, is negative: where the parameter `s`
lies above the parameter `t`, the direction at `s` followed by the direction at `t` is a negatively
oriented pair of directions of the plane `z = 0`. -/
theorem leftTrefoil_crossing_negative {s t : ℝ} (hx : leftTrefoil 0 s 0 = leftTrefoil 0 t 0)
    (hy : leftTrefoil 0 s 1 = leftTrefoil 0 t 1) (hz : leftTrefoil 0 t 2 < leftTrefoil 0 s 2) :
    deriv (leftTrefoil 0) s 0 * deriv (leftTrefoil 0) t 1
      - deriv (leftTrefoil 0) s 1 * deriv (leftTrefoil 0) t 0 < 0 := by
  have h := trefoilCurve_crossing_det hx hy hz
  have h' : deriv (leftTrefoil 0) s 0 * deriv (leftTrefoil 0) t 1
      - deriv (leftTrefoil 0) s 1 * deriv (leftTrefoil 0) t 0 = -24 := h
  rw [h']
  norm_num

/-- The right trefoil is the curve `x = (2 + cos 3t) cos 2t`, `y = (2 + cos 3t) sin 2t`,
`z = -sin 3t`. -/
theorem rightTrefoil_apply (t : ℝ) :
    rightTrefoil 0 t
      = !₂[(2 + cos (3 * t)) * cos (2 * t), (2 + cos (3 * t)) * sin (2 * t), -sin (3 * t)] := rfl

/-- Every crossing of the right trefoil, seen from above, is positive: where the parameter `s`
lies above the parameter `t`, the direction at `s` followed by the direction at `t` is a positively
oriented pair of directions of the plane `z = 0`. -/
theorem rightTrefoil_crossing_positive {s t : ℝ} (hx : rightTrefoil 0 s 0 = rightTrefoil 0 t 0)
    (hy : rightTrefoil 0 s 1 = rightTrefoil 0 t 1) (hz : rightTrefoil 0 t 2 < rightTrefoil 0 s 2) :
    0 < deriv (rightTrefoil 0) s 0 * deriv (rightTrefoil 0) t 1
      - deriv (rightTrefoil 0) s 1 * deriv (rightTrefoil 0) t 0 := by
  have hd : ∀ r : ℝ, deriv (rightTrefoil 0) r = mirrorMap (deriv trefoilCurve r) := fun r =>
    (mirrorMap.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_trefoilCurve r)).deriv.trans
      (by rw [(hasDerivAt_trefoilCurve r).deriv]; rfl)
  have hz' : trefoilCurve s 2 < trefoilCurve t 2 := by
    have h1 : -(trefoilCurve t 2) < -(trefoilCurve s 2) := hz
    linarith
  have h := trefoilCurve_crossing_det (s := t) (t := s) hx.symm hy.symm hz'
  rw [hd s, hd t]
  have e : ∀ v : EuclideanSpace ℝ (Fin 3), mirrorMap v 0 = v 0 ∧ mirrorMap v 1 = v 1 :=
    fun v => ⟨rfl, rfl⟩
  rw [(e _).1, (e _).2, (e _).1, (e _).2]
  linarith

/-- The mirror image of the right trefoil is the left trefoil. -/
theorem mirror_rightTrefoil : rightTrefoil.mirror = leftTrefoil :=
  mirror_mirror leftTrefoil

/-- The two trefoils are different parametrized knots: they pass a crossing at different
heights. -/
theorem leftTrefoil_ne_rightTrefoil : leftTrefoil ≠ rightTrefoil := by
  intro h
  have h1 : leftTrefoil 0 (π / 6) 2 = rightTrefoil 0 (π / 6) 2 := by rw [h]
  rw [leftTrefoil_crossing.1] at h1
  have h2 : rightTrefoil 0 (π / 6) 2 = -(leftTrefoil 0 (π / 6) 2) := rfl
  rw [h2, leftTrefoil_crossing.1] at h1
  have h3 : (1 : ℝ) = -1 := h1
  norm_num at h3

/-- The left trefoil is invertible: the half turn about the first axis carries it to its
reverse. -/
theorem reverse_leftTrefoil_isotopic : leftTrefoil.reverse.IsotopicB leftTrefoil := by
  refine Link.isotopic_of_halfTurn_first_axis fun i t => ?_
  show trefoilCurve t
    = !₂[trefoilCurve (-t) 0, -(trefoilCurve (-t) 1), -(trefoilCurve (-t) 2)]
  ext j
  fin_cases j <;> simp [trefoilCurve]

/-- The right trefoil is invertible. -/
theorem reverse_rightTrefoil_isotopic : rightTrefoil.reverse.IsotopicB rightTrefoil :=
  (mirror_isotopic_iff leftTrefoil.reverse leftTrefoil).2 reverse_leftTrefoil_isotopic

/-- The curves `x = (u + cos 3t) cos 2t`, `y = (u + cos 3t) sin 2t`, `z = sin 3t` with `u > 1`
are knots isotopic to the left trefoil, which is the case `u = 2`. -/
theorem leftTrefoil_isotopic_family {u : ℝ} (hu : 1 < u) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t
        = !₂[(u + cos (3 * t)) * cos (2 * t), (u + cos (3 * t)) * sin (2 * t), sin (3 * t)]) ∧
      leftTrefoil.IsotopicB K := by
  refine ⟨Link.ofContDiff (fun _ => trefoilFamily u) (fun _ => contDiff_trefoilFamily u)
    (fun _ => periodic_trefoilFamily u) (fun _ => deriv_trefoilFamily_ne_zero hu)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, trefoilFamily_injective hu h⟩), fun t => rfl, ?_⟩
  have hpos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 1 < (1 - v) * 2 + v * u := by
    intro v hv
    have e : (1 - v) * 2 + v * u = 1 + ((1 - v) + v * (u - 1)) := by ring
    have h0 : 0 ≤ v * (u - 1) := mul_nonneg hv.1 (sub_pos.2 hu).le
    rw [e]
    rcases hv.2.lt_or_eq with h | h
    · linarith
    · rw [h]
      linarith
  refine Link.isotopic_of_curveFamily _ _ (fun v _ t => trefoilFamily ((1 - v) * 2 + v * u) t)
    (fun _ => ?_) (fun v _ _ => periodic_trefoilFamily _)
    (fun v hv _ => deriv_trefoilFamily_ne_zero (hpos v hv))
    (fun v hv i j _ _ h => ⟨Subsingleton.elim i j, trefoilFamily_injective (hpos v hv) h⟩)
    (fun _ t => ?_) (fun _ t => ?_)
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((1 - p.1) * 2 + p.1 * u, p.2) :=
      (((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
    have h2 := contDiff_trefoilFamily_uncurry.comp h1
    exact h2
  · show trefoilFamily ((1 - 0) * 2 + 0 * u) t = trefoilCurve t
    rw [sub_zero, one_mul, zero_mul, add_zero, trefoilFamily_two]
  · show trefoilFamily ((1 - 1) * 2 + 1 * u) t = trefoilFamily u t
    rw [sub_self, zero_mul, zero_add, one_mul]

/-- The curve on the torus of the trefoil that winds once around the axis instead of twice,
`x = (2 + cos 3t) cos t`, `y = (2 + cos 3t) sin t`, `z = sin 3t`, is a knot, and it is an unknot:
the angle around the axis is its parameter, and shrinking the tube to its core circle carries it
through knots to a round circle of the plane.  The two turns around the axis knot the trefoil. -/
theorem exists_onceAround_isUnknot :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = !₂[(2 + cos (3 * t)) * cos t, (2 + cos (3 * t)) * sin t, sin (3 * t)]) ∧
      K.IsUnknot := by
  refine ⟨Link.ofContDiff (fun _ => onceAroundCurve) (fun _ => contDiff_onceAroundCurve)
    (fun _ => periodic_onceAroundCurve) (fun _ => deriv_onceAroundCurve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, onceAroundCurve_injective h⟩), fun t => rfl, ?_⟩
  refine Link.isotopic_of_curveFamily _ _
    (fun v _ t => onceAroundFamily (2 - v) (1 - v) t)
    (fun _ => contDiff_onceAroundFamily_uncurry (contDiff_const.sub contDiff_id)
      (contDiff_const.sub contDiff_id))
    (fun v _ _ => periodic_onceAroundFamily _ _)
    (fun v hv _ => deriv_onceAroundFamily_ne_zero (abs_one_sub_lt_two_sub hv))
    (fun v hv i j _ _ h => ⟨Subsingleton.elim i j,
      onceAroundFamily_injective (abs_one_sub_lt_two_sub hv) h⟩)
    (fun _ t => ?_) (fun _ t => ?_)
  · show onceAroundFamily (2 - 0) (1 - 0) t = onceAroundCurve t
    rw [sub_zero, sub_zero, onceAroundFamily_two_one]
  · show onceAroundFamily (2 - 1) (1 - 1) t = unknotCurve t
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e, sub_self, onceAroundFamily_one_zero]

/-- The left trefoil is knotted: it is not isotopic to the unknot.  An isotopy would extend to a
homeomorphism of `ℝ³` carrying the trefoil curve onto the plane circle, but the complement of the
trefoil curve has a non-commutative fundamental group and the complement of the circle has not. -/
theorem leftTrefoil_not_isUnknot : ¬ leftTrefoil.IsUnknot := by
  intro h
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph
  refine not_exists_homeomorph_image_range_trefoilCurve ⟨φ, ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun t => hφ 0 t)

/-- The right trefoil is knotted: it is not isotopic to the unknot. -/
theorem rightTrefoil_not_isUnknot : ¬ rightTrefoil.IsUnknot := by
  intro h
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph
  refine not_exists_homeomorph_image_range_trefoilCurve
    ⟨mirrorMap.toHomeomorph.trans φ, ?_⟩
  rw [← Set.range_comp]
  exact congrArg Set.range (funext fun t => hφ 0 t)

/-- The right trefoil lies on the same standard torus as the left trefoil: the points at distance
`1` from the circle of radius `2` in the plane `z = 0`. -/
theorem rightTrefoil_mem_torus (t : ℝ) :
    (√(rightTrefoil 0 t 0 ^ 2 + rightTrefoil 0 t 1 ^ 2) - 2) ^ 2 + rightTrefoil 0 t 2 ^ 2 = 1 := by
  have h := leftTrefoil_mem_torus t
  have h2 : rightTrefoil 0 t 2 = -(leftTrefoil 0 t 2) := rfl
  have h0 : rightTrefoil 0 t 0 = leftTrefoil 0 t 0 := rfl
  have h1 : rightTrefoil 0 t 1 = leftTrefoil 0 t 1 := rfl
  rw [h0, h1, h2, neg_sq]
  exact h

/-- The right trefoil has a crossing over the point `(1, √3)` of the plane `z = 0`, with the
heights of the left trefoil exchanged: it passes through `(1, √3, -1)` at the parameter `π / 6`
and through `(1, √3, 1)` at the parameter `7π / 6`. -/
theorem rightTrefoil_crossing :
    rightTrefoil 0 (π / 6) = !₂[1, √3, -1] ∧ rightTrefoil 0 (7 * π / 6) = !₂[1, √3, 1] := by
  have e : ∀ t, rightTrefoil 0 t = mirrorMap (leftTrefoil 0 t) := fun _ => rfl
  rw [e, e, leftTrefoil_crossing.1, leftTrefoil_crossing.2]
  constructor <;> ext j <;> fin_cases j <;> simp [mirrorMap_apply]

/-- The curves `x = (u + cos 3t) cos 2t`, `y = (u + cos 3t) sin 2t`, `z = -sin 3t` with `u > 1`
are knots isotopic to the right trefoil, which is the case `u = 2`. -/
theorem rightTrefoil_isotopic_family {u : ℝ} (hu : 1 < u) :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t
        = !₂[(u + cos (3 * t)) * cos (2 * t), (u + cos (3 * t)) * sin (2 * t), -sin (3 * t)]) ∧
      rightTrefoil.IsotopicB K := by
  obtain ⟨K, hK, h⟩ := leftTrefoil_isotopic_family hu
  refine ⟨K.mirror, fun t => ?_, (mirror_isotopic_iff leftTrefoil K).2 h⟩
  have e : K.mirror 0 t = mirrorMap (K 0 t) := rfl
  rw [e, hK]
  ext j
  fin_cases j <;> simp [mirrorMap_apply]

/-- The right trefoil is knotted as an unoriented knot too: neither it nor its reverse is
isotopic to the plane circle. -/
theorem not_unorientedEquivalent_rightTrefoil_unknot :
    ¬ rightTrefoil.UnorientedEquivalent unknot := by
  rw [Link.unorientedEquivalent_iff]
  rintro (h | h)
  · exact rightTrefoil_not_isUnknot h
  · exact rightTrefoil_not_isUnknot (reverse_rightTrefoil_isotopic.symm.trans h)

/-! ### Trivial knots -/

section IsUnknot

variable (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The plane circle is an unknot. -/
theorem isUnknot_unknot : unknot.IsUnknot :=
  Link.IsotopicB.refl _

/-- Being an unknot is a property of the isotopy class of a knot. -/
theorem isUnknot_congr
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : K.IsUnknot ↔ K'.IsUnknot :=
  ⟨fun hK => h.symm.trans hK, fun hK' => h.trans hK'⟩

/-- A knot is an unknot exactly when its reverse is one: the plane circle is invertible. -/
theorem isUnknot_reverse_iff : K.reverse.IsUnknot ↔ K.IsUnknot := by
  constructor
  · intro h
    have h' : K.reverse.reverse.IsotopicB unknot.reverse := Link.IsotopicB.reverse h
    rw [Link.reverse_reverse] at h'
    exact h'.trans reverse_unknot_isotopic
  · intro h
    exact (Link.IsotopicB.reverse h).trans reverse_unknot_isotopic

/-- The unknots are the knots equivalent to the plane circle as unoriented knots as well: the
two readings of the equivalence of knots give the same trivial knots. -/
theorem isUnknot_iff_unorientedEquivalent : K.IsUnknot ↔ K.UnorientedEquivalent unknot := by
  rw [Link.unorientedEquivalent_iff]
  constructor
  · exact Or.inl
  · rintro (h | h)
    · exact h
    · exact (isUnknot_reverse_iff K).1 h

/-- A knot is an unknot exactly when its mirror image is one. -/
theorem isUnknot_mirror_iff : K.mirror.IsUnknot ↔ K.IsUnknot := by
  have h := mirror_isotopic_iff K unknot
  rwa [mirror_unknot] at h

/-- Changing the parametrization of an unknot by an orientation-preserving diffeomorphism of the
circle gives an unknot. -/
theorem isUnknot_reparam_iff (φ : Fin 1 → ℝ → ℝ) (hφ : ∀ i, ContDiff ℝ ∞ (φ i))
    (hpos : ∀ i t, 0 < deriv (φ i) t) (hper : ∀ i t, φ i (t + 2 * π) = φ i t + 2 * π) :
    (K.reparam φ hφ hpos hper).IsUnknot ↔ K.IsUnknot :=
  (isUnknot_congr (Link.isotopic_reparam K φ hφ hpos hper)).symm

/-- Every circle of a trivial link is an unknot. -/
theorem isUnknot_component_trivialLink (n : ℕ) (i : Fin n) :
    ((trivialLink n).component i).IsUnknot :=
  (sublink_trivialLink_isotopic (n := n)
    ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩).trans trivialLink_one_isotopic_unknot

/-- A trivial knot need not look trivial: the curl `t ↦ (cos t, sin 2t, sin t)` is a knot whose
projection to the plane `z = 0` crosses itself over the origin, at the heights `1` and `-1`, and it
is an unknot: every point of the segment from the curl to the plane circle is a knot. -/
theorem exists_curl_isUnknot :
    ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, K 0 t = !₂[cos t, sin (2 * t), sin t]) ∧
        K 0 (π / 2) = !₂[0, 0, 1] ∧ K 0 (-(π / 2)) = !₂[0, 0, -1] ∧ K.IsUnknot := by
  -- the curl is a knot
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => (!₂[cos t, sin (2 * t), sin t] : EuclideanSpace ℝ (Fin 3)))
      (!₂[-sin t, 2 * cos (2 * t), cos t] : EuclideanSpace ℝ (Fin 3)) t := by
    intro t
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact hasDerivAt_cos t
    · exact hasDerivAt_sin_mul 2 t
    · exact hasDerivAt_sin t
  have hc : ContDiff ℝ ∞
      (fun t : ℝ => (!₂[cos t, sin (2 * t), sin t] : EuclideanSpace ℝ (Fin 3))) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_cos
    · exact contDiff_sin.comp (contDiff_const.mul contDiff_id)
    · exact contDiff_sin
  have hper : Function.Periodic
      (fun t : ℝ => (!₂[cos t, sin (2 * t), sin t] : EuclideanSpace ℝ (Fin 3))) (2 * π) := by
    intro t
    have h2 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
    simp only [h2, cos_add_two_pi, sin_add_two_pi, sin_add_nat_mul_two_pi]
  let K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    Link.ofContDiff (fun _ t => !₂[cos t, sin (2 * t), sin t]) (fun _ => hc) (fun _ => hper)
      (fun _ t => by
        rw [(hd t).deriv]
        intro h
        have h0 : -sin t = 0 := congrFun (congrArg WithLp.ofLp h) 0
        have h2 : cos t = 0 := congrFun (congrArg WithLp.ofLp h) 2
        nlinarith [sin_sq_add_cos_sq t])
      (fun i j s t h => by
        have h0 : cos s = cos t := congrFun (congrArg WithLp.ofLp h) 0
        have h2 : sin s = sin t := congrFun (congrArg WithLp.ofLp h) 2
        exact ⟨Subsingleton.elim i j, exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h2⟩)
  have hK : ∀ (i : Fin 1) (t : ℝ), K i t = !₂[cos t, sin (2 * t), sin t] := fun _ _ => rfl
  have hU : ∀ (i : Fin 1) (t : ℝ), unknot i t = !₂[cos t, sin t, 0] := fun _ _ => rfl
  refine ⟨K, hK 0, ?_, ?_, ?_⟩
  · rw [hK]
    ext j
    fin_cases j
    · exact cos_pi_div_two
    · show sin (2 * (π / 2)) = 0
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), sin_pi]
    · exact sin_pi_div_two
  · rw [hK]
    ext j
    fin_cases j
    · show cos (-(π / 2)) = 0
      rw [cos_neg, cos_pi_div_two]
    · show sin (2 * -(π / 2)) = 0
      rw [mul_neg, mul_div_cancel₀ _ (two_ne_zero' ℝ), sin_neg, sin_pi, neg_zero]
    · show sin (-(π / 2)) = -1
      rw [sin_neg, sin_pi_div_two]
  -- the segment from the curl to the plane circle
  refine Link.isotopic_of_segment K unknot ?_ ?_
  · intro a _ i t h
    have hc' : deriv (K i) t = !₂[-sin t, 2 * cos (2 * t), cos t] := (hd t).deriv
    have hu : deriv (unknot i) t = !₂[-sin t, cos t, 0] := (hasDerivAt_unknotCurve t).deriv
    rw [hc', hu] at h
    have h0 : (1 - a) * -sin t + a * -sin t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * (2 * cos (2 * t)) + a * cos t = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * cos t + a * 0 = 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    have hs : sin t = 0 := by linarith
    have hcos : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    have hcos0 : cos t ≠ 0 := by
      intro h0'
      rw [h0'] at hcos
      norm_num at hcos
    have ha1 : 1 - a = 0 := by
      rcases mul_eq_zero.1 (by linarith : (1 - a) * cos t = 0) with h' | h'
      · exact h'
      · exact absurd h' hcos0
    have h3 : a * cos t = 0 := by rw [ha1] at h1; linarith
    have ha : a = 1 := by linarith
    rw [ha] at h3
    exact hcos0 (by linarith)
  · intro a _ i j s t h
    refine ⟨Subsingleton.elim i j, ?_⟩
    rw [hK, hK, hU, hU] at h
    have h0 : (1 - a) * cos s + a * cos s = (1 - a) * cos t + a * cos t := by
      simpa using congrFun (congrArg WithLp.ofLp h) 0
    have h1 : (1 - a) * sin (2 * s) + a * sin s = (1 - a) * sin (2 * t) + a * sin t := by
      simpa using congrFun (congrArg WithLp.ofLp h) 1
    have h2 : (1 - a) * sin s + a * 0 = (1 - a) * sin t + a * 0 := by
      simpa using congrFun (congrArg WithLp.ofLp h) 2
    have hcs : cos s = cos t := by linarith
    have hss : sin s = sin t := by
      by_cases ha1 : 1 - a = 0
      · have ha' : a = 1 := by linarith
        rw [ha1, ha'] at h1
        linarith
      · have h3 : (1 - a) * (sin s - sin t) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h' | h'
        · exact absurd h' ha1
        · linarith
    exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcs hss

end IsUnknot

end Sanity

end Standard

end Knot
