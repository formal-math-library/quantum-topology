/-
Tests for the cable of a knot along a tube.
-/
import Canon.Knot.CableCurve
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Knot.Torus.Witnesses.Trefoil

/-!
# Tests for `Knot.Tube.IsCableCurve`

Let the 3-sphere carry an orientation `o`.  The `(p, q)`-cable of a knot along a zero-framed tube
that preserves orientation exists exactly for coprime `p` and `q`, it is unique, and up to isotopy
it does not depend on the tube.  Every knot has such a tube, for each orientation of the 3-sphere.
For the standard orientation the knots isotopic to the cable are the `(p, q)`-cables of the knot in
the sense of `Knot.IsCable`, and on the standard tube of the great circle the `(p, q)`-cable is the
torus knot `T(p, q)`, the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`.

The orientation matters.  A tube carries cables for at most one of the two orientations of the
3-sphere, and the conjugate tube `(t, w) ↦ T 0 (t, conj w)` carries them for the other one: its
`(p, q)`-cable for the opposite orientation is the `(-p, q)`-cable along `T`.  So for the
opposite of the standard orientation the `(p, q)`-cable of the great circle is the torus knot
`T(-p, q)`.  The twisted tubes of the great circle, which are not zero-framed, carry no cables.
-/

namespace Knot

namespace Tube

open scoped Manifold ContDiff
open Metric

variable {K C C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-! ### Existence and uniqueness -/

/-- A tube has a `(p, q)`-cable only if `p` and `q` are coprime. -/
theorem IsCableCurve.isCoprime {T : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C) :
    IsCoprime p q := by
  by_contra hc
  exact T.not_torus_of_not_isCoprime 0 1 hc C fun t => by rw [h.2.2 t, one_mul]

/-- No knot is the `(2, 4)`-cable of a knot along a tube. -/
theorem not_isCableCurve_two_four (T : Tube K) : ¬ T.IsCableCurve o 2 4 C := by
  intro h
  have h1 : IsCoprime (2 : ℤ) 4 := h.isCoprime
  rw [Int.isCoprime_iff_gcd_eq_one] at h1
  revert h1
  decide

/-- No knot is the `(0, 0)`-cable of a knot along a tube. -/
theorem not_isCableCurve_zero_zero (T : Tube K) : ¬ T.IsCableCurve o 0 0 C := by
  intro h
  have h1 : IsCoprime (0 : ℤ) 0 := h.isCoprime
  rw [Int.isCoprime_iff_gcd_eq_one] at h1
  revert h1
  decide

/-- A zero-framed tube that preserves orientation has a `(p, q)`-cable exactly when `p` and `q`
are coprime. -/
theorem exists_isCableCurve_iff (T : Tube K) (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation o) (p q : ℤ) :
    (∃ C, T.IsCableCurve o p q C) ↔ IsCoprime p q := by
  constructor
  · rintro ⟨C, h⟩
    exact h.isCoprime
  · intro h
    exact ⟨T.torusKnot 0 p q 1 one_ne_zero h, hz, ho,
      fun t => by rw [Tube.torusKnot_apply, one_mul]⟩

/-- The `(p, q)`-cable along a tube is unique. -/
theorem IsCableCurve.unique {T : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C)
    (h' : T.IsCableCurve o p q C') : C = C' := by
  ext i t
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [h.2.2 t, h'.2.2 t]

/-- **The cable does not depend on the tube.**  The `(p, q)`-cables of a knot along two tubes,
for one orientation of the 3-sphere, are isotopic. -/
theorem IsCableCurve.isotopic {T T' : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C)
    (h' : T'.IsCableCurve o p q C') : C.IsotopicB C' := by
  have hc : ContDiff ℝ ∞ fun t : ℝ =>
      (((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) : ℝ × ℂ) :=
    (contDiff_const.mul contDiff_id).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
  exact T'.isotopic_of_parallelHomology_eq_one_of_preservesOrientation T 0 (h'.1 0) (h.1 0)
    h'.2.1 h.2.1 hc (fun t => h.2.2 t) fun t => h'.2.2 t

/-! ### The orientation of the 3-sphere -/

/-- A tube carries cables for at most one of the two orientations of the 3-sphere. -/
theorem IsCableCurve.not_neg {T : Tube K} {p q p' q' : ℤ} (h : T.IsCableCurve o p q C) :
    ¬ T.IsCableCurve (-o) p' q' C' := fun h' =>
  T.not_preserves_neg 0 (h.2.1 0) (h'.2.1 0)

/-- **Reversing the orientation of the 3-sphere.**  The `(p, q)`-cable along the conjugate tube
`(t, w) ↦ T 0 (t, conj w)`, for the opposite orientation of the 3-sphere, is the `(-p, q)`-cable
along the tube `T`: the conjugate tube has the same parallel, and its meridian runs the other
way. -/
theorem isCableCurve_conj_neg_iff {T : Tube K} {p q : ℤ} :
    T.conj.IsCableCurve (-o) p q C ↔ T.IsCableCurve o (-p) q C := by
  have hcurve : T.conj.IsTorusCurve p q C ↔ T.IsTorusCurve (-p) q C := by
    refine forall_congr' fun t => ?_
    have he : (starRingEnd ℂ) (Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) =
        Complex.exp ((((-p : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [Tube.conj_apply, he]
  have hconj : ∀ i, T.conj.conj i = T i := fun i => funext fun x => T.conj_conj_apply i x
  constructor
  · rintro ⟨hz, ho, hC⟩
    refine ⟨(Tube.isZeroFramed_conj_iff T).1 hz, fun i => ?_, hcurve.1 hC⟩
    have h := Tube.conj_preserves_neg (ho i)
    rwa [Manifold.Orientation.neg_neg, hconj i] at h
  · rintro ⟨hz, ho, hC⟩
    exact ⟨(Tube.isZeroFramed_conj_iff T).2 hz, fun i => Tube.conj_preserves_neg (ho i),
      hcurve.2 hC⟩

/-- The conjugate of a tube that carries a cable carries none for the same orientation of the
3-sphere: it reverses orientation. -/
theorem not_isCableCurve_conj {T : Tube K} {p q p' q' : ℤ} (h : T.IsCableCurve o p q C) :
    ¬ T.conj.IsCableCurve o p' q' C' := fun h' =>
  T.conj.not_preserves_neg 0 (h'.2.1 0) (Tube.conj_preserves_neg (h.2.1 0))

/-- For each orientation of the 3-sphere, every knot has a tube along which it has a
`(p, q)`-cable, for all coprime `p` and `q`. -/
theorem exists_tube_isCableCurve
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {p q : ℤ} (h : IsCoprime p q) : ∃ (T : Tube K) (C : _), T.IsCableCurve o p q C := by
  obtain ⟨T, hz, -, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  rcases T.preserves_or_preserves_neg 0 o Manifold3.stdOrientationRealComplex with ho | ho
  · have ho' : T.PreservesOrientation o := fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      exact ho
    obtain ⟨C, hC⟩ := (exists_isCableCurve_iff T hz ho' p q).2 h
    exact ⟨T, C, hC⟩
  · have ho' : T.conj.PreservesOrientation o := fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have h' := Tube.conj_preserves_neg ho
      rwa [Manifold.Orientation.neg_neg] at h'
    obtain ⟨C, hC⟩ :=
      (exists_isCableCurve_iff T.conj ((Tube.isZeroFramed_conj_iff T).2 hz) ho' p q).2 h
    exact ⟨T.conj, C, hC⟩

/-! ### The cables of a knot, for the standard orientation -/

/-- The `(p, q)`-cable of a knot along a tube, for the standard orientation of the 3-sphere, is a
`(p, q)`-cable of the knot. -/
theorem IsCableCurve.isCable {T : Tube K} {p q : ℤ}
    (h : T.IsCableCurve (Manifold.sphereOrientation 3) p q C) : IsCable p q K C :=
  ⟨T, h.1, h.2.1, C, h.2.2, Link.IsotopicB.refl C⟩

/-- The `(p, q)`-cables of a knot are the knots isotopic to its `(p, q)`-cable along some
tube, for the standard orientation of the 3-sphere. -/
theorem exists_isCableCurve_isotopic_iff_isCable {p q : ℤ} :
    (∃ (T : Tube K) (C' : _), T.IsCableCurve (Manifold.sphereOrientation 3) p q C' ∧
      C.IsotopicB C') ↔ IsCable p q K C :=
  ⟨fun ⟨T, C', h, hiso⟩ => ⟨T, h.1, h.2.1, C', h.2.2, hiso⟩,
    fun ⟨T, hz, ho, C', hC', hiso⟩ => ⟨T, C', ⟨hz, ho, hC'⟩, hiso⟩⟩

/-- With the cable along one tube in hand, for the standard orientation, the `(p, q)`-cables of
the knot are the knots isotopic to it. -/
theorem IsCableCurve.isCable_iff {T : Tube K} {p q : ℤ}
    (h : T.IsCableCurve (Manifold.sphereOrientation 3) p q C) :
    IsCable p q K C' ↔ C'.IsotopicB C := by
  constructor
  · rintro ⟨T', hz, ho, C₀, hC₀, hiso⟩
    exact hiso.trans (IsCableCurve.isotopic ⟨hz, ho, hC₀⟩ h)
  · intro hiso
    exact ⟨T, h.1, h.2.1, C, h.2.2, hiso⟩

/-! ### First values -/

/-- The `(0, 1)`-cable along a tube is the parallel `t ↦ T 0 (t, 1)` of the tube, the longitude
of the knot: it runs once along the knot and does not turn around it. -/
theorem IsCableCurve.eq_parallel {T : Tube K} (h : T.IsCableCurve o 0 1 C) :
    C = T.parallel 0 := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [h.2.2 t]
  change T 0 (((1 : ℤ) : ℝ) * t, Complex.exp ((((0 : ℤ) : ℝ) * t : ℝ) * Complex.I)) = T 0 (t, 1)
  simp

/-- The `(1, 0)`-cable along a tube is the meridian `θ ↦ T 0 (0, e^{iθ})` of the tube: it turns
once around the knot, counterclockwise in the disc coordinate, and does not advance along it. -/
theorem IsCableCurve.eq_meridian {T : Tube K} (h : T.IsCableCurve o 1 0 C) :
    C = T.meridian 0 := by
  refine Link.ext fun i t => ?_
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [h.2.2 t]
  change T 0 (((0 : ℤ) : ℝ) * t, Complex.exp ((((1 : ℤ) : ℝ) * t : ℝ) * Complex.I)) =
    T 0 (0, Complex.exp (t * Complex.I))
  simp

/-- The reverse of the `(p, q)`-cable along a tube is the `(-p, -q)`-cable along that tube. -/
theorem IsCableCurve.neg_neg {T : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C) :
    T.IsCableCurve o (-p) (-q) C.reverse := by
  refine ⟨h.1, h.2.1, fun t => ?_⟩
  rw [Link.reverse_apply, h.2.2 (-t)]
  congr 2
  · push_cast; ring
  · push_cast; ring_nf

/-- The `(p, q)`-cable along a tube lies on the boundary torus of the tube. -/
theorem IsCableCurve.mem_boundaryTorus {T : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C)
    (t : ℝ) : C 0 t ∈ T.boundaryTorus 0 := by
  rw [h.2.2 t]
  have hn : ‖Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  exact ⟨_, ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.2 hn⟩, rfl⟩

/-- The `(p, q)`-cable along a tube does not meet the knot. -/
theorem IsCableCurve.apply_ne {T : Tube K} {p q : ℤ} (h : T.IsCableCurve o p q C) (s t : ℝ) :
    C 0 t ≠ K 0 s := by
  rw [h.2.2 t, ← T.core 0 s]
  intro e
  have hw := T.disc_eq_of_apply_eq e
  have hn : ‖Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  rw [hw, norm_zero] at hn
  exact zero_ne_one hn

/-- The `(p, 1)`-cable of a knot along a tube is isotopic to the knot: a curve that runs once
along the knot can be pushed onto it. -/
theorem IsCableCurve.isotopic_of_one {T : Tube K} {p : ℤ} (h : T.IsCableCurve o p 1 C) :
    C.IsotopicB K := by
  have hC : C = T.torusKnot 0 p 1 1 one_ne_zero isCoprime_one_right := by
    ext i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [h.2.2 t, Tube.torusKnot_apply, one_mul]
  have hK : K.component 0 = K := by
    ext i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  have key := T.component_isotopic_torusKnot_one 0 p 1 one_ne_zero
  rw [hK, ← hC] at key
  exact key.symm

/-! ### The cables of the unknot along the standard tube: torus knots -/

/-- For the standard orientation of the 3-sphere, the torus knot `T(p, q)` is the `(p, q)`-cable
of the great circle `t ↦ (e^{it}, 0)` along its standard tube
`(t, w) ↦ (e^{it}, w) / √(1 + |w|²)`. -/
theorem isCableCurve_sphereTube_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    (SphereTube.tube 0).IsCableCurve (Manifold.sphereOrientation 3) p q (Knot.torusKnot p q h) :=
  ⟨(SphereTube.tube_isZeroFramed_iff 0).2 rfl, SphereTube.preservesOrientation_tube 0,
    SphereTube.torusKnot_apply_eq_tube p q h⟩

/-- For the opposite of the standard orientation of the 3-sphere, the `(p, q)`-cable of the great
circle along the conjugate of its standard tube is the torus knot `T(-p, q)`, the mirror image of
`T(p, q)` in the hyperplane of vanishing last coordinate. -/
theorem isCableCurve_conj_sphereTube_torusKnot (p q : ℤ) (h : Int.gcd (-p) q = 1) :
    (SphereTube.tube 0).conj.IsCableCurve (-Manifold.sphereOrientation 3) p q
      (Knot.torusKnot (-p) q h) :=
  isCableCurve_conj_neg_iff.2 (isCableCurve_sphereTube_torusKnot (-p) q h)

/-- The cable of the great circle in coordinates: its `(p, q)`-cable along the standard tube is
the curve `t ↦ (e^{iqt}, e^{ipt}) / √2`.  The first coordinate, which runs along the great
circle, turns `q` times, and the second one, which turns around the great circle, turns `p`
times, both counterclockwise. -/
theorem coe_apply_of_isCableCurve_sphereTube {p q : ℤ}
    (h : (SphereTube.tube 0).IsCableCurve o p q C) (t : ℝ) :
    ((C 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (q * t) / √2, Real.sin (q * t) / √2, Real.cos (p * t) / √2,
        Real.sin (p * t) / √2] := by
  rw [h.2.2 t, SphereTube.coe_tube_zero_torus, euclidean_four_ext_iff]
  simp [div_eq_inv_mul]

/-- The `(3, 2)`-cable of the unknot along the standard tube is knotted: a cable of a knot need
not be isotopic to the knot. -/
theorem exists_isCableCurve_not_isotopic :
    ∃ (K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Tube K),
      T.IsCableCurve (Manifold.sphereOrientation 3) 3 2 C ∧ ¬ C.IsotopicB K := by
  refine ⟨SphereTube.greatCircle, Knot.torusKnot 3 2 (by decide), SphereTube.tube 0,
    isCableCurve_sphereTube_torusKnot 3 2 (by decide), ?_⟩
  rw [SphereTube.greatCircle_eq_unknot_toSphere]
  exact TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)

/-! ### The framing of the tube matters -/

/-- The twisted standard tubes of the great circle, which are not zero-framed, carry no
cables. -/
theorem not_isCableCurve_sphereTube_of_ne_zero {k : ℤ} (hk : k ≠ 0) (p q : ℤ) :
    ¬ (SphereTube.tube k).IsCableCurve o p q C := fun h =>
  hk ((SphereTube.tube_isZeroFramed_iff k).1 h.1)

/-- The standard tube of the great circle carries no cables for the opposite of the standard
orientation of the 3-sphere. -/
theorem not_isCableCurve_sphereTube_neg (p q : ℤ) :
    ¬ (SphereTube.tube 0).IsCableCurve (-Manifold.sphereOrientation 3) p q C := fun h =>
  (SphereTube.tube 0).not_preserves_neg 0 (SphereTube.preservesOrientation_tube 0 0) (h.2.1 0)

end Tube

end Knot
