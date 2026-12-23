/-
Tests for cables of knots, iterated cables and iterated torus knots.
-/
import Canon.Knot.Cable
import Canon.Lemmas.Knot.TubeCurve
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Knot.Torus.Witnesses.Trefoil
import Canon.Lemmas.Knot.CableRoot
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.Manifold3.OrientedSurgery

/-!
# Tests for `Knot.IsCable`, `Knot.IsIteratedCable` and `Knot.IsIteratedTorusKnot`

The curve of type `(p, q)` on the boundary torus of a tube exists exactly for coprime `p` and `q`;
the curve of type `(0, 1)` is the parallel of the tube and the curve of type `(1, 0)` is its
meridian.
-/

namespace Knot

open scoped Manifold ContDiff
open Metric

variable {K K' C C' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-! ### Torus curves on the boundary of a tube -/

/-- For coprime `p` and `q`, the curve of type `(p, q)` on the boundary torus of a tube is a
knot. -/
theorem Tube.exists_isTorusCurve (T : Tube K) {p q : ℤ} (h : IsCoprime p q) :
    ∃ C, T.IsTorusCurve p q C :=
  ⟨T.torusKnot 0 p q 1 one_ne_zero h, fun t => by rw [Tube.torusKnot_apply, one_mul]⟩

/-- No knot is the curve of type `(p, q)` on the boundary torus of a tube unless `p` and `q` are
coprime. -/
theorem Tube.IsTorusCurve.isCoprime {T : Tube K} {p q : ℤ} (h : T.IsTorusCurve p q C) :
    IsCoprime p q := by
  by_contra hc
  exact T.not_torus_of_not_isCoprime 0 1 hc C fun t => by rw [h t, one_mul]

/-- There is at most one curve of a given type on the boundary torus of a tube. -/
theorem Tube.IsTorusCurve.unique {T : Tube K} {p q : ℤ} (h : T.IsTorusCurve p q C)
    (h' : T.IsTorusCurve p q C') : C = C' := by
  ext i t
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [h t, h' t]

/-- The curve of type `(0, 1)` on the boundary torus of a tube is the parallel `t ↦ T 0 (t, 1)`:
it runs once along the knot and does not turn around it. -/
theorem Tube.isTorusCurve_zero_one_iff (T : Tube K) :
    T.IsTorusCurve 0 1 C ↔ ∀ t : ℝ, C 0 t = T 0 (t, 1) := by
  unfold Tube.IsTorusCurve
  simp

/-- The curve of type `(1, 0)` on the boundary torus of a tube is the meridian
`t ↦ T 0 (0, e^{it})`: it turns once around the knot and does not advance along it. -/
theorem Tube.isTorusCurve_one_zero_iff (T : Tube K) :
    T.IsTorusCurve 1 0 C ↔ ∀ t : ℝ, C 0 t = T 0 (0, Complex.exp (t * Complex.I)) := by
  unfold Tube.IsTorusCurve
  simp

/-- The curve of type `(-p, -q)` is the curve of type `(p, q)` run backwards. -/
theorem Tube.IsTorusCurve.neg_neg {T : Tube K} {p q : ℤ} (h : T.IsTorusCurve p q C) :
    T.IsTorusCurve (-p) (-q) C.reverse := by
  intro t
  rw [Link.reverse_apply, h (-t)]
  congr 2
  · push_cast; ring
  · push_cast; ring_nf

/-- On the conjugate tube `(t, w) ↦ T 0 (t, conj w)`, whose meridian runs the other way, the
curve of type `(p, q)` is the curve of type `(-p, q)` of the tube `T`. -/
theorem Tube.isTorusCurve_conj_iff (T : Tube K) (p q : ℤ) :
    T.conj.IsTorusCurve p q C ↔ T.IsTorusCurve (-p) q C := by
  have key : ∀ t : ℝ, (starRingEnd ℂ) (Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) =
      Complex.exp ((((-p : ℤ) : ℝ) * t : ℝ) * Complex.I) := by
    intro t
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  constructor
  · intro h t
    rw [h t, Tube.conj_apply, key]
  · intro h t
    rw [h t, Tube.conj_apply, key]

/-- The curve of type `(p, q)` on the boundary torus of a tube is the curve along which a Dehn
surgery with coefficient `p / q` glues the meridian of the new solid torus. -/
theorem Tube.isTorusCurve_iff_tubeCurve (T : Tube K) (p q : ℤ) :
    T.IsTorusCurve p q C ↔ ∀ t : ℝ, C 0 t = Manifold3.tubeCurve T 0 p q (Circle.exp t) := by
  unfold Tube.IsTorusCurve
  simp only [Manifold3.tubeCurve_exp]

/-- On the standard tube `(t, w) ↦ (e^{it}, w) / √(1 + |w|²)` of the great circle
`t ↦ (e^{it}, 0)` of the 3-sphere, the curve of type `(p, q)` is `t ↦ (e^{iqt}, e^{ipt}) / √2`: the
first coordinate, which runs along the great circle, turns `q` times, and the second one, which
turns around the great circle, turns `p` times. -/
theorem Tube.IsTorusCurve.coe_apply_sphereTube {p q : ℤ}
    (h : (SphereTube.tube 0).IsTorusCurve p q C) (t : ℝ) :
    ((C 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos (q * t) / √2, Real.sin (q * t) / √2, Real.cos (p * t) / √2,
        Real.sin (p * t) / √2] := by
  rw [h t, SphereTube.coe_tube_zero_torus, euclidean_four_ext_iff]
  simp [div_eq_inv_mul]

/-- The torus knot `T(p, q)` is the curve of type `(p, q)` on the boundary torus of the standard
tube of the great circle. -/
theorem isTorusCurve_sphereTube_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    (SphereTube.tube 0).IsTorusCurve p q (torusKnot p q h) :=
  SphereTube.torusKnot_apply_eq_tube p q h

/-! ### Cables -/

/-- A knot is a `(p, q)`-cable of some knot only if `p` and `q` are coprime. -/
theorem IsCable.isCoprime {p q : ℤ} (h : IsCable p q K C) : IsCoprime p q := by
  obtain ⟨T, -, -, C', hC', -⟩ := h
  exact hC'.isCoprime

/-- No knot is a `(2, 4)`-cable of a knot. -/
theorem not_isCable_two_four : ¬ IsCable 2 4 K C := by
  intro h
  have h1 : IsCoprime (2 : ℤ) 4 := h.isCoprime
  rw [Int.isCoprime_iff_gcd_eq_one] at h1
  revert h1
  decide

/-- No knot is a `(0, 0)`-cable of a knot. -/
theorem not_isCable_zero_zero : ¬ IsCable 0 0 K C := by
  intro h
  have h1 : IsCoprime (0 : ℤ) 0 := h.isCoprime
  rw [Int.isCoprime_iff_gcd_eq_one] at h1
  revert h1
  decide

/-- A knot isotopic to a `(p, q)`-cable of `K` is a `(p, q)`-cable of `K`. -/
theorem IsCable.of_isotopic {p q : ℤ} (h : IsCable p q K C) (hC : C'.IsotopicB C) :
    IsCable p q K C' := by
  obtain ⟨T, hz, hpos, C₀, hC₀, hiso⟩ := h
  exact ⟨T, hz, hpos, C₀, hC₀, hC.trans hiso⟩

/-- Cabling is defined on isotopy classes of companions: a `(p, q)`-cable of a knot is a
`(p, q)`-cable of every knot isotopic to it.  The diffeomorphism of the sphere at the end of an
ambient isotopy carries a zero-framed tube that preserves orientation to such a tube of the
other knot, and the curve of type `(p, q)` to the curve of type `(p, q)`. -/
theorem IsCable.of_isotopic_companion {p q : ℤ} (h : IsCable p q K C) (hK : K.IsotopicB K') :
    IsCable p q K' C := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hK.exists_diffeomorph_family_sphere
  obtain ⟨T, hz, ho, C₀, hC₀, hiso⟩ := h
  obtain rfl : K.mapDiffeo (ψ 1) = K' := Link.ext hψ1
  refine ⟨T.mapDiffeo (ψ 1), (T.isZeroFramed_mapDiffeo_iff _).2 hz,
    ho.mapDiffeo ((Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1),
    C₀.mapDiffeo (ψ 1), fun t => ?_, hiso.trans ?_⟩
  · rw [Link.mapDiffeo_apply, hC₀ t]
    rfl
  · exact Link.isotopic_of_smoothAmbientIsotopic ⟨inferInstance, inferInstance, ψ, hψ, hψ0, rfl⟩

/-- Reversing a `(p, q)`-cable of `K` gives a `(-p, -q)`-cable of `K`. -/
theorem IsCable.neg_neg {p q : ℤ} (h : IsCable p q K C) : IsCable (-p) (-q) K C.reverse := by
  obtain ⟨T, hz, hpos, C₀, hC₀, hiso⟩ := h
  exact ⟨T, hz, hpos, C₀.reverse, hC₀.neg_neg, hiso.reverse⟩

/-- The reverse of a `(p, q)`-cable of a knot is a `(p, q)`-cable of the reverse of the knot: on
the tube `(t, w) ↦ T 0 (-t, conj w)` of the reversed knot, which is zero-framed and preserves
orientation when `T` does, the curve of type `(p, q)` is the reversed curve. -/
theorem IsCable.reverse {p q : ℤ} (h : IsCable p q K C) : IsCable p q K.reverse C.reverse := by
  obtain ⟨T, hz, hpos, C₀, hC₀, hiso⟩ := h
  refine ⟨T.rev, T.isZeroFramed_rev_iff.2 hz, fun i => Tube.rev_preserves (hpos i), C₀.reverse,
    ?_, hiso.reverse⟩
  intro t
  rw [Link.reverse_apply, hC₀ (-t), Tube.rev_apply, ← Complex.exp_conj]
  congr 2
  · ring
  · congr 1
    simp

/-- A knot with a zero-framed tube that preserves orientation is a `(p, 1)`-cable of itself, for
every `p`: a curve that runs once along the knot can be pushed onto the knot. -/
theorem isCable_one_self (T : Tube K) (hz : T.IsZeroFramed)
    (hpos : T.PreservesOrientation (Manifold.sphereOrientation 3)) (p : ℤ) : IsCable p 1 K K := by
  refine ⟨T, hz, hpos, T.torusKnot 0 p 1 1 one_ne_zero isCoprime_one_right,
    fun t => by rw [Tube.torusKnot_apply, one_mul], ?_⟩
  have h := T.component_isotopic_torusKnot_one 0 p 1 one_ne_zero
  have hK : K.component 0 = K := by
    ext i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    simp
  rwa [hK] at h

/-- A knot with a zero-framed tube that preserves orientation has a `(p, q)`-cable for all
coprime `p` and `q`. -/
theorem exists_isCable (T : Tube K) (hz : T.IsZeroFramed)
    (hpos : T.PreservesOrientation (Manifold.sphereOrientation 3)) {p q : ℤ}
    (h : IsCoprime p q) : ∃ C, IsCable p q K C := by
  obtain ⟨C, hC⟩ := T.exists_isTorusCurve h
  exact ⟨C, T, hz, hpos, C, hC, Link.IsotopicB.refl C⟩

/-- A knot in the 3-sphere has a `(p, q)`-cable exactly when `p` and `q` are coprime: the knot
has a zero-framed tube that preserves orientation, and the curve of type `(p, q)` on its boundary
torus is a knot. -/
theorem exists_isCable_iff (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (p q : ℤ) : (∃ C, IsCable p q K C) ↔ IsCoprime p q := by
  constructor
  · rintro ⟨C, h⟩
    exact h.isCoprime
  · intro h
    obtain ⟨T, hz, hpos, -⟩ :=
      Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
    exact exists_isCable T hz hpos h

/-- Every knot in the 3-sphere is a `(p, 1)`-cable of itself, for every `p`. -/
theorem isCable_one (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (p : ℤ) :
    IsCable p 1 K K := by
  obtain ⟨T, hz, hpos, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  exact isCable_one_self T hz hpos p

/-- The torus knot `T(p, q)` is a `(p, q)`-cable of the unknot of the 3-sphere. -/
theorem isCable_unknot_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) :
    IsCable p q unknot.toSphere (torusKnot p q h) := by
  rw [← SphereTube.greatCircle_eq_unknot_toSphere]
  exact ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    SphereTube.preservesOrientation_tube 0, torusKnot p q h,
    SphereTube.torusKnot_apply_eq_tube p q h, Link.IsotopicB.refl _⟩

/-- The cable of the unknot in coordinates.  A knot that is the curve of type `(p, q)` on the
boundary torus of the standard tube of the great circle `t ↦ (e^{it}, 0)` is a `(p, q)`-cable of
the unknot, and it is the curve `t ↦ (e^{iqt}, e^{ipt}) / √2` of the 3-sphere: the coordinate
along the unknot turns `q` times and the coordinate around it turns `p` times. -/
theorem isCable_unknot_of_isTorusCurve_sphereTube {p q : ℤ}
    (h : (SphereTube.tube 0).IsTorusCurve p q C) :
    IsCable p q unknot.toSphere C ∧ ∀ t : ℝ,
      ((C 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos (q * t) / √2, Real.sin (q * t) / √2, Real.cos (p * t) / √2,
          Real.sin (p * t) / √2] := by
  refine ⟨?_, h.coe_apply_sphereTube⟩
  rw [← SphereTube.greatCircle_eq_unknot_toSphere]
  exact ⟨SphereTube.tube 0, (SphereTube.tube_isZeroFramed_iff 0).2 rfl,
    SphereTube.preservesOrientation_tube 0, C, h, Link.IsotopicB.refl _⟩

/-- The unknot is a `(p, 1)`-cable of itself, for every `p`. -/
theorem isCable_one_unknot (p : ℤ) : IsCable p 1 unknot.toSphere unknot.toSphere := by
  rw [← SphereTube.greatCircle_eq_unknot_toSphere]
  exact isCable_one_self (SphereTube.tube 0) ((SphereTube.tube_isZeroFramed_iff 0).2 rfl)
    (SphereTube.preservesOrientation_tube 0) p

/-- The unknot is a `(1, q)`-cable of itself, for every `q`: a curve on the boundary torus that
turns only once around the unknot is unknotted, however often it runs along it. -/
theorem isCable_unknot_one (q : ℤ) : IsCable 1 q unknot.toSphere unknot.toSphere := by
  have h : Int.gcd 1 q = 1 := Int.gcd_one_left q
  refine (isCable_unknot_torusKnot 1 q h).of_isotopic ?_
  rw [← SphereTube.greatCircle_eq_unknot_toSphere]
  exact SphereTube.greatCircle_isotopic_torusKnot_one q h

/-- A cable of a knot need not be isotopic to the knot: the `(3, 2)`-cable `T(3, 2)` of the unknot
is knotted. -/
theorem exists_isCable_not_isotopic :
    ∃ K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsCable 3 2 K C ∧ ¬ C.IsotopicB K :=
  ⟨unknot.toSphere, torusKnot 3 2 (by decide), isCable_unknot_torusKnot 3 2 (by decide),
    TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)⟩

/-! ### The cable is unique -/

/-- **The `(p, q)`-cable of a knot is unique up to isotopy.**  The zero-framed tubes of a knot
that preserve orientation carry isotopic knots from the curve `t ↦ (q t, e^{ipt})`, so the cable
does not depend on the tube. -/
theorem IsCable.isotopic {p q : ℤ} (h : IsCable p q K C) (h' : IsCable p q K C') :
    C.IsotopicB C' := by
  obtain ⟨A, hzA, hoA, C₀, hC₀, hiso⟩ := h
  obtain ⟨B, hzB, hoB, C₁, hC₁, hiso'⟩ := h'
  have hc : ContDiff ℝ ∞ fun t : ℝ =>
      (((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) : ℝ × ℂ) :=
    (contDiff_const.mul contDiff_id).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
        contDiff_const).cexp
  have key : C₁.IsotopicB C₀ :=
    A.isotopic_of_parallelHomology_eq_one_of_preservesOrientation B 0 (hzA 0) (hzB 0) hoA hoB hc
      (fun t => hC₁ t) fun t => hC₀ t
  exact hiso.trans (key.symm.trans hiso'.symm)

/-- The `(p, q)`-cables of the unknot are exactly the knots isotopic to the torus knot
`T(p, q)`. -/
theorem isCable_unknot_iff (p q : ℤ) (h : Int.gcd p q = 1) :
    IsCable p q unknot.toSphere C ↔ C.IsotopicB (torusKnot p q h) :=
  ⟨fun hC => hC.isotopic (isCable_unknot_torusKnot p q h),
    fun hC => (isCable_unknot_torusKnot p q h).of_isotopic hC⟩

/-- A cable of an invertible knot is invertible: if `K` is isotopic to its reverse, so is every
cable of `K`. -/
theorem IsCable.isotopic_reverse {p q : ℤ} (h : IsCable p q K C) (hK : K.IsotopicB K.reverse) :
    C.IsotopicB C.reverse :=
  h.isotopic (h.reverse.of_isotopic_companion hK.symm)

/-- The `(p, 1)`-cables of a knot are exactly the knots isotopic to it. -/
theorem isCable_one_iff (p : ℤ) : IsCable p 1 K C ↔ C.IsotopicB K :=
  ⟨fun h => h.isotopic (isCable_one K p), fun h => (isCable_one K p).of_isotopic h⟩

/-- The `(1, q)`-cables of the unknot are exactly the trivial knots. -/
theorem isCable_unknot_one_iff (q : ℤ) :
    IsCable 1 q unknot.toSphere C ↔ C.IsotopicB unknot.toSphere :=
  ⟨fun h => h.isotopic (isCable_unknot_one q), fun h => (isCable_unknot_one q).of_isotopic h⟩

/-- The unknot is not a `(3, 2)`-cable of the unknot, although `3` and `2` are coprime: that
cable is the trefoil `T(3, 2)`. -/
theorem not_isCable_three_two_unknot_unknot :
    ¬ IsCable 3 2 unknot.toSphere unknot.toSphere := fun h =>
  TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)
    ((isCable_unknot_iff 3 2 (by decide)).1 h).symm

/-- The framing matters: the trefoil `T(3, 2)` is the curve of type `(1, 2)` on the boundary of
the once twisted tube of the unknot, which is not zero-framed, and it is not a `(1, 2)`-cable of
the unknot. -/
theorem not_isCable_one_two_unknot_trefoil (h : Int.gcd 3 2 = 1) :
    ¬ IsCable 1 2 unknot.toSphere (torusKnot 3 2 h) := fun hC =>
  TrefoilTorus.not_isotopic_torusKnot_three_two_unknot h ((isCable_unknot_one_iff 2).1 hC)

/-! ### Iterated cables -/

/-- No knot is an iterated cable with an empty list of cabling parameters. -/
theorem not_isIteratedCable_nil : ¬ IsIteratedCable [] K C := fun h => h.1 rfl

/-- With one pair of parameters, an iterated cable is a non-trivial cable. -/
theorem isIteratedCable_singleton_iff (p q : ℤ) :
    IsIteratedCable [(p, q)] K C ↔ 1 < |q| ∧ IsCable p q K C := by
  constructor
  · rintro ⟨-, hq, J, hJ, hC⟩
    have hCJ : C = J := hC
    subst hCJ
    exact ⟨hq (p, q) (by simp), hJ⟩
  · rintro ⟨hq, hJ⟩
    refine ⟨by simp, ?_, C, hJ, rfl⟩
    intro a ha
    rw [List.mem_singleton] at ha
    subst ha
    exact hq

/-- A cabling with `q = 1` does not count as an iterated cable. -/
theorem not_isIteratedCable_one (p : ℤ) : ¬ IsIteratedCable [(p, 1)] K C := by
  rw [isIteratedCable_singleton_iff]
  rintro ⟨h, -⟩
  norm_num at h

/-- A cabling with `q = 0`, which gives a meridian curve, does not count as an iterated cable. -/
theorem not_isIteratedCable_zero (p : ℤ) : ¬ IsIteratedCable [(p, 0)] K C := by
  rw [isIteratedCable_singleton_iff]
  rintro ⟨h, -⟩
  norm_num at h

/-- The first cabling can be split off: an iterated cable with parameters `(p, q) :: a :: l` of
`K` is an iterated cable with parameters `a :: l` of a non-trivial `(p, q)`-cable of `K`. -/
theorem isIteratedCable_cons_cons_iff (p q : ℤ) (a : ℤ × ℤ) (l : List (ℤ × ℤ)) :
    IsIteratedCable ((p, q) :: a :: l) K C ↔
      1 < |q| ∧ ∃ J, IsCable p q K J ∧ IsIteratedCable (a :: l) J C := by
  constructor
  · rintro ⟨-, hq, J, hJ, hC⟩
    exact ⟨hq (p, q) (by simp), J, hJ, by simp, fun b hb => hq b (List.mem_cons_of_mem _ hb), hC⟩
  · rintro ⟨hq, J, hJ, -, hl, hC⟩
    refine ⟨by simp, ?_, J, hJ, hC⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hq
    · exact hl b hb

/-- Iterated cables compose: an iterated cable of an iterated cable of `K` is an iterated cable
of `K`, with the two lists of parameters concatenated. -/
theorem IsIteratedCable.append {l l' : List (ℤ × ℤ)}
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : IsIteratedCable l K J)
    (h' : IsIteratedCable l' J C) : IsIteratedCable (l ++ l') K C := by
  obtain ⟨hne, hq, hch⟩ := h
  obtain ⟨-, hq', hch'⟩ := h'
  refine ⟨by simp [hne], ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hq a ha
    · exact hq' a ha
  · clear hne hq hq'
    induction l generalizing K with
    | nil =>
      have hJK : J = K := hch
      subst hJK
      exact hch'
    | cons a l ih =>
      obtain ⟨J₁, hJ₁, hch₁⟩ := hch
      exact ⟨J₁, hJ₁, ih hch₁⟩

/-- A knot isotopic to an iterated cable of `K` is an iterated cable of `K` with the same
parameters. -/
theorem IsIteratedCable.of_isotopic {l : List (ℤ × ℤ)} (h : IsIteratedCable l K C)
    (hC : C'.IsotopicB C) : IsIteratedCable l K C' := by
  obtain ⟨hne, hq, hch⟩ := h
  refine ⟨hne, hq, ?_⟩
  clear hq
  induction l generalizing K with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨J, hJ, hch₁⟩ := hch
    cases l with
    | nil =>
      have hCJ : C = J := hch₁
      subst hCJ
      exact ⟨C', hJ.of_isotopic hC, rfl⟩
    | cons b l => exact ⟨J, hJ, ih (by simp) hch₁⟩

/-- An iterated cable of a knot is an iterated cable, with the same parameters, of every knot
isotopic to it. -/
theorem IsIteratedCable.of_isotopic_companion {l : List (ℤ × ℤ)} (h : IsIteratedCable l K C)
    (hK : K.IsotopicB K') : IsIteratedCable l K' C := by
  obtain ⟨hne, hq, hch⟩ := h
  refine ⟨hne, hq, ?_⟩
  cases l with
  | nil => exact absurd rfl hne
  | cons a l =>
    obtain ⟨J, hJ, hch₁⟩ := hch
    exact ⟨J, hJ.of_isotopic_companion hK, hch₁⟩

/-- **The iterated cable of a knot with given parameters is unique up to isotopy.** -/
theorem IsIteratedCable.isotopic {l : List (ℤ × ℤ)} (h : IsIteratedCable l K C)
    (h' : IsIteratedCable l K C') : C.IsotopicB C' := by
  obtain ⟨hne, hq, hch⟩ := h
  obtain ⟨-, -, hch'⟩ := h'
  clear hq
  induction l generalizing K with
  | nil => exact absurd rfl hne
  | cons a l ih =>
    obtain ⟨J, hJ, hch₁⟩ := hch
    obtain ⟨J', hJ', hch₁'⟩ := hch'
    have hJJ' : J.IsotopicB J' := hJ.isotopic hJ'
    cases l with
    | nil =>
      have hCJ : C = J := hch₁
      have hCJ' : C' = J' := hch₁'
      rw [hCJ, hCJ']
      exact hJJ'
    | cons b l =>
      obtain ⟨J₂, hJ₂, hch₂⟩ := hch₁'
      exact ih (by simp) hch₁ ⟨J₂, hJ₂.of_isotopic_companion hJJ'.symm, hch₂⟩

/-- The reverse of an iterated cable of a knot is the iterated cable of the reverse of the knot
with the same parameters. -/
theorem IsIteratedCable.reverse {l : List (ℤ × ℤ)} (h : IsIteratedCable l K C) :
    IsIteratedCable l K.reverse C.reverse := by
  obtain ⟨hne, hq, hch⟩ := h
  refine ⟨hne, hq, ?_⟩
  clear hne hq
  induction l generalizing K with
  | nil =>
    have hCK : C = K := hch
    subst hCK
    exact rfl
  | cons a l ih =>
    obtain ⟨J, hJ, hch₁⟩ := hch
    exact ⟨J.reverse, hJ.reverse, ih hch₁⟩

/-- The iterated cables of the unknot with one pair of parameters `(p, q)`, `|q| > 1`, are the
knots isotopic to the torus knot `T(p, q)`. -/
theorem isIteratedCable_singleton_unknot_iff (p q : ℤ) (h : Int.gcd p q = 1) :
    IsIteratedCable [(p, q)] unknot.toSphere C ↔ 1 < |q| ∧ C.IsotopicB (torusKnot p q h) := by
  rw [isIteratedCable_singleton_iff, isCable_unknot_iff p q h]

/-- A knot in the 3-sphere has an iterated cable with the list of parameters `l` exactly when `l`
is not empty and consists of coprime pairs `(p, q)` with `|q| > 1`. -/
theorem exists_isIteratedCable_iff (l : List (ℤ × ℤ))
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ C, IsIteratedCable l K C) ↔ l ≠ [] ∧ ∀ a ∈ l, 1 < |a.2| ∧ IsCoprime a.1 a.2 := by
  constructor
  · rintro ⟨C, hne, hq, hch⟩
    refine ⟨hne, fun a ha => ⟨hq a ha, ?_⟩⟩
    clear hne hq
    induction l generalizing K with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨J, hJ, hch₁⟩ := hch
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hJ.isCoprime
      · exact ih J hch₁ ha
  · rintro ⟨hne, h⟩
    have hch : ∃ C, IsCableChain l K C := by
      clear hne
      induction l generalizing K with
      | nil => exact ⟨K, rfl⟩
      | cons b l ih =>
        obtain ⟨J, hJ⟩ := (exists_isCable_iff K b.1 b.2).2 (h b (by simp)).2
        obtain ⟨C, hC⟩ := ih J fun a ha => h a (List.mem_cons_of_mem _ ha)
        exact ⟨C, J, hJ, hC⟩
    obtain ⟨C, hC⟩ := hch
    exact ⟨C, hne, fun a ha => (h a ha).1, hC⟩

/-- The torus knot `T(p, q)` with `|q| > 1` is the iterated cable of the unknot with the single
pair of parameters `(p, q)`. -/
theorem isIteratedCable_unknot_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (hq : 1 < |q|) :
    IsIteratedCable [(p, q)] unknot.toSphere (torusKnot p q h) :=
  (isIteratedCable_singleton_iff p q).2 ⟨hq, isCable_unknot_torusKnot p q h⟩

/-- An iterated cable of a knot need not be isotopic to the knot: each cabling is applied to the
cable obtained at the step before, and the iterated cable `T(3, 2)` of the unknot with the
parameters `(3, 2)` is knotted. -/
theorem exists_isIteratedCable_not_isotopic :
    ∃ (l : List (ℤ × ℤ)) (K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsIteratedCable l K C ∧ ¬ C.IsotopicB K :=
  ⟨[(3, 2)], unknot.toSphere, torusKnot 3 2 (by decide),
    isIteratedCable_unknot_torusKnot 3 2 (by decide) (by norm_num),
    TrefoilTorus.not_isotopic_torusKnot_three_two_unknot (by decide)⟩

/-- The unknot is the iterated cable of itself with the parameters `(1, 2)`, and with the
parameters `(1, 2)` followed by `(1, -3)`. -/
theorem isIteratedCable_unknot_unknot :
    IsIteratedCable [(1, 2)] unknot.toSphere unknot.toSphere ∧
      IsIteratedCable [(1, 2), (1, -3)] unknot.toSphere unknot.toSphere := by
  have h2 : IsIteratedCable [(1, 2)] unknot.toSphere unknot.toSphere :=
    (isIteratedCable_singleton_iff 1 2).2 ⟨by norm_num, isCable_unknot_one 2⟩
  have h3 : IsIteratedCable [(1, -3)] unknot.toSphere unknot.toSphere :=
    (isIteratedCable_singleton_iff 1 (-3)).2 ⟨by norm_num, isCable_unknot_one (-3)⟩
  exact ⟨h2, h2.append h3⟩

/-! ### Iterated torus knots -/

/-- An iterated cable of an iterated torus knot is an iterated torus knot. -/
theorem IsIteratedTorusKnot.of_isIteratedCable {l : List (ℤ × ℤ)} (hK : IsIteratedTorusKnot K)
    (h : IsIteratedCable l K C) : IsIteratedTorusKnot C := by
  obtain ⟨l₀, U, hU, hl₀⟩ := hK
  exact ⟨l₀ ++ l, U, hU, hl₀.append h⟩

/-- A knot isotopic to an iterated torus knot is an iterated torus knot. -/
theorem IsIteratedTorusKnot.of_isotopic (hC : IsIteratedTorusKnot C) (h : C'.IsotopicB C) :
    IsIteratedTorusKnot C' := by
  obtain ⟨l, U, hU, hl⟩ := hC
  exact ⟨l, U, hU, hl.of_isotopic h⟩

/-- The choice of the trivial knot does not matter: a knot is an iterated torus knot exactly when
it is an iterated cable of the standard unknot of the 3-sphere. -/
theorem isIteratedTorusKnot_iff_unknot :
    IsIteratedTorusKnot K ↔ ∃ l : List (ℤ × ℤ), IsIteratedCable l unknot.toSphere K := by
  constructor
  · rintro ⟨l, U, hU, hl⟩
    exact ⟨l, hl.of_isotopic_companion hU⟩
  · rintro ⟨l, hl⟩
    exact ⟨l, unknot.toSphere, Link.IsotopicB.refl _, hl⟩

/-- The torus knots `T(p, q)` with `|q| > 1` are iterated torus knots. -/
theorem isIteratedTorusKnot_torusKnot (p q : ℤ) (h : Int.gcd p q = 1) (hq : 1 < |q|) :
    IsIteratedTorusKnot (torusKnot p q h) :=
  ⟨[(p, q)], unknot.toSphere, Link.IsotopicB.refl _, isIteratedCable_unknot_torusKnot p q h hq⟩

/-- The unknot is an iterated torus knot. -/
theorem isIteratedTorusKnot_unknot : IsIteratedTorusKnot unknot.toSphere :=
  ⟨[(1, 2)], unknot.toSphere, Link.IsotopicB.refl _, isIteratedCable_unknot_unknot.1⟩

/-- **Iterated torus knots are invertible**: every iterated torus knot is isotopic to its reverse.
The unknot is, and reversing a cable of a knot gives the cable, with the same parameters, of the
reversed knot. -/
theorem IsIteratedTorusKnot.isotopic_reverse (hK : IsIteratedTorusKnot K) :
    K.IsotopicB K.reverse := by
  obtain ⟨l, hl⟩ := isIteratedTorusKnot_iff_unknot.1 hK
  have hU : unknot.toSphere.reverse.IsotopicB unknot.toSphere := by
    rw [← Link.toSphere_reverse]
    exact (Link.isotopic_toSphere_iff.2 unknot_isotopic_reverse).symm
  exact hl.isotopic (hl.reverse.of_isotopic_companion hU)

/-- An iterated torus knot with two cablings: the trefoil `T(3, 2)` has a `(13, 2)`-cable, and
every such cable is the iterated cable of the unknot with the parameters `(3, 2)`, `(13, 2)` and
an iterated torus knot. -/
theorem exists_isCable_trefoil (h : Int.gcd 3 2 = 1) :
    (∃ C, IsCable 13 2 (torusKnot 3 2 h) C) ∧
      ∀ C, IsCable 13 2 (torusKnot 3 2 h) C →
        IsIteratedCable [(3, 2), (13, 2)] unknot.toSphere C ∧ IsIteratedTorusKnot C := by
  refine ⟨(exists_isCable_iff _ 13 2).2 (by decide), fun C hC => ?_⟩
  have h1 : IsIteratedCable [(3, 2), (13, 2)] unknot.toSphere C :=
    (isIteratedCable_cons_cons_iff 3 2 (13, 2) []).2 ⟨by norm_num, torusKnot 3 2 h,
      isCable_unknot_torusKnot 3 2 h, (isIteratedCable_singleton_iff 13 2).2 ⟨by norm_num, hC⟩⟩
  exact ⟨h1, [(3, 2), (13, 2)], unknot.toSphere, Link.IsotopicB.refl _, h1⟩

/-- The iterated cables of the unknot with the parameters `(3, 2)`, `(13, 2)` are exactly the
`(13, 2)`-cables of the trefoil `T(3, 2)`, and any two of them are isotopic: the iterated torus
knot with given parameters is one knot. -/
theorem isIteratedCable_unknot_trefoil_iff (h : Int.gcd 3 2 = 1) :
    (IsIteratedCable [(3, 2), (13, 2)] unknot.toSphere C ↔ IsCable 13 2 (torusKnot 3 2 h) C) ∧
      (IsCable 13 2 (torusKnot 3 2 h) C → IsCable 13 2 (torusKnot 3 2 h) C' →
        C.IsotopicB C') := by
  refine ⟨⟨fun hC => ?_, fun hC => ((exists_isCable_trefoil h).2 C hC).1⟩, fun hC hC' =>
    hC.isotopic hC'⟩
  obtain ⟨-, J, hJ, hJC⟩ := (isIteratedCable_cons_cons_iff 3 2 (13, 2) []).1 hC
  exact ((isIteratedCable_singleton_iff 13 2).1 hJC).2.of_isotopic_companion
    ((isCable_unknot_iff 3 2 h).1 hJ)

/-- There is a knotted iterated torus knot: the torus knot `T(3, 2)`, a trefoil, is an iterated
torus knot and is not isotopic to the unknot. -/
theorem isIteratedTorusKnot_trefoil (h : Int.gcd 3 2 = 1) :
    IsIteratedTorusKnot (torusKnot 3 2 h) ∧ ¬ (torusKnot 3 2 h).IsotopicB unknot.toSphere :=
  ⟨isIteratedTorusKnot_torusKnot 3 2 h (by norm_num),
    TrefoilTorus.not_isotopic_torusKnot_three_two_unknot h⟩

/-! ### A knot that is no cable -/

/-- The figure-eight knot is not a `(p, q)`-cable of any knot with `|q| > 1`, although it is, as
every knot, a `(p, 1)`-cable of itself. -/
theorem isCable_figureEight_iff_one (p q : ℤ) (hq : 0 < q) :
    IsCable p q figureEight.toSphere figureEight.toSphere ↔ q = 1 := by
  constructor
  · intro h
    by_contra h1
    exact not_isCable_figureEight (by rw [abs_of_pos hq]; omega) h
  · rintro rfl
    exact isCable_one _ p

/-- The figure-eight knot is not an iterated cable of any knot. -/
theorem not_isIteratedCable_figureEight (l : List (ℤ × ℤ)) :
    ¬ IsIteratedCable l K figureEight.toSphere := fun h => by
  obtain ⟨p, q, J, hq, hJ⟩ := h.exists_isCable
  exact not_isCable_figureEight hq hJ

/-- The figure-eight knot, and any knot isotopic to it, is not an iterated torus knot. -/
theorem not_isIteratedTorusKnot_figureEight (h : K.IsotopicB figureEight.toSphere) :
    ¬ IsIteratedTorusKnot K := by
  rintro ⟨l, U, -, hl⟩
  obtain ⟨p, q, J, hq, hJ⟩ := hl.exists_isCable
  exact not_isCable_figureEight hq (hJ.of_isotopic h.symm)

/-- The trefoil `T(3, 2)` is an iterated torus knot and the figure-eight knot is not, so the two
are not isotopic. -/
theorem not_isotopic_torusKnot_figureEight (h : Int.gcd 3 2 = 1) :
    ¬ (torusKnot 3 2 h).IsotopicB figureEight.toSphere := fun hiso =>
  not_isIteratedTorusKnot_figureEight hiso (isIteratedTorusKnot_trefoil h).1

end Knot
