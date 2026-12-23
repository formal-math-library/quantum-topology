/-
Tests for the intersection pairing of a closed oriented surface.
-/
import Canon.Bordism.SurfaceIntersectionPairing
import Canon.Bordism.Lagrangian.Sanity
import Canon.Lemmas.Bordism.SurfaceHomologyPairing

/-!
# Tests for the intersection pairing of a closed oriented surface

* A closed oriented surface has at most one intersection pairing: the intersection number of
  two classes does not depend on the cohomology classes chosen to be dual to them.
* The formulas: the intersection number of two classes is the cup product pairing of any two
  classes dual to them, and it is the value on the second class of a class dual to the first.
* The properties of the source: the pairing is skew-symmetric, and it vanishes on the diagonal;
  it changes sign with the orientation.
* The torus `ℝ² / ℤ²`: it has an intersection pairing; the two circles, the classes of the lower
  side and of the left side of the unit square, have the intersection number `1` in this order,
  the example of the source, and `-1` in the other order; the pairing is non-degenerate, and
  unimodular: every integral functional is the pairing with exactly one class.
* Non-examples on the torus: the zero form, the opposite form and the transposed form are not
  the intersection pairing, and no form with a non-zero value on the diagonal is the
  intersection pairing of a surface.
-/

namespace BordismB.SurfaceIntersectionPairingSanity

open CategoryTheory AlgebraicTopology Manifold.FlatTorus
open scoped Manifold

section General

/-- **A closed oriented surface has at most one intersection pairing.**  The cohomology classes
dual to two homology classes are chosen in forming their intersection number; the number does
not depend on them. -/
theorem eq_of_isIntersectionPairing (S : ClosedOrientedManifold 2)
    (ω ω' : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (h : S.IsIntersectionPairing ω) (h' : S.IsIntersectionPairing ω') : ω = ω' := by
  obtain ⟨β, hβ, hω⟩ := h
  obtain ⟨β', hβ', hω'⟩ := h'
  have e : β' = β :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).unique hβ' hβ
  subst e
  refine LinearMap.ext fun c => LinearMap.ext fun d => ?_
  obtain ⟨a, b, ha, hb, e⟩ := hω c d
  obtain ⟨a', b', ha', hb', e'⟩ := hω' c d
  rw [e, e']
  exact hβ.apply_eq_of_isPoincareDual ha ha' hb hb'

/-- The formula through Poincaré duality: the intersection number of the Poincaré duals of two
classes `a` and `b` of the first cohomology is the cup product pairing `⟨a ∪ b, [S]⟩`. -/
theorem apply_eq_cupPairing (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1))
    (a b : singularCohomologyB ℤ S.carrier ℤ 1)
    (c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier))
    (h : S.IsIntersectionPairing ω) (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β)
    (ha : S.IsPoincareDual (q := 1) (p := 1) a c) (hb : S.IsPoincareDual (q := 1) (p := 1) b d) :
    ω c d = β a b := by
  obtain ⟨β', hβ', hω⟩ := h
  have e : β' = β :=
    (ClosedOrientedManifold.existsUnique_isCupPairing (p := 1) (q := 1) S ℤ).unique hβ' hβ
  subst e
  obtain ⟨a', b', ha', hb', e⟩ := hω c d
  rw [e]
  exact hβ'.apply_eq_of_isPoincareDual ha' ha hb' hb

/-- The intersection number as a value: the intersection number of `c` and `d` is the value on
`d` of a cohomology class whose Poincaré dual is `c`. -/
theorem apply_eq_kronecker (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (a : singularCohomologyB ℤ S.carrier ℤ 1)
    (c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier))
    (h : S.IsIntersectionPairing ω) (ha : S.IsPoincareDual (q := 1) (p := 1) a c) :
    ω c d = singularCohomologyB.kronecker ℤ S.carrier ℤ 1 a d := by
  obtain ⟨β, hβ, hω⟩ := h
  obtain ⟨a', b', ha', hb', e⟩ := hω c d
  rw [e, hβ.apply_eq_of_isPoincareDual ha' ha hb' hb']
  exact hβ.apply_eq_kronecker_of_isPoincareDual a hb'

/-- **The intersection pairing is skew-symmetric**: `c · d = -(d · c)`. -/
theorem apply_eq_neg_apply (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier))
    (h : S.IsIntersectionPairing ω) : ω c d = -ω d c := by
  obtain ⟨β, hβ, hω⟩ := h
  obtain ⟨a, b, ha, hb, e⟩ := hω c d
  obtain ⟨b', a', hb', ha', e'⟩ := hω d c
  rw [e, e', hβ.apply_eq_of_isPoincareDual hb' hb ha' ha]
  exact ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply (S := S) hβ a b

/-- The intersection pairing vanishes on the diagonal: a class has the intersection number `0`
with itself. -/
theorem apply_self (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier))
    (h : S.IsIntersectionPairing ω) : ω c c = 0 := by
  have h2 := apply_eq_neg_apply S ω c c h
  omega

/-- A form with a non-zero value on the diagonal, for instance a positive definite form on a
non-zero group, is not the intersection pairing of a surface. -/
theorem not_isIntersectionPairing_of_apply_self_ne_zero (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier)))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of S.carrier))
    (hc : ω c c ≠ 0) : ¬ S.IsIntersectionPairing ω :=
  fun h => hc (apply_self S ω c h)

/-- The pairing is computed with the orientation: the surface with the opposite orientation has
the opposite intersection pairing. -/
theorem isIntersectionPairing_reverse_iff (S : ClosedOrientedManifold 2)
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S.carrier))) :
    S.reverse.IsIntersectionPairing ω ↔ S.IsIntersectionPairing (-ω) := by
  constructor
  · rintro ⟨β, hβ, hω⟩
    refine ⟨-β, (ClosedOrientedManifold.isCupPairing_reverse_iff (M := S) (p := 1) (q := 1) β).1 hβ,
      fun c d => ?_⟩
    obtain ⟨a, b, ha, hb, e⟩ := hω c d
    exact ⟨-a, -b, ha.neg_of_reverse, hb.neg_of_reverse,
      LinearMap.BilinForm.neg_apply_eq_neg_apply_neg_neg e⟩
  · rintro ⟨β, hβ, hω⟩
    refine ⟨-β, (ClosedOrientedManifold.isCupPairing_reverse_iff (M := S) (p := 1) (q := 1)
      (-β)).2 (by rwa [neg_neg]), fun c d => ?_⟩
    obtain ⟨a, b, ha, hb, e⟩ := hω c d
    exact ⟨-a, -b, ha.reverse_neg, hb.reverse_neg,
      LinearMap.BilinForm.apply_eq_neg_apply_neg_neg_of_neg e⟩

end General

section Torus

/-- The circles of the torus `ℝ² / ℤ²`: the class `circleOne` is the class of the lower side of
the unit square, the singular simplex from `(0, 0)` to `(1, 0)` read in the torus, and the class
`circleTwo` is the class of the left side, from `(0, 0)` to `(0, 1)`. -/
theorem circleOne_eq_circleTwo_eq :
    circleOne = cycleClass ℤ (singularChainComplexB ℤ (Manifold.FlatTorus 2)) 1
        ((singularChainLinearEquivFinsupp ℤ (Manifold.FlatTorus 2) 1).symm
          (affineChain (projMap 2) ![pt 0 0, pt 1 0])) ∧
      circleTwo = cycleClass ℤ (singularChainComplexB ℤ (Manifold.FlatTorus 2)) 1
        ((singularChainLinearEquivFinsupp ℤ (Manifold.FlatTorus 2) 1).symm
          (affineChain (projMap 2) ![pt 0 0, pt 0 1])) :=
  ⟨rfl, rfl⟩

/-- **The torus `ℝ² / ℤ²`**, with its standard orientation, has an intersection pairing: the
form carried by Poincaré duality from the period form of its first cohomology. -/
theorem isIntersectionPairing_flatTorus_homologyForm :
    flatTorus.IsIntersectionPairing homologyForm :=
  ⟨periodForm ℤ, isIntersectionForm_flatTorus_periodForm ℤ, fun c d =>
    ⟨dualEquiv.symm c, dualEquiv.symm d, isPoincareDual_dualEquiv_symm c,
      isPoincareDual_dualEquiv_symm d, rfl⟩⟩

/-- A form is the intersection pairing of the torus exactly when it is the form carried by
Poincaré duality from the period form. -/
theorem isIntersectionPairing_flatTorus_iff
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Manifold.FlatTorus 2)))) :
    flatTorus.IsIntersectionPairing ω ↔ ω = homologyForm :=
  ⟨fun h => eq_of_isIntersectionPairing flatTorus ω homologyForm h
    isIntersectionPairing_flatTorus_homologyForm,
    fun h => h ▸ isIntersectionPairing_flatTorus_homologyForm⟩

/-- **The example of the source**: the two circles of the torus, in this order, have the
intersection number `1`; in the other order they have the intersection number `-1`, and each
circle has the intersection number `0` with itself. -/
theorem flatTorus_apply_circles
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Manifold.FlatTorus 2))))
    (h : flatTorus.IsIntersectionPairing ω) :
    ω circleOne circleTwo = 1 ∧ ω circleTwo circleOne = -1 ∧ ω circleOne circleOne = 0 ∧
      ω circleTwo circleTwo = 0 := by
  rw [(isIntersectionPairing_flatTorus_iff ω).1 h]
  exact ⟨homologyForm_circleOne_circleTwo, homologyForm_circleTwo_circleOne, homologyForm_self _,
    homologyForm_self _⟩

/-- The classes dual to the two circles of the torus: the circle in the first direction is the
Poincaré dual of the second winding class, the class with the periods `(0, 1)`, and the circle
in the second direction is the Poincaré dual of minus the first winding class. -/
theorem isPoincareDual_flatTorus_circles :
    flatTorus.IsPoincareDual (q := 1) (p := 1) (windingClassTwo ℤ) circleOne ∧
      flatTorus.IsPoincareDual (q := 1) (p := 1) (-windingClassOne ℤ) circleTwo := by
  constructor
  · have h := isPoincareDual_dualEquiv (windingClassTwo ℤ)
    rwa [dualEquiv_apply, dualMap_windingClassTwo] at h
  · have h := isPoincareDual_dualEquiv (-windingClassOne ℤ)
    rwa [dualEquiv_apply, map_neg, dualMap_windingClassOne, neg_neg] at h

/-- The intersection number with a circle of the torus is a period: the intersection number of
the Poincaré dual of a class `v` with the first circle is minus the period of `v` along the
first circle, and with the second circle it is minus the period of `v` along the second
circle. -/
theorem flatTorus_apply_circle_eq_period
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Manifold.FlatTorus 2))))
    (v : singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Manifold.FlatTorus 2)))
    (h : flatTorus.IsIntersectionPairing ω)
    (hv : flatTorus.IsPoincareDual (q := 1) (p := 1) v c) :
    ω circleOne c = -periodOne ℤ v ∧ ω circleTwo c = -periodTwo ℤ v := by
  have h1 : ω circleOne c = periodForm ℤ (windingClassTwo ℤ) v :=
    apply_eq_cupPairing flatTorus ω (periodForm ℤ) (windingClassTwo ℤ) v circleOne c h
      (isIntersectionForm_flatTorus_periodForm ℤ) isPoincareDual_flatTorus_circles.1 hv
  have h2 : ω circleTwo c = periodForm ℤ (-windingClassOne ℤ) v :=
    apply_eq_cupPairing flatTorus ω (periodForm ℤ) (-windingClassOne ℤ) v circleTwo c h
      (isIntersectionForm_flatTorus_periodForm ℤ) isPoincareDual_flatTorus_circles.2 hv
  rw [periodForm_apply] at h1 h2
  simp only [map_neg, periodOne_windingClassOne, periodTwo_windingClassTwo,
    periodTwo_windingClassOne, periodOne_windingClassTwo] at h1 h2
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

/-- **The intersection pairing of the torus is non-degenerate**: a class whose intersection
number with every class vanishes is zero. -/
theorem flatTorus_eq_zero_of_forall_apply_eq_zero
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Manifold.FlatTorus 2))))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of (Manifold.FlatTorus 2)))
    (h : flatTorus.IsIntersectionPairing ω) (hc : ∀ d, ω c d = 0) : c = 0 := by
  rw [(isIntersectionPairing_flatTorus_iff ω).1 h] at hc
  exact (injective_iff_map_eq_zero homologyForm).1 homologyForm_bijective.1 c
    (LinearMap.ext fun d => hc d)

/-- **The intersection pairing of the torus is unimodular**: every integral functional on the
first homology is the intersection number `x · -` with exactly one class `x`. -/
theorem flatTorus_bijective
    (ω : LinearMap.BilinForm ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Manifold.FlatTorus 2))))
    (h : flatTorus.IsIntersectionPairing ω) : Function.Bijective ⇑ω := by
  rw [(isIntersectionPairing_flatTorus_iff ω).1 h]
  exact homologyForm_bijective

/-- **Non-examples on the torus**: the zero form is not its intersection pairing, and neither
are the opposite nor the transpose of its intersection pairing. -/
theorem not_isIntersectionPairing_flatTorus :
    ¬ flatTorus.IsIntersectionPairing 0 ∧
      ∀ ω : LinearMap.BilinForm ℤ
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (Manifold.FlatTorus 2))),
        flatTorus.IsIntersectionPairing ω →
          ¬ flatTorus.IsIntersectionPairing (-ω) ∧ ¬ flatTorus.IsIntersectionPairing ω.flip := by
  refine ⟨fun h => ?_, fun ω h => ⟨fun h' => ?_, fun h' => ?_⟩⟩
  · exact zero_ne_one (flatTorus_apply_circles 0 h).1
  · have h1 := (flatTorus_apply_circles ω h).1
    have h2 := (flatTorus_apply_circles (-ω) h').1
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h1] at h2
    norm_num at h2
  · have h1 := (flatTorus_apply_circles ω h).2.1
    have h2 : ω circleTwo circleOne = 1 := (flatTorus_apply_circles ω.flip h').1
    rw [h1] at h2
    norm_num at h2

end Torus

end BordismB.SurfaceIntersectionPairingSanity
