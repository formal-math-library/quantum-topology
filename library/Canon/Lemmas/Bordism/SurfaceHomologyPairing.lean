/-
The cup product pairing of a closed oriented surface on Poincaré dual classes, and the
intersection numbers of the first integral homology of the torus.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Bordism.PoincareDualityMap
import Canon.Lemmas.Bordism.TorusHomologyPairing

/-!
# The cup product pairing on Poincaré dual classes

The intersection number of two classes of the first integral homology of a closed oriented
surface is the cup product pairing of two classes of the first cohomology of which they are the
Poincaré duals.  This does not depend on the two classes chosen: the pairing of `a` and `b` is
the value of `a` on the Poincaré dual of `b`, and the pairing is skew-symmetric.

## Main results

* `BordismB.ClosedOrientedManifold.IsCupPairing.apply_eq_kronecker_of_isPoincareDual`: the cup
  product pairing of `a` with a class whose Poincaré dual is `d` is the value of `a` on `d`.
* `BordismB.ClosedOrientedManifold.IsCupPairing.apply_eq_of_isPoincareDual`: the cup product
  pairing depends on two classes through their Poincaré duals only.
* `Manifold.FlatTorus.homologyForm_bijective`: the form on the first integral homology of the
  torus `ℝ² / ℤ²` is unimodular.
-/

open CategoryTheory AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

variable {S : ClosedOrientedManifold 2}
  {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
  {a a' b b' : singularCohomologyB ℤ S.carrier ℤ 1}
  {c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of S.carrier)}

/-- The cup product pairing of a closed oriented surface, on a class `a` and a class with the
Poincaré dual `d`, is the value of `a` on `d`. -/
theorem IsCupPairing.apply_eq_kronecker_of_isPoincareDual
    (h : S.IsCupPairing (p := 1) (q := 1) ℤ β) (a : singularCohomologyB ℤ S.carrier ℤ 1)
    (hb : S.IsPoincareDual (q := 1) (p := 1) b d) :
    β a b = singularCohomologyB.kronecker ℤ S.carrier ℤ 1 a d := by
  rw [← isPoincareDual_iff_poincareDualMap_eq.1 hb]
  exact (h.kronecker_poincareDualMap a b).symm

/-- The cup product pairing of a closed oriented surface depends on two classes through their
Poincaré duals only. -/
theorem IsCupPairing.apply_eq_of_isPoincareDual (h : S.IsCupPairing (p := 1) (q := 1) ℤ β)
    (ha : S.IsPoincareDual (q := 1) (p := 1) a c) (ha' : S.IsPoincareDual (q := 1) (p := 1) a' c)
    (hb : S.IsPoincareDual (q := 1) (p := 1) b d)
    (hb' : S.IsPoincareDual (q := 1) (p := 1) b' d) : β a b = β a' b' := by
  have hskew : ∀ x y, β x y = -β y x := fun x y =>
    IsCupPairing.apply_eq_neg_apply (S := S) h x y
  calc β a b = β a b' := by
        rw [h.apply_eq_kronecker_of_isPoincareDual a hb,
          h.apply_eq_kronecker_of_isPoincareDual a hb']
    _ = -β b' a := hskew a b'
    _ = -β b' a' := by
        rw [h.apply_eq_kronecker_of_isPoincareDual b' ha,
          h.apply_eq_kronecker_of_isPoincareDual b' ha']
    _ = β a' b' := (hskew a' b').symm

/-- A class whose Poincaré dual for the opposite orientation is `c` has an opposite with the
Poincaré dual `c`. -/
theorem IsPoincareDual.neg_of_reverse (h : S.reverse.IsPoincareDual (q := 1) (p := 1) a c) :
    S.IsPoincareDual (q := 1) (p := 1) (-a) c := by
  have h2 := (isPoincareDual_reverse_iff.1 h).neg
  rwa [neg_neg] at h2

/-- The opposite of a class with the Poincaré dual `c` has the Poincaré dual `c` for the
opposite orientation. -/
theorem IsPoincareDual.reverse_neg (h : S.IsPoincareDual (q := 1) (p := 1) a c) :
    S.reverse.IsPoincareDual (q := 1) (p := 1) (-a) c :=
  isPoincareDual_reverse_iff.2 h.neg

end BordismB.ClosedOrientedManifold

namespace LinearMap.BilinForm

variable {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
  {ω : LinearMap.BilinForm ℤ M} {β : LinearMap.BilinForm ℤ N} {c d : M} {a b : N}

/-- If a value of a form is a value of a second form, the same holds for the opposite forms, on
the opposite elements in the second form. -/
theorem neg_apply_eq_neg_apply_neg_neg (e : ω c d = β a b) : (-ω) c d = (-β) (-a) (-b) := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, e, LinearMap.neg_apply, LinearMap.neg_apply,
    map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- If a value of the opposite of a form is a value of a second form, the value of the form is
the value of the opposite of the second form on the opposite elements. -/
theorem apply_eq_neg_apply_neg_neg_of_neg (e : (-ω) c d = β a b) : ω c d = (-β) (-a) (-b) := by
  have h := neg_apply_eq_neg_apply_neg_neg e
  rwa [neg_neg] at h

end LinearMap.BilinForm

namespace Manifold.FlatTorus

variable (c d : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 2)))

/-- Every class of the first integral homology of the torus is the Poincaré dual of its image
under the inverse of the Poincaré duality isomorphism. -/
theorem isPoincareDual_dualEquiv_symm :
    BordismB.ClosedOrientedManifold.IsPoincareDual (q := 1) (p := 1) BordismB.flatTorus
      (dualEquiv.symm c) c := by
  have h := isPoincareDual_dualEquiv (dualEquiv.symm c)
  rwa [LinearEquiv.apply_symm_apply] at h

/-- The form on the first integral homology of the torus is the period form on the classes
dual to the two classes. -/
theorem homologyForm_apply :
    homologyForm c d = periodForm ℤ (dualEquiv.symm c) (dualEquiv.symm d) :=
  rfl

/-- The form on the first integral homology of the torus is skew-symmetric. -/
theorem homologyForm_apply_eq_neg : homologyForm c d = -homologyForm d c := by
  rw [homologyForm_apply, homologyForm_apply]
  exact BordismB.ClosedOrientedManifold.IsCupPairing.apply_eq_neg_apply
    (BordismB.isIntersectionForm_flatTorus_periodForm ℤ) _ _

/-- The opposite of the form on the first integral homology of the torus is the period form on
the classes dual to the two classes, in the other order. -/
theorem neg_homologyForm_apply :
    (-homologyForm) c d = periodForm ℤ (dualEquiv.symm d) (dualEquiv.symm c) := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, homologyForm_apply_eq_neg, neg_neg]
  rfl

/-- The opposite of the form on the first integral homology of the torus is the period form on
the opposite of the class dual to the first class and the class dual to the second. -/
theorem neg_homologyForm_apply_eq_neg :
    (-homologyForm) c d = periodForm ℤ (-dualEquiv.symm c) (dualEquiv.symm d) := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]
  rfl

/-- The two winding classes span the first integral cohomology of the torus, with coefficients
given by the period form: `v = (v · w₂) w₁ + (w₁ · v) w₂`. -/
theorem eq_periodForm_smul_windingClassOne_add (v : singularCohomologyB ℤ (FlatTorus 2) ℤ 1) :
    v = periodForm ℤ v (windingClassTwo ℤ) • windingClassOne ℤ +
      periodForm ℤ (windingClassOne ℤ) v • windingClassTwo ℤ := by
  have hv := eq_periodOne_smul_add_periodTwo_smul ℤ v
  rw [periodForm_apply, periodForm_apply]
  simp only [periodOne_windingClassOne, periodTwo_windingClassTwo, periodTwo_windingClassOne,
    periodOne_windingClassTwo, mul_one, mul_zero, sub_zero, one_mul, zero_mul]
  exact hv

/-- **The period form on the first integral cohomology of the torus is unimodular**: every
integral functional on the first cohomology is the form with exactly one class in the first
place. -/
theorem periodForm_int_bijective : Function.Bijective ⇑(periodForm ℤ) := by
  have hskew : ∀ v w : singularCohomologyB ℤ (FlatTorus 2) ℤ 1,
      periodForm ℤ v w = -periodForm ℤ w v := fun v w => by
    rw [periodForm_apply, periodForm_apply]
    ring
  constructor
  · refine (injective_iff_map_eq_zero (periodForm ℤ)).2 fun x hx => ?_
    have h1 := eq_periodForm_smul_windingClassOne_add x
    have h2 : periodForm ℤ (windingClassOne ℤ) x = 0 := by
      rw [hskew, hx, LinearMap.zero_apply, neg_zero]
    rw [h1, hx, h2, LinearMap.zero_apply, zero_smul, zero_smul, add_zero]
  · intro f
    refine ⟨f (windingClassTwo ℤ) • windingClassOne ℤ - f (windingClassOne ℤ) • windingClassTwo ℤ,
      LinearMap.ext fun y => ?_⟩
    have hy := eq_periodForm_smul_windingClassOne_add y
    have hsk : periodForm ℤ (windingClassTwo ℤ) y = -periodForm ℤ y (windingClassTwo ℤ) :=
      hskew _ y
    calc periodForm ℤ
          (f (windingClassTwo ℤ) • windingClassOne ℤ - f (windingClassOne ℤ) • windingClassTwo ℤ) y
        = f (windingClassTwo ℤ) * periodForm ℤ (windingClassOne ℤ) y -
            f (windingClassOne ℤ) * periodForm ℤ (windingClassTwo ℤ) y := by
          rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
            LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
      _ = periodForm ℤ y (windingClassTwo ℤ) * f (windingClassOne ℤ) +
            periodForm ℤ (windingClassOne ℤ) y * f (windingClassTwo ℤ) := by
          rw [hsk]
          ring
      _ = f (periodForm ℤ y (windingClassTwo ℤ) • windingClassOne ℤ +
            periodForm ℤ (windingClassOne ℤ) y • windingClassTwo ℤ) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      _ = f y := by rw [← hy]

/-- **The form on the first integral homology of the torus is unimodular**: every integral
functional on the first homology is the form with exactly one class in the first place. -/
theorem homologyForm_bijective : Function.Bijective ⇑homologyForm := by
  constructor
  · refine (injective_iff_map_eq_zero homologyForm).2 fun x hx => ?_
    have h0 : periodForm ℤ (dualEquiv.symm x) = 0 := LinearMap.ext fun w => by
      have h : homologyForm x (dualEquiv w) = 0 := by rw [hx, LinearMap.zero_apply]
      rwa [homologyForm_apply, LinearEquiv.symm_apply_apply] at h
    have h1 := (injective_iff_map_eq_zero (periodForm ℤ)).1 periodForm_int_bijective.1 _ h0
    exact dualEquiv.symm.map_eq_zero_iff.1 h1
  · intro f
    obtain ⟨v, hv⟩ := periodForm_int_bijective.2
      (f ∘ₗ (dualEquiv : singularCohomologyB ℤ (FlatTorus 2) ℤ 1 →ₗ[ℤ] _))
    refine ⟨dualEquiv v, LinearMap.ext fun y => ?_⟩
    rw [homologyForm_apply, LinearEquiv.symm_apply_apply, hv]
    exact congrArg f (dualEquiv.apply_symm_apply y)

end Manifold.FlatTorus
