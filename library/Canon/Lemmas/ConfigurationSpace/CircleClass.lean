/-
The degree one class of the circle and the classes it gives to non-vanishing functions.
-/
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.SingularCohomology.RingMap
import Canon.Lemmas.SingularCohomology.SphereClass
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The class of the circle and of the direction of a non-vanishing function

The class `circleGenerator R` of `H¹(S¹; R)` takes the value `1` on the counterclockwise loop.  It
is a sphere class, so it gives the cohomology of every product with a circle.  A continuous
function `h : X → ℂ` without zeros gives the class `directionClass R h hne` of `H¹(X; R)`, the
pullback of the generator along `x ↦ h x / ‖h x‖`.

## Main results

* `AlgebraicTopology.isSphereClass_circleGenerator`: the generator is a sphere class.
* `AlgebraicTopology.directionClass_mul`: the class of a product is the sum of the classes.
* `AlgebraicTopology.directionClass_const_mul`: a constant factor does not change the class.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable (R : Type w) [CommRing R]

/-- The class of the circle with the value `1` on the loop that runs once counterclockwise. -/
def circleGenerator : singularCohomologyB R Circle R 1 :=
  (singularCohomologyOneCircle R R).symm 1

/-- The generator has value one. -/
theorem singularCohomologyOneCircle_circleGenerator :
    singularCohomologyOneCircle R R (circleGenerator R) = 1 :=
  LinearEquiv.apply_symm_apply _ _

/-- Every class of degree one of the circle is a multiple of the generator. -/
theorem smul_circleGenerator (c : singularCohomologyB R Circle R 1) :
    singularCohomologyOneCircle R R c • circleGenerator R = c := by
  refine (singularCohomologyOneCircle R R).injective ?_
  rw [map_smul, singularCohomologyOneCircle_circleGenerator, smul_eq_mul, mul_one]

/-- A constant map pulls a class of positive degree back to zero. -/
theorem singularCohomologyB.map_const_eq_zero {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} (hn : n ≠ 0) (y : Y) (a : singularCohomologyB R Y R n) :
    singularCohomologyB.map R R n (ContinuousMap.const X y) a = 0 := by
  have e : ContinuousMap.const X y =
      (ContinuousMap.const PUnit y).comp (ContinuousMap.const X PUnit.unit) := rfl
  have := subsingleton_singularCohomology_of_subsingleton R PUnit R hn
  rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map R R n (ContinuousMap.const PUnit y) a) 0, map_zero]

/-- The unit class is a left unit for classes of degree one. -/
theorem cupProductB_one_left_degree_one {X : Type} [TopologicalSpace X]
    (y : singularCohomologyB R X R 1) :
    cupProductB (LinearMap.mul R R)
      (GradedMonoid.GOne.one : singularCohomologyB R X R 0) y = y := by
  have h := gradedMonoid_mk_cupProductB_constantCocycle_left (LinearMap.mul R R) (1 : R)
    (fun b => one_mul b) y
  exact eq_of_heq (Sigma.mk.inj h).2

/-- Some multiple of the generator by a unit is a sphere class. -/
theorem exists_isSphereClass_units_smul_circleGenerator :
    ∃ (u : Rˣ) (e : Circle), IsSphereClass R 1 ((u : R) • circleGenerator R) e := by
  obtain ⟨x₀, e₀, hx₀⟩ := exists_isSphereClass_sphere R 1
  obtain ⟨x, hx⟩ := hx₀.exists_of_homotopyEquiv
    Circle.homeomorphEuclideanSphere.symm.toHomotopyEquiv
  set e := Circle.homeomorphEuclideanSphere.symm.toHomotopyEquiv.toFun e₀
  obtain ⟨α, β, hαβ⟩ := hx.exists_eq PUnit 0
    (singularCohomologyB.map R R 1 (prodProjSnd PUnit Circle) (circleGenerator R))
  -- the coefficient of a point is a scalar
  have hβ : ∃ b : R, β = b • (GradedMonoid.GOne.one : singularCohomologyB R PUnit R 0) := by
    refine ⟨singularCohomologyZeroEquivOfPathConnected R PUnit R β,
      (singularCohomologyZeroEquivOfPathConnected R PUnit R).injective ?_⟩
    have h1 : singularCohomologyZeroEquivOfPathConnected R PUnit R
        (GradedMonoid.GOne.one : singularCohomologyB R PUnit R 0) = 1 :=
      singularCohomologyZeroEquivOfPathConnected_mk _ PUnit.unit
    rw [map_smul, h1, smul_eq_mul, mul_one]
  obtain ⟨b, rfl⟩ := hβ
  have := subsingleton_singularCohomology_of_subsingleton R PUnit R (n := 0 + 1) one_ne_zero
  rw [Subsingleton.elim α 0, map_zero] at hαβ
  replace hαβ := (zero_add _).symm.trans hαβ
  rw [map_smul, map_smul, LinearMap.smul_apply] at hαβ
  let s : C(Circle, PUnit × Circle) :=
    (ContinuousMap.const Circle PUnit.unit).prodMk (ContinuousMap.id Circle)
  have h := congrArg (singularCohomologyB.map R R 1 s) hαβ
  rw [map_smul, singularCohomologyB.map_map] at h
  have e2 : (prodProjSnd PUnit Circle).comp s = ContinuousMap.id Circle := rfl
  rw [e2, singularCohomologyB.map_id, LinearMap.id_apply] at h
  have h' : b • singularCohomologyB.map R R 1 s (cupProductB (LinearMap.mul R R)
      (singularCohomologyB.map R R 0 (prodProjFst PUnit Circle)
        (GradedMonoid.GOne.one : singularCohomologyB R PUnit R 0))
      (singularCohomologyB.map R R 1 (prodProjSnd PUnit Circle) x)) = b • x := by
    refine congrArg (b • ·) ?_
    refine (singularCohomologyB.map_cupProductB (p := 0) (q := 1) s _ _).trans ?_
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map, e2,
      singularCohomologyB.map_id, LinearMap.id_apply]
    refine Eq.trans (congrArg (fun z => cupProductB (LinearMap.mul R R) z x) ?_)
      (cupProductB_one_left_degree_one R x)
    rfl
  rw [h', ← smul_circleGenerator R x, smul_smul] at h
  have hunit : b * singularCohomologyOneCircle R R x = 1 := by
    have := congrArg (singularCohomologyOneCircle R R) h
    simpa [singularCohomologyOneCircle_circleGenerator] using this
  refine ⟨⟨singularCohomologyOneCircle R R x, b, (mul_comm _ _).trans hunit, hunit⟩, e, ?_⟩
  rw [Units.val_mk, smul_circleGenerator]
  exact hx

/-- **The generator of the circle is a sphere class**, at every base point. -/
theorem isSphereClass_circleGenerator (e : Circle) :
    IsSphereClass R 1 (circleGenerator R) e := by
  obtain ⟨u, e', hu⟩ := exists_isSphereClass_units_smul_circleGenerator R
  refine ⟨fun Y _ => singularCohomologyB.map_const_eq_zero R one_ne_zero e _, hu.low, ?_, ?_⟩
  · intro Y _ m γ
    obtain ⟨α, β, h⟩ := hu.exists_eq Y m γ
    refine ⟨α, (u : R) • β, ?_⟩
    rw [← h]
    simp only [map_smul, LinearMap.smul_apply]
  · intro Y _ m α β h
    have hinv : (u : R) • ((↑u⁻¹ : R) • β) = β := by rw [smul_smul, u.mul_inv, one_smul]
    have h0 : (↑u⁻¹ : R) • β = 0 := by
      refine hu.unique Y m α ((↑u⁻¹ : R) • β) ?_
      rw [← h]
      simp only [map_smul, LinearMap.smul_apply, smul_smul, u.mul_inv, one_smul]
    rw [← hinv, h0, smul_zero]

/-- The multiplication of the circle, as a continuous map. -/
abbrev circleMulMap : C(Circle × Circle, Circle) :=
  ⟨fun p => p.1 * p.2, continuous_mul⟩

/-- The pullback of the generator along multiplication is the sum of its two pullbacks. -/
theorem map_circleMulMap_circleGenerator :
    singularCohomologyB.map R R 1 circleMulMap (circleGenerator R) =
      singularCohomologyB.map R R 1 (prodProjFst Circle Circle) (circleGenerator R) +
        singularCohomologyB.map R R 1 (prodProjSnd Circle Circle) (circleGenerator R) := by
  obtain ⟨⟨a, b⟩, hab⟩ := (singularCohomologyOneProdMap_bijective R R
    (X := Circle) (Y := Circle)).2 (singularCohomologyB.map R R 1 circleMulMap (circleGenerator R))
  rw [singularCohomologyOneProdMap, LinearMap.coprod_apply] at hab
  let i₁ : C(Circle, Circle × Circle) :=
    (ContinuousMap.id Circle).prodMk (ContinuousMap.const Circle 1)
  let i₂ : C(Circle, Circle × Circle) :=
    (ContinuousMap.const Circle 1).prodMk (ContinuousMap.id Circle)
  have hmul₁ : circleMulMap.comp i₁ =
        ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => mul_one z
  have hmul₂ : circleMulMap.comp i₂ =
        ContinuousMap.id Circle :=
    ContinuousMap.ext fun z => one_mul z
  have ha : a = circleGenerator R := by
    have h := congrArg (singularCohomologyB.map R R 1 i₁) hab
    rw [map_add, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, hmul₁] at h
    have e1 : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp i₁ =
        ContinuousMap.id Circle :=
      rfl
    have e2 : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp i₁ =
        ContinuousMap.const Circle 1 := rfl
    rw [e1, e2, singularCohomologyB.map_id, LinearMap.id_apply, LinearMap.id_apply,
      singularCohomologyB.map_const_eq_zero R one_ne_zero, add_zero] at h
    exact h
  have hb : b = circleGenerator R := by
    have h := congrArg (singularCohomologyB.map R R 1 i₂) hab
    rw [map_add, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map, hmul₂] at h
    have e1 : (ContinuousMap.fst : C(Circle × Circle, Circle)).comp i₂ =
        ContinuousMap.const Circle 1 := rfl
    have e2 : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp i₂ =
        ContinuousMap.id Circle :=
      rfl
    rw [e1, e2, singularCohomologyB.map_id, LinearMap.id_apply, LinearMap.id_apply,
      singularCohomologyB.map_const_eq_zero R one_ne_zero, zero_add] at h
    exact h
  rw [← hab, ha, hb]

section Direction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of degree one of a complex function without zeros: the pullback of the generator
of the circle along the direction of the function. -/
def directionClass (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) : singularCohomologyB R X R 1 :=
  singularCohomologyB.map R R 1 (Circle.unitDirection h hne) (circleGenerator R)

/-- Functions with the same values have the same class. -/
theorem directionClass_congr {h k : C(X, ℂ)} {hh : ∀ x, h x ≠ 0} {hk : ∀ x, k x ≠ 0}
    (e : ∀ x, h x = k x) : directionClass R h hh = directionClass R k hk := by
  obtain rfl : h = k := ContinuousMap.ext e
  rfl

/-- The pullback of the class of a function is the class of the composite. -/
theorem map_directionClass (f : C(Y, X)) (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) :
    singularCohomologyB.map R R 1 f (directionClass R h hne) =
      directionClass R (h.comp f) fun y => hne (f y) := by
  rw [directionClass, singularCohomologyB.map_map]
  rfl

/-- The class of a product is the sum of the classes. -/
theorem directionClass_mul (h k : C(X, ℂ)) (hh : ∀ x, h x ≠ 0) (hk : ∀ x, k x ≠ 0) :
    directionClass R (h * k) (fun x => mul_ne_zero (hh x) (hk x)) =
      directionClass R h hh + directionClass R k hk := by
  have e : Circle.unitDirection (h * k) (fun x => mul_ne_zero (hh x) (hk x)) =
      circleMulMap.comp ((Circle.unitDirection h hh).prodMk (Circle.unitDirection k hk)) := by
    refine ContinuousMap.ext fun x => Circle.ext ?_
    simp [Circle.coe_unitDirection, mul_div_mul_comm]
  refine (congrArg (fun φ => singularCohomologyB.map R R 1 φ (circleGenerator R)) e).trans ?_
  rw [← singularCohomologyB.map_map, map_circleMulMap_circleGenerator,
    map_add, singularCohomologyB.map_map, singularCohomologyB.map_map]
  rfl

/-- The class of a constant is zero. -/
theorem directionClass_const (c : ℂ) (hc : c ≠ 0) :
    directionClass R (ContinuousMap.const X c) (fun _ => hc) = 0 := by
  have e : Circle.unitDirection (ContinuousMap.const X c) (fun _ => hc) =
      ContinuousMap.const X ⟨c / ‖c‖, by simp [Submonoid.unitSphere, hc]⟩ := rfl
  refine (congrArg (fun φ => singularCohomologyB.map R R 1 φ (circleGenerator R)) e).trans ?_
  exact singularCohomologyB.map_const_eq_zero R one_ne_zero _ _

/-- A constant factor does not change the class. -/
theorem directionClass_const_mul (c : ℂ) (hc : c ≠ 0) (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) :
    directionClass R (ContinuousMap.const X c * h) (fun x => mul_ne_zero hc (hne x)) =
      directionClass R h hne := by
  rw [directionClass_mul R _ _ (fun _ => hc) hne, directionClass_const, zero_add]

/-- A function and its negative have the same class. -/
theorem directionClass_neg {h k : C(X, ℂ)} {hh : ∀ x, h x ≠ 0} {hk : ∀ x, k x ≠ 0}
    (e : ∀ x, k x = -h x) : directionClass R k hk = directionClass R h hh := by
  refine Eq.trans (directionClass_congr R fun x => ?_)
    (directionClass_const_mul R (-1) (neg_ne_zero.2 one_ne_zero) h hh)
  simp [e x]

/-- The square of the class of a function vanishes. -/
theorem cupProductB_directionClass_self (h : C(X, ℂ)) (hne : ∀ x, h x ≠ 0) :
    cupProductB (LinearMap.mul R R) (directionClass R h hne) (directionClass R h hne) = 0 := by
  rw [directionClass, ← singularCohomologyB.map_cupProductB]
  have : Subsingleton (singularCohomologyB R Circle R (1 + 1)) :=
    (isSphereClass_circleGenerator R 1).subsingleton (by decide) (by decide)
  rw [Subsingleton.elim (cupProductB (LinearMap.mul R R) (circleGenerator R) (circleGenerator R)) 0,
    map_zero]

end Direction

end AlgebraicTopology
