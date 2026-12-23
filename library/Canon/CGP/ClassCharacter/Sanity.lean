/-
Tests for the homomorphism `φ_ω` of a class of `H¹(X; ℂ/2ℤ)`.
-/
import Canon.CGP.ClassCharacter
import Canon.Lemmas.SingularCohomology.LoopKronecker

/-!
# Tests for `CGP.classCharacter`

* The homomorphism `x ↦ e^{iπx}` of `ℂ/2ℤ`: its value on the class of `x`; the values `i` at
  `1/2`, `-1` at `1` and `-i` at `3/2`; it is injective.
* `φ_ω(h) = e^{iπx} = i^{2x}` for every complex number `x` of the class `⟨ω, h⟩`; every value
  of `φ_ω` has absolute value `e^{-π Im x}`, so it lies on the unit circle exactly when `x` is
  real modulo `2`.
* `φ_0 = 1`, `φ_{ω + ω'} = φ_ω φ_{ω'}`, `φ_{-ω} = φ_ω⁻¹`; `φ_ω = φ_{ω'}` exactly when `ω` and
  `ω'` have the same values on `H₁(X)`; `φ_ω` is natural in the space.
* On the class of a loop `γ`, `φ_ω` is `e^{iπ ω(γ)}`, where `ω(γ)` is the value of a cocycle of
  `ω` on `γ`.
* The circle: for every `c` in `ℂ/2ℤ` there is a class whose `φ_ω` takes the value `e^{iπc}` on
  the class of the loop that runs once counterclockwise; for `c = 1/2` it is `i`, of order
  four, and for the integral class `c = 1` it is `-1`.
* On the spheres `S^n`, `n ≥ 2`, as on the 3-sphere, every `φ_ω` is trivial.
-/

namespace CGP

universe u

open Complex AlgebraicTopology CategoryTheory

/-! ### The homomorphism `x ↦ e^{iπx}` -/

/-- The value of `classCharacter.expPi` on the class of `x` is `e^{iπx}`. -/
theorem expPi_mk (x : ℂ) :
    ((classCharacter.expPi (Multiplicative.ofAdd ((x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : ℂˣ) : ℂ) =
      Complex.exp (Real.pi * I * x) :=
  rfl

/-- Value. `e^{iπ/2} = i`. -/
theorem expPi_one_half :
    ((classCharacter.expPi (Multiplicative.ofAdd (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : ℂˣ) :
      ℂ) = I := by
  rw [expPi_mk]
  have h : (Real.pi : ℂ) * I * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- Value. `e^{iπ} = -1`. -/
theorem expPi_one :
    ((classCharacter.expPi (Multiplicative.ofAdd (((1 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) : ℂˣ) : ℂ) =
      -1 := by
  rw [expPi_mk, mul_one, Complex.exp_pi_mul_I]

/-- Property. The homomorphism `x ↦ e^{iπx}` of `ℂ/2ℤ` is injective: `e^{iπx} = 1` only for
`x` an even integer. -/
theorem expPi_injective : Function.Injective classCharacter.expPi := by
  rw [injective_iff_map_eq_one]
  intro a ha
  induction a using Multiplicative.rec with
  | _ a =>
    induction a using QuotientAddGroup.induction_on with
    | _ x =>
      have h1 : Complex.exp (Real.pi * I * x) = 1 := by
        rw [← expPi_mk, ha]
        rfl
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hx : x = n * 2 := by
        have hpi : (Real.pi : ℂ) * I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
        apply mul_left_cancel₀ hpi
        rw [hn]
        ring
      have h0 : ((x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := by
        rw [QuotientAddGroup.eq_zero_iff]
        exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by rw [hx, zsmul_eq_mul]⟩
      rw [h0]
      rfl

/-! ### The values of `φ_ω` -/

variable {X : Type u} [TopologicalSpace X]

/-- The value of `φ_ω` on `h` is the image of `⟨ω, h⟩` under `x ↦ e^{iπx}`. -/
theorem classCharacter_ofAdd
    (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    classCharacter ω (Multiplicative.ofAdd h) =
      classCharacter.expPi (Multiplicative.ofAdd
        (singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω h)) :=
  rfl

/-- Value. `φ_ω(h) = e^{iπx}` for every complex number `x` whose class modulo `2` is the value
`⟨ω, h⟩` of `ω` on `h`. -/
theorem classCharacter_apply (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : ℂ)
    (hx : singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω h =
      ((x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ((classCharacter ω (Multiplicative.ofAdd h) : ℂˣ) : ℂ) = Complex.exp (Real.pi * I * x) := by
  rw [classCharacter_ofAdd, hx, expPi_mk]

/-- Value, the second form of the source. `φ_ω(h) = i^{2x}` for every complex number `x` whose
class modulo `2` is `⟨ω, h⟩`, the power of `i` being `e^{(iπ/2) · 2x}`. -/
theorem classCharacter_apply_eq_cpow
    (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : ℂ)
    (hx : singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω h =
      ((x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ((classCharacter ω (Multiplicative.ofAdd h) : ℂˣ) : ℂ) = I ^ (2 * x) := by
  rw [classCharacter_apply ω h x hx, Complex.cpow_def_of_ne_zero I_ne_zero, Complex.log_I]
  congr 1
  ring

/-- Property. The absolute value of `φ_ω(h)` is `e^{-π Im x}` for `x` of the class `⟨ω, h⟩`:
the values of `φ_ω` lie on the unit circle when `ω` takes real values modulo `2`. -/
theorem norm_classCharacter_apply
    (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) (x : ℂ)
    (hx : singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω h =
      ((x : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) :
    ‖((classCharacter ω (Multiplicative.ofAdd h) : ℂˣ) : ℂ)‖ = Real.exp (-(Real.pi * x.im)) := by
  rw [classCharacter_apply ω h x hx, Complex.norm_exp]
  congr 1
  simp

/-! ### The dependence on the class -/

/-- Property. The zero class has the trivial homomorphism. -/
theorem classCharacter_zero :
    classCharacter (0 : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) = 1 := by
  refine MonoidHom.ext fun a => ?_
  rw [← ofAdd_toAdd a, classCharacter_ofAdd, map_zero, LinearMap.zero_apply, ofAdd_zero,
    map_one]
  rfl

/-- Property. `φ_{ω + ω'} = φ_ω φ_{ω'}`. -/
theorem classCharacter_add
    (ω ω' : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    classCharacter (ω + ω') = classCharacter ω * classCharacter ω' := by
  refine MonoidHom.ext fun a => ?_
  rw [MonoidHom.mul_apply, ← ofAdd_toAdd a, classCharacter_ofAdd, classCharacter_ofAdd,
    classCharacter_ofAdd, map_add, LinearMap.add_apply, ofAdd_add, map_mul]

/-- Property. `φ_{-ω} = φ_ω⁻¹`. -/
theorem classCharacter_neg (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    classCharacter (-ω) = (classCharacter ω)⁻¹ := by
  refine MonoidHom.ext fun a => ?_
  rw [MonoidHom.inv_apply, ← ofAdd_toAdd a, classCharacter_ofAdd, classCharacter_ofAdd, map_neg,
    LinearMap.neg_apply, ofAdd_neg, map_inv]

/-- Property. The classes `ω` and `ω'` have the same homomorphism exactly when they take the
same values on the first homology group. -/
theorem classCharacter_eq_iff
    (ω ω' : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    classCharacter ω = classCharacter ω' ↔
      singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω =
        singularCohomologyB.kronecker ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ω' := by
  constructor
  · intro h
    ext a
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd a)
    rw [classCharacter_ofAdd, classCharacter_ofAdd] at h1
    exact Multiplicative.ofAdd.injective (expPi_injective h1)
  · intro h
    unfold classCharacter
    rw [h]

/-- Property. `φ` is natural: for a continuous map `f : X → Y` and a class `ω` of `Y`,
`φ_{f^* ω}(h) = φ_ω(f_* h)`. -/
theorem classCharacter_map {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (ω : singularCohomologyB ℤ Y (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) :
    classCharacter (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f ω)
        (Multiplicative.ofAdd h) =
      classCharacter ω (Multiplicative.ofAdd
        ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).hom h)) := by
  rw [classCharacter_ofAdd, classCharacter_ofAdd, singularCohomologyB.kronecker_map]

/-! ### Loops -/

/-- Property. On the homology class of a loop `γ`, the class of a cycle whose chain is the
`1`-chain `1 · γ`, the homomorphism `φ_ω` takes the value `e^{iπ ω(γ)}`, where `ω(γ)` is the
value of `ω` on the loop. -/
theorem classCharacter_loop (ω : singularCohomologyB ℤ X (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
    {x : X} (γ : Path x x)
    (z : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).cycles 1)
    (hz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 1).hom z =
        singularSimplexChain ℤ (SingularSimplex.ofPath γ)) :
    classCharacter ω (Multiplicative.ofAdd
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homologyπ 1).hom z)) =
      classCharacter.expPi (Multiplicative.ofAdd
        (singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ ω)) := by
  exact (classCharacter_ofAdd ω _).trans (congrArg (fun c => classCharacter.expPi (Multiplicative.ofAdd c))
    (singularCohomologyB.kronecker_homologyπ_eq_evalLoop ℤ ω γ z hz))

/-! ### Examples -/

/-- Real example, the circle. For every `c` in `ℂ/2ℤ` the circle carries a class `ω` with the
value `c` on the loop that runs once counterclockwise around it, and `φ_ω` takes the value
`e^{iπc}` on the homology class of this loop. -/
theorem exists_classCharacter_circle (c : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (ω : singularCohomologyB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).cycles 1),
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (Circle.loop 0 1) ω =
          c ∧
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).iCycles 1).hom z =
            singularSimplexChain ℤ (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
        classCharacter ω (Multiplicative.ofAdd
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).homologyπ 1).hom z)) =
          classCharacter.expPi (Multiplicative.ofAdd c) := by
  obtain ⟨ω, z, hc, hz, -⟩ :=
    exists_kronecker_circle_eq ℤ (A := ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) c
  exact ⟨ω, z, hc, hz, by rw [classCharacter_loop ω (Circle.loop 0 1) z hz, hc]⟩

/-- Real example, a value. The circle carries a class `ω` whose homomorphism `φ_ω` takes the
value `i` on the class of the loop that runs once counterclockwise: a homomorphism with values
of order four. -/
theorem exists_classCharacter_circle_eq_I :
    ∃ (ω : singularCohomologyB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).cycles 1),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).iCycles 1).hom z =
            singularSimplexChain ℤ (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
        ((classCharacter ω (Multiplicative.ofAdd
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).homologyπ 1).hom z)) :
          ℂˣ) : ℂ) = I := by
  obtain ⟨ω, z, -, hz, h⟩ := exists_classCharacter_circle
    (((1 / 2 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨ω, z, hz, by rw [h, expPi_one_half]⟩

/-- Real example, an integral class. The circle carries a class `ω` with the integral value `1`
on the loop that runs once counterclockwise, and its homomorphism `φ_ω` takes the value `-1` on
the class of this loop: `φ_ω` is not trivial although `ω` comes from `ℤ/2ℤ`. -/
theorem exists_classCharacter_circle_eq_neg_one :
    ∃ (ω : singularCohomologyB ℤ Circle (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1)
      (z : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).cycles 1),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).iCycles 1).hom z =
            singularSimplexChain ℤ (SingularSimplex.ofPath (Circle.loop 0 1)) ∧
        ((classCharacter ω (Multiplicative.ofAdd
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Circle)).homologyπ 1).hom z)) :
          ℂˣ) : ℂ) = -1 := by
  obtain ⟨ω, z, -, hz, h⟩ := exists_classCharacter_circle
    (((1 : ℂ)) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  exact ⟨ω, z, hz, by rw [h, expPi_one]⟩

/-- Failing example. On the sphere `S^n`, `n ≥ 2`, as on the 3-sphere, every class of
`H¹(S^n; ℂ/2ℤ)` is zero, and `φ_ω` is trivial for all of them. -/
theorem classCharacter_sphere {n : ℕ} (hn : 2 ≤ n)
    (ω : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1) :
    classCharacter ω = 1 := by
  have := subsingleton_singularCohomology_one_sphere ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) hn
  rw [Subsingleton.elim ω 0, classCharacter_zero]

end CGP
