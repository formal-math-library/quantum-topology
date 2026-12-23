/-
The connected sum of a three-manifold with a thickened torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The connected sum with a thickened torus

Let `b` be a ball around a point `z` of a three-manifold `Y`.  The connected sum of `Y` and
`T² × [0, 1]` at `z` is formed by turning the ball without `z` inside out and gluing it to a ball of
`T² × [1/4, 3/4]` without its centre.  When a surface `Σ` splits `Y` into two handlebodies and the
ball into two half balls, the connected sum is the union of two compression bodies, which meet in the
connected sum of `Σ` and `T²`.

## Main definitions

* `FurtherTheory.LagrangianFloer.TorusSum b`: the connected sum.
* `FurtherTheory.LagrangianFloer.TorusSum.part b U J`: the parts of the connected sum that come from
  a part `U` of `Y` and a part `J` of `[0, 1]`, without the line over a point `w` of `T²`.
-/

open Complex Set Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

universe u

variable {Y : Type u}

/-- The open ball around `(1, 1, 1/2)` in `T² × [1/4, 3/4]`, with coordinates in `ℂ × ℝ`. -/
def torusBall (x : ℂ × ℝ) : (Circle × Circle) × unitInterval :=
  ((Circle.exp (2 * Real.arctan x.1.re), Circle.exp (2 * Real.arctan x.1.im)),
    projIcc 0 1 zero_le_one (1 / 2 + Real.arctan x.2 / (2 * Real.pi)))

theorem arg_exp_arctan (x : ℝ) : arg (Circle.exp (2 * Real.arctan x)) = 2 * Real.arctan x :=
  Circle.arg_exp (by linarith [Real.neg_pi_div_two_lt_arctan x])
    (by linarith [Real.arctan_lt_pi_div_two x])

/-- The ball does not reach the point `(-1, -1)`. -/
theorem torusBall_ne (x : ℂ × ℝ) : (torusBall x).1 ≠ -1 := fun h => by
  have h1 := arg_exp_arctan x.1.re
  rw [show Circle.exp (2 * Real.arctan x.1.re) = -1 from congrArg Prod.fst h, Circle.coe_neg,
    Circle.coe_one, arg_neg_one] at h1
  linarith [Real.arctan_lt_pi_div_two x.1.re]

/-- Only the points over `0` lie over `(1, 1)`. -/
theorem eq_zero_of_torusBall {x : ℂ × ℝ} (h : (torusBall x).1 = 1) : x.1 = 0 := by
  have h1 : ∀ {x : ℝ}, Circle.exp (2 * Real.arctan x) = 1 → x = 0 := fun {x} hx => by
    have := arg_exp_arctan x
    rw [hx, Circle.coe_one, arg_one] at this
    exact Real.arctan_eq_zero_iff.1 (by linarith)
  exact Complex.ext (h1 (congrArg Prod.fst h)) (h1 (congrArg Prod.snd h))

/-- The map `(p, t) ↦ (p̄, t) / (|p|² + t²)`, which turns the ball without its centre inside out.  On
`ℂ × {0}` it is `p ↦ 1 / p`. -/
def evert (x : ℂ × ℝ) : ℂ × ℝ :=
  (normSq x.1 + x.2 ^ 2)⁻¹ • (star x.1, x.2)

variable (b : ℂ × ℝ → Y)

/-- The connected sum `Y#` of `Y` and `T² × [0, 1]` along a ball `b` of `Y`: the centres of `b` and
`torusBall` are taken out, and the rest of the two balls is glued by `evert`. -/
def TorusSum : Type u :=
  Quot fun (p q : {y // y ≠ b 0} ⊕ {q // q ≠ torusBall 0}) =>
    ∃ x hx hx', p = .inl ⟨b x, hx⟩ ∧ q = .inr ⟨torusBall (evert x), hx'⟩

namespace TorusSum

/-- The points of `Y#` that come from a point of `U` or from one of `(T² ∖ {w}) × J`, where
`w = (-1, -1)`.  For the surface `Σ` and `J = {1/2}` this is `Σ# ∖ {w}`; for `U₀` and `[0, 1/2]`, or
`U₁` and `[1/2, 1]`, it is the compression body `Uᵢ#` without the line `ℓᵢ` over `w`. -/
def part (U : Set Y) (J : Set ℝ) : Set (TorusSum b) :=
  (fun y => Quot.mk _ (.inl y)) '' {y | y.1 ∈ U} ∪
    (fun q => Quot.mk _ (.inr q)) '' {q | q.1.1 ≠ -1 ∧ (q.1.2 : ℝ) ∈ J}

theorem part_mono {U V : Set Y} {J K : Set ℝ} (h : U ⊆ V) (h' : J ⊆ K) : part b U J ⊆ part b V K :=
  union_subset_union (image_mono fun _ hy => h hy) (image_mono fun _ hq => ⟨hq.1, h' hq.2⟩)

variable [TopologicalSpace Y]

instance : TopologicalSpace (TorusSum b) := inferInstanceAs (TopologicalSpace (Quot _))

/-- The inclusion of `U ∖ {z}` in a part of `Y#`, where `z` is the centre of the ball. -/
def inclusion (U : Set Y) (J : Set ℝ) : C(↥(U \ {b 0}), part b U J) where
  toFun y := ⟨Quot.mk _ (.inl ⟨y, y.2.2⟩), .inl ⟨_, y.2.1, rfl⟩⟩
  continuous_toFun := (continuous_quot_mk.comp (by fun_prop)).subtype_mk _

/-- A circle around `w` in `Σ# ∖ {w}`, run clockwise. -/
def meridian (U : Set Y) : C(Circle, part b U {1 / 2}) where
  toFun u := ⟨Quot.mk _ (.inr ⟨(-(torusBall (star (u : ℂ), 0)).1, (torusBall 0).2), fun h =>
      torusBall_ne _ (neg_eq_iff_eq_neg.1 ((congrArg Prod.fst h).trans (by simp [torusBall])))⟩),
    .inr ⟨_, ⟨fun h => by simpa using eq_zero_of_torusBall (neg_inj.1 h),
      by simp [torusBall, projIcc]; norm_num⟩, rfl⟩⟩
  continuous_toFun := by
    refine (continuous_quot_mk.comp (continuous_inr.comp (Continuous.subtype_mk ?_ _))).subtype_mk _
    unfold torusBall
    fun_prop

end TorusSum

end FurtherTheory.LagrangianFloer

end
