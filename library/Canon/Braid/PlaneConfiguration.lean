import Canon.Lemmas.Topology.UnorderedConfiguration
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Braid groups as fundamental groups of configuration spaces of the plane

Configurations of `n` distinct points of `ℂ`, ordered or not, based at `1, 2, …, n`. The product
of loops is concatenation, the left factor running first; Mathlib's `FundamentalGroup` composes
in the opposite order, so the groups here are its opposites.

## Main definitions

* `Braid.ConfigBraidGroup n`: the fundamental group of the unordered configurations.
* `Braid.ConfigPureBraidGroup n`: the fundamental group of the ordered configurations.
* `Braid.ConfigPureBraidGroup.toBraid n`: forgetting the order.
* `Braid.halfTwistLoop j`: the counterclockwise half turn of two neighbouring points.
* `Braid.loopGraph γ`: the graph of a loop of configurations.
-/

open Function MulOpposite unitInterval

noncomputable section

namespace Braid

variable {n : ℕ}

/-- The point `k + 1` of `ℂ`. -/
def slot (k : ℕ) : ℂ := k + 1

theorem slot_injective : Injective slot := fun _ _ h =>
  Nat.cast_injective (R := ℂ) (add_right_cancel h)

/-- The ordered configuration `(1, 2, …, n)`, the base point of the ordered configurations.

See more: cdm-vassiliev-book p.361
Convention: the base points are the natural numbers `1, …, n` on the real line. -/
def orderedBase (n : ℕ) : TopCat.configurationSpace (Fin n) ℂ :=
  ⟨fun k => slot k, slot_injective.comp Fin.val_injective⟩

/-- Forgetting the order of the points of a configuration. -/
def forgetOrder (n : ℕ) :
    C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ) :=
  ⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩

/-- The unordered configuration `{1, 2, …, n}`, the base point of the unordered configurations.

See more: egno-tensor-categories p.215
Convention: the base points are the natural numbers `1, …, n` on the real line. -/
def planeBase (n : ℕ) : UnorderedConfigurationSpace (Fin n) ℂ :=
  forgetOrder n (orderedBase n)

/-- The braid group as the fundamental group of the space of `n`-point subsets of `ℂ` at
`{1, 2, …, n}`.

See more: egno-tensor-categories p.215
See more: paris-braid-groups-artin p.9
Convention: the product of two loops is their concatenation, the left factor first; so this is the opposite of Mathlib's `FundamentalGroup`. -/
abbrev ConfigBraidGroup (n : ℕ) : Type :=
  (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (planeBase n))ᵐᵒᵖ

/-- The pure braid group as the fundamental group of the ordered configuration space of `n`
points of `ℂ` at `(1, 2, …, n)`.

See more: cdm-vassiliev-book p.361
Convention: the product of two loops is their concatenation, the left factor first; so this is the opposite of Mathlib's `FundamentalGroup`. -/
abbrev ConfigPureBraidGroup (n : ℕ) : Type :=
  (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) (orderedBase n))ᵐᵒᵖ

/-- A pure braid seen as a braid: the order of the strands is forgotten.

See more: egno-tensor-categories p.215 -/
def ConfigPureBraidGroup.toBraid (n : ℕ) : ConfigPureBraidGroup n →* ConfigBraidGroup n :=
  MonoidHom.op (FundamentalGroup.map (forgetOrder n) (orderedBase n))

/-- The angle-`θ` positions of the two moving points: opposite ends of a diameter of the circle
of radius `1/2` about `c`, at angle `0` the points `c ∓ 1/2`. -/
def halfTwistPoints (j : Fin (n - 1)) (t : ℝ) (k : Fin n) : ℂ :=
  if k.val = j.val then slot j + 1 / 2 - 1 / 2 * Complex.exp (Real.pi * t * Complex.I)
  else if k.val = j.val + 1 then slot j + 1 / 2 + 1 / 2 * Complex.exp (Real.pi * t * Complex.I)
  else slot k

theorem dist_halfTwistCentre (j : ℕ) (t : ℝ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (k : ℕ)
    (h : slot j + 1 / 2 + ε * (1 / 2 * Complex.exp (Real.pi * t * Complex.I)) = slot k) :
    k = j ∨ k = j + 1 := by
  have h1 : ‖slot k - (slot j + 1 / 2)‖ = 1 / 2 := by
    rw [← h, add_sub_cancel_left, norm_mul, norm_mul,
      show (Real.pi : ℂ) * t * Complex.I = ((Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    rcases hε with rfl | rfl <;> norm_num
  have h2 : slot k - (slot j + 1 / 2) = (((k : ℝ) - j - 1 / 2 : ℝ) : ℂ) := by
    simp only [slot]; push_cast; ring
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rcases (abs_eq (by norm_num)).1 h1 with e | e
  · exact .inr (by exact_mod_cast (by linarith : (k : ℝ) = j + 1))
  · exact .inl (by exact_mod_cast (by linarith : (k : ℝ) = j))

theorem halfTwistPoints_injective (j : Fin (n - 1)) (t : ℝ) :
    Injective (halfTwistPoints j t) := fun a b h => by
  have e := Complex.exp_ne_zero (Real.pi * t * Complex.I)
  have hM : ∀ k, slot j + 1 / 2 - 1 / 2 * Complex.exp (Real.pi * t * Complex.I) = slot k →
      k = j.val ∨ k = j.val + 1 := fun k h =>
    dist_halfTwistCentre j t (-1) (.inr rfl) k (by rw [← h]; ring)
  have hP : ∀ k, slot j + 1 / 2 + 1 / 2 * Complex.exp (Real.pi * t * Complex.I) = slot k →
      k = j.val ∨ k = j.val + 1 := fun k h =>
    dist_halfTwistCentre j t 1 (.inl rfl) k (by rw [← h]; ring)
  unfold halfTwistPoints at h
  split_ifs at h with ha ha' hb hb' hb hb' hb hb'
  all_goals first
    | exact Fin.ext (by omega)
    | exact Fin.ext (slot_injective h)
    | exact absurd (by linear_combination -h) e
    | exact absurd (by linear_combination h) e
    | exact absurd (hM _ h) (by omega)
    | exact absurd (hM _ h.symm) (by omega)
    | exact absurd (hP _ h) (by omega)
    | exact absurd (hP _ h.symm) (by omega)

theorem continuous_halfTwistPoints (j : Fin (n - 1)) (k : Fin n) :
    Continuous fun t : I => halfTwistPoints j t k := by
  unfold halfTwistPoints
  split_ifs <;> fun_prop

/-- The half twist `σ_{j+1}` as a loop: the points `j + 1` and `j + 2` make a counterclockwise
half turn about their midpoint and the others stay.

See more: egno-tensor-categories p.214
Convention: `j` counts from `0`, so the moving points are `j + 1` and `j + 2` and the loop is the sources' `σ_{j+1}`; the turn is counterclockwise. -/
def halfTwistLoop (j : Fin (n - 1)) : Path (planeBase n) (planeBase n) where
  toFun t := UnorderedConfigurationSpace.mk ⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩
  continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp
    (UnorderedConfigurationSpace.continuous_tuple fun k => continuous_halfTwistPoints j k)
  source' := by
    refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))
    simp only [orderedBase, halfTwistPoints, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, mul_one, slot]
    split_ifs with h h'
    · rw [h]; ring
    · rw [h']; push_cast; ring
    · rfl
  target' := by
    refine UnorderedConfigurationSpace.mk_eq_mk_iff.2
      ⟨Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩, funext fun k => ?_⟩
    simp only [orderedBase, Function.comp_apply, halfTwistPoints, Set.Icc.coe_one,
      Complex.ofReal_one, mul_one, Complex.exp_pi_mul_I, slot, Equiv.swap_apply_def, Fin.ext_iff,
      apply_ite Fin.val]
    split_ifs <;> first | omega | (push_cast [*]; ring)

/-- The class of a half twist.

See more: egno-tensor-categories p.214 -/
def halfTwistClass (j : Fin (n - 1)) : ConfigBraidGroup n :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (halfTwistLoop j)))

/-- The graph of a loop of configurations: the pairs `(z, t)` with `z` a point of `γ t`.

See more: egno-tensor-categories p.215 -/
def loopGraph (γ : Path (planeBase n) (planeBase n)) : Set (ℂ × I) :=
  {p | p.1 ∈ UnorderedConfigurationSpace.descend (fun w => Set.range w.1)
    (fun τ w => τ.surjective.range_comp w.1) (γ p.2)}

end Braid
