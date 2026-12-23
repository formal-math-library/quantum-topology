import Canon.AlgebraicGeometry.Group.Torsor.Connection
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Linarith

namespace TwistByGSetWidening

open Representation

/-- The representation of `ℚˣ` on `ℚ` by multiplication, `t · x = t x` (the weight-one character of
`𝔾_m(ℚ)`). -/
abbrev weightOne : Representation ℚ ℚˣ ℚ := Representation.ofDistribMulAction ℚ ℚˣ ℚ

/-- Fact (1), the declaration at the instance: twisting `weightOne` by the one-point `ℚˣ`-set gives
the zero submodule (the invariants of `t ↦ t`), although `weightOne` is a line: off torsors the
twist need not be `≅ M`. -/
theorem twistByGSet_punit_eq_bot : weightOne.twistByGSet PUnit = ⊥ := by
  ext f
  rw [Submodule.mem_bot]
  refine ⟨fun hf => ?_, fun hf => hf ▸ Submodule.zero_mem _⟩
  have h : f PUnit.unit = (2 : ℚ) * f PUnit.unit := hf (Units.mk0 2 two_ne_zero) PUnit.unit
  have h0 : f PUnit.unit = 0 := by linarith
  funext s
  exact h0

/-- Fact (2), the dropped assumption negated at the same instance: the one-point set is not a
`ℚˣ`-torsor, the action is not simply transitive (both `1` and `2` fix the point). -/
theorem not_simplyTransitive_punit : ¬ ∀ s t : PUnit, ∃! g : ℚˣ, g • s = t := by
  intro h
  obtain ⟨g, -, hg⟩ := h PUnit.unit PUnit.unit
  have h1 : (1 : ℚˣ) = g := hg 1 rfl
  have h2 : Units.mk0 (2 : ℚ) two_ne_zero = g := hg _ rfl
  have h3 : (1 : ℚ) = 2 := congrArg Units.val (h1.trans h2.symm)
  norm_num at h3

/-- The printed case back: twisting by `S = G` (left multiplication; a torsor when `G` is a group)
gives `M`, by
evaluation at `1`. -/
theorem twistByGSet_self_eval_one_bijective {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) :
    Function.Bijective (fun f : ρ.twistByGSet G => (f : G → V) 1) := by
  refine ⟨fun f f' h => Subtype.ext (funext fun s => ?_), fun v => ⟨⟨fun s => ρ s v, ?_⟩, ?_⟩⟩
  · have e1 : (f : G → V) (s • 1) = ρ s ((f : G → V) 1) := f.2 s 1
    have e2 : (f' : G → V) (s • 1) = ρ s ((f' : G → V) 1) := f'.2 s 1
    rw [smul_eq_mul, mul_one] at e1 e2
    rw [e1, e2]
    exact congrArg (ρ s) h
  · intro g s
    simp only [smul_eq_mul, map_mul, Module.End.mul_apply]
  · simp

end TwistByGSetWidening
