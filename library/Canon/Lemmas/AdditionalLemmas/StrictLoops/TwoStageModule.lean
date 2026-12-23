import Canon.Lemmas.AdditionalLemmas.StrictLoops.CircleRing
import Canon.Lemmas.AdditionalLemmas.StrictLoops.Product
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Knot.AxisComplement

/-!
# A module with two homotopy groups, on which the positive degrees act by zero

Let `A` be the square-zero extension of `ℤ` by the circle group, with `π₀A = π₁A = ℤ`. The module
`M` has `π₀M = π₁M = ℤ`, and `A` acts on it through `ℤ`. So there is an isomorphism
`π₁A ⊗ π₀M ≅ π₁M`, but the map that the action induces is zero.

## Main definitions

* `AdditionalLemmas.StrictLoops.twoStageModule P`: the module `M`.

## Main results

* `AdditionalLemmas.StrictLoops.nonempty_pi_one_circleRing`,
  `AdditionalLemmas.StrictLoops.subsingleton_pi_circleRing`: the homotopy groups of `A`.
* `AdditionalLemmas.StrictLoops.nonempty_pi_zero_twoStageModule`,
  `AdditionalLemmas.StrictLoops.nonempty_pi_one_twoStageModule`,
  `AdditionalLemmas.StrictLoops.subsingleton_pi_twoStageModule`: the homotopy groups of `M`.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open DeltaGeneratedQuillen GenLoop

namespace AdditionalLemmas.StrictLoops

/-- The point of the circle of an element. -/
def circlePoint : C(CircleExtension, Circle) :=
  ⟨fun a => Additive.toMul (show Additive Circle from a.snd),
    (continuous_toMul : Continuous (Additive.toMul (α := Circle))).comp
      TrivSqZeroExt.continuous_snd⟩

theorem circleIncl_one : circleIncl 1 = 0 :=
  rfl

/-- The homotopy groups of the extension are those of the circle. -/
theorem bijective_piMap_circleIncl {x : CircleExtension} (hx : x = 0) (n : ℕ) :
    Function.Bijective (piMap circleIncl (circleIncl_one.trans hx.symm) (n + 1)) := by
  have h1 : circlePoint x = 1 := congrArg circlePoint hx
  constructor
  · refine Function.LeftInverse.injective (g := piMap circlePoint h1 (n + 1)) fun y => ?_
    induction y using Quotient.inductionOn with | _ q
    exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t => rfl)
  · intro y
    induction y using Quotient.inductionOn with | _ q
    refine ⟨⟦loopMap circlePoint h1 (n + 1) q⟧, congrArg (Quotient.mk _) (GenLoop.ext _ _ fun t =>
      TrivSqZeroExt.ext ?_ rfl)⟩
    exact (fst_eq_zero_of_loop hx q t).symm

/-- The fundamental group of the extension is infinite cyclic. -/
theorem nonempty_pi_one_circleExtension {x : CircleExtension} (hx : x = 0) :
    Nonempty (π_ 1 CircleExtension x ≃* Multiplicative ℤ) :=
  ⟨(piMulEquiv (bijective_piMap_circleIncl hx 0)).symm.trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup.trans (Circle.fundamentalGroupEquiv 1))⟩

variable (P : Operad.EInfinityPair.{0})

/-- The group `π₁A` is infinite cyclic. -/
theorem nonempty_pi_one_circleRing :
    Nonempty (π_ 1 (circleRing P).carrier (circleRing P).zero ≃* Multiplicative ℤ) :=
  nonempty_pi_one_circleExtension (circleRing_zero P)

/-- The groups `πₙA` vanish for `n ≥ 2`. -/
theorem subsingleton_pi_circleRing (n : ℕ) :
    Subsingleton (π_ (n + 2) (circleRing P).carrier (circleRing P).zero) :=
  have := Knot.OpenBook.subsingleton_homotopyGroup_circle 1 (n := n + 2) (by omega)
  (bijective_piMap_circleIncl (circleRing_zero P) (n + 1)).2.subsingleton

/-- The module with two homotopy groups. -/
def twoStageModule : (circleRing P).RingSpaceHomotopyModule :=
  windModule (circleValue P) (twoStageSequence ℤ)

theorem subsingleton_pi_twoStageModule {i j : ℕ} (h : i + 1 ≠ j) (h' : i ≠ j) :
    Subsingleton (π_ (i + 1) ((twoStageModule P).seq.space j) ((twoStageModule P).seq.base j)) :=
  have := subsingleton_pi_twoStageSequence ℤ (n := j + 1) (k := i + 1) (by omega) (by omega)
  (HomotopyGroup.loopsEquiv (w := (twoStageSequence ℤ).base (j + 1)) (i + 1)).toEquiv.subsingleton

theorem nonempty_pi_zero_twoStageModule :
    Nonempty ((twoStageModule P).homotopyGroup 0 ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_pi_twoStageSequence ℤ 1
  exact ⟨(HomotopyGroup.loopsEquiv (w := (twoStageSequence ℤ).base 3) 2).trans e⟩

theorem nonempty_pi_one_twoStageModule :
    Nonempty ((twoStageModule P).homotopyGroup 1 ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_pi_twoStageSequence_succ ℤ 2
  exact ⟨(HomotopyGroup.loopsEquiv (w := (twoStageSequence ℤ).base 3) 3).trans e⟩

end AdditionalLemmas.StrictLoops
