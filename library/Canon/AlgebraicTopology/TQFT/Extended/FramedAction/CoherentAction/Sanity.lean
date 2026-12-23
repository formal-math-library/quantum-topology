import Canon.AlgebraicTopology.TQFT.Extended.FramedAction.CoherentAction
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

universe u v w

namespace CoherentActionSanity

/-- The trivial coherent action of `ΩX` on `Y`, the product fibration `X × Y → X`
(a homotopy lifts by keeping the `Y`-coordinate of its start). Degenerate: every loop acts by
the identity. -/
def prodAction (X : Type u) [TopologicalSpace X] (x₀ : X) (Y : Type v) [TopologicalSpace Y] :
    CoherentLoopAction.{u, v, max u v} X x₀ Y where
  Total := X × Y
  proj := ContinuousMap.fst
  lift Z _ f F hF :=
    ⟨⟨fun q => (F q, (f q.2).2), by fun_prop⟩, fun _ => rfl,
      fun z => Prod.ext (hF z) rfl⟩
  fibreEquiv := Homeomorph.toHomotopyEquiv
    { toFun := fun y => ⟨(x₀, y), rfl⟩
      invFun := fun e => e.1.2
      left_inv := fun _ => rfl
      right_inv := fun e => Subtype.ext (Prod.ext e.2.symm rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The coherent action of the loop space of the circle `ΩS¹` (based at `1`) on the fibre
`exp⁻¹(1) = 2πℤ` of the universal cover `exp : ℝ → S¹`, `t ↦ e^{it}` (a covering map, hence
a fibration). Non-degenerate: it has no
homotopy fixed points (`isEmpty_homotopyFixedPoints_expAction`). -/
noncomputable def expAction :
    CoherentLoopAction.{0, 0, 0} Circle 1 {t : ℝ // Circle.exp t = 1} where
  Total := ℝ
  proj := Circle.exp
  lift _ _ f F hF := ⟨Circle.isCoveringMap_exp.liftHomotopy F f hF,
    fun q => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F f hF) q,
    Circle.isCoveringMap_exp.liftHomotopy_zero F f hF⟩
  fibreEquiv := ContinuousMap.HomotopyEquiv.refl _

/-- Over a path-connected base, a coherent action on a nonempty space has a surjective
projection: a point of the fibre over `x₀` is carried along a path to every point of `X`.
A map without the homotopy lifting property, such as the inclusion of the base point into `ℝ`,
fails this. Catalogue: qt-con-homotopy-action-of-x-on-the-fully-dualizable-objects. -/
theorem proj_surjective {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}
    {Y : Type v} [TopologicalSpace Y] [Nonempty Y] (a : CoherentLoopAction.{u, v, w} X x₀ Y) :
    Function.Surjective a.proj := by
  intro x
  obtain ⟨y⟩ := ‹Nonempty Y›
  have h₀ : a.proj (a.fibreEquiv.toFun y).1 = x₀ := (a.fibreEquiv.toFun y).2
  obtain ⟨F', hF', -⟩ := a.lift PUnit.{w + 1}
    (ContinuousMap.const _ (a.fibreEquiv.toFun y).1)
    ((PathConnectedSpace.somePath x₀ x).toContinuousMap.comp ContinuousMap.fst)
    (fun _ => by simp [h₀])
  exact ⟨F' (1, PUnit.unit), by simp [hF']⟩

/-- The trivial action of `ΩX` on a nonempty `Y` has homotopy fixed points: the constant
sections `x ↦ (x, y)` of the product fibration. -/
theorem nonempty_homotopyFixedPoints_prodAction (X : Type u) [TopologicalSpace X] (x₀ : X)
    (Y : Type v) [TopologicalSpace Y] [Nonempty Y] :
    Nonempty (prodAction X x₀ Y).HomotopyFixedPoints :=
  ⟨⟨⟨fun x => (x, Classical.arbitrary Y), by fun_prop⟩, fun _ => rfl⟩⟩

/-- The action of `ΩS¹` on the fibre of the universal cover has no homotopy fixed points: the
exponential `ℝ → S¹` has no continuous section (a section `s` would make `s(e^{it}) - t` a
continuous function with values in `2πℤ` that drops by `2π` over `[0, 2π]`). -/
theorem isEmpty_homotopyFixedPoints_expAction : IsEmpty expAction.HomotopyFixedPoints := by
  refine ⟨fun p => ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : C(Circle, ℝ), ∀ z, Circle.exp (s z) = z := ⟨p.1, p.2⟩
  have hs' : ∀ t : ℝ, ∃ m : ℤ, s (Circle.exp t) - t = m * (2 * Real.pi) := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hs (Circle.exp t))
    exact ⟨m, by rw [hm]; ring⟩
  have hgc : Continuous fun t : ℝ => s (Circle.exp t) - t := by fun_prop
  have h2π : s (Circle.exp (2 * Real.pi)) - 2 * Real.pi = s (Circle.exp 0) - 0 - 2 * Real.pi := by
    rw [show Circle.exp (2 * Real.pi) = Circle.exp 0 by simp]
    ring
  have hmem : s (Circle.exp 0) - 0 - Real.pi ∈ Set.Icc
      (s (Circle.exp (2 * Real.pi)) - 2 * Real.pi) (s (Circle.exp 0) - 0) := by
    rw [h2π]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨t, -, ht⟩ :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hgc.continuousOn hmem
  obtain ⟨m, hm⟩ := hs' t
  obtain ⟨m₀, hm₀⟩ := hs' 0
  have ht' : s (Circle.exp t) - t = s (Circle.exp 0) - 0 - Real.pi := ht
  have key : ((2 * (m₀ - m) - 1 : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast
    linear_combination hm - hm₀ - ht'
  have h0 : ((2 * (m₀ - m) - 1 : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.1 key).resolve_right Real.pi_ne_zero
  have h1 : (2 * (m₀ - m) - 1 : ℤ) = 0 := by exact_mod_cast h0
  omega

/-- The trivial action on a point and the action of `ΩS¹` on `2πℤ` differ in their homotopy
fixed points: the first has one, the second none. -/
theorem prodAction_ne_expAction_fixedPoints :
    Nonempty (prodAction Circle 1 PUnit.{1}).HomotopyFixedPoints ∧
      IsEmpty expAction.HomotopyFixedPoints :=
  ⟨nonempty_homotopyFixedPoints_prodAction Circle 1 PUnit, isEmpty_homotopyFixedPoints_expAction⟩

end CoherentActionSanity
