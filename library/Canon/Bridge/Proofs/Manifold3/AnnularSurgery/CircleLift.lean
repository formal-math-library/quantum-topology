/-
Lifts of free homotopies of closed curves.
-/
import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Manifold.Aspherical
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifted lines

A closed curve lifts to a line that a deck transformation moves along itself. A free homotopy
lifts to a homotopy of lines that the same transformation moves, and if that has infinite order the
curve is injective on fundamental groups.

## Main results

* `Canon.IsUniversalCover.exists_lift_circleHomotopy`
* `Canon.IsUniversalCover.injective_map_of_lift`
-/

noncomputable section

open Set Function Topology unitInterval
open scoped Real

namespace Canon.IsUniversalCover

variable {M W : Type*} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (hp : IsUniversalCover p)

include hp

/-- A free homotopy of closed curves lifts from a lifted line, and moves with it. -/
theorem exists_lift_circleHomotopy (H : C(I × Circle, M)) {Λ₀ : C(ℝ, W)}
    (hΛ : ∀ θ, p (Λ₀ θ) = H (0, Circle.exp θ)) {δ : deckTransformations p}
    (hδ : ∀ θ, δ • Λ₀ θ = Λ₀ (θ + 2 * π)) :
    ∃ G : C(I × ℝ, W), (∀ z, p (G z) = H (z.1, Circle.exp z.2)) ∧ (∀ θ, G (0, θ) = Λ₀ θ) ∧
      ∀ z, δ • G z = G (z.1, z.2 + 2 * π) := by
  let H' : C(I × ℝ, M) := H.comp ⟨fun z => (z.1, Circle.exp z.2), by fun_prop⟩
  have h0 : ∀ θ, H' (0, θ) = p (Λ₀ θ) := fun θ => (hΛ θ).symm
  let G := hp.isCoveringMap.liftHomotopy H' Λ₀ h0
  have hG : ∀ z, p (G z) = H (z.1, Circle.exp z.2) :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts H' Λ₀ h0)
  have hG0 : ∀ θ, G (0, θ) = Λ₀ θ := hp.isCoveringMap.liftHomotopy_zero H' Λ₀ h0
  refine ⟨G, hG, hG0, congrFun (hp.isCoveringMap.eq_of_comp_eq
    (δ.1.continuous.comp G.continuous)
    (G.continuous.comp (f := fun z : I × ℝ => (z.1, z.2 + 2 * π)) (by fun_prop))
    (funext fun z => ?_) (0, 0) ?_)⟩
  · show p (δ • G z) = p (G (z.1, z.2 + 2 * π))
    rw [show p (δ • G z) = p (G z) from δ.2 _, hG, hG, Circle.periodic_exp]
  · show δ • G (0, 0) = G (0, 0 + 2 * π)
    rw [hG0, hG0, hδ]

/-- A curve whose lifted line is moved by a transformation of infinite order is injective on
fundamental groups. -/
theorem injective_map_of_lift (c : C(Circle, M)) {Λ : C(ℝ, W)}
    (hΛ : ∀ θ, p (Λ θ) = c (Circle.exp θ)) {δ : deckTransformations p}
    (hδ : ∀ θ, δ • Λ θ = Λ (θ + 2 * π)) (hord : ¬ IsOfFinOrder δ) (u : Circle) :
    Injective (FundamentalGroup.map c u) := by
  have hstep : ∀ (n : ℤ) θ, δ ^ n • Λ θ = Λ (θ + n * (2 * π)) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ k hk =>
      intro θ
      rw [zpow_add_one, mul_smul, hδ, hk]
      push_cast
      ring_nf
    | pred k hk =>
      intro θ
      rw [zpow_sub_one, mul_smul, show δ⁻¹ • Λ θ = Λ (θ - 2 * π) by
        rw [inv_smul_eq_iff, hδ, sub_add_cancel], hk]
      push_cast
      ring_nf
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u
  obtain ⟨L, hL, hL0⟩ := Circle.isCoveringMap_exp.exists_path_lifts l.toContinuousMap θ₀ l.source
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (L 1) = Circle.exp θ₀ from (congrFun hL 1).trans l.target)
  -- the lifted loop closes
  let cl : C(I, M) := c.comp l.toContinuousMap
  have hh : cl.HomotopicRel (ContinuousMap.const I (c (Circle.exp θ₀))) {0, 1} :=
    (Path.Homotopic.Quotient.eq.1 (show Path.Homotopic.Quotient.mk (l.map c.continuous) =
      Path.Homotopic.Quotient.mk (Path.refl _) from hg) :)
  have hend := hp.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel hh (Λ θ₀)
    (by simp [cl, hΛ]) (by simp [hΛ])
  rw [← (hp.isCoveringMap.eq_liftPath_iff' (γ := cl) (Γ := Λ.comp L) (by simp [cl, hΛ])).2
      ⟨funext fun t => by
        show p (Λ (L t)) = c (l t)
        rw [hΛ]
        exact congrArg c (congrFun hL t), by simp [hL0]⟩,
    hp.isCoveringMap.liftPath_const (by simp [hΛ])] at hend
  have hfix : δ ^ n • Λ θ₀ = Λ θ₀ := by
    rw [hstep, ← hn]
    exact hend
  have h1 : δ ^ n = 1 := by
    refine Subtype.ext (Homeomorph.ext fun w => ?_)
    have := hp.simplyConnectedSpace
    exact congrFun (hp.isCoveringMap.eq_of_comp_eq (g₁ := fun w => δ ^ n • w) (g₂ := id)
      (δ ^ n).1.continuous continuous_id (funext fun w => (δ ^ n).2 w) (Λ θ₀) hfix) w
  obtain rfl : n = 0 := by_contra fun hne => hord (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hne, h1⟩)
  -- so the loop is null-homotopic
  let P : Path θ₀ θ₀ := ⟨L, hL0, by simpa using hn⟩
  have hP := (SimplyConnectedSpace.paths_homotopic P (Path.refl θ₀)).map
    (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle))
  show Path.Homotopic.Quotient.mk l = Path.Homotopic.Quotient.mk (Path.refl _)
  refine Path.Homotopic.Quotient.eq.2 ?_
  have e1 : P.map Circle.exp.continuous = l := Path.ext (funext fun t => congrFun hL t)
  have e2 : (Path.refl θ₀).map Circle.exp.continuous = Path.refl (Circle.exp θ₀) :=
    Path.ext (funext fun t => rfl)
  rw [← e1, ← e2]
  exact hP

end Canon.IsUniversalCover

end
