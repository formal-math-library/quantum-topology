/-
The calculus of families of operations between generators.
-/
import Canon.Lemmas.BorderedKnot.OperationsBridge
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Tactic.Abel

/-!
# The convolution calculus of operations

A family of operations gives an element of the outgoing algebra for two generators and a list
of pure elements.  Two families compose by cutting the list and multiplying the outputs, and the
boundary of a family differentiates the output and feeds it the bar differential of the list.
Composition is associative, the boundary is a derivation of it, and the structure equation says
that the boundary of the operations is their square.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.compose_assoc`, `BorderedKnot.Duality.boundary_compose`: the calculus.
* `BorderedKnot.Duality.relation_eq`: the structure equation in it.
* `BorderedKnot.Duality.boundary_defect`: the defect of a lift is closed.
-/

namespace BorderedKnot.Duality

open Coefficients SliceAlgebra Finsupp

variable {G : Type*} {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- A family of operations between generators. -/
abbrev Family (G : Type*) (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) : Type _ :=
  G → List (PureElement m₁ k₁ S₁) → G → SliceAlgebra m₂ k₂ S₂

variable (T φ ψ χ : Family G m₂ k₂ S₂ m₁ k₁ S₁)

/-- The value of a family on a combination of lists. -/
noncomputable def evalAt (x y : G) :
    (List (PureElement m₁ k₁ S₁) →₀ ZMod 2) →ₗ[ZMod 2] SliceAlgebra m₂ k₂ S₂ :=
  Finsupp.linearCombination (ZMod 2) fun w => φ x w y

/-- One family followed by another. -/
noncomputable def compose [Fintype G] : Family G m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => splitSum (fun u v => ∑ z, φ x u z * ψ z v y) as

/-- The boundary of a family. -/
noncomputable def boundary : Family G m₂ k₂ S₂ m₁ k₁ S₁ :=
  fun x as y => differential (φ x as y) + evalAt φ x y (barD mulCoef diffCoef as)

/-- A linear map on combinations of lists through linear extension. -/
theorem evalAt_eq_spread (x y : G) (v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2) :
    toFinsupp (evalAt φ x y v) = spread (fun w => toFinsupp (φ x w y)) v := by
  induction v using Finsupp.induction_linear <;>
    simp_all [evalAt, spread, map_smul]

theorem evalAt_add (x y : G) (v : List (PureElement m₁ k₁ S₁) →₀ ZMod 2) :
    evalAt (φ + ψ) x y v = evalAt φ x y v + evalAt ψ x y v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]; abel
  | single w r => simp [evalAt]

/-- The boundary is additive. -/
theorem boundary_add : boundary (φ + ψ) = boundary φ + boundary ψ := by
  funext x as y
  simp only [boundary, evalAt_add, Pi.add_apply, map_add]
  abel

/-- Twice a family is zero. -/
theorem family_add_self : φ + φ = 0 := by
  funext x as y
  exact ZModModule.add_self _

variable [Fintype G]

/-- Composition distributes over sums on the left. -/
theorem add_compose : compose (φ + ψ) χ = compose φ χ + compose ψ χ := by
  funext x as y
  simp only [compose, Pi.add_apply, add_mul, Finset.sum_add_distrib, splitSum_add]

/-- Composition distributes over sums on the right. -/
theorem compose_add : compose φ (ψ + χ) = compose φ ψ + compose φ χ := by
  funext x as y
  simp only [compose, Pi.add_apply, mul_add, Finset.sum_add_distrib, splitSum_add]

/-- A factor passes into a cutting sum. -/
theorem mul_splitSum (a : SliceAlgebra m₂ k₂ S₂)
    (f : List (PureElement m₁ k₁ S₁) → List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂)
    (as : List (PureElement m₁ k₁ S₁)) :
    a * splitSum f as = splitSum (fun u v => a * f u v) as :=
  map_splitSum (AddMonoidHom.mulLeft a) f as

/-- A factor on the right passes into a cutting sum. -/
theorem splitSum_mul (a : SliceAlgebra m₂ k₂ S₂)
    (f : List (PureElement m₁ k₁ S₁) → List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂)
    (as : List (PureElement m₁ k₁ S₁)) :
    splitSum f as * a = splitSum (fun u v => f u v * a) as :=
  map_splitSum (AddMonoidHom.mulRight a) f as

/-- Composition is associative. -/
theorem compose_assoc : compose (compose φ ψ) χ = compose φ (compose ψ χ) := by
  funext x as y
  simp only [compose, splitSum_mul, mul_splitSum, ← splitSum_sum, splitSum_assoc, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact splitSum_congr as fun u v => splitSum_congr u fun s t => Finset.sum_comm

/-- The boundary is a derivation of composition. -/
theorem boundary_compose :
    boundary (compose φ ψ) = compose (boundary φ) ψ + compose φ (boundary ψ) := by
  funext x as y
  have hd : differential (compose φ ψ x as y) =
      splitSum (fun u v => ∑ z, (differential (φ x u z) * ψ z v y +
        φ x u z * differential (ψ z v y))) as := by
    rw [compose, ← LinearMap.toAddMonoidHom_coe, map_splitSum]
    simp only [LinearMap.toAddMonoidHom_coe, map_sum, differential_mul]
  have he : evalAt (compose φ ψ) x y (barD mulCoef diffCoef as) =
      splitSum (fun u v => ∑ z, (evalAt φ x z (barD mulCoef diffCoef u) * ψ z v y +
        φ x u z * evalAt ψ z y (barD mulCoef diffCoef v))) as := by
    refine toFinsupp.injective ?_
    rw [evalAt_eq_spread]
    have hmap : ∀ (f : List (PureElement m₁ k₁ S₁) → List (PureElement m₁ k₁ S₁) →
        SliceAlgebra m₂ k₂ S₂) l, toFinsupp (splitSum f l) =
        splitSum (fun u v => toFinsupp (f u v)) l :=
      map_splitSum toFinsupp.toLinearMap.toAddMonoidHom
    simp only [compose, hmap]
    refine (spread_splitSum_barD mulCoef diffCoef _ as).trans ?_
    refine splitSum_congr as fun u v => ?_
    simp only [map_sum, map_add, sum_spread, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [toFinsupp_mul, toFinsupp_mul, evalAt_eq_spread, evalAt_eq_spread, spread_spread]
    congr 1
    · exact spread_congr fun w _ => toFinsupp_mul _ _
    · rw [show (fun b => spread (mulCoef b) (spread (fun w => toFinsupp (ψ z w y))
          (barD mulCoef diffCoef v))) = fun b => spread (fun w => spread (mulCoef b)
            (toFinsupp (ψ z w y))) (barD mulCoef diffCoef v) from funext fun b => spread_spread ..,
        spread_comm]
      exact spread_congr fun w _ => toFinsupp_mul _ _
  change differential (compose φ ψ x as y) + evalAt (compose φ ψ) x y (barD _ _ as) = _
  rw [hd, he]
  simp only [boundary, compose, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
    splitSum_add]
  abel

/-- The defect `∂F + TF + FT + c` of a candidate `F` is closed when `c` is. -/
theorem boundary_defect (hT : boundary T + compose T T = 0) (F c : Family G m₂ k₂ S₂ m₁ k₁ S₁)
    (hc : boundary c + (compose T c + compose c T) = 0) :
    boundary (c + (compose T F + compose F T)) =
      compose T (c + boundary F + (compose T F + compose F T)) +
        compose (c + boundary F + (compose T F + compose F T)) T := by
  have hneg : ∀ a b : Family G m₂ k₂ S₂ m₁ k₁ S₁, a + b = 0 → a = b := fun a b h => by
    rw [← add_zero a, ← family_add_self b, ← add_assoc, h, zero_add]
  rw [boundary_add, boundary_add, boundary_compose, boundary_compose, hneg _ _ hT, hneg _ _ hc]
  simp only [add_compose, compose_add, compose_assoc]
  generalize compose T (compose F T) = a
  generalize compose T c = a₁, compose c T = a₂, compose T (compose T F) = a₃,
    compose T (boundary F) = a₄, compose (boundary F) T = a₅, compose F (compose T T) = a₆
  have := family_add_self a
  rw [← sub_eq_zero, ← this]
  simp only [sub_eq_add_neg, neg_eq_of_add_eq_zero_right (family_add_self _)]
  abel_nf
  simp [two_smul, family_add_self]

/-- The structure equation in the calculus. -/
theorem relation_eq (X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁) (x y : X.Gen)
    (as : List (PureElement m₁ k₁ S₁)) :
    X.relation x as y = (boundary X.op + compose X.op X.op) x as y := by
  have hext : ∀ (f : PureElement m₁ k₁ S₁ → SliceAlgebra m₂ k₂ S₂) (a : SliceAlgebra m₁ k₁ S₁),
      toFinsupp (extend f a) = spread (fun b => toFinsupp (f b)) (toFinsupp a) := fun f a => by
    induction a using SliceAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p r => simp [map_smul, spread, Finsupp.linearCombination_single]
  refine toFinsupp.injective ?_
  simp only [Pi.add_apply, boundary, compose, map_add, evalAt_eq_spread, barD,
    spread_dList_eq_sum, spread_pList_eq_sum, DAOperations.relation, hext, map_sum,
    splitSum_eq_sum]
  simp only [diffCoef, mulCoef, mul_def, mulHom_basisElem]
  abel

end BorderedKnot.Duality
