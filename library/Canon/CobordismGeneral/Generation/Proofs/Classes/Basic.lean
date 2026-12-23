import Canon.CobordismGeneral.Generation.Proofs.Classes.Labelled
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Framed functions on framed bordisms, as classes of bordisms

The last time is a function on each member and a framing gives coordinates of the tangent spaces,
in which a label is a list of covectors, with no condition. At a critical point the negative
directions are taken orthogonal for the standard inner product of the coordinates, so that they
vary continuously with the Hessian, also through a birth. A critical point of index `k` is framed
when the first `k` covectors are independent on the negative directions, and a birth of the
indices `k` and `k + 1` when, in addition, the first `k + 1` orient the kernel as the cubic term.

## Main definitions

* `CobordismGeneral.CriticalData.IsMorse`, `IsBirth`: the allowed critical points;
  `IsAllowed k`, `IsBeforeBirths k`: those of the steps of index `k`.
* `CobordismGeneral.Generation.filtration`, `framedSub`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord fieldBordMap value)
open scoped ContDiff Topology Matrix

noncomputable section

namespace CobordismGeneral

namespace Generation

/-- The coordinates of a tangent space in a frame. -/
abbrev Coord (n : ℕ) : Type := Fin n → ℝ

end Generation

namespace CriticalData

open Generation (Coord)

variable {n : ℕ} (J : CriticalData n)

/-- `P` is the orthogonal projection to `k` negative directions which the Hessian separates from
their orthogonal complement. -/
structure IsSplitting (k : ℕ) (P : Coord n →ₗ[ℝ] Coord n) : Prop where
  /-- It is a projection. -/
  idempotent : ∀ u, P (P u) = P u
  /-- It is orthogonal. -/
  symm : ∀ u w, P u ⬝ᵥ w = u ⬝ᵥ P w
  /-- Its image has dimension `k`. -/
  finrank_range : Module.finrank ℝ (LinearMap.range P) = k
  /-- The Hessian separates image and kernel. -/
  orth : ∀ u w, J.hessian (P u) (w - P w) = 0 ∧ J.hessian (w - P w) (P u) = 0
  /-- The Hessian is negative on the image. -/
  neg : ∀ u, P u ≠ 0 → J.hessian (P u) (P u) < 0

/-- A nondegenerate critical point of index `k` whose negative directions are framed by the first
`k` covectors. -/
def IsMorse (k : ℕ) : Prop :=
  ∃ (h : k ≤ n) (P : Coord n →ₗ[ℝ] Coord n), J.IsSplitting k P ∧
    (∀ u, P u = 0 → u ≠ 0 → 0 < J.hessian u u) ∧
    LinearIndependent ℝ fun i : Fin k ↦ P (J.label (i.castLE h))

/-- A birth of the indices `k` and `k + 1`: the negative directions are framed by the first `k`
covectors, and the first `k + 1` orient the kernel as the cubic term: the vector `z` of negative
directions and kernel on which they take the values `0, …, 0, 1` is on the rising side. -/
def IsBirth (k : ℕ) : Prop :=
  ∃ (h : k < n) (P : Coord n →ₗ[ℝ] Coord n) (v z : Coord n), J.IsSplitting k P ∧
    P v = 0 ∧ v ≠ 0 ∧ (∀ w, J.hessian v w = 0) ∧
    (∀ u, P u = 0 → u ⬝ᵥ v = 0 → u ≠ 0 → 0 < J.hessian u u) ∧
    LinearIndependent ℝ (fun i : Fin k ↦ P (J.label (i.castLE h.le))) ∧
    (∃ c : ℝ, z - P z = c • v) ∧ (∀ i : Fin k, J.label (i.castLE h.le) ⬝ᵥ z = 0) ∧
    J.label ⟨k, h⟩ ⬝ᵥ z = 1 ∧ 0 < (z ⬝ᵥ v) * J.cubic v

/-- The critical points of the functions of index at most `k`: Morse points of index at most `k`
and births of smaller index. -/
def IsAllowed (k : ℕ) : Prop :=
  (∃ i ≤ k, J.IsMorse i) ∨ ∃ i < k, J.IsBirth i

/-- Those of the middle of the step of index `k`, before its births are allowed. -/
def IsBeforeBirths (k : ℕ) : Prop :=
  (∃ i ≤ k, J.IsMorse i) ∨ ∃ i, i + 1 < k ∧ J.IsBirth i

/-- The conditions of the filtration: nothing, then index at most `0`, `1`, and so on. -/
def IsInFiltration (k : ℕ) (J : CriticalData n) : Prop :=
  ∃ i, i + 1 = k ∧ J.IsAllowed i

/-- The first condition allows nothing. -/
theorem not_isInFiltration_zero : ¬ IsInFiltration 0 J :=
  fun ⟨i, h, _⟩ ↦ Nat.succ_ne_zero i h

/-- The later conditions allow the points of index at most one less. -/
theorem isInFiltration_succ {k : ℕ} : IsInFiltration (k + 1) J ↔ J.IsAllowed k :=
  ⟨fun ⟨_, h, hJ⟩ ↦ Nat.succ_injective h ▸ hJ, fun h ↦ ⟨k, rfl, h⟩⟩

/-- The middle of a step allows less than its end. -/
theorem IsBeforeBirths.isAllowed {k : ℕ} (h : J.IsBeforeBirths k) : J.IsAllowed k :=
  h.imp_right fun ⟨i, hi, hb⟩ ↦ ⟨i, i.lt_succ_self.trans hi, hb⟩

/-- The end of a step allows less than the middle of the next. -/
theorem IsAllowed.isBeforeBirths {k : ℕ} (h : J.IsAllowed k) : J.IsBeforeBirths (k + 1) :=
  h.imp (fun ⟨i, hi, hm⟩ ↦ ⟨i, hi.trans k.le_succ, hm⟩)
    fun ⟨i, hi, hb⟩ ↦ ⟨i, Nat.succ_lt_succ hi, hb⟩

/-- The conditions of the filtration increase. -/
theorem IsInFiltration.succ {k : ℕ} (h : IsInFiltration k J) : IsInFiltration (k + 1) J := by
  obtain ⟨i, rfl, hi⟩ := h
  exact ⟨i + 1, rfl, hi.isBeforeBirths.isAllowed⟩

end CriticalData

namespace Generation

variable {n : ℕ}

/-- The filtration of the labelled bordisms by the index: no critical points, then index at most
`0`, `1`, and so on. -/
def filtration (n k : ℕ) : Local.Sub (fieldBord (labelType (n + 1))) :=
  criticalSub (CriticalData.IsInFiltration k)

/-- The filtration increases. -/
theorem monotone_filtration : Monotone (filtration n) :=
  monotone_nat_of_le_succ fun _ ↦ criticalSub_mono fun J h ↦ h.succ J

/-- The bordisms with a framed function as last time. -/
abbrev framedSub (n : ℕ) : Local.Sub (fieldBord (labelType (n + 1))) := filtration n (n + 2)

end Generation

end CobordismGeneral
