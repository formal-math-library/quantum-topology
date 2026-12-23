/-
Derivations of observables of odd degree that commute with a contraction.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Series

/-!
# Derivations of odd degree and contractions

A derivation of odd degree of the observables that commutes with the contraction with a kernel is a
derivation of the cross terms of this contraction, too.  So it passes the operator of the linearised
flow up to the cross terms with its value on the interaction.

## Main definitions

* `BVTheory.IsOddDerivation`: derivations of odd degree.
* `BVTheory.IsInvariantContraction`: the contraction commutes with the derivation.

## Main results

* `BVTheory.IsOddDerivation.map_observableCross`: the cross terms.
* `BVTheory.IsOddDerivation.map_flowOperator`: the operator of the linearised flow.
-/

open scoped Manifold ContDiff
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {a b f g : ℤ} {K : Kernel E 2} {D : Jet E →ₗ[ℝ] Jet E} {X Y : Jet E}
  {A O : Series E}

/-- A derivation of the odd degree `a` of the observables on the manifold. -/
structure IsOddDerivation (a : ℤ) (D : Jet E →ₗ[ℝ] Jet E) : Prop where
  odd : Odd a
  /-- Observables go to observables. -/
  mem : ∀ f X, IsClassicalObservable univ f X → IsClassicalObservable univ (f + a) (D X)
  /-- The Leibniz rule. -/
  map_mul : ∀ f g X Y, IsClassicalObservable univ f X → IsClassicalObservable univ g Y →
    D (observableMul X Y) = observableMul (D X) Y + (-1 : ℝ) ^ f • observableMul X (D Y)
  /-- A coefficient of a value depends on that one and the next one. -/
  congr : ∀ m X Y, X (1 + m) = Y (1 + m) → X m = Y m → D X m = D Y m

/-- The contraction with the kernel `K` commutes with the operator `D` on the observables. -/
def IsInvariantContraction (K : Kernel E 2) (D : Jet E →ₗ[ℝ] Jet E) : Prop :=
  ∀ f X, IsClassicalObservable univ f X → observableContract K (D X) = D (observableContract K X)

/-- The sign of passing a factor of odd degree. -/
theorem negOnePow_smul_of_odd {V : Type*} [AddCommGroup V] [Module ℝ V] (ha : Odd a) (f : ℤ)
    (v : V) : (a * f).negOnePow • v = (-1 : ℝ) ^ f • v := by
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_negOnePow ℝ]
  obtain ⟨r, hr⟩ := ha
  congr 1
  refine neg_one_zpow_congr ?_
  rw [hr]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl]
  ring

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

namespace IsOddDerivation

variable (hD : IsOddDerivation a D) (hK : IsSmoothKernel K)
  (hKe : ∀ x α, E.wordDegree α ≠ b → K x α = 0) (hKD : IsInvariantContraction K D)
include hD hK hKe hKD

/-- **The derivation acts on cross terms** by acting on both factors. -/
theorem map_observableCross (hX : IsClassicalObservable univ f X)
    (hY : IsClassicalObservable univ g Y) :
    D (observableCross K X Y) =
      observableCross K (D X) Y + (-1 : ℝ) ^ f • observableCross K X (D Y) := by
  have hdX := hD.mem f X hX
  have hdY := hD.mem g Y hY
  have hKX := hX.observableContract hK hKe
  have hKY := hY.observableContract hK hKe
  have e := hKD _ _ (observableMul_mem hX hY)
  simp only [hD.map_mul f g X Y hX hY, observableContract_add, observableContract_smul,
    observableContract_observableMul hK hKe hdX hY, observableContract_observableMul hK hKe hX hdY,
    observableContract_observableMul hK hKe hX hY, map_add, map_smul,
    hD.map_mul _ _ _ _ hKX hY, hD.map_mul _ _ _ _ hX hKY, hKD f X hX, hKD g Y hY] at e
  have hs : (-1 : ℝ) ^ f * (-1 : ℝ) ^ (b * g + b * a) =
      (-1 : ℝ) ^ (b * g) * (-1 : ℝ) ^ (f + b) := by
    rw [neg_one_zpow_mul, neg_one_zpow_mul]
    obtain ⟨r, hr⟩ := hD.odd
    refine neg_one_zpow_congr ?_
    rw [hr]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]
    ring
  funext m w
  have ew := congrFun (congrFun e m) w
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add] at ew ⊢
  linear_combination -ew + observableMul (observableContract K X) (D Y) m w * hs

/-- **The derivation passes the operator of the linearised flow** up to the cross terms with its
value on the interaction. -/
theorem map_flowOperator (hA : ∀ j, IsClassicalObservable univ 0 (A j))
    (hO : ∀ j, IsClassicalObservable univ f (O j)) (i : ℕ) :
    D (flowOperator K A O i) = flowOperator K A (fun j => D (O j)) i +
      ∑ q ∈ antidiagonal i, observableCross K (D (A q.1)) (O q.2) := by
  have hshift : D (shiftSeq (observableContract K) O i) =
      shiftSeq (observableContract K) (fun j => D (O j)) i := by
    rcases i with _ | j
    · exact map_zero D
    · exact (hKD f (O j) (hO j)).symm
  simp only [flowOperator_eq_jets, map_add, map_sum, hshift,
    hD.map_observableCross hK hKe hKD (hA _) (hO _), zpow_zero, one_smul, Finset.sum_add_distrib]
  abel

end IsOddDerivation

end BVTheory
