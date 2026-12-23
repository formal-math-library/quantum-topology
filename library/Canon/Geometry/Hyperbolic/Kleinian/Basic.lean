import Mathlib.Topology.Algebra.Group.Matrix
import Canon.Geometry.Hyperbolic.ThickThin


noncomputable section

open scoped MatrixGroups
open Matrix

namespace Hyperboloid

variable {n : ℕ}

def isometryGroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) ℝ) where
  carrier := {g | (∀ x, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ x ∈ upperSheet n ↔
    x ∈ upperSheet n) ∧ 0 < (GeneralLinearGroup.det g : ℝ)}
  one_mem' := by
    simp only [GeneralLinearGroup.val_det_apply, Set.mem_ofPred_eq, Units.val_one, one_mulVec,
      implies_true, det_one, zero_lt_one, and_self]
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    refine ⟨fun x => ?_, ?_⟩
    · rw [Units.val_mul, ← mulVec_mulVec, hg.1, hh.1]
    · rw [map_mul, Units.val_mul]; exact mul_pos hg.2 hh.2
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    refine ⟨fun x => ?_, ?_⟩
    · rw [← hg.1, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    · rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.2 hg.2

def kleinProjection (x : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => x i.succ / x 0

def limitSet (Γ : Subgroup (isometryGroup n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1 ∩ closure (Set.range fun γ : Γ => kleinProjection
    ((((γ : isometryGroup n) : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ
      Pi.single 0 1))

def domainOfDiscontinuity (Γ : Subgroup (isometryGroup n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1 \ limitSet Γ

def IsElementary (Γ : Subgroup (isometryGroup n)) : Prop :=
  DiscreteTopology Γ ∧ (limitSet Γ).encard ≤ 2

def halfSpace (v : Fin (n + 1) → ℝ) : Set (Fin (n + 1) → ℝ) :=
  {x | x ∈ upperSheet n ∧ 0 ≤ minkowskiForm x v}

structure SchottkyData (n k : ℕ) where
  normal : Fin k ⊕ Fin k → Fin (n + 1) → ℝ
  spacelike : ∀ j, 0 < minkowskiForm (normal j) (normal j)
  disjoint_closure : Pairwise fun j j' =>
    Disjoint (closure (kleinProjection '' halfSpace (normal j)))
      (closure (kleinProjection '' halfSpace (normal j')))
  pairing : Fin k → isometryGroup n
  pairing_spec : ∀ i, ∀ x ∈ upperSheet n,
    0 ≤ minkowskiForm (((pairing i : GL (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *ᵥ x) (normal (.inr i)) ↔
      minkowskiForm x (normal (.inl i)) ≤ 0

def SchottkyData.group {k : ℕ} (S : SchottkyData n k) : Subgroup (isometryGroup n) :=
  Subgroup.closure (Set.range S.pairing)

end Hyperboloid

namespace UpperHalfSpace

def basepoint : UpperHalfSpace := ⟨!₂[0, 0, 1], by simp only [Fin.reduceLast, Fin.isValue, cons_val, zero_lt_one]⟩

def boundaryPoint : OnePoint ℂ → OnePoint (EuclideanSpace ℝ (Fin 3)) :=
  OnePoint.map fun z => !₂[z.re, z.im, 0]

def limitSet (Γ : Subgroup SL(2, ℂ)) : Set (OnePoint ℂ) :=
  boundaryPoint ⁻¹' closure (Set.range fun γ : Γ =>
    ((((γ : SL(2, ℂ)) • basepoint).1 : EuclideanSpace ℝ (Fin 3)) :
      OnePoint (EuclideanSpace ℝ (Fin 3))))

def domainOfDiscontinuity (Γ : Subgroup SL(2, ℂ)) : Set (OnePoint ℂ) :=
  (limitSet Γ)ᶜ

def IsKleinian (Γ : Subgroup SL(2, ℂ)) : Prop :=
  DiscreteTopology Γ ∧ (domainOfDiscontinuity Γ).Nonempty

def IsOfTypeOne (Γ : Subgroup SL(2, ℂ)) : Prop :=
  DiscreteTopology Γ ∧ limitSet Γ = Set.univ

def extendedRealLine : Set (OnePoint ℂ) :=
  Set.range (OnePoint.map ((↑) : ℝ → ℂ))

def IsFuchsianOfFirstKind (Γ : Subgroup SL(2, ℂ)) : Prop :=
  DiscreteTopology Γ ∧ (∀ γ ∈ Γ, ∀ i j, ((γ : SL(2, ℂ)) i j).im = 0) ∧
    limitSet Γ = extendedRealLine

def IsQuasiFuchsian (Γ : Subgroup SL(2, ℂ)) : Prop :=
  IsKleinian Γ ∧ Nonempty (limitSet Γ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

end UpperHalfSpace
