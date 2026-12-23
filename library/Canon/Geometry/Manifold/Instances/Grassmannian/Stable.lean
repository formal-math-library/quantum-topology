import Canon.Geometry.Manifold.Instances.Grassmannian
import Canon.AlgebraicTopology.ThomSpace.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.VectorBundle.Constructions

open Bundle Module

noncomputable section

namespace OrientedGrassmannian

variable (V : Type*) [AddCommGroup V] [Module ℝ V] (n : ℕ)

abbrev Tautological : OrientedGrassmannian V n → Type _ :=
  (OrientedGrassmannian.proj (V := V) (n := n)) *ᵖ (Grassmannian.Tautological ℝ V n)

abbrev UniversalBundle (k p : ℕ) :
    OrientedGrassmannian (EuclideanSpace ℝ (Fin (k + p))) k → Type :=
  Tautological (EuclideanSpace ℝ (Fin (k + p))) k

end OrientedGrassmannian

/-- The classifying space `BO(n)`: the infinite Grassmannian of `n`-dimensional subspaces of `ℝ^∞`
as a topological space, the underlying type of the space formed by `Grassmannian ℝ RealInfty n`
with the topology `Grassmannian.instTopologicalSpace`: a set of planes is open if the `n`-frames
spanning its members form an open set. It is the base of `BO.universalBundle`.

See more: standard textbooks
Convention: a space: its topology, the instance on the type, is the quotient topology along `StiefelManifold.span` of the `n`-frames in `RealInfty`, which has the direct limit topology of the `ℝ^k`; `BO(0)` is a point. -/
abbrev BO (n : ℕ) : Type := TopCat.of (Grassmannian ℝ RealInfty n)

abbrev BO.universalBundle (n : ℕ) : BO n → Type := Grassmannian.Tautological ℝ RealInfinity n

def RealInfinity.unitVector (i : ℕ) : RealInfinity :=
  Finsupp.single i 1

def RealInfinity.shiftUp : RealInfinity →ₗ[ℝ] RealInfinity :=
  Finsupp.lmapDomain ℝ ℝ Nat.succ

namespace Grassmannian

def stabilize {n : ℕ} (ℓ : Grassmannian ℝ RealInfinity n) : Grassmannian ℝ RealInfinity (n + 1) :=
  ⟨(ℝ ∙ RealInfinity.unitVector 0) ⊔ ℓ.1.map RealInfinity.shiftUp, by
    have he : RealInfinity.unitVector 0 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
    have h0 : ∀ x : RealInfinity, (RealInfinity.shiftUp x : ℕ →₀ ℝ) 0 = 0 := fun x =>
      Finsupp.mapDomain_of_notMem_range (f := Nat.succ) x 0 fun ⟨k, hk⟩ => Nat.succ_ne_zero k hk
    have hinf : (ℝ ∙ RealInfinity.unitVector 0) ⊓ ℓ.1.map RealInfinity.shiftUp = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx1
      obtain ⟨y, -, hy⟩ := Submodule.mem_map.1 hx2
      have h : (a • Finsupp.single 0 1 : ℕ →₀ ℝ) 0 = 0 :=
        (congrArg (fun z : ℕ →₀ ℝ => z 0) hy).symm.trans (h0 y)
      rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h
      rw [h, zero_smul]
      exact Submodule.zero_mem _
    have h1 : Module.rank ℝ (ℝ ∙ RealInfinity.unitVector 0) = 1 := by
      rw [← Module.finrank_eq_rank, finrank_span_singleton he, Nat.cast_one]
    have h := Submodule.rank_sup_add_rank_inf_eq (ℝ ∙ RealInfinity.unitVector 0)
      (ℓ.1.map RealInfinity.shiftUp)
    have h2 : Module.rank ℝ (ℓ.1.map RealInfinity.shiftUp) = n :=
      (rank_map_eq (f := RealInfinity.shiftUp) (Finsupp.mapDomain_injective Nat.succ_injective)
        ℓ.1).trans ℓ.2
    rw [hinf, rank_bot, add_zero, h1, h2] at h
    rw [h, Nat.cast_succ, add_comm]⟩

def StabilizationRel (a b : Σ n, Grassmannian ℝ RealInfinity n) : Prop :=
  ∃ (n : ℕ) (ℓ : Grassmannian ℝ RealInfinity n), a = ⟨n, ℓ⟩ ∧ b = ⟨n + 1, stabilize ℓ⟩

end Grassmannian

abbrev StableGrassmannian : Type := Quot Grassmannian.StabilizationRel
