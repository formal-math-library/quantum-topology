import Canon.Lemmas.Braid.OrthoschemeComplex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# The orthoscheme complex of the braid group as a universal cover

The braid group acts freely and properly discontinuously on its contractible orthoscheme complex. So
the complex is the universal cover of its quotient, whose fundamental group is the braid group.

## Main results

* `Braid.OrthoschemeComplex.isQuotientCoveringMap`: the covering.
* `Braid.OrthoschemeComplex.nonempty_fundamentalGroup_mulEquiv`: the fundamental group.
-/

open Topology Geometry.OrthoschemeComplex

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

/-- The braid group acts freely. -/
theorem eq_one_of_smul_eq {g : BraidGroup n} {p : OrthoschemeComplex n} (h : g • p = p) :
    g = 1 := by
  have hs : p.weight.support.map ⟨(g * ·), mul_right_injective g⟩ = p.weight.support := by
    rw [← support_smul, h]
  obtain ⟨v, hv⟩ := ((dualComplex n).isRelLowerSet_faces p.support_mem).1
  have hg : dualRank g = 0 := by
    have hsum : ∑ x ∈ p.weight.support, dualRank (g * x) = ∑ x ∈ p.weight.support, dualRank x := by
      conv_rhs => rw [← hs, Finset.sum_map]
      rfl
    simp only [dualRank_mul, Finset.sum_add_distrib, add_eq_right, Finset.sum_const, nsmul_eq_mul,
      mul_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero] at hsum
    exact hsum.resolve_left (Finset.ne_empty_of_mem hv)
  have hgv : g * v ∈ p.weight.support := hs ▸ Finset.mem_map.2 ⟨v, hv, rfl⟩
  exact mul_eq_right.1 (injOn_dualRank p.support_mem hgv hv (by rw [dualRank_mul, hg, zero_add]))

/-- Two points can be separated. -/
theorem t2Space (n : ℕ) : T2Space (OrthoschemeComplex n) :=
  let _ : EMetricSpace (OrthoschemeComplex n) :=
    { (inferInstance : PseudoEMetricSpace (OrthoschemeComplex n)) with
      eq_of_edist_eq_zero := eq_of_edist_eq_zero }
  inferInstance

/-- The complex is locally compact. -/
theorem weaklyLocallyCompactSpace (n : ℕ) : WeaklyLocallyCompactSpace (OrthoschemeComplex n) :=
  ⟨fun p => ⟨_, isCompact_closedEBall p 1, Filter.mem_of_superset (Metric.eball_mem_nhds p one_pos)
    (by rw [ENNReal.ofReal_one]; exact Metric.eball_subset_closedEBall)⟩⟩

/-- **The orthoscheme complex covers its quotient by the braid group.** -/
theorem isQuotientCoveringMap (n : ℕ) :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel (BraidGroup n) (OrthoschemeComplex n)))
      (BraidGroup n) := by
  have := t2Space n
  have := weaklyLocallyCompactSpace n
  have := properlyDiscontinuousSMul (n := n)
  have : IsCancelSMul (BraidGroup n) (OrthoschemeComplex n) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ => eq_one_of_smul_eq
  have : ContinuousConstSMul (BraidGroup n) (OrthoschemeComplex n) :=
    ⟨fun g => (isometry_smul g).continuous⟩
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- **The fundamental group of the quotient is the braid group.** -/
theorem nonempty_fundamentalGroup_mulEquiv
    (x : MulAction.orbitRel.Quotient (BraidGroup n) (OrthoschemeComplex n)) :
    Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient (BraidGroup n) (OrthoschemeComplex n)) x
      ≃* BraidGroup n) := by
  have := contractibleSpace n
  have h := isQuotientCoveringMap n
  obtain ⟨e, rfl⟩ := h.surjective x
  exact ⟨(h.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' _).symm⟩

end Braid.OrthoschemeComplex
