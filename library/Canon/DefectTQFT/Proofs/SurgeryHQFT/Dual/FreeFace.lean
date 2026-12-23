/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System
import Canon.Lemmas.AlgebraicTopology.KanRealization.LiftSimplex

/-!
# Free faces lie in the boundary

The boundary of a bordism is closed, and a free face of a system lies in a closed boundary
altogether.

## Main results

* `DefectTQFT.TetraSystem.free_face_mem`: free faces lie in the boundary.
-/

open Set Filter
open scoped Manifold ContDiff Topology
open BordismB

noncomputable section

namespace DefectTQFT.TetraSystem

/-- A free face lies in the boundary altogether. -/
theorem free_face_mem {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B)
    (hB : IsClosed B) {a : Fin T.card × Fin 4} (ha : T.mate a = none)
    (q : stdSimplex ℝ (Fin 3)) : T.cell a.1 (stdSimplex.map a.2.succAbove q) ∈ B := by
  let τ : ℝ → ℝ := fun r => max 0 (min r 1)
  have hτ : ∀ r, 0 ≤ τ r ∧ τ r ≤ 1 := fun r => ⟨le_max_left _ _,
    max_le zero_le_one (min_le_right _ _)⟩
  let path : ℝ → stdSimplex ℝ (Fin 3) := fun r =>
    ⟨fun i => (1 - τ r) * q i + τ r * (1 / 3), fun i =>
      add_nonneg (mul_nonneg (sub_nonneg.2 (hτ r).2) (q.2.1 i))
        (mul_nonneg (hτ r).1 (by norm_num)),
      by
        have hq : ∑ i, q i = 1 := q.2.2
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq]
        simp
        ring⟩
  have hpath : Continuous fun r => T.cell a.1 (stdSimplex.map a.2.succAbove (path r)) :=
    (T.cell a.1).continuous.comp ((stdSimplex.continuous_map _).comp
      (Continuous.subtype_mk (by fun_prop) _))
  have h0 : path 0 = q := Subtype.ext (funext fun i => by
    show (1 - τ 0) * q i + τ 0 * (1 / 3) = q i
    simp [τ])
  rw [← h0]
  refine hB.mem_of_tendsto ((hpath.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hpos : 0 < τ r := lt_max_of_lt_right (lt_min hr one_pos)
  refine (T.mem_boundary a.1 _ (Finset.card_le_one.2 fun i hi i' hi' => ?_)).2
    ⟨a.2, stdSimplex.map_succAbove_apply_self a.2 _, ha⟩
  have key : ∀ l, stdSimplex.map a.2.succAbove (path r) l = 0 → l = a.2 := fun l hl => by
    rcases Fin.eq_self_or_eq_succAbove a.2 l with rfl | ⟨m, rfl⟩
    · rfl
    · have e : (1 - τ r) * q m + τ r * (1 / 3) = 0 :=
        (stdSimplex.map_succAbove_apply a.2 (path r) m).symm.trans hl
      have h1 : 0 ≤ q m := q.2.1 m
      nlinarith [(hτ r).2]
  exact (key i (Finset.mem_filter.1 hi).2).trans (key i' (Finset.mem_filter.1 hi').2).symm

/-- The boundary of a bordism is closed. -/
theorem isClosed_boundary_bordism {P Q : ClosedOrientedManifold 2} (V : BordismB P Q) :
    IsClosed ((𝓡∂ (2 + 1)).boundary V.carrier) := by
  have h := ((𝓡∂ (2 + 1)).isOpen_interior (M := V.carrier)
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).isClosed_compl
  rwa [ModelWithCorners.compl_interior] at h

end DefectTQFT.TetraSystem

end
