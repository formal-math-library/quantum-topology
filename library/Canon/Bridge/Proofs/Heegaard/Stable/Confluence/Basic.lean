/-
First lemmas: bends can be brought to one side.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Mathlib.Logic.Relation

/-!
# Bends can be brought to one side: first lemmas

## Main results

* `Bridge.Stable.exists_isMove_apply_eq_of_isPreconnected`,
  `Bridge.Stable.exists_isMove_apply_eq`: moves act transitively on a connected piece of the
  frontier;
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace Bridge.Stable

open Canon Canon.BirthModel Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {U : Set M}

/-- Moves carry any point of a preconnected piece of the frontier of a locally flat set to any
other one. -/
theorem exists_isMove_apply_eq_of_isPreconnected (hU : IsLocallyFlat U) {S : Set M}
    (hS : IsPreconnected S) (hSU : S ⊆ frontier U) {p q : M} (hp : p ∈ S) (hq : q ∈ S) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h p = q := by
  refine hS.induction₂ (fun x y => ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h x = y)
    (fun x hx => ?_) ?_ ?_ hp hq
  · obtain ⟨e, he, hxe, hex, hside⟩ := hU x (hSU hx)
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (hex ▸ e.map_source hxe))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem
      (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds
        (show closedBall (0 : Space) r ∈ 𝓝 (e x) from by
          rw [hex]; exact closedBall_mem_nhds _ hr)))]
      with y hyS hy
    have hy0 : e y 0 = 0 := apply_eq_zero_of_mem_frontier
      (L := fun p : Space => p 0) (by fun_prop) hside hy.1 (hSU hyS)
    obtain ⟨h, hh, hhe⟩ := exists_isMove_slide he hball hside hy.2 hy0
    rw [← hex, e.left_inv hxe, e.left_inv hy.1] at hhe
    exact ⟨h, hh, hhe⟩
  · rintro x y z - - - ⟨h, hh, rfl⟩ ⟨k, hk, rfl⟩
    exact ⟨h.trans k, hh.trans hk, rfl⟩
  · rintro x y - - ⟨h, hh, rfl⟩
    exact ⟨h.symm, hh.symm, h.symm_apply_apply x⟩

/-- Moves carry any point of the frontier of a flat side to any other one. -/
theorem exists_isMove_apply_eq (hU : IsFlatSide U) {p q : M} (hp : p ∈ frontier U)
    (hq : q ∈ frontier U) : ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMove U h ∧ h p = q :=
  exists_isMove_apply_eq_of_isPreconnected hU.2 hU.1 Subset.rfl hp hq

omit [T2Space M] in
/-- A set moved by flows from a flat side is a flat side. -/
theorem IsFlatSide.of_isFlowMovable {V : Set M} (hU : IsFlatSide U) (h : IsFlowMovable 3 U V) :
    IsFlatSide V := by
  induction h with
  | refl => exact hU
  | tail _ hs ih =>
    obtain ⟨φ, Y, -, hφ, rfl⟩ := hs
    exact ih.image (hφ.timeDiffeo 1)

omit [T2Space M] in
/-- On a compact manifold every move by flows has compact support. -/
theorem isCompactlyMovable_of_isFlowMovable [CompactSpace M] {V : Set M}
    (h : IsFlowMovable 3 U V) : IsCompactlyMovable U V :=
  Relation.ReflTransGen.mono (fun _ _ ⟨ψ, Y, hY, hψ, h⟩ =>
    ⟨ψ, Y, univ, hY, hψ, isCompact_univ, fun x hx => absurd (mem_univ x) hx, h⟩) _ _ h

end Bridge.Stable

end
