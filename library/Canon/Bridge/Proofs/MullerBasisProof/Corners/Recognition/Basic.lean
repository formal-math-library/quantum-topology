/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Chart
import Canon.Bridge.Proofs.MullerBasisProof.Corners.Recognition.Overlap

/-!
# Recognising corner curves

A simple arc between boundary points of a glued space of ideal triangles which is homotopic with
fixed ends to a path around the fan of a cusp on the boundary cuts a neighbourhood of this cusp
off: it is a corner curve at the cusp.

## Main statements

* `Surface.IdealRealization.isCornerCurveAt_of_homotopicRel_fanPath`: the arc is a corner curve.
-/

open scoped Manifold Topology unitInterval
open Set Skein

noncomputable section

namespace Surface.IdealRealization

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {c : ℝ} {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F}
  {k : ℕ → Fin 3} {ψ : EuclideanHalfSpace 2 → IdealRealization side}
  {γ γ' : ℝ → IdealRealization side}

/-- **A simple arc homotopic to a path around the fan of a cusp is a corner curve at the cusp.**
The arc only has to be continuous, to be injective and to meet the boundary at its two ends
only. -/
theorem isCornerCurveAt_of_homotopicRel_fanPath (h : IsBoundaryFan hs.out c₀ n a k)
    (hψ : IsCuspCorner (a 0) (k 0) c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hγ : ContinuousOn γ (Icc 0 1)) (hγi : InjOn γ (Icc 0 1))
    (hγb : ∀ s ∈ Icc (0 : ℝ) 1,
      (γ s ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ s = 0 ∨ s = 1))
    (hγ' : IsFanPath side n a k γ') {g₀ g : C(I, IdealRealization side)}
    (hg₀ : ∀ s : I, g₀ s = γ s) (hg : ∀ s : I, g s = γ' s) (hh : g₀.HomotopicRel g {0, 1}) :
    IsCornerCurveAt (𝓡∂ 2) ψ (γ '' Icc 0 1) := by
  have hends := ends_eq_of_homotopicRel hg₀ hg hh
  obtain ⟨t, x, hx, -, hfirst, hlast⟩ := id hγ'
  have hlast' : (x (n - 1) 1 : Fin 3 → ℝ) (k (n - 1) + 2 + 2) = 0 := by
    rw [add_two_add_two]
    exact hlast
  set A := (x 0 0 : Fin 3 → ℝ) (k 0 + 1)
  set B := (x (n - 1) 1 : Fin 3 → ℝ) (k (n - 1) + 2 + 1)
  have h0 : γ 0 = sidePt side (a 0) (k 0) A := by
    rw [← hends.1, hx.eq_mk 0 (Nat.zero_le _) 0
      ⟨hx.start.le, (hx.time_mem (i := 0 + 1) (by omega)).1⟩, mk_eq_sidePt _ hfirst]
  have h1 : γ 1 = sidePt side (a (n - 1)) (k (n - 1) + 2) B := by
    rw [← hends.2, hx.eq_mk (n - 1) le_rfl 1
      ⟨(hx.time_mem (i := n - 1) (by omega)).2, hx.finish.ge⟩, mk_eq_sidePt _ hlast']
  exact isCornerCurveAt_of_ordered h hψ hc hc' hγ hγi hγb (coord_mem_Ioo hfirst)
    (coord_mem_Ioo hlast') h0 h1
    (fun hsame => lt_of_homotopicRel_fanPath h hψ hc hc' hsame hγ hγi hγb (coord_mem_Ioo hfirst)
      (coord_mem_Ioo hlast') h0 h1 hγ' hg₀ hg hh) hγ' hg₀ hg hh

end Surface.IdealRealization
