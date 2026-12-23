/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Orbifold.Proofs.Invariance.CollaredUniqueness

/-!
# The homotopy that contracts a collar

A compact manifold that is the union of the embedded collar and of itself pushed off it is
homotopic relative to the boundary to the map that projects the collar to the boundary and undoes
the push.

## Main results

* `DefectTQFT.exists_collarRetraction`: the homotopy.
-/

open scoped Manifold ContDiff
open Set Function Manifold

noncomputable section

namespace DefectTQFT

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y]
  [CompactSpace Y] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) W]

/-- **The homotopy that contracts a collar.** -/
theorem exists_collarRetraction {c : EuclideanHalfSpace 1 × Y → W} (hc : Continuous c)
    (hcinj : Injective c) (hbd : (𝓡∂ (m + 1)).boundary W = c '' {p | halfLineCoord p.1 = 0})
    {j : PrismSpace m Y → W} (hj : Continuous j)
    (hjr : range j = c '' {q | halfLineCoord q.1 ≤ 1})
    (hjc : ∀ (t : Icc (0 : ℝ) 1) (y : Y), j (toPrismSpace m Y (t, y)) = c (halfLineMk t, y))
    {σ : W → W} (hσ : Continuous σ) (hσinj : Injective σ)
    (hσr : range σ = (c '' {q | halfLineCoord q.1 < 1})ᶜ)
    (hσ0 : ∀ y, σ (c (halfLineMk 0, y)) = c (halfLineMk 1, y))
    {H : C(unitInterval × W, W)} (hH1 : ∀ w, H (1, w) = σ w) (hH0 : ∀ w, H (0, w) = w)
    (hHc : ∀ (s : unitInterval) y, H (s, c (halfLineMk 0, y)) = c (halfLineMk s, y)) :
    ∃ G : C(unitInterval × W, W), (∀ w, G (0, w) = w) ∧ (∀ w, G (1, σ w) = w) ∧
      (∀ (t : Icc (0 : ℝ) 1) (y : Y), G (1, j (toPrismSpace m Y (t, y))) = c (halfLineMk 0, y)) ∧
      ∀ s, ∀ w ∈ (𝓡∂ (m + 1)).boundary W, G (s, w) = w := by
  classical
  have hY : CompactSpace (PrismSpace m Y) := (toPrismSpace m Y).compactSpace
  let q : C((unitInterval × PrismSpace m Y) ⊕ (unitInterval × W), unitInterval × W) :=
    ⟨Sum.elim (Prod.map id j) (Prod.map id σ),
      (continuous_id.prodMap hj).sumElim (continuous_id.prodMap hσ)⟩
  have hqs : Surjective q := fun ⟨s, w⟩ => by
    by_cases hw : w ∈ c '' {p | halfLineCoord p.1 < 1}
    · obtain ⟨p, hp, rfl⟩ := hw
      obtain ⟨z, hz⟩ : c p ∈ range j :=
        hjr ▸ mem_image_of_mem c (le_of_lt (show halfLineCoord p.1 < 1 from hp))
      exact ⟨Sum.inl (s, z), by simp [q, hz]⟩
    · obtain ⟨w', hw'⟩ : w ∈ range σ := hσr ▸ hw
      exact ⟨Sum.inr (s, w'), by simp [q, hw']⟩
  have hqq : Topology.IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hqs
  let F : C((unitInterval × PrismSpace m Y) ⊕ (unitInterval × W), W) :=
    ⟨Sum.elim
      (fun p => c (halfLineMk (((unitInterval.symm p.1 : unitInterval) : ℝ) *
        (((toPrismSpace m Y).symm p.2).1 : ℝ)),
        ((toPrismSpace m Y).symm p.2).2))
      (fun p => H (unitInterval.symm p.1, p.2)),
      (hc.comp ((continuous_halfLineMk.comp (by fun_prop)).prodMk (by fun_prop))).sumElim
        (by fun_prop)⟩
  -- on the overlap the two definitions agree
  have hmeet : ∀ (t : Icc (0 : ℝ) 1) (y : Y) (w : W),
      j (toPrismSpace m Y (t, y)) = σ w → (t : ℝ) = 1 ∧ w = c (halfLineMk 0, y) := by
    intro t y w h
    have hnot : σ w ∈ (c '' {q | halfLineCoord q.1 < 1})ᶜ := hσr ▸ mem_range_self w
    rw [← h, hjc] at hnot
    have ht : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.1 fun hlt => hnot
      ⟨_, show halfLineCoord (halfLineMk (t : ℝ)) < 1 by
        rwa [halfLineCoord_mk_of_nonneg t.2.1], rfl⟩)
    rw [hjc, ht, ← hσ0] at h
    exact ⟨ht, (hσinj h).symm⟩
  have hfact : Function.FactorsThrough F q := by
    have key : ∀ (s : unitInterval) (z : PrismSpace m Y) (w : W), j z = σ w →
        F (Sum.inl (s, z)) = F (Sum.inr (s, w)) := fun s z w h => by
      obtain ⟨⟨t, y⟩, rfl⟩ := (toPrismSpace m Y).surjective z
      obtain ⟨ht, rfl⟩ := hmeet t y w h
      simp [F, ht, hHc]
    rintro (⟨s, z⟩ | ⟨s, w⟩) (⟨s', z'⟩ | ⟨s', w'⟩) h <;>
      simp only [q, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, Prod.map, id,
        Prod.mk.injEq] at h <;>
      obtain ⟨rfl, h⟩ := h
    · obtain ⟨⟨t, y⟩, rfl⟩ := (toPrismSpace m Y).surjective z
      obtain ⟨⟨t', y'⟩, rfl⟩ := (toPrismSpace m Y).surjective z'
      rw [hjc, hjc] at h
      obtain ⟨h1, rfl⟩ := Prod.mk.injEq .. ▸ hcinj h
      have e : (t : ℝ) = t' := by
        rw [← halfLineCoord_mk_of_nonneg t.2.1, ← halfLineCoord_mk_of_nonneg t'.2.1, h1]
      simp [F, e]
    · exact key _ z w' h
    · exact (key _ z' w h.symm).symm
    · rw [hσinj h]
  refine ⟨hqq.lift F hfact, fun w => ?_, fun w => ?_, fun t y => ?_, fun s w hw => ?_⟩
  · obtain ⟨⟨s, z⟩ | ⟨s, w'⟩, hz⟩ := hqs (0, w) <;>
      simp only [q, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, Prod.map, id,
        Prod.mk.injEq] at hz <;>
      obtain ⟨rfl, rfl⟩ := hz
    · obtain ⟨⟨t, y⟩, rfl⟩ := (toPrismSpace m Y).surjective z
      rw [show ((0 : unitInterval), j (toPrismSpace m Y (t, y)))
        = q (Sum.inl (0, toPrismSpace m Y (t, y)))
        from rfl]
      exact (congrFun (congrArg DFunLike.coe (hqq.lift_comp F hfact)) _).trans (by simp [F, hjc])
    · rw [show ((0 : unitInterval), σ w') = q (Sum.inr (0, w')) from rfl]
      exact (congrFun (congrArg DFunLike.coe (hqq.lift_comp F hfact)) _).trans (by simp [F, hH1])
  · rw [show ((1 : unitInterval), σ w) = q (Sum.inr (1, w)) from rfl]
    exact (congrFun (congrArg DFunLike.coe (hqq.lift_comp F hfact)) _).trans (by simp [F, hH0])
  · rw [show ((1 : unitInterval), j (toPrismSpace m Y (t, y)))
        = q (Sum.inl (1, toPrismSpace m Y (t, y)))
      from rfl]
    exact (congrFun (congrArg DFunLike.coe (hqq.lift_comp F hfact)) _).trans (by simp [F])
  · rw [hbd] at hw
    obtain ⟨⟨u, y⟩, hu, rfl⟩ := hw
    have e : (s, c (u, y)) =
        q (Sum.inl (s, toPrismSpace m Y (⟨0, left_mem_Icc.2 zero_le_one⟩, y))) := by
      have hu' : u = halfLineMk 0 := by
        rw [← halfLineMk_coord u, show halfLineCoord u = 0 from hu]
      simp [q, hjc, hu']
    have hu' : u = halfLineMk 0 := by
      rw [← halfLineMk_coord u, show halfLineCoord u = 0 from hu]
    rw [e]
    exact (congrFun (congrArg DFunLike.coe (hqq.lift_comp F hfact)) _).trans (by simp [F, hu'])

end DefectTQFT
