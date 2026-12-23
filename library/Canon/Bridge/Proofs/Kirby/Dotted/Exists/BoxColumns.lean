/-
The extended boxes at the saddles of index two are injective.
-/
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.UpperLevel

/-!
# Extended boxes at the saddles of index two

Boxes of a flow at the saddles of index two of a handle order, the orbits through whose sides
cross the lower level and meet the sides once, extend injectively along the flow.

## Main definitions

* `Kirby.IsBoxSystem`: such boxes.

## Main results

* `Kirby.IsBoxSystem.boxExtend_injective`, `Kirby.IsBoxSystem.above`.
-/

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [T2Space W] [CompactSpace W]
  {f : W → ℝ} {X : W → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → W → W} {a b : ℝ} {m : ℕ}
  {c : Fin m → ℂ × ℂ → W}

/-- Boxes at all saddles of index two whose sides are crossed once by the orbits, each of which
reaches the lower level. -/
structure IsBoxSystem (f : W → ℝ) (X : W → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → W → W) (a : ℝ)
    (c : Fin m → ℂ × ℂ → W) : Prop where
  /-- They are boxes of the flow. -/
  box : ∀ j, IsFlowBox φ (c j)
  /-- They are disjoint. -/
  disjoint : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)
  /-- Their centres are the saddles of index two. -/
  centre : ∀ p, IsLinearZero X p 2 ↔ ∃ j, c j 0 = p
  /-- The orbits through the sides cross the level. -/
  side : ∀ j u w, ‖u‖ = 1 → ‖w‖ ≤ 2 → ∃ t, f (φ t (c j (u, w))) = a
  /-- The orbits meet the sides once. -/
  once : ∀ i j p p', ‖p.1‖ = 1 → ‖p.2‖ ≤ 2 → ‖p'.1‖ = 1 → ‖p'.2‖ ≤ 2 →
    ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p'

namespace IsBoxSystem

variable (hB : IsBoxSystem f X φ a c) (h : IsHandleOrder f X φ a b)

include hB h in
omit [CompactSpace W] in
/-- The cocores are above the level, and stay there. -/
theorem above (j : Fin m) {w : ℂ} (hw : ‖w‖ < 2) (t : ℝ) :
    a < f (φ t (c j (0, w))) := by
  have hfc : Continuous f := h.isMorse.1.continuous
  have hlim := ((hfc.tendsto (c j 0)).comp ((hB.box j).tendsto_snd hw))
  exact (h.index_middle _ ((hB.centre _).2 ⟨j, rfl⟩)).1.trans_le
    ((h.isGradientLike.monotone_height h.isFlow h.isMorse.1 _).le_of_tendsto hlim t)

include hB h in
omit [T2Space W] [CompactSpace W] in
/-- A point off the cocore is carried by the flow to a side of its box. -/
theorem flow_log_boxExtend (j : Fin m) {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (hu : q.1 ≠ 0) :
    φ (Real.log ‖q.1‖) (boxExtend φ (c j) q) = c j (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) ∧
      ‖‖q.1‖⁻¹ • q.1‖ = 1 ∧ ‖‖q.1‖ • q.2‖ < 1 := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 hu
  have e : boxFlow (Real.log ‖q.1‖) q = (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) := by
    rw [boxFlow_apply, Real.exp_neg, Real.exp_log hn]
  have h1 : ‖‖q.1‖⁻¹ • q.1‖ = 1 := norm_smul_inv_norm hu
  have h2 : ‖‖q.1‖ • q.2‖ < 1 := by
    rw [norm_smul, norm_norm]
    exact hq
  refine ⟨?_, h1, h2⟩
  rw [(hB.box j).flow_boxExtend h.isFlow hq, e, (hB.box j).boxExtend_of_mem h.isFlow
    (e ▸ boxFlow_mem_boxOrbits hq _) ⟨h1 ▸ one_lt_two, h2.trans one_lt_two⟩]

include hB h in
omit [CompactSpace W] in
/-- The orbits through the sides are not constant: a time that fixes a point of a side is zero. -/
theorem eq_zero_of_flow_eq (j : Fin m) {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 2) {t : ℝ}
    (ht : φ t (c j (u, w)) = c j (u, w)) : t = 0 := by
  obtain ⟨s, hs⟩ := hB.side j u w hu hw
  have hm : StrictMono fun s => f (φ s (c j (u, w))) := by
    refine h.isGradientLike.strictMono_height h.isFlow h.isMorse.1 fun hc => ?_
    rw [h.isGradientLike.flow_eq_self h.isFlow hc] at hs
    exact h.ne_low hc hs
  exact hm.injective (by simp [ht, h.isFlow.map_zero])

include hB h in
omit [CompactSpace W] in
/-- The extended boxes are injective and disjoint on the points near their cores. -/
theorem boxExtend_injective {i j : Fin m} {q q' : ℂ × ℂ} (hq : q ∈ boxOrbits)
    (hq' : q' ∈ boxOrbits) (hw : ‖q.2‖ < 2) (hw' : ‖q'.2‖ < 2)
    (e : boxExtend φ (c i) q = boxExtend φ (c j) q') : i = j ∧ q = q' := by
  -- no orbit through a side is one through a cocore
  have key : ∀ {i j : Fin m} {q q' : ℂ × ℂ}, q ∈ boxOrbits → q' ∈ boxOrbits → ‖q'.2‖ < 2 →
      q.1 ≠ 0 → q'.1 = 0 → boxExtend φ (c i) q ≠ boxExtend φ (c j) q' := by
    intro i j q q' hq hq' hw' hu hu' e
    obtain ⟨h1, h2, h3⟩ := hB.flow_log_boxExtend h i hq hu
    obtain ⟨t, ht⟩ := hB.side i _ _ h2 (h3.trans one_lt_two).le
    rw [← h1, ← h.isFlow.map_add, e, (hB.box j).boxExtend_of_mem h.isFlow hq'
      ⟨by simp [hu'], hw'⟩, ← Prod.mk.eta (p := q'), hu'] at ht
    exact (hB.above h j hw' _).ne' ht
  by_cases hu : q.1 = 0 <;> by_cases hu' : q'.1 = 0
  · rw [(hB.box i).boxExtend_of_mem h.isFlow hq ⟨by simp [hu], hw⟩,
      (hB.box j).boxExtend_of_mem h.isFlow hq' ⟨by simp [hu'], hw'⟩] at e
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (hB.disjoint hne) ⟨q, ⟨by simp [hu], hw⟩, rfl⟩
        ⟨q', ⟨by simp [hu'], hw'⟩, e.symm⟩
    exact ⟨rfl, (hB.box i).injOn ⟨by simp [hu], hw⟩ ⟨by simp [hu'], hw'⟩ e⟩
  · exact absurd e.symm (key hq' hq hw hu' hu)
  · exact absurd e (key hq hq' hw' hu hu')
  obtain ⟨h1, h2, h3⟩ := hB.flow_log_boxExtend h i hq hu
  obtain ⟨h1', h2', h3'⟩ := hB.flow_log_boxExtend h j hq' hu'
  have hflow : φ (Real.log ‖q'.1‖ - Real.log ‖q.1‖)
      (c i (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2)) = c j (‖q'.1‖⁻¹ • q'.1, ‖q'.1‖ • q'.2) := by
    rw [← h1, ← h1', ← h.isFlow.map_add, sub_add_cancel, e]
  obtain ⟨rfl, hp⟩ := hB.once i j _ _ h2 (h3.trans one_lt_two).le h2' (h3'.trans one_lt_two).le
    _ hflow
  rw [← hp] at hflow
  have hn : ‖q.1‖ = ‖q'.1‖ := (Real.log_injOn_pos (norm_pos_iff.2 hu') (norm_pos_iff.2 hu)
    (sub_eq_zero.1 (hB.eq_zero_of_flow_eq h i h2 (h3.trans one_lt_two).le hflow))).symm
  rw [hn] at hp
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hp
  have hne : ‖q'.1‖ ≠ 0 := norm_ne_zero_iff.2 hu'
  exact ⟨rfl, Prod.ext (smul_right_injective ℂ (inv_ne_zero hne) e1)
    (smul_right_injective ℂ hne e2)⟩

end IsBoxSystem

end Kirby

end
