/-
The model of the boundary of a cobordism is the boundary of the cube with handles and tunnels.
-/
import Canon.Lemmas.SharedLemmasB.CubeWithHandles
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube

/-!
# The cube with handles and tunnels

The cube `[-1, 1]³` with `g` handles on its top and `f` tunnels in its bottom is a compact body
whose frontier is the surface `FiniteTypeFoundations.modelSurface g f`: the surface `F_g` on the
top, the surface `F_f` at the bottom and the vertical faces between them.

## Main definitions and results

* `FiniteTypeFoundations.cubeWithTunnels g f`: the cube with `g` handles and `f` tunnels.
* `FiniteTypeFoundations.frontier_cubeWithTunnels`: its frontier is `modelSurface g f`.
-/

open Set Topology Filter

noncomputable section

namespace FiniteTypeFoundations

open SharedLemmasB.CubeWithHandles

/-- The cube `[-1, 1]³` with `g` handles on its top and `f` tunnels in its bottom: the open half
tubes of the handles of `F_f` are taken out of the cube at its bottom, and the solid half tubes of
the handles of `F_g` are put on its top. -/
def cubeWithTunnels (g f : ℕ) : Set Space :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧
    (|q 2| ≤ 1 ∧ (∀ i, (1 / 12) ^ 2 ≤ coreDistSq f i (q + vertical)) ∨
      1 ≤ q 2 ∧ ∃ i, coreDistSq g i (q - vertical) ≤ (1 / 12) ^ 2)}

variable {g f : ℕ}

theorem add_vertical_apply (q : Space) :
    (q + vertical) 0 = q 0 ∧ (q + vertical) 1 = q 1 ∧ (q + vertical) 2 = q 2 + 1 := by
  simp [vertical]

theorem sub_vertical_apply (q : Space) :
    (q - vertical) 0 = q 0 ∧ (q - vertical) 1 = q 1 ∧ (q - vertical) 2 = q 2 - 1 := by
  simp [vertical]

/-- Points high above the square are outside the tubes. -/
theorem le_coreDistSq_of_lt {q : Space} (h : 1 / 3 < q 2) (i : Fin f) :
    (1 / 12) ^ 2 ≤ coreDistSq f i q := by
  by_contra hc
  have h1 := (bounds_of_coreDistSq_le (not_le.1 hc).le).2.1
  have h2 : |q 2| ≤ √(handleCoord f i q ^ 2 + q 2 ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  linarith [le_abs_self (q 2)]

/-- The cube with handles and tunnels is the cube with handles without the open tunnels. -/
theorem mem_cubeWithTunnels_iff {q : Space} : q ∈ cubeWithTunnels g f ↔
    q - vertical ∈ standardHandlebody g ∧
      ∀ i, (1 / 12) ^ 2 ≤ coreDistSq f i (q + vertical) := by
  obtain ⟨e0, e1, e2⟩ := sub_vertical_apply q
  have e2' := (add_vertical_apply q).2.2
  simp only [cubeWithTunnels, standardHandlebody, mem_ofPred_eq, e0, e1, e2, abs_le (a := q 2),
    mem_Icc]
  constructor
  · rintro ⟨h0, h1, ⟨h2, h⟩ | ⟨h2, h⟩⟩
    · exact ⟨⟨h0, h1, Or.inl ⟨by linarith, by linarith⟩⟩, h⟩
    · exact ⟨⟨h0, h1, Or.inr ⟨by linarith, h⟩⟩, le_coreDistSq_of_lt (by linarith)⟩
  · rintro ⟨⟨h0, h1, h2 | ⟨h2, h⟩⟩, h'⟩
    · exact ⟨h0, h1, Or.inl ⟨⟨by linarith, by linarith⟩, h'⟩⟩
    · exact ⟨h0, h1, Or.inr ⟨by linarith, h⟩⟩

theorem isClosed_cubeWithTunnels (g f : ℕ) : IsClosed (cubeWithTunnels g f) := by
  have e : cubeWithTunnels g f = (· - vertical) ⁻¹' standardHandlebody g ∩
      ⋂ i, {q | (1 / 12) ^ 2 ≤ coreDistSq f i (q + vertical)} := by
    ext q
    simp [mem_cubeWithTunnels_iff]
  rw [e]
  exact ((isClosed_standardHandlebody g).preimage (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_coreDistSq i).comp (by fun_prop)))

/-- Interior points of the cube with tunnels are interior points of the cube without them. -/
theorem sub_vertical_mem_interior {q : Space} (h : q ∈ interior (cubeWithTunnels g f)) :
    q - vertical ∈ interior (standardHandlebody g) := by
  have h1 : q ∈ interior (Homeomorph.subRight vertical ⁻¹' standardHandlebody g) :=
    interior_mono (fun p hp => (mem_cubeWithTunnels_iff.1 hp).1) h
  rwa [← Homeomorph.preimage_interior] at h1

/-- **The model of the boundary of a cobordism is the boundary of the cube with handles and
tunnels.** -/
theorem frontier_cubeWithTunnels (g f : ℕ) :
    frontier (cubeWithTunnels g f) = modelSurface g f := by
  rw [(isClosed_cubeWithTunnels g f).frontier_eq]
  refine Subset.antisymm (fun q ⟨hq, hi⟩ => ?_) ?_
  · obtain ⟨hA, hB⟩ := mem_cubeWithTunnels_iff.1 hq
    obtain ⟨e0, e1, e2⟩ := sub_vertical_apply q
    obtain ⟨e0', e1', e2'⟩ := add_vertical_apply q
    have h0 : |(q + vertical) 0| ≤ 1 := by rw [e0', ← e0]; exact hA.1
    have h1 : |(q + vertical) 1| ≤ 1 := by rw [e1', ← e1]; exact hA.2.1
    have h2 : 0 ≤ (q + vertical) 2 := by
      rcases hA.2.2 with h | h
      · linarith [h.1]
      · linarith [h.1]
    by_cases hint : q - vertical ∈ interior (standardHandlebody g)
    · by_contra hm
      have hlt (i) : (1 / 12) ^ 2 < coreDistSq f i (q + vertical) :=
        lt_of_le_of_ne (hB i) fun e =>
          hm (Or.inr ⟨q + vertical, ⟨h0, h1, h2, Or.inr ⟨i, e.symm⟩⟩, add_sub_cancel_right _ _⟩)
      refine hi (mem_interior_iff_mem_nhds.2 ?_)
      have hc : Continuous fun p : Space => p - vertical := by fun_prop
      have hc' : Continuous fun p : Space => p + vertical := by fun_prop
      filter_upwards [(isOpen_interior.preimage hc).mem_nhds hint, eventually_all.2 fun i =>
        (isOpen_lt continuous_const ((continuous_coreDistSq (g := f) i).comp hc')).mem_nhds
          (hlt i)] with p hp hp'
      exact mem_cubeWithTunnels_iff.2 ⟨interior_subset hp, fun i => (hp' i).le⟩
    · have hf : q - vertical ∈ frontier (standardHandlebody g) := by
        rw [(isClosed_standardHandlebody g).frontier_eq]
        exact ⟨hA, hint⟩
      rw [frontier_standardHandlebody] at hf
      rcases hf with h | ⟨h, h' | h'⟩
      · exact Or.inl (Or.inl ⟨_, h, sub_add_cancel _ _⟩)
      · rw [e0, e1] at h'
        exact Or.inl (Or.inr ⟨h', abs_le.2 ⟨by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩)
      · exact Or.inr ⟨q + vertical, ⟨h0, h1, h2, Or.inl ⟨by linarith, hB⟩⟩,
          add_sub_cancel_right _ _⟩
  · rintro q ((⟨x, hx, rfl⟩ | hq) | ⟨x, hx, rfl⟩)
    · have e2 := (add_vertical_apply x).2.2
      have e2' := (add_vertical_apply (x + vertical)).2.2
      refine ⟨mem_cubeWithTunnels_iff.2 ⟨?_, le_coreDistSq_of_lt (by linarith [hx.2.2.1])⟩,
        fun h => ?_⟩
      · rw [add_sub_cancel_right]
        exact standardSurface_subset_standardHandlebody g hx
      · have := sub_vertical_mem_interior h
        rw [add_sub_cancel_right] at this
        exact (standardSurface_subset_frontier g hx).2 this
    · have hq0 := (le_max_left |q 0| |q 1|).trans hq.1.le
      have hq1 := (le_max_right |q 0| |q 1|).trans hq.1.le
      refine ⟨⟨hq0, hq1, Or.inl ⟨hq.2, fun i => ?_⟩⟩, fun h => ?_⟩
      · by_contra hc
        have hX := abs_handleCoord_le_of_coreDistSq_le (not_le.1 hc).le
        have hy := (bounds_of_coreDistSq_le (not_le.1 hc).le).2.2
        have hx := abs_zero_lt_one (i := i) (q := q + vertical) (by linarith)
        rw [(add_vertical_apply q).1] at hx
        rw [(add_vertical_apply q).2.1] at hy
        exact (max_lt hx (hy.trans_lt (by norm_num))).ne hq.1
      · obtain ⟨h0, h1, -⟩ := bounds_of_mem_interior (sub_vertical_mem_interior h)
        rw [(sub_vertical_apply q).1] at h0
        rw [(sub_vertical_apply q).2.1] at h1
        exact (max_lt h0 h1).ne hq.1
    · obtain ⟨e0, e1, e2⟩ := sub_vertical_apply x
      have hT := standardSurface_subset_tunnelCube f hx
      refine ⟨⟨by rw [e0]; exact hx.1, by rw [e1]; exact hx.2.1, Or.inl ⟨?_, ?_⟩⟩, fun h => ?_⟩
      · rw [e2, abs_le]
        exact ⟨by linarith [hT.2.2.1.1], by linarith [hT.2.2.1.2]⟩
      · rw [sub_add_cancel]
        exact hT.2.2.2
      · rcases hx.2.2.2 with ⟨h', -⟩ | ⟨i, h'⟩
        · have := (bounds_of_mem_interior (sub_vertical_mem_interior h)).2.2
          rw [(sub_vertical_apply _).2.2, e2] at this
          linarith
        · have hR : 0 < √(handleCoord f i x ^ 2 + x 2 ^ 2) :=
            (by norm_num : (0 : ℝ) < 1 / 6).trans_le (bounds_of_coreDistSq_le h'.le).1
          have hd := hasDerivAt_coreDistSq i (δ := 0) hR (zero_mul _)
          have hc : Continuous fun t : ℝ => x + t • shrinkVector i 0 x - vertical := by fun_prop
          have hmin : IsLocalMin (fun t : ℝ => coreDistSq f i (x + t • shrinkVector i 0 x)) 0 := by
            filter_upwards [(isOpen_interior.preimage hc).mem_nhds
              (show x + (0 : ℝ) • shrinkVector i 0 x - vertical ∈ interior _ by simpa using h)]
              with t ht
            have := (mem_cubeWithTunnels_iff.1 (interior_subset ht)).2 i
            rw [sub_add_cancel] at this
            simpa [h'] using this
          have := hmin.hasDerivAt_eq_zero hd
          rw [h'] at this
          norm_num at this

end FiniteTypeFoundations

end
