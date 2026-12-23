/-
Squeezing the outside of a ball, and retracting the outside of the core of a tube onto the exterior.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.Exterior
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Minimal.InnerLoops

/-!
# Squeezes and the retraction off the core

The chart of a compressing disc is squeezed so that all of it outside the disc lies near the rim;
the complement of the core of a tube retracts to the exterior along the radii.

## Main definitions

* `Manifold3.CyclicSurgery.squeeze`: the homeomorphism that fixes a ball and scales the distance
  to it.

## Main results

* `Manifold3.CyclicSurgery.IsTubeExterior.exists_retraction`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold

namespace Manifold3.CyclicSurgery

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a c : ℝ}

/-- The map that fixes the ball of radius `a` and scales the distance to it by `c`. -/
def squeezeMap (a c : ℝ) (x : E) : E :=
  ((a + c * (max ‖x‖ a - a)) / max ‖x‖ a) • x

/-- A squeeze fixes its ball. -/
theorem squeezeMap_of_norm_le (ha : 0 < a) {x : E} (hx : ‖x‖ ≤ a) : squeezeMap a c x = x := by
  simp [squeezeMap, max_eq_right hx, ha.ne']

/-- A squeeze scales the distance to its ball. -/
theorem norm_squeezeMap_of_lt (ha : 0 < a) (hc : 0 < c) {x : E} (hx : a < ‖x‖) :
    ‖squeezeMap a c x‖ = a + c * (‖x‖ - a) := by
  have hx0 : 0 < ‖x‖ := ha.trans hx
  have hpos : 0 < a + c * (‖x‖ - a) := add_pos ha (mul_pos hc (sub_pos.2 hx))
  rw [squeezeMap, max_eq_left hx.le, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hpos hx0),
    div_mul_cancel₀ _ hx0.ne']

/-- Squeezes by inverse factors are inverse. -/
theorem squeezeMap_squeezeMap (ha : 0 < a) (hc : 0 < c) (x : E) :
    squeezeMap a c⁻¹ (squeezeMap a c x) = x := by
  rcases le_or_gt ‖x‖ a with hx | hx
  · rw [squeezeMap_of_norm_le ha hx, squeezeMap_of_norm_le ha hx]
  · have hx0 : 0 < ‖x‖ := ha.trans hx
    have hd : 0 < c * (‖x‖ - a) := mul_pos hc (sub_pos.2 hx)
    have hn := norm_squeezeMap_of_lt ha hc hx
    rw [squeezeMap, hn, max_eq_left (by linarith), squeezeMap, max_eq_left hx.le, smul_smul,
      add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne', add_sub_cancel,
      div_mul_div_cancel₀ (add_pos ha hd).ne', div_self hx0.ne', one_smul]

/-- A squeeze is continuous. -/
theorem continuous_squeezeMap (ha : 0 < a) : Continuous (squeezeMap a c : E → E) := by
  have hm : ∀ x : E, max ‖x‖ a ≠ 0 := fun x => (lt_max_of_lt_right ha).ne'
  unfold squeezeMap
  fun_prop (disch := exact hm)

/-- The squeeze as a homeomorphism. -/
def squeeze (ha : 0 < a) (hc : 0 < c) : E ≃ₜ E where
  toFun := squeezeMap a c
  invFun := squeezeMap a c⁻¹
  left_inv := squeezeMap_squeezeMap ha hc
  right_inv x := by simpa using squeezeMap_squeezeMap ha (inv_pos.2 hc) x
  continuous_toFun := continuous_squeezeMap ha
  continuous_invFun := continuous_squeezeMap ha

/-- Inside the ball the squeeze is the identity. -/
theorem squeeze_of_norm_le (ha : 0 < a) (hc : 0 < c) {x : E} (hx : ‖x‖ ≤ a) :
    squeeze ha hc x = x :=
  squeezeMap_of_norm_le ha hx

/-- Outside the ball the squeeze scales the distance to it. -/
theorem norm_squeeze_of_lt (ha : 0 < a) (hc : 0 < c) {x : E} (hx : a < ‖x‖) :
    ‖squeeze ha hc x‖ = a + c * (‖x‖ - a) :=
  norm_squeezeMap_of_lt ha hc hx

end Squeeze

namespace IsTubeExterior

variable {W M : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [T2Space W]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {j : C(M, W)}
  {ν : Circle × ℂ → W}

omit [T2Space W] in
/-- The exterior misses the core. -/
theorem notMem_tubeCentre (h : IsTubeExterior j ν) (y : M) : j y ∉ tubeCentre ν := by
  rintro ⟨z, hz : ν (z, 0) = j y⟩
  have h1 := (h.tube_mem_range_iff z 0).1 (hz ▸ mem_range_self y)
  norm_num at h1

omit [T2Space W] in
/-- The torus lies in the exterior. -/
theorem tube_mem_range (h : IsTubeExterior j ν) (z : Circle) {w : ℂ} (hw : ‖w‖ = 1) :
    ν (z, w) ∈ range j :=
  (h.tube_mem_range_iff z w).2 hw.ge

/-- The complement of the core retracts to the exterior along the radii of the tube. -/
theorem exists_retraction (h : IsTubeExterior j ν) :
    ∃ r : C(↥(tubeCentre ν)ᶜ, M),
      (∀ y (hy : j y ∈ (tubeCentre ν)ᶜ), r ⟨j y, hy⟩ = y) ∧
      ∀ z w (hw : ν (z, w) ∈ (tubeCentre ν)ᶜ), ‖w‖ ≤ 1 →
        j (r ⟨ν (z, w), hw⟩) = ν (z, (‖w‖ : ℂ)⁻¹ * w) := by
  classical
  set τ := h.isOpenEmbedding.toOpenPartialHomeomorph ν
  set push : W → W := fun y => ν ((τ.symm y).1, (‖(τ.symm y).2‖ : ℂ)⁻¹ * (τ.symm y).2)
  set g : ↥(tubeCentre ν)ᶜ → W := fun y => if (y : W) ∈ range j then y else push y
  have hτ : ∀ q, τ.symm (ν q) = q := fun q => τ.left_inv (by simp [τ])
  set Tb : Set W := ν '' (univ ×ˢ closedBall 0 1)
  have hTb : IsClosed Tb :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image h.isOpenEmbedding.continuous).isClosed
  have hrj : IsClosed (range j) := by
    rw [h.range_eq]
    exact (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have hne : ∀ {z w}, ν (z, w) ∈ (tubeCentre ν)ᶜ → w ≠ 0 := fun hw h0 =>
    hw ((mem_tubeCentre_iff h.isOpenEmbedding).2 h0)
  have hgT : ∀ y : ↥(tubeCentre ν)ᶜ, (y : W) ∈ Tb → g y = push y := by
    rintro ⟨y, hy⟩ ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    simp only [g]
    split_ifs with hr
    · have h1 : ‖w‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.1 hw) ((h.tube_mem_range_iff z w).1 hr)
      simp [push, hτ, h1]
    · rfl
  have hc1 : ContinuousOn g (Subtype.val ⁻¹' range j) :=
    continuous_subtype_val.continuousOn.congr fun y hy => if_pos hy
  have hc2 : ContinuousOn g (Subtype.val ⁻¹' Tb) := by
    have hpush : ContinuousOn push (Tb \ tubeCentre ν) := by
      have hs : ContinuousOn τ.symm (Tb \ tubeCentre ν) := τ.continuousOn_symm.mono fun y hy => by
        obtain ⟨q, -, rfl⟩ := hy.1
        exact τ.map_source (by simp [τ])
      refine h.isOpenEmbedding.continuous.comp_continuousOn (hs.fst.prodMk (ContinuousOn.mul
        (ContinuousOn.inv₀ (Complex.continuous_ofReal.comp_continuousOn hs.snd.norm) ?_) hs.snd))
      rintro y ⟨⟨⟨z, w⟩, -, rfl⟩, hy⟩
      simpa [hτ] using hne hy
    exact (hpush.comp continuous_subtype_val.continuousOn fun y hy => ⟨hy, y.2⟩).congr hgT
  have hcov : Subtype.val ⁻¹' range j ∪ Subtype.val ⁻¹' Tb = (univ : Set ↥(tubeCentre ν)ᶜ) := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : (y : W) ∈ range j
    · exact Or.inl hy
    · rw [h.range_eq, mem_compl_iff, not_not] at hy
      exact Or.inr (image_mono (Set.prod_mono Subset.rfl ball_subset_closedBall) hy)
  have hg : Continuous g := continuousOn_univ.1 (hcov ▸ hc1.union_of_isClosed hc2
    (hrj.preimage continuous_subtype_val) (hTb.preimage continuous_subtype_val))
  have hmem : ∀ y, g y ∈ range j := by
    rintro ⟨y, hy⟩
    simp only [g]
    split_ifs with hr
    · exact hr
    · rw [h.range_eq, mem_compl_iff, not_not] at hr
      obtain ⟨⟨z, w⟩, -, rfl⟩ := hr
      simp only [push, hτ]
      exact h.tube_mem_range _ (by simp [hne hy])
  set r : C(↥(tubeCentre ν)ᶜ, M) :=
    ⟨fun y => h.isEmbedding.toHomeomorph.symm ⟨g y, hmem y⟩,
      h.isEmbedding.toHomeomorph.symm.continuous.comp (hg.subtype_mk _)⟩
  have hjr : ∀ y, j (r y) = g y := fun y => congrArg Subtype.val
    (h.isEmbedding.toHomeomorph.apply_symm_apply ⟨g y, hmem y⟩)
  refine ⟨r, fun y hy => h.isEmbedding.injective ?_, fun z w hw hw1 => ?_⟩
  · rw [hjr]
    exact if_pos (mem_range_self y)
  · rw [hjr, hgT ⟨ν (z, w), hw⟩ ⟨(z, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw1⟩, rfl⟩]
    simp [push, hτ]

end IsTubeExterior

end Manifold3.CyclicSurgery

end
