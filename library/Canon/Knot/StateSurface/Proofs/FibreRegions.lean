/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.StateSurface.Proofs.FibrePushCore
import Canon.Lemmas.SkeinStructure.StateSurface.LowerRegions
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# The two sides of the projection plane off a state surface

In the sphere the projection plane and the point at infinity form the great sphere where the
coordinate `2` vanishes.  Off an all-`A` state surface the two sides of this sphere make a planar
split: the upper side is simply connected, so are the pieces of the lower side, and a small cap
round a point of the great sphere is a box.

## Main results

* `SkeinStructure.StateSurface.planarSplit`: the split of the complement of a state surface.
-/

noncomputable section

open Set Topology Metric
open scoped Manifold RealInnerProductSpace

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The sign of the coordinate `2` is that of the height over the projection plane. -/
theorem stereoInv_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4)) 2 = 2 * x 2 / (‖x‖ ^ 2 + 1) := by
  rw [Knot.stereoInv_apply]
  rfl

/-- The half space above the plane goes to the half of the sphere with positive coordinate `2`. -/
theorem image_stereoInv_setOf_pos :
    Knot.stereoInv '' {x | 0 < x 2} =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 < (y : EuclideanSpace ℝ (Fin 4)) 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : 0 < x 2 := hx
    rw [mem_ofPred, stereoInv_apply_two]
    positivity
  · intro hy
    obtain ⟨x, rfl⟩ : y ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]
      intro h3
      have h := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
      rw [norm_eq_of_mem_sphere y, h3] at h
      have : 0 < (y : EuclideanSpace ℝ (Fin 4)) 2 := hy
      nlinarith
    refine ⟨x, ?_, rfl⟩
    rw [mem_ofPred, stereoInv_apply_two] at hy
    show 0 < x 2
    by_contra hn
    exact not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hy

/-- The half space below the plane goes to the half of the sphere with negative coordinate `2`. -/
theorem image_stereoInv_setOf_neg :
    Knot.stereoInv '' {x | x 2 < 0} =
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (y : EuclideanSpace ℝ (Fin 4)) 2 < 0} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx : x 2 < 0 := hx
    rw [mem_ofPred, stereoInv_apply_two]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  · intro hy
    obtain ⟨x, rfl⟩ : y ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv]
      intro h3
      have h := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
      rw [norm_eq_of_mem_sphere y, h3] at h
      have : (y : EuclideanSpace ℝ (Fin 4)) 2 < 0 := hy
      nlinarith
    refine ⟨x, ?_, rfl⟩
    rw [mem_ofPred, stereoInv_apply_two] at hy
    show x 2 < 0
    by_contra hn
    exact not_lt.2 (div_nonneg (by linarith) (by positivity)) hy

/-- A small cap of the sphere round a point of the great sphere of coordinate `2` zero lies in
any neighbourhood of it in an open set, is simply connected and meets each half in one piece. -/
theorem exists_cap {Y : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hY : IsOpen Y) {p : Y}
    (hp : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0) {W : Set Y} (hW : W ∈ 𝓝 p) :
    ∃ B ⊆ W, IsOpen B ∧ p ∈ B ∧ IsSimplyConnected B ∧
      IsPathConnected (B ∩ {y | 0 < (y : EuclideanSpace ℝ (Fin 4)) 2}) ∧
      IsPathConnected (B ∩ {y | (y : EuclideanSpace ℝ (Fin 4)) 2 < 0}) := by
  set P : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4))
  have hP : ‖P‖ = 1 := norm_eq_of_mem_sphere _
  obtain ⟨u, hu, huW⟩ := (mem_nhds_subtype _ _ _).1 hW
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hu (hY.mem_nhds p.2))
  let g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v =>
    v + Real.sqrt (1 - ‖v‖ ^ 2) • P
  have hg : Continuous g := by fun_prop
  obtain ⟨δ', hδ', hgδ⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := 0)) ε hε
  set δ := min δ' (1 / 2)
  have hδ : 0 < δ := lt_min hδ' (by norm_num)
  have hg0 : g 0 = P := by simp [g]
  set C : Set (EuclideanSpace ℝ (Fin 4)) := {v | ⟪v, P⟫ = 0} ∩ ball 0 δ with hC
  set B : Set Y := {y | 0 < ⟪(y : EuclideanSpace ℝ (Fin 4)), P⟫ ∧
    ‖(y : EuclideanSpace ℝ (Fin 4)) -
      ⟪(y : EuclideanSpace ℝ (Fin 4)), P⟫ • P‖ < δ} with hB
  have hsq : ∀ v ∈ C, 0 < 1 - ‖v‖ ^ 2 := fun v hv => by
    have h1 : ‖v‖ < 1 / 2 := lt_of_lt_of_le (mem_ball_zero_iff.1 hv.2) (min_le_right _ _)
    nlinarith [norm_nonneg v]
  have hnorm : ∀ v ∈ C, g v ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun v hv => by
    rw [mem_sphere_zero_iff_norm]
    have h : ‖g v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, inner_smul_right, hv.1, norm_smul, hP, Real.norm_eq_abs, mul_one,
        sq_abs, Real.sq_sqrt (hsq v hv).le]
      ring
    nlinarith [norm_nonneg (g v)]
  have hinner : ∀ v ∈ C, ⟪g v, P⟫ = Real.sqrt (1 - ‖v‖ ^ 2) := fun v hv => by
    rw [inner_add_left, inner_smul_left, hv.1, real_inner_self_eq_norm_sq, hP]
    simp
  have hnear : ∀ (v) (hv : v ∈ C),
      (⟨g v, hnorm v hv⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ u ∩ Y := fun v hv => by
    refine hεu ?_
    rw [mem_ball, Subtype.dist_eq]
    show dist (g v) P < ε
    rw [← hg0]
    refine hgδ ?_
    rw [dist_zero_right]
    exact lt_of_lt_of_le (mem_ball_zero_iff.1 hv.2) (min_le_left _ _)
  have hback : ∀ y ∈ B, g ((y : EuclideanSpace ℝ (Fin 4)) -
      ⟪(y : EuclideanSpace ℝ (Fin 4)), P⟫ • P) = (y : EuclideanSpace ℝ (Fin 4)) := by
    intro y hy
    set x : EuclideanSpace ℝ (Fin 4) := (y : EuclideanSpace ℝ (Fin 4))
    have h : 1 - ‖x - ⟪x, P⟫ • P‖ ^ 2 = ⟪x, P⟫ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, hP,
        norm_eq_of_mem_sphere (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    show x - _ + Real.sqrt _ • P = x
    rw [h, Real.sqrt_sq hy.1.le, sub_add_cancel]
  have hCmem : ∀ y ∈ B, (y : EuclideanSpace ℝ (Fin 4)) -
      ⟪(y : EuclideanSpace ℝ (Fin 4)), P⟫ • P ∈ C := fun y hy => by
    refine ⟨?_, mem_ball_zero_iff.2 hy.2⟩
    rw [mem_ofPred, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hP]
    simp
  have hBmem : ∀ (v) (hv : v ∈ C), (⟨⟨g v, hnorm v hv⟩, (hnear v hv).2⟩ : Y) ∈ B :=
      fun v hv => by
    refine ⟨by rw [hinner v hv]; exact Real.sqrt_pos.2 (hsq v hv), ?_⟩
    show ‖g v - ⟪g v, P⟫ • P‖ < δ
    rw [hinner v hv, show g v - Real.sqrt (1 - ‖v‖ ^ 2) • P = v from add_sub_cancel_right _ _]
    exact mem_ball_zero_iff.1 hv.2
  let h : C ≃ₜ B :=
    { toFun := fun v => ⟨⟨⟨g v, hnorm v v.2⟩, (hnear v v.2).2⟩, hBmem v v.2⟩
      invFun := fun y => ⟨_, hCmem y y.2⟩
      left_inv := fun v => Subtype.ext (by
        show g v - ⟪g v, P⟫ • P = v
        rw [hinner v v.2]
        exact add_sub_cancel_right _ _)
      right_inv := fun y => Subtype.ext (Subtype.ext (Subtype.ext (hback y y.2)))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hCc : Convex ℝ C := (convex_hyperplane (LinearMap.isLinear
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin 4))).flip P).toLinearMap) 0).inter (convex_ball _ _)
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ C := ⟨inner_zero_left _, mem_ball_self hδ⟩
  have hside : ∀ σ : ℝ, σ ≠ 0 →
      IsPathConnected (B ∩ {y | 0 < σ * (y : EuclideanSpace ℝ (Fin 4)) 2}) := by
    intro σ hσ
    let π : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ :=
      σ • (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).toLinearMap
    have hne : (C ∩ {v | 0 < π v}).Nonempty := by
      refine ⟨(σ / |σ| * (δ / 2)) • EuclideanSpace.single 2 1, ⟨?_, ?_⟩, ?_⟩
      · simp [inner_smul_left, EuclideanSpace.inner_single_left, P, hp]
      · rw [mem_ball_zero_iff, norm_smul, PiLp.norm_single, Real.norm_eq_abs]
        simp [abs_div, hσ, abs_of_pos hδ]
        linarith
      · have hσ2 : 0 < σ * (σ / |σ|) := by
          rw [mul_div_assoc']
          exact div_pos (mul_self_pos.2 hσ) (abs_pos.2 hσ)
        simp [π]
        nlinarith [mul_pos hσ2 (half_pos hδ)]
    have hpc := (hCc.inter (convex_halfSpace_gt π.isLinear 0)).isPathConnected hne
    have himg : IsPathConnected (Subtype.val ⁻¹' {v | 0 < π v} : Set C) :=
      IsInducing.subtypeVal.isPathConnected_iff.2 (by rwa [Subtype.image_preimage_coe])
    refine (congrArg IsPathConnected ?_).mp (himg.image (continuous_subtype_val.comp h.continuous))
    have hcoord : ∀ v : C, (g v) 2 = (v : EuclideanSpace ℝ (Fin 4)) 2 := fun v => by
      simp [g, P, hp]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(h v).2, ?_⟩
      show 0 < σ * (g v) 2
      rw [hcoord]
      exact hv
    · rintro ⟨hy, hy2⟩
      refine ⟨h.symm ⟨y, hy⟩, ?_, congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)⟩
      have hy' : (g (h.symm ⟨y, hy⟩)) 2 = (y : EuclideanSpace ℝ (Fin 4)) 2 :=
        congrArg (fun z => ((z : Y) : EuclideanSpace ℝ (Fin 4)) 2)
          (congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩))
      show 0 < σ * ((h.symm ⟨y, hy⟩ : C) : EuclideanSpace ℝ (Fin 4)) 2
      rw [← hcoord, hy']
      exact hy2
  refine ⟨B, fun y hy => huW ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (hnear _ (hCmem y hy)).1
    rwa [show (⟨_, hnorm _ (hCmem y hy)⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = y from Subtype.ext (hback y hy)] at this
  · have hc : Continuous fun y : Y => (y : EuclideanSpace ℝ (Fin 4)) := by fun_prop
    have hi : Continuous fun y : Y => ⟪(y : EuclideanSpace ℝ (Fin 4)), P⟫ :=
      hc.inner continuous_const
    exact (isOpen_lt continuous_const hi).inter
      (isOpen_lt (hc.sub (hi.smul continuous_const)).norm continuous_const)
  · have := hBmem 0 h0
    rwa [show (⟨⟨g 0, hnorm 0 h0⟩, (hnear 0 h0).2⟩ : Y) = p from
      Subtype.ext (Subtype.ext hg0)] at this
  · have : ContractibleSpace C := hCc.contractibleSpace ⟨0, h0⟩
    have : ContractibleSpace B := h.symm.contractibleSpace
    exact SimplyConnectedSpace.ofContractible B
  · simpa using hside 1 one_ne_zero
  · simpa using hside (-1) (by norm_num)

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- A state surface is closed in the sphere. -/
theorem isClosed_image_stereoInv (hF : D.IsAllAStateSurface L F) :
    IsClosed (Knot.stereoInv '' F) := by
  have : Finite D.crossings := D.finite_crossings.to_subtype
  obtain ⟨m, S, rfl, -⟩ := exists_lowerSystem hF
  exact ((isCompact_iUnion fun j => isCompact_range (S.isEmbedding j).continuous).union
    (isCompact_iUnion fun x => (S.box x).isCompact_band)).image
    Knot.continuous_stereoInv |>.isClosed

/-- Below the plane the components off a state surface in the sphere are those in space. -/
theorem image_val_connectedComponentIn_lower {p : ↥(Knot.stereoInv '' F)ᶜ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hxp : Knot.stereoInv x = (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Subtype.val '' connectedComponentIn
        {y : ↥(Knot.stereoInv '' F)ᶜ | (y : EuclideanSpace ℝ (Fin 4)) 2 < 0} p =
      Knot.stereoInv '' connectedComponentIn ({q | q 2 < 0} \ F) x := by
  rw [Knot.isOpenEmbedding_stereoInv.isEmbedding.image_connectedComponentIn_eq,
    hxp, image_sdiff Knot.stereoInv_injective, image_stereoInv_setOf_neg]
  rw [IsEmbedding.subtypeVal.image_connectedComponentIn_eq]
  congr 1
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hy, hyF⟩
    exact ⟨⟨y, hyF⟩, hy, rfl⟩

/-- **The split of the complement of a state surface by the projection sphere.** -/
def planarSplit (hF : D.IsAllAStateSurface L F) : PlanarSplit ↥(Knot.stereoInv '' F)ᶜ where
  upper := {y | 0 < (y : EuclideanSpace ℝ (Fin 4)) 2}
  lower := {y | (y : EuclideanSpace ℝ (Fin 4)) 2 < 0}
  isOpen_upper := isOpen_lt continuous_const (by fun_prop)
  isOpen_lower := isOpen_lt (by fun_prop) continuous_const
  disjoint := disjoint_left.2 fun _ h h' => lt_asymm (α := ℝ) h h'
  isSimplyConnected_upper := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image]
    convert isSimplyConnected_stereoInv_pos_diff hF using 1
    rw [image_stereoInv_setOf_pos]
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨hy, hyF⟩
      exact ⟨⟨y, hyF⟩, hy, rfl⟩
  isSimplyConnected_lower p hp := by
    have : Finite D.crossings := D.finite_crossings.to_subtype
    obtain ⟨m, S, hS, -⟩ := exists_lowerSystem hF
    obtain ⟨x, hx, hxp⟩ : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
        Knot.stereoInv '' {q | q 2 < 0} := by
      rw [image_stereoInv_setOf_neg]
      exact hp
    have hxF : x ∉ F := fun h => p.2 ⟨x, h, hxp⟩
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,
      image_val_connectedComponentIn_lower hxp,
      Knot.isOpenEmbedding_stereoInv.isEmbedding.isSimplyConnected_image]
    subst hS
    exact S.isSimplyConnected_connectedComponentIn ⟨hx, hxF⟩
  exists_box p hp W hW := by
    simp only [mem_compl_iff, mem_union, mem_ofPred, not_or, not_lt] at hp
    obtain ⟨B, hBW, hBo, hpB, hBs, hBu, hBl⟩ :=
      exists_cap (isClosed_image_stereoInv hF).isOpen_compl (le_antisymm hp.1 hp.2) hW
    exact ⟨B, hBW, hBo, hpB, hBs, hBu, hBl.isConnected⟩

/-- The white points of the split are those of the projection sphere. -/
theorem mem_white_planarSplit_iff (hF : D.IsAllAStateSurface L F)
    {y : ↥(Knot.stereoInv '' F)ᶜ} :
    y ∈ (planarSplit hF).white ↔ (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
  simp only [PlanarSplit.white, planarSplit, mem_compl_iff, mem_union, mem_ofPred, not_or, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end SkeinStructure.StateSurface
