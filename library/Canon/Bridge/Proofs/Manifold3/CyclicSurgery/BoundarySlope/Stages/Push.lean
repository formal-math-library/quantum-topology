/-
A collared closed set without a part of its boundary.
-/
import Canon.Lemmas.Manifold.PuncturedTangentProduct
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# Removing part of the boundary of a collared set

A closed set of a compact space whose boundary has a collar is pushed along the collar into its
interior.  So removing points of the boundary changes neither its fundamental groups nor its path
connectedness.

## Main results

* `CyclicSurgery.exists_push`: the push.
* `CyclicSurgery.bijective_map_inclusion_diff`, `CyclicSurgery.isPathConnected_diff`
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace CyclicSurgery

variable {W : Type*} [TopologicalSpace W] [T2Space W] {X : Set W} (C : Canon.TwoSidedCut W)

/-- **The push along the collar.** A motion that keeps a collared set, moves none of its interior
points to the boundary, and ends off the boundary. -/
theorem exists_push (hC : ∀ s t, C.collar (s, t) ∈ X ↔ 0 ≤ t) :
    ∃ H : C(I × W, W), (∀ x, H (0, x) = x) ∧ (∀ τ, ∀ x ∈ X, H (τ, x) ∈ X) ∧
      (∀ τ, ∀ x ∈ X, H (τ, x) ∈ C.surface → H (τ, x) = x) ∧
      ∀ x ∈ X, H (1, x) ∉ C.surface := by
  classical
  let bump : I → ℝ → ℝ := fun τ t => t + (τ : ℝ) * (max 0 (1 - |t|) / 2)
  have hbump : ∀ τ t, t ≤ bump τ t := fun τ t =>
    le_add_of_nonneg_right (mul_nonneg τ.2.1 (div_nonneg (le_max_left _ _) zero_le_two))
  let H : I × W → W := fun p => if h : p.2 ∈ range C.collar then
    C.collar ((C.coord ⟨p.2, h⟩).1, bump p.1 (C.coord ⟨p.2, h⟩).2) else p.2
  have hin : ∀ τ s t, H (τ, C.collar (s, t)) = C.collar (s, bump τ t) := fun τ s t => by
    show dite _ _ _ = _
    rw [dif_pos (mem_range_self _)]
    have := C.isOpenEmbedding.injective (C.collar_coord ⟨_, mem_range_self (s, t)⟩)
    rw [this]
  have hout : ∀ τ, ∀ x ∉ range C.collar, H (τ, x) = x := fun τ x hx => dif_neg hx
  -- outside the middle of the collar nothing moves
  set K := C.collar '' (univ ×ˢ Icc (-1 : ℝ) 1)
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hK : IsClosed K :=
    ((isCompact_univ.prod isCompact_Icc).image C.isOpenEmbedding.continuous).isClosed
  have hoff : ∀ τ, ∀ x ∉ K, H (τ, x) = x := fun τ x hx => by
    by_cases h : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      have ht : 1 - |t| ≤ 0 := by
        by_contra! h
        exact hx ⟨(s, t), ⟨trivial, abs_le.1 (by linarith)⟩, rfl⟩
      simp [hin, bump, max_eq_left ht]
    · exact hout τ x h
  have hcont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨τ, x⟩
    by_cases h : x ∈ range C.collar
    · obtain ⟨z, rfl⟩ := h
      have he : IsOpenEmbedding fun q : I × (C.surface × ℝ) => (q.1, C.collar q.2) :=
        IsOpenEmbedding.id.prodMap C.isOpenEmbedding
      refine (he.continuousAt_iff (x := (τ, z))).1 ?_
      rw [show (H ∘ fun q : I × (C.surface × ℝ) => (q.1, C.collar q.2)) =
        fun q => C.collar (q.2.1, bump q.1 q.2.2) from funext fun q => hin q.1 q.2.1 q.2.2]
      exact (C.isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt
    · have hxK : x ∉ K := fun ⟨z, _, hz⟩ => h ⟨z, hz⟩
      refine continuousAt_snd.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
        (x := (τ, x)) hxK] with q hq
      exact (hoff q.1 q.2 hq).symm
  have hheight : ∀ x ∈ X, x ∈ range C.collar → ∃ s t, 0 ≤ t ∧ C.collar (s, t) = x := by
    rintro _ hx ⟨⟨s, t⟩, rfl⟩
    exact ⟨s, t, (hC s t).1 hx, rfl⟩
  refine ⟨⟨H, hcont⟩, fun x => ?_, fun τ x hx => ?_, fun τ x hx hS => ?_, fun x hx hS => ?_⟩
  · show H (0, x) = x
    by_cases h : x ∈ range C.collar
    · obtain ⟨⟨s, t⟩, rfl⟩ := h
      simp [hin, bump]
    · exact hout 0 x h
  · show H (τ, x) ∈ X
    by_cases h : x ∈ range C.collar
    · obtain ⟨s, t, ht, rfl⟩ := hheight x hx h
      rw [hin, hC]
      exact ht.trans (hbump τ t)
    · rwa [hout τ x h]
  · change H (τ, x) ∈ C.surface at hS
    show H (τ, x) = x
    by_cases h : x ∈ range C.collar
    · obtain ⟨s, t, ht, rfl⟩ := hheight x hx h
      rw [hin] at hS ⊢
      have h0 := C.collar_mem_surface_iff.1 hS
      rw [h0, show t = 0 from le_antisymm (h0 ▸ hbump τ t) ht]
    · exact hout τ x h
  · change H (1, x) ∈ C.surface at hS
    by_cases h : x ∈ range C.collar
    · obtain ⟨s, t, ht, rfl⟩ := hheight x hx h
      rw [hin] at hS
      have h0 : t + ((1 : I) : ℝ) * (max 0 (1 - |t|) / 2) = 0 := C.collar_mem_surface_iff.1 hS
      rw [Icc.coe_one, one_mul, abs_of_nonneg ht] at h0
      have := le_max_right 0 (1 - t)
      have := le_max_left 0 (1 - t)
      linarith
    · rw [hout 1 x h] at hS
      exact h (C.surface_subset_range hS)

/-- **Part of the boundary may be removed.** The inclusion of a collared closed set without some of
its boundary points is bijective on fundamental groups. -/
theorem bijective_map_inclusion_diff (hCS : C.surface = frontier X)
    (hC : ∀ s t, C.collar (s, t) ∈ X ↔ 0 ≤ t) {R : Set W} (hR : R ⊆ frontier X)
    (x : ↥(X \ R)) :
    Bijective (FundamentalGroup.map
      (⟨inclusion sdiff_subset, continuous_inclusion _⟩ : C(↥(X \ R), X)) x) := by
  obtain ⟨H, h0, hX, hkeep, h1⟩ := exists_push C hC
  have hdiff : ∀ τ, ∀ y : ↥(X \ R), H (τ, y) ∈ X \ R := fun τ y => ⟨hX τ y y.2.1, fun h => by
    have := hkeep τ y y.2.1 (hCS ▸ hR h)
    exact y.2.2 (this ▸ h)⟩
  let p : C(X, ↥(X \ R)) := ⟨fun y => ⟨H (1, y), hX 1 y y.2, fun h => h1 y y.2 (hCS ▸ hR h)⟩,
    by fun_prop⟩
  let i : C(↥(X \ R), X) := ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  refine FundamentalGroup.map_bijective_of_homotopyEquiv
    { toFun := i
      invFun := p
      left_inv := ⟨(ContinuousMap.Homotopy.mk ⟨fun q : I × ↥(X \ R) =>
        ⟨H (q.1, (q.2 : W)), hdiff q.1 q.2⟩, by fun_prop⟩
          (fun y => Subtype.ext (h0 y)) fun y => rfl).symm⟩
      right_inv := ⟨(ContinuousMap.Homotopy.mk ⟨fun q : I × X =>
        ⟨H (q.1, (q.2 : W)), hX q.1 q.2 q.2.2⟩, by fun_prop⟩
          (fun y => Subtype.ext (h0 y)) fun y => rfl).symm⟩ } x

/-- A path connected collared closed set stays path connected without some of its boundary. -/
theorem isPathConnected_diff (hCS : C.surface = frontier X)
    (hC : ∀ s t, C.collar (s, t) ∈ X ↔ 0 ≤ t) {R : Set W} (hR : R ⊆ frontier X)
    (hX : IsPathConnected X) : IsPathConnected (X \ R) := by
  obtain ⟨H, h0, hmem, hkeep, h1⟩ := exists_push C hC
  have himg : (fun y => H (1, y)) '' X ⊆ X \ R := image_subset_iff.2 fun y hy =>
    ⟨hmem 1 y hy, fun h => h1 y hy (hCS ▸ hR h)⟩
  have hjoin : ∀ y ∈ X \ R, JoinedIn (X \ R) y (H (1, y)) := fun y hy =>
    ⟨⟨⟨fun τ => H (τ, y), by fun_prop⟩, h0 y, rfl⟩, fun τ => ⟨hmem τ y hy.1, fun h => by
      have := hkeep τ y hy.1 (hCS ▸ hR h)
      exact hy.2 (this ▸ h)⟩⟩
  have hp := hX.image (f := fun y => H (1, y)) (by fun_prop)
  obtain ⟨z, hz⟩ := hp.nonempty
  refine ⟨z, himg hz, fun {y} hy => ?_⟩
  exact ((hp.joinedIn _ hz _ (mem_image_of_mem _ hy.1)).mono himg).trans (hjoin y hy).symm

end CyclicSurgery

end
