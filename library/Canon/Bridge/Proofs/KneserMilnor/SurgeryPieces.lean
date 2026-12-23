/-
The pieces of a system of spheres before and after a cut.
-/
import Canon.Bridge.Proofs.KneserMilnor.PlanarCut
import Canon.Bridge.Proofs.KneserMilnor.SurgerySpheres

/-!
# Pieces before and after a cut

The pieces of a system are path connected, and clopen in their side.  A cut changes only the piece
through its disc, whose points on the new side lie in the two pieces at the ends of the handle.

* `KneserMilnor.IsSphereSystem.isPathConnected_piece`.
* `KneserMilnor.piece_subset_of_isClosed`.
* `KneserMilnor.piece_cut_eq_piece`, `KneserMilnor.mem_piece_top_or_bottom`.
* `KneserMilnor.IsTwoTrivial.of_retraction`.
-/

open Set Metric Filter Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

section Space

variable {X : Type*} [TopologicalSpace X]

/-- A piece meeting a closed set which is open in the side lies in it. -/
theorem piece_subset_of_isClosed {h : X → ℝ} {x : X} {C : Set X} (hC : IsClosed C)
    (hopen : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, 0 ≤ h z → z ∈ C) (hne : (piece h x ∩ C).Nonempty) :
    piece h x ⊆ C := by
  obtain ⟨y, hy, hyC⟩ := hne
  intro z hz
  by_contra hzC
  obtain ⟨w, hw, hwO, hwC⟩ := (isPreconnected_connectedComponentIn : IsPreconnected (piece h x))
    (interior {z | 0 ≤ h z → z ∈ C}) Cᶜ isOpen_interior hC.isOpen_compl
    (fun w _ ↦ (em (w ∈ C)).imp (fun h' ↦ mem_interior_iff_mem_nhds.2 (hopen w h')) id)
    ⟨y, hy, mem_interior_iff_mem_nhds.2 (hopen y hyC)⟩ ⟨z, hz, hzC⟩
  exact hwC ((interior_subset hwO : w ∈ {z | 0 ≤ h z → z ∈ C})
    (connectedComponentIn_subset {z | 0 ≤ h z} _ hw))

/-- Two-triviality passes to a retract. -/
theorem IsTwoTrivial.of_retraction {P Q : Set X} (hP : IsTwoTrivial P) (hQP : Q ⊆ P)
    {r : X → X} (hr : ContinuousOn r P) (hrQ : MapsTo r P Q) (hid : ∀ y ∈ Q, r y = y) :
    IsTwoTrivial Q := fun x ↦ by
  have := hP (ContinuousMap.inclusion hQP x)
  refine ⟨fun u v ↦ MonoidHom.ext fun c ↦ ?_⟩
  let ρ : C(P, Q) := ⟨hrQ.restrict r P Q, hr.mapsToRestrict hrQ⟩
  have hρ : ρ (ContinuousMap.inclusion hQP x) = x := Subtype.ext (hid x x.2)
  have huv : u.comp (FundamentalGroup.mapOfEq ρ hρ) = v.comp (FundamentalGroup.mapOfEq ρ hρ) :=
    Subsingleton.elim _ _
  have hc : FundamentalGroup.mapOfEq ρ hρ
      (FundamentalGroup.map (ContinuousMap.inclusion hQP) x c) = c := by
    rw [FundamentalGroup.mapOfEq_apply]
    induction c using Quotient.ind with
    | _ γ =>
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t ↦ Subtype.ext (hid _ (γ t).2)))
  have h := DFunLike.congr_fun huv (FundamentalGroup.map (ContinuousMap.inclusion hQP) x c)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hc] at h
  exact h

/-- Neighbourhoods in an open image of a locally path connected space have path connected ones
inside. -/
private theorem hasBasis_pathConnected {Z : Type*} [TopologicalSpace Z]
    [LocallyPathConnectedSpace Z] {f : Z → X} (hf : IsOpenEmbedding f) (z : Z) :
    (𝓝 (f z)).HasBasis (fun s ↦ s ∈ 𝓝 (f z) ∧ IsPathConnected s) id := by
  rw [← hf.map_nhds_eq]
  exact ((path_connected_basis z).map f).to_hasBasis'
    (fun s hs ↦ ⟨f '' s, ⟨image_mem_map hs.1, hs.2.image hf.continuous⟩, subset_rfl⟩)
    fun t ht ↦ ht.1

end Space

section Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ σ : ℝ}

/-- A side of a system of spheres is locally path connected. -/
theorem IsSphereSystem.locallyPathConnectedSpace [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsSphereSystem h) : LocallyPathConnectedSpace {x // 0 ≤ h x} := by
  have hN : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  refine ⟨fun x ↦ ?_⟩
  rcases x.2.lt_or_eq with hpos | hzero
  · have ho : IsOpen {y | 0 < h y} := isOpen_lt continuous_const hh.contMDiff.continuous
    have := ho.locallyPathConnectedSpace
    have hsub : {y | 0 < h y} ⊆ {y | 0 ≤ h y} := fun y (hy : 0 < h y) ↦ hy.le
    have hf : IsOpenEmbedding (Set.inclusion hsub) :=
      ⟨IsEmbedding.inclusion hsub, by
        rw [range_inclusion]
        exact ho.preimage continuous_subtype_val⟩
    exact hasBasis_pathConnected hf ⟨x, hpos⟩
  · obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar hzero.symm
    obtain ⟨v₀, hv₀⟩ := hmid.symm.subset
      (mem_connectedComponentIn (F := {z | h z = 0}) hzero.symm)
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    have : LocallyPathConnectedSpace (Ioc (-1 : ℝ) 0) :=
      (convex_Ioc (-1 : ℝ) 0).locallyPathConnectedSpace ℝ
    let k : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioc (-1 : ℝ) 0 ≃ₜ c ⁻¹' {y | 0 ≤ h y} :=
      { toFun := fun p ↦ ⟨(p.1, ⟨p.2, p.2.2.1, p.2.2.2.trans_lt one_pos⟩),
          (hs _ _).1.2 p.2.2.2⟩
        invFun := fun q ↦ (q.1.1, ⟨q.1.2, q.1.2.2.1, (hs _ _).1.1 q.2⟩)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hf := (hc.restrictPreimage {y | 0 ≤ h y}).comp k.isOpenEmbedding
    rw [show x = ({y | 0 ≤ h y}.restrictPreimage c ∘ k) (v₀, ⟨0, by simp⟩) from
      Subtype.ext hv₀.symm]
    exact hasBasis_pathConnected hf _

/-- The pieces of a system of spheres are path connected. -/
theorem IsSphereSystem.isPathConnected_piece [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsSphereSystem h) {x : N} (hx : 0 ≤ h x) : IsPathConnected (piece h x) := by
  have := hh.locallyPathConnectedSpace
  rw [piece, connectedComponentIn_eq_image (F := {y | 0 ≤ h y}) hx]
  exact ((isOpen_connectedComponent (x := (⟨x, hx⟩ : {y // 0 ≤ h y}))).isConnected_iff_isPathConnected.1
    isConnected_connectedComponent).image continuous_subtype_val

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A point lies in its piece. -/
theorem mem_piece_self {x : N} (hx : 0 ≤ h x) : x ∈ piece h x :=
  mem_connectedComponentIn hx

/-- The centre of the disc is in the side. -/
theorem nonneg_centre (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    0 ≤ h (e (0, 0)) :=
  (he.nonneg_iff (hc.slab_subset ⟨by simp; linarith [hc.pos], by simp [hc.pos.le]⟩)).2 (by simp)

/-- The cylinder inside the slab lies in the piece through the disc. -/
theorem mem_piece_centre (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {q : ℂ × ℝ}
    (hq : q ∈ slab τ) (hw : ‖q.1‖ ≤ 1) : e q ∈ piece h (e (0, 0)) := by
  have hsub : closedBall (0 : ℂ) 1 ×ˢ Icc (-τ) τ ⊆ slab τ :=
    prod_mono (closedBall_subset_closedBall (by linarith [hc.pos])) subset_rfl
  refine (((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (-τ) τ)).isPreconnected.image e
    (e.continuousOn.mono (hsub.trans hc.slab_subset))).subset_connectedComponentIn
      ⟨(0, 0), ⟨by simp, by simp [hc.pos.le]⟩, rfl⟩ ?_ ⟨q, ⟨by simpa using hw, hq.2⟩, rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (he.nonneg_iff (hc.slab_subset (hsub hp))).2 (mem_closedBall_zero_iff.1 hp.1)

/-- The pieces of the cut side which meet the piece through the disc lie in it. -/
theorem piece_cut_subset (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N}
    (hne : (piece h₁ x ∩ piece h (e (0, 0))).Nonempty) : piece h₁ x ⊆ piece h (e (0, 0)) := by
  obtain ⟨y, hy₁, hy⟩ := hne
  rw [piece_eq_of_mem hy]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hy₁
    fun z hz ↦ hc.nonneg_of_nonneg he (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hz)

/-- The piece at the top of the handle lies in the piece through the disc. -/
theorem piece_top_subset (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    piece h₁ (e (0, τ)) ⊆ piece h (e (0, 0)) := by
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hq : ((0 : ℂ), τ) ∈ slab τ := ⟨by simp; linarith, by simp [hτ.le]⟩
  exact piece_cut_subset he hc ⟨e (0, τ),
    mem_piece_of_handleHeight_le hc hσ hsrc ⟨by simp; linarith, by constructor <;> linarith⟩
      (by simp) (handleHeight_mem hτ (by simp)).2,
    mem_piece_centre he hc hq (by simp)⟩

/-- A piece other than that through the disc is not changed by the cut. -/
theorem piece_cut_eq_piece (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N}
    (hx : 0 ≤ h x) (hne : piece h x ≠ piece h (e (0, 0))) :
    0 ≤ h₁ x ∧ piece h₁ x = piece h x := by
  have hoff : ∀ y ∈ piece h x, y ∉ e '' slab τ := by
    rintro _ hy ⟨q, hq, rfl⟩
    have hy0 : 0 ≤ h (e q) := connectedComponentIn_subset {z | 0 ≤ h z} _ hy
    exact hne ((piece_eq_of_mem hy).trans (piece_eq_of_mem
      (mem_piece_centre he hc hq ((he.nonneg_iff (hc.slab_subset hq)).1 hy0))).symm)
  have hsub : piece h x ⊆ {y | 0 ≤ h₁ y} := fun y hy ↦
    (nonneg_iff_of_notMem hc (hoff y hy)).2 (connectedComponentIn_subset {z | 0 ≤ h z} _ hy)
  have hx₁ : 0 ≤ h₁ x := hsub (mem_piece_self hx)
  exact ⟨hx₁, Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_piece_self hx₁)
      fun y hy ↦ hc.nonneg_of_nonneg he (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hy))
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_piece_self hx) hsub)⟩

/-- A point of the piece through the disc on the new side is in the piece at the top or at the
bottom of the handle. -/
theorem mem_piece_top_or_bottom [T2Space N] [IsManifold (𝓡 3) ∞ N] (hh₁ : IsSphereSystem h₁)
    (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) {x : N}
    (hx : x ∈ piece h (e (0, 0))) (hx₁ : 0 ≤ h₁ x) :
    x ∈ piece h₁ (e (0, τ)) ∨ x ∈ piece h₁ (e (0, -τ)) := by
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hslabc : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  by_cases hmeet : (piece h₁ x ∩ e '' slab τ).Nonempty
  · obtain ⟨_, hy, q, hq, rfl⟩ := hmeet
    obtain ⟨hw, hle⟩ := (nonneg_cut_iff hc (hc.slab_subset hq)).1
      (connectedComponentIn_subset {z | 0 ≤ h₁ z} _ hy)
    have hqσ : q ∈ slab σ := ⟨closedBall_subset_closedBall (by linarith) hq.1,
      by constructor <;> linarith [hq.2.1, hq.2.2]⟩
    rcases le_abs.1 hle with h' | h'
    · left
      rw [piece_eq_of_mem (mem_piece_of_handleHeight_le hc hσ hsrc hqσ hw h'),
        ← piece_eq_of_mem hy]
      exact mem_piece_self hx₁
    · right
      rw [piece_eq_of_mem (mem_piece_of_handleHeight_le_neg hc hσ hsrc hqσ hw h'),
        ← piece_eq_of_mem hy]
      exact mem_piece_self hx₁
  · exfalso
    have hsub : piece h (e (0, 0)) ⊆ piece h₁ x := by
      refine piece_subset_of_isClosed (isClosed_piece hh₁.contMDiff.continuous x) (fun y hy ↦ ?_)
        ⟨x, hx, mem_piece_self hx₁⟩
      filter_upwards [hslabc.isOpen_compl.mem_nhds fun h' ↦ hmeet ⟨y, hy, h'⟩,
        hh₁.eventually_mem_piece hy] with z hz hz₁ h0
      exact hz₁ ((nonneg_iff_of_notMem hc hz).2 h0)
    exact hmeet ⟨e (0, 0), hsub (mem_piece_self (nonneg_centre he hc)),
      mem_image_of_mem e ⟨by simp; linarith, by simp [hτ.le]⟩⟩

end Manifold

end KneserMilnor

end
