/-
The rest of the boundary of a cut manifold.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.SimplyConnected
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatSide

/-!
# The rest of the boundary of a cut manifold

Cutting a manifold along a two-sided surface leaves of the old boundary a surface, whose boundary
consists of its points on the two copies.  Locally it is a half of the band that the collar traces
on the old boundary about the rim.

## Main results

* `Canon.TwoSidedCut.collar_mem_boundary_iff_surface`
* `Manifold3.IsSplitting.isTopologicalManifold_rim`
* `Manifold3.IsSplitting.boundary_rim`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

namespace Canon.TwoSidedCut

variable {X : Type} [TopologicalSpace X] (C : TwoSidedCut X)
  (hS : IsTopologicalManifold 2 C.surface)

include hS in
/-- The collar meets the boundary over the boundary of the surface. -/
theorem collar_mem_boundary_iff_surface (s : C.surface) (t : ℝ) :
    C.collar (s, t) ∈ boundary 3 X ↔ s ∈ boundary 2 C.surface := by
  obtain ⟨ψ, hψ⟩ := hS.exists_halfSpace_chart s
  rw [mem_boundary_iff_of_isOpenEmbedding C.isOpenEmbedding (s, t)]
  exact mem_boundary_prod_iff (k := 2) (m := 1) ⟨ψ, hψ⟩
    ⟨euclideanLine.symm.toOpenPartialHomeomorph, mem_univ t⟩

include hS in
/-- A point of the surface in the boundary of the manifold is in the boundary of the surface. -/
theorem mem_boundary_iff (s : C.surface) :
    (s : X) ∈ boundary 3 X ↔ s ∈ boundary 2 C.surface := by
  rw [← C.collar_mem_boundary_iff_surface hS s 0, C.collar_zero]

include hS in
/-- The two halves of the band about the rim in the boundary are flat sides at the rim. -/
theorem isFlatSideAt_halfBand {σ : ℝ} (hσ : σ ≠ 0) (s : C.surface)
    (hs : (s : X) ∈ boundary 3 X) :
    IsFlatSideAt 1 {y : boundary 3 X | ∃ h : (y : X) ∈ range C.collar, 0 ≤ σ * (C.coord ⟨y, h⟩).2}
      ⟨s, hs⟩ := by
  let g : boundary 2 C.surface × ℝ → boundary 3 X := fun r =>
    ⟨C.collar ((r.1 : C.surface), r.2), (C.collar_mem_boundary_iff_surface hS _ _).2 r.1.2⟩
  have hemb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.1
    (C.isOpenEmbedding.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
  have hg : IsOpenEmbedding g := by
    refine ⟨hemb, ?_⟩
    have : range g = Subtype.val ⁻¹' range C.collar := by
      ext y
      refine ⟨fun ⟨r, hr⟩ => ⟨_, congrArg Subtype.val hr⟩, fun ⟨⟨s', t⟩, h⟩ => ?_⟩
      exact ⟨(⟨s', (C.collar_mem_boundary_iff_surface hS s' t).1 (h ▸ y.2)⟩, t), Subtype.ext h⟩
    exact this ▸ C.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
  have hrim : s ∈ boundary 2 C.surface := (C.mem_boundary_iff hS s).1 hs
  have hg0 : g (⟨s, hrim⟩, 0) = ⟨s, hs⟩ := Subtype.ext (C.collar_zero s)
  rw [← hg0]
  refine .of_isOpenEmbedding hg ?_
  obtain ⟨ψ, hψ⟩ := exists_chart_boundary (n := 1) (⟨s, hrim⟩ : boundary 2 C.surface)
  refine ⟨ψ.prod (Homeomorph.mulLeft₀ σ hσ).toOpenPartialHomeomorph, ⟨hψ, trivial⟩, mul_zero σ, ?_⟩
  rintro ⟨r, t⟩ -
  show 0 ≤ σ * t ↔ ∃ h : C.collar ((r : C.surface), t) ∈ range C.collar,
    0 ≤ σ * (C.coord ⟨_, h⟩).2
  have hco : C.coord ⟨C.collar ((r : C.surface), t), mem_range_self _⟩ = ((r : C.surface), t) :=
    C.isOpenEmbedding.injective (C.collar_coord _)
  exact ⟨fun h => ⟨mem_range_self _, by rw [hco]; exact h⟩, fun ⟨_, h⟩ => by rwa [hco] at h⟩

end Canon.TwoSidedCut

namespace Manifold3.IsSplitting

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X']
  {q : X' → X} {A B : Set X'} {C : Canon.TwoSidedCut X}

section Cover

variable {W : Type} [TopologicalSpace W] [LocallyPathConnectedSpace W] {p : W → X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X)
  (hS : IsTopologicalManifold 2 C.surface)

omit [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X'] in
include hS in
/-- A closed region meets the lifted boundary in a flat side at the lifted rim. -/
theorem isFlatSideAt_region_boundary (v : Canon.Piece (p w₀) C.surfaceᶜ)
    (hne : ∀ e : Canon.Piece (p w₀) C.surface, C.minus e ≠ C.plus e) (z : ↥(p ⁻¹' boundary 3 X))
    (hzv : (z : W) ∈ C.region hp w₀ v) (hzS : p z ∈ C.surface) :
    IsFlatSideAt 1 (Subtype.val ⁻¹' C.region hp w₀ v) z := by
  set e := hp.pieceAt w₀ C.surface z hzS with he
  obtain ⟨σ, hσ, hside⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ y (hy : p y ∈ range C.collar),
      C.edgeOver hp w₀ y hy = e → (y ∈ C.region hp w₀ v ↔ 0 ≤ σ * C.height y hy) := by
    rcases hzv with ⟨h, -⟩ | ⟨_, hm | hp'⟩
    · exact absurd hzS h
    · rw [← he] at hm
      refine ⟨-1, by norm_num, fun y hy hye => ?_⟩
      have hpl : C.plus e ≠ v := fun h => hne e (hm.trans h.symm)
      rw [C.mem_region_iff_of_mem_slab hp w₀ hy hye]
      simp [hm, hpl]
    · rw [← he] at hp'
      refine ⟨1, one_ne_zero, fun y hy hye => ?_⟩
      have hmi : C.minus e ≠ v := fun h => hne e (h.trans hp'.symm)
      rw [C.mem_region_iff_of_mem_slab hp w₀ hy hye]
      simp [hp', hmi]
  let π : ↥(p ⁻¹' boundary 3 X) → ↥(boundary 3 X) := (boundary 3 X).restrictPreimage p
  obtain ⟨Φ, hzΦ, hΦ⟩ := (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph z
  obtain ⟨φ, hφ, h0, hP⟩ := C.isFlatSideAt_halfBand hS hσ ⟨p z, hzS⟩ z.2
  have hΦz : Φ z = ⟨p z, z.2⟩ := (congrFun hΦ z).symm
  have hflat : IsFlatSideAt 1
      (π ⁻¹' {y : boundary 3 X | ∃ h : (y : X) ∈ range C.collar,
        0 ≤ σ * (C.coord ⟨y, h⟩).2}) z := by
    refine ⟨Φ.trans φ, ⟨hzΦ, by
      show Φ z ∈ φ.source
      rw [hΦz]
      exact hφ⟩, ?_, fun y hy => ?_⟩
    · show (φ (Φ z)).2 = 0
      rw [hΦz]
      exact h0
    · exact (hP hy.2).trans (by rw [mem_preimage, show π y = Φ y from congrFun hΦ y]; rfl)
  refine hflat.of_eq_near ((C.isOpen_slab hp w₀ e).preimage continuous_subtype_val)
    ⟨C.surface_subset_range hzS, C.edgeOver_of_mem hp w₀ hzS⟩ fun y ⟨hy, hye⟩ => ?_
  exact ⟨fun ⟨_, h⟩ => (hside y hy hye).2 h, fun h => ⟨hy, (hside y hy hye).1 h⟩⟩

omit [PathConnectedSpace X] [LocallyPathConnectedSpace X] [CompactSpace X'] in
/-- The frontier of a closed region in the lifted boundary is over the surface. -/
theorem mem_surface_of_mem_frontier_region (v : Canon.Piece (p w₀) C.surfaceᶜ)
    {z : ↥(p ⁻¹' boundary 3 X)}
    (hz : z ∈ frontier (Subtype.val ⁻¹' C.region hp w₀ v : Set ↥(p ⁻¹' boundary 3 X))) :
    (z : W) ∈ C.region hp w₀ v ∧ p z ∈ C.surface := by
  have hzv : (z : W) ∈ C.region hp w₀ v :=
    ((C.isClosed_region hp w₀ v).preimage continuous_subtype_val).frontier_subset hz
  refine ⟨hzv, ?_⟩
  by_contra hzS
  rcases hzv with ⟨h', hv⟩ | ⟨h, -⟩
  · exact hz.2 (interior_maximal (preimage_mono subset_union_left)
      ((C.isOpen_pieceSet_compl hp w₀ v).preimage continuous_subtype_val) ⟨h', hv⟩)
  · exact hzS h

include hq hp w₀ hX' hX hS in
/-- Near each of its points the rest of the boundary is an open piece of a surface with boundary
on the two copies. -/
theorem exists_rim_chart (a : ↥(q ⁻¹' boundary 3 X)) :
    (∃ Φ : OpenPartialHomeomorph ↥(q ⁻¹' boundary 3 X) (EuclideanHalfSpace 2), a ∈ Φ.source) ∧
      (a ∈ boundary 2 ↥(q ⁻¹' boundary 3 X) ↔ (a : X') ∈ A ∪ B) := by
  have := hp.simplyConnectedSpace
  have hloc := exists_nhds_loops_null hX
  have hW := hX.toOther.of_isCoveringMap hp.isCoveringMap
  have := hW.t2Space
  have := hW.secondCountable
  obtain ⟨w, hw⟩ := hp.surjective (q a)
  let z : LiftedCut q p := ⟨(a.1, w), hw.symm⟩
  set v := hq.vertex hp w₀ hX' z
  let R := q ⁻¹' boundary 3 X
  let f : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) → X' := fun y => y.1.1.1
  have hf : IsLocalHomeomorph (R.restrictPreimage f) :=
    ((hq.isCoveringMap_vertex_preimage hp w₀ hX' v).restrictPreimage R).isLocalHomeomorph
  let N := p ⁻¹' boundary 3 X
  let P : Set ↥N := Subtype.val ⁻¹' C.region hp w₀ v
  let e := hq.regionHomeomorph hp w₀ hX' hloc v
  have hiff : ∀ y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}), y ∈ f ⁻¹' R ↔ p y.1.1.2 ∈ boundary 3 X :=
    fun y => by show q y.1.1.1 ∈ boundary 3 X ↔ _; rw [y.1.2]
  let κ : ↥(f ⁻¹' R) ≃ₜ ↥P :=
    { toFun := fun y => ⟨⟨(e y.1 : W), (hiff y.1).1 y.2⟩, (e y.1).2⟩
      invFun := fun n => ⟨e.symm ⟨n.1.1, n.2⟩, (hiff _).2 (by
        have h := congrArg Subtype.val (e.apply_symm_apply ⟨n.1.1, n.2⟩)
        rw [hq.regionHomeomorph_apply] at h
        exact h.symm ▸ n.1.2)⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
      right_inv := fun n => Subtype.ext (Subtype.ext
        (show (e (e.symm ⟨n.1.1, n.2⟩) : W) = n.1.1 by rw [e.apply_symm_apply]))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hN : ∀ n : ↥N, ∃ φ : OpenPartialHomeomorph ↥N (EuclideanSpace ℝ (Fin 2)), n ∈ φ.source :=
    fun n => by
      obtain ⟨Φ, hn, -⟩ :=
        (hp.isCoveringMap.restrictPreimage (boundary 3 X)).isLocalHomeomorph n
      obtain ⟨φ, hφ⟩ := exists_chart_boundary (n := 2) (Φ n)
      exact ⟨Φ.trans φ, hn, hφ⟩
  have hflat : ∀ n ∈ frontier P, IsFlatSideAt 1 P n := fun n hn =>
    isFlatSideAt_region_boundary hp w₀ hS v (C.minus_ne_plus_self hloc) n
      (mem_surface_of_mem_frontier_region hp w₀ v hn).1
      (mem_surface_of_mem_frontier_region hp w₀ v hn).2
  have hP2 : IsTopologicalManifold 2 P := isTopologicalManifold_of_flatSide hN hflat
  have hPb : boundary 2 P = Subtype.val ⁻¹' frontier P := boundary_of_flatSide hN hflat
  let y : ↥(f ⁻¹' R) := ⟨⟨z, rfl⟩, a.2⟩
  obtain ⟨Φ, hyΦ, hΦ⟩ := hf y
  have hΦy : Φ y = a := (congrFun hΦ y).symm
  obtain ⟨φ, hφ⟩ := hP2.exists_halfSpace_chart (κ y)
  refine ⟨⟨Φ.symm.trans (κ.toOpenPartialHomeomorph.trans φ),
    hΦy ▸ Φ.map_source hyΦ, mem_univ _, ?_⟩, ?_⟩
  · show κ (Φ.symm a) ∈ φ.source
    rwa [← hΦy, Φ.left_inv hyΦ]
  have h1 : a ∈ boundary 2 ↥R ↔ κ y ∈ boundary 2 ↥P := by
    rw [← mem_boundary_iff_of_isOpenEmbedding κ.symm.isOpenEmbedding (κ y)]
    rw [κ.symm_apply_apply, ← hΦy]
    have hs : IsOpenEmbedding (Φ.source.domRestrict Φ) := Φ.isOpenEmbedding_restrict
    rw [show Φ y = Φ.source.domRestrict Φ ⟨y, hyΦ⟩ from rfl,
      mem_boundary_iff_of_isOpenEmbedding hs,
      ← mem_boundary_iff_of_isOpenEmbedding Φ.open_source.isOpenEmbedding_subtypeVal]
  rw [h1, hPb]
  have hval : ((κ y : ↥N) : W) = w := rfl
  constructor
  · intro h
    have hS' := (mem_surface_of_mem_frontier_region hp w₀ v h).2
    rw [hval, hw] at hS'
    exact hq.preimage_eq.le hS'
  · intro h
    exact (isFlatSideAt_region_boundary hp w₀ hS v (C.minus_ne_plus_self hloc) _ (κ y).2
      (show p w ∈ C.surface from hw ▸ hq.preimage_eq.ge h)).mem_frontier

end Cover

/-- **The rest of the boundary is a surface.** -/
theorem isTopologicalManifold_rim (hq : IsSplitting q C.surface A B) [CompactSpace X]
    (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X)
    (hS : IsTopologicalManifold 2 C.surface) :
    IsTopologicalManifold 2 ↥(q ⁻¹' boundary 3 X) := by
  obtain ⟨W, _, p, hp⟩ := hX.toOther.exists_isUniversalCover
  have := hp.simplyConnectedSpace
  have := (hX.toOther.of_isCoveringMap hp.isCoveringMap).locallyPathConnectedSpace
  have := hX'.secondCountableTopology
  have := hX'.t2Space
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  exact isTopologicalManifold_of_forall_exists_chart fun a =>
    (hq.exists_rim_chart hp w₀ hX' hX hS a).1

/-- **Its boundary lies on the two copies.** -/
theorem boundary_rim (hq : IsSplitting q C.surface A B) [CompactSpace X]
    (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X)
    (hS : IsTopologicalManifold 2 C.surface) :
    boundary 2 ↥(q ⁻¹' boundary 3 X) = Subtype.val ⁻¹' (A ∪ B) := by
  obtain ⟨W, _, p, hp⟩ := hX.toOther.exists_isUniversalCover
  have := hp.simplyConnectedSpace
  have := (hX.toOther.of_isCoveringMap hp.isCoveringMap).locallyPathConnectedSpace
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  exact Set.ext fun a => (hq.exists_rim_chart hp w₀ hX' hX hS a).2

end Manifold3.IsSplitting

end
