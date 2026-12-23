/-
The lifted pieces of a cut are universal covers.
-/
import Canon.Bridge.Proofs.Surface.UniversalCoverExtensor
import Canon.Bridge.Proofs.Manifold3.Lifted.Pieces
import Canon.Lemmas.Manifold3.SurfaceSetting
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Sheets
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Topology.Retract

/-!
# The lifted pieces are universal covers

A piece over a π₁-injective surface with boundary on each component is a simply connected
surface with boundary, so maps into it extend from closed sets, and the universal cover retracts onto every
closed region of the tree.  Hence the lifted pieces of a manifold cut along such a surface are
simply connected: each is the universal cover of a component of the cut manifold, whose
fundamental group therefore injects.

## Main results

* `Canon.TwoSidedCut.tietzeExtension_pieceSet_of_boundary`
* `Manifold3.IsSplitting.simplyConnectedSpace_region`
* `Manifold3.IsSplitting.simplyConnectedSpace_vertex_preimage`
* `Manifold3.IsSplitting.isUniversalCover_vertex_preimage`
* `Manifold3.IsSplitting.exists_deck_of_fst_eq`: the stabiliser is transitive on fibres.
* `Manifold3.IsSplitting.injective_map`: the cut manifold is π₁-injective.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold
open scoped Manifold

universe u

namespace Canon.TwoSidedCut

variable {X : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace W] {p : W → X}
  (C : TwoSidedCut X) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

/-- A piece covers the surface. -/
theorem isCoveringMap_pieceSet [T2Space X] [LocallyConnectedSpace C.surface]
    (e : Piece (p w₀) C.surface) :
    IsCoveringMap fun z : hp.pieceSet w₀ e => (⟨p z, z.2.1⟩ : C.surface) := by
  have h := hp.isCoveringMap.restrictPreimage C.surface
  let K : Set ↥(p ⁻¹' C.surface) := Subtype.val ⁻¹' hp.pieceSet w₀ e
  have hKo : IsOpen K := by
    have : K = Subtype.val ⁻¹' C.slab hp w₀ e := by
      ext ⟨z, hz⟩
      exact ⟨fun ⟨_, he⟩ => ⟨C.surface_subset_range hz, (C.edgeOver_of_mem hp w₀ hz).trans he⟩,
        fun ⟨_, he⟩ => ⟨hz, (C.edgeOver_of_mem hp w₀ hz).symm.trans he⟩⟩
    rw [this]
    exact (C.isOpen_slab hp w₀ e).preimage continuous_subtype_val
  have hK : IsClopen K := ⟨(C.isClosed_pieceSet hp w₀ e).preimage continuous_subtype_val, hKo⟩
  let j : hp.pieceSet w₀ e ≃ₜ K :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (h.comp_subtypeVal_of_isClopen hK).comp_homeomorph j

/-- Maps into a piece over a π₁-injective surface with boundary on each component extend from
closed sets. -/
theorem tietzeExtension_pieceSet_of_boundary [T2Space X]
    (hS : IsTopologicalManifold 2 C.surface)
    (hb : ∀ s : C.surface, (connectedComponent s ∩ boundary 2 C.surface).Nonempty) (hinj : IsPi1Injective C.surface)
    (e : Piece (p w₀) C.surface) : TietzeExtension.{u} (hp.pieceSet w₀ e) := by
  have := hS.locallyPathConnectedSpace
  have := C.simplyConnectedSpace_pieceSet hp w₀ hinj e
  have hcov := C.isCoveringMap_pieceSet hp w₀ e
  have hV := hS.toOther.of_isCoveringMap hcov
  refine hV.tietzeExtension_of_simplyConnected (.inl ?_)
  obtain ⟨z₀, hz₀⟩ := (hp.isPathConnected_pieceSet w₀ e).nonempty
  obtain ⟨s, hs', hs⟩ := hb ⟨p z₀, hz₀.1⟩
  obtain ⟨γ, -⟩ := (isOpen_connectedComponent.isConnected_iff_isPathConnected.1
    isConnected_connectedComponent).joinedIn _ mem_connectedComponent s hs'
  let z := hcov.liftPath γ ⟨z₀, hz₀⟩ γ.source 1
  have hz : (⟨p z, z.2.1⟩ : C.surface) = s :=
    (congrFun (hcov.liftPath_lifts γ ⟨z₀, hz₀⟩ γ.source) 1).trans γ.target
  refine ⟨z, ?_⟩
  rw [← boundary_eq_other_of_other hV]
  obtain ⟨φ, hzφ, hφ⟩ := hcov.isLocalHomeomorph z
  obtain ⟨Φ, hΦ, h0⟩ := hs
  refine ⟨φ.trans Φ, ⟨hzφ, ?_⟩, ?_⟩
  · show φ z ∈ Φ.source
    rw [← hφ]
    change (⟨p z, z.2.1⟩ : C.surface) ∈ Φ.source
    rw [hz]
    exact hΦ
  · show (Φ (φ z)).1 0 = 0
    rw [← hφ]
    change (Φ (⟨p z, z.2.1⟩ : C.surface)).1 0 = 0
    rw [hz]
    exact h0

end Canon.TwoSidedCut

namespace Manifold3.IsSplitting

variable {X X' : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X)
  [LocallyPathConnectedSpace W] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hS : IsTopologicalManifold 2 C.surface)
  (hb : ∀ s : C.surface, (connectedComponent s ∩ boundary 2 C.surface).Nonempty) (hinj : Canon.IsPi1Injective C.surface)

include hX in
omit [LocallyPathConnectedSpace W] [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] in
/-- Small loops of a manifold are null-homotopic. -/
theorem exists_nhds_loops_null (x : X) :
    ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a) := by
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hX
  exact Canon.exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) x

include hX hS hb hinj

/-- **The closed region of a vertex is simply connected.** -/
theorem simplyConnectedSpace_region (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    SimplyConnectedSpace (C.region hp w₀ v) := by
  have := hp.simplyConnectedSpace
  have hW := hX.toOther.of_isCoveringMap hp.isCoveringMap
  have := hW.t2Space
  have := hW.secondCountable
  have := hW.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := C.exists_retraction_region hp w₀ (exists_nhds_loops_null hX) v
    fun e _ => C.tietzeExtension_pieceSet_of_boundary hp w₀ hS hb hinj e
  exact Canon.simplyConnectedSpace_of_retraction ⟨Subtype.val, continuous_subtype_val⟩ ρ
    fun z => hρ z z.2

variable [CompactSpace X']

/-- **A lifted piece of the cut manifold is simply connected.** -/
theorem simplyConnectedSpace_vertex_preimage (v : Canon.Piece (p w₀) C.surfaceᶜ) :
    SimplyConnectedSpace ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) := by
  have := simplyConnectedSpace_region hp w₀ hX hS hb hinj v
  let e := hq.regionHomeomorph hp w₀ hX' (exists_nhds_loops_null hX) v
  exact Canon.simplyConnectedSpace_of_retraction ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
    e.symm_apply_apply

omit hX hS hb hinj [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- Two points of one lifted piece over one point differ by a homeomorphism over the base that
keeps the piece. -/
theorem exists_deck_of_fst_eq {z z' : LiftedCut q p}
    (hv : hq.vertex hp w₀ hX' z' = hq.vertex hp w₀ hX' z) (h : z'.1.1 = z.1.1) :
    ∃ δ : Canon.deckTransformations p, δ • z.1.2 = z'.1.2 ∧
      hp.deckLoop w₀ δ • hq.vertex hp w₀ hX' z = hq.vertex hp w₀ hX' z := by
  have := hp.simplyConnectedSpace
  obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq hp.isCoveringMap
    (show p z'.1.2 = p z.1.2 by rw [← z'.2, ← z.2, h])
  exact ⟨δ, hδ, (hq.vertex_smul hp w₀ hX' δ h hδ.symm).symm.trans hv⟩

omit hX hS hb hinj [CompactSpace X'] [T2Space X] [PathConnectedSpace X]
  [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace W] in
include hq hp in
/-- A path of the cut space lifts to the lifted cut from any point over its source. -/
theorem exists_lift_path {z : LiftedCut q p} {x : X'} (γ : Path z.1.1 x) :
    ∃ (z' : LiftedCut q p) (Γ : Path z z'), z'.1.1 = x ∧ ∀ t, (Γ t).1.1 = γ t := by
  have hπ := hp.isCoveringMap.pullback_fst hq.continuous
  let Γ := hπ.liftPath γ z γ.source
  have hΓ : ∀ t, (Γ t).1.1 = γ t := congrFun (hπ.liftPath_lifts γ z γ.source)
  exact ⟨Γ 1, ⟨Γ, hπ.liftPath_zero γ z γ.source, rfl⟩, (hΓ 1).trans γ.target, hΓ⟩

/-- **A lifted piece is the universal cover of its component of the cut manifold.** -/
theorem isUniversalCover_vertex_preimage (z : LiftedCut q p) :
    ∃ π : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) → ↥(connectedComponent z.1.1),
      Canon.IsUniversalCover π ∧ ∀ y, (π y : X') = y.1.1.1 := by
  have := hX'.locallyPathConnectedSpace
  set v := hq.vertex hp w₀ hX' z
  have hmem : ∀ y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}), y.1.1.1 ∈ connectedComponent z.1.1 :=
    fun y => by
    have hc : Continuous fun u : LiftedCut q p => u.1.1 := by fun_prop
    refine hc.image_connectedComponent_subset z ⟨y.1, ?_, rfl⟩
    rw [hq.connectedComponent_eq hp w₀ hX' (exists_nhds_loops_null hX) z]
    exact y.2
  refine ⟨fun y => ⟨y.1.1.1, hmem y⟩, ⟨?_, fun x => ?_,
    hq.simplyConnectedSpace_vertex_preimage hp w₀ hX' hX hS hb hinj v⟩, fun _ => rfl⟩
  · let f := fun y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) => y.1.1.1
    let hu : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) ≃ₜ ↥(f ⁻¹' connectedComponent z.1.1) :=
      { toFun := fun y => ⟨y, hmem y⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have h := ((hq.isCoveringMap_vertex_preimage hp w₀ hX' v).restrictPreimage
      (connectedComponent z.1.1)).comp_homeomorph hu
    exact h
  · have hconn : IsPathConnected (connectedComponent z.1.1) :=
      isOpen_connectedComponent.isConnected_iff_isPathConnected.1 isConnected_connectedComponent
    obtain ⟨γ, -⟩ := hconn.joinedIn z.1.1 mem_connectedComponent x.1 x.2
    obtain ⟨z', Γ, hz', -⟩ := hq.exists_lift_path hp γ
    have hv : hq.vertex hp w₀ hX' z' = v := by
      have h := (hq.isLocallyConstant_vertex hp w₀ hX').apply_eq_of_isPreconnected
        (isPreconnected_range Γ.continuous) ⟨1, Γ.target⟩ ⟨0, Γ.source⟩
      exact h
    exact ⟨⟨z', hv⟩, Subtype.ext hz'⟩

include hq hp hX' in
/-- **The cut manifold is π₁-injective**: a loop that is null-homotopic after gluing is
null-homotopic. -/
theorem injective_map (x : X') :
    Function.Injective (FundamentalGroup.map (⟨q, hq.continuous⟩ : C(X', X)) x) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  have := hp.simplyConnectedSpace
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨w, hw⟩ := hp.surjective (q x)
  let z : LiftedCut q p := ⟨(x, w), hw.symm⟩
  obtain ⟨z', Γ, hz', hΓ⟩ := hq.exists_lift_path hp (z := z) γ
  have hsnd : Continuous fun u : LiftedCut q p => u.1.2 := by fun_prop
  have hend : z' = z := by
    refine Subtype.ext (Prod.ext hz' ?_)
    have hnull : (γ.map hq.continuous).Homotopic (Path.refl (q x)) :=
      Path.Homotopic.Quotient.eq.1 hg
    have h := hp.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel hnull w
      (by simp [hw]) (by simp [hw])
    have hΔ : p ∘ (Γ.map hsnd).toContinuousMap = (γ.map hq.continuous).toContinuousMap :=
      funext fun t => (Γ t).2.symm.trans (congrArg q (hΓ t))
    have hc : p ∘ (Path.refl w).toContinuousMap = (Path.refl (q x)).toContinuousMap :=
      funext fun _ => hw
    rw [← (hp.isCoveringMap.eq_liftPath_iff' (Γ := (Γ.map hsnd).toContinuousMap) _).2
      ⟨hΔ, (Γ.map hsnd).source⟩,
      ← (hp.isCoveringMap.eq_liftPath_iff' (Γ := (Path.refl w).toContinuousMap) _).2
      ⟨hc, (Path.refl w).source⟩] at h
    exact (Γ.map hsnd).target.symm.trans h
  subst hend
  have hv : ∀ t, Γ t ∈ hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z} := fun t =>
    (hq.isLocallyConstant_vertex hp w₀ hX').apply_eq_of_isPreconnected
      (isPreconnected_range Γ.continuous) ⟨t, rfl⟩ ⟨0, Γ.source⟩
  have := hq.simplyConnectedSpace_vertex_preimage hp w₀ hX' hX hS hb hinj
    (hq.vertex hp w₀ hX' z)
  let Γ' : Path (⟨z, rfl⟩ : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z})) ⟨z, rfl⟩ :=
    ⟨⟨fun t => ⟨Γ t, hv t⟩, Γ.continuous.subtype_mk _⟩, Subtype.ext Γ.source,
      Subtype.ext Γ.target⟩
  have h := (SimplyConnectedSpace.paths_homotopic Γ' (Path.refl _)).map
    ⟨fun y : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) => y.1.1.1, by fun_prop⟩
  refine Path.Homotopic.Quotient.eq.2 ?_
  obtain ⟨H⟩ := h
  refine ⟨H.cast ?_ ?_⟩ <;> ext t
  · exact hΓ t
  · rfl

end Manifold3.IsSplitting

end
