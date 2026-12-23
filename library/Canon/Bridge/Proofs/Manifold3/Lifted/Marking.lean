/-
Parts of the boundary seen from a lifted piece of a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Faces
import Canon.Bridge.Proofs.Manifold3.Lifted.Pieces

/-!
# Parts of the boundary in a lifted piece

Cutting along a surface puts both copies of the surface into the boundary.  So what the cut
manifold has outside a part `P` of the old boundary is, up to closure, what the manifold had
outside `P` together with the surface, and in a lifted piece it is read off in the closed region
of its vertex.  A component of a lifted part leaves one component in a region when it crosses each
lifted surface in a connected set, as a lifted side does, in one point at most.

## Main results

* `Manifold3.IsSplitting.closure_boundary_diff_preimage`: the patterned part of the cut manifold.
* `Manifold3.IsSplitting.connectedComponentIn_vertex_preimage`: components in a lifted piece.
* `Canon.TwoSidedCut.connectedComponentIn_inter_region`: the component left in a region.
* `Canon.TwoSidedCut.subsingleton_inter_pieceSet`: a lifted side crosses in one point.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology Filter TopManifold

universe u v

namespace Manifold3.IsSplitting

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {q : X' → X} {A B : Set X'}
  {S : Set X}

/-- A point of the cut manifold is in the boundary when it lies over the boundary or the
surface. -/
theorem mem_boundary_iff (hq : IsSplitting q S A B) {x' : X'} :
    x' ∈ boundary 3 X' ↔ q x' ∈ boundary 3 X ∪ S := by
  rw [hq.boundary_eq, union_assoc, ← hq.preimage_eq]
  rfl

variable [CompactSpace X'] [T2Space X]

/-- **Outside a part of the old boundary** the boundary of the cut manifold closes up to what lay
outside that part, and the two copies of the surface. -/
theorem closure_boundary_diff_preimage (hq : IsSplitting q S A B) (hS : IsClosed S) {P : Set X}
    (hP : P ⊆ boundary 3 X) (hdense : S ⊆ closure (S \ boundary 3 X)) :
    closure (boundary 3 X' \ q ⁻¹' P) = q ⁻¹' (closure (boundary 3 X \ P) ∪ S) := by
  refine Subset.antisymm (closure_minimal ?_ ((isClosed_closure.union hS).preimage hq.continuous))
    fun x' hx' => ?_
  · rintro u ⟨hu, huP⟩
    exact (hq.mem_boundary_iff.1 hu).imp (fun h => subset_closure ⟨h, huP⟩) id
  by_cases hxS : q x' ∈ S
  · have hcopy : ∀ {A' : Set X'}, IsClosed A' → InjOn q A' → q '' A' = S → x' ∈ A' →
        x' ∈ closure (boundary 3 X' \ q ⁻¹' P) := fun {A'} hA hinj him hx => by
      let K := closure (A' ∩ q ⁻¹' (S \ boundary 3 X))
      have hK : IsClosed (q '' K) := (isClosed_closure.isCompact.image hq.continuous).isClosed
      have hKS : S \ boundary 3 X ⊆ q '' K := fun s hs => by
        obtain ⟨a, ha, rfl⟩ := him.ge hs.1
        exact ⟨a, subset_closure ⟨ha, hs⟩, rfl⟩
      obtain ⟨a, ha, hax⟩ := closure_minimal hKS hK (hdense hxS)
      have haA : a ∈ A' := closure_minimal inter_subset_left hA ha
      rw [← hinj haA hx hax]
      refine closure_mono ?_ ha
      rintro u ⟨-, huS, hub⟩
      exact ⟨hq.mem_boundary_iff.2 (.inr huS), fun h => hub (hP h)⟩
    rcases hq.preimage_eq.le hxS with h | h
    · exact hcopy hq.isClosed_left hq.injOn_left hq.image_left h
    · exact hcopy hq.isClosed_right hq.injOn_right hq.image_right h
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    have hcl : IsClosed (q '' (interior N)ᶜ) :=
      (isOpen_interior.isClosed_compl.isCompact.image hq.continuous).isClosed
    have hxN : q x' ∈ (q '' (interior N)ᶜ)ᶜ := by
      rintro ⟨u, hu, hux⟩
      refine hu ?_
      rw [hq.injOn_compl (show q u ∈ Sᶜ by rw [hux]; exact hxS) hxS hux]
      exact mem_interior_iff_mem_nhds.2 hN
    obtain ⟨y, hy, hyb, hyP⟩ := mem_closure_iff.1 (hx'.resolve_right hxS) _ hcl.isOpen_compl hxN
    obtain ⟨u, rfl⟩ := hq.surjective y
    exact ⟨u, interior_subset (by_contra fun h => hy ⟨u, h, rfl⟩),
      hq.mem_boundary_iff.2 (.inl hyb), hyP⟩

end Manifold3.IsSplitting

namespace Manifold3.IsSplitting

variable {X X' : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X') [LocallyPathConnectedSpace W] [T2Space X] [CompactSpace X']
  [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **Components in a lifted piece** are read off in the closed region of its vertex. -/
theorem connectedComponentIn_vertex_preimage (v : Canon.Piece (p w₀) C.surfaceᶜ) (P : Set W)
    {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v})} (hy : y.1.1.2 ∈ P) :
    connectedComponentIn {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | u.1.1.2 ∈ P} y =
      {u | u.1.1.2 ∈ connectedComponentIn (P ∩ C.region hp w₀ v) y.1.1.2} := by
  let e := hq.regionHomeomorph hp w₀ hX' hloc v
  have himg : e '' {u | u.1.1.2 ∈ P} = Subtype.val ⁻¹' P := by
    ext z
    refine ⟨?_, fun hz => ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · show (e.symm z).1.1.2 ∈ P
      rw [show (e.symm z).1.1.2 = z.1 from congrArg Subtype.val (e.apply_symm_apply z)]
      exact hz
  have hcomp : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' P) (e y) =
      connectedComponentIn (P ∩ C.region hp w₀ v) y.1.1.2 := by
    refine Subset.antisymm ?_ ?_
    · refine (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset
        (show e y ∈ Subtype.val ⁻¹' P from hy)).trans ?_
      rw [Subtype.image_preimage_coe, inter_comm]
      rfl
    · have h : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn (P ∩ C.region hp w₀ v) y.1.1.2 :
          Set (C.region hp w₀ v)) = connectedComponentIn (P ∩ C.region hp w₀ v) y.1.1.2 := by
        rw [Subtype.image_preimage_coe, inter_eq_right]
        exact (connectedComponentIn_subset _ _).trans inter_subset_right
      rw [← h]
      refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
        (show e y ∈ Subtype.val ⁻¹' connectedComponentIn (P ∩ C.region hp w₀ v) y.1.1.2 from
          mem_connectedComponentIn (F := P ∩ C.region hp w₀ v) ⟨hy, (e y).2⟩)
        fun z hz => (connectedComponentIn_subset _ _ hz).1)
      rw [← IsInducing.subtypeVal.isPreconnected_image, h]
      exact isPreconnected_connectedComponentIn
  ext u
  rw [mem_ofPred_eq, ← hcomp, ← himg, ← e.image_connectedComponentIn
    (show y ∈ {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | u.1.1.2 ∈ P} from hy), image_image]
  refine ⟨fun h => ⟨u, h, rfl⟩, ?_⟩
  rintro ⟨u', h, hu'⟩
  rwa [← e.injective (Subtype.ext hu')]

end Manifold3.IsSplitting

namespace Canon.TwoSidedCut

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]

/-- **A component crossing each lifted piece in a connected set leaves one component in each
region.** -/
theorem connectedComponentIn_inter_region [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    {P : Set W} {w : W} {v : Piece (p w₀) C.surfaceᶜ} (hw : w ∈ P ∩ C.region hp w₀ v)
    (hcut : ∀ e : Piece (p w₀) C.surface,
      IsPreconnected (connectedComponentIn P w ∩ hp.pieceSet w₀ e)) :
    connectedComponentIn (P ∩ C.region hp w₀ v) w =
      connectedComponentIn P w ∩ C.region hp w₀ v := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_mono w inter_subset_left)
    ((connectedComponentIn_subset _ _).trans inter_subset_right)) ?_
  exact (C.isPreconnected_inter_region hp w₀ hloc isPreconnected_connectedComponentIn hcut v
    ).subset_connectedComponentIn ⟨mem_connectedComponentIn hw.1, hw.2⟩
      fun z hz => ⟨connectedComponentIn_subset _ _ hz.1, hz.2⟩

/-- A piece over the set is a component of what lies over it. -/
theorem connectedComponentIn_preimage_surface {z : W} (hz : p z ∈ C.surface) :
    connectedComponentIn (p ⁻¹' C.surface) z =
      hp.pieceSet w₀ (hp.pieceAt w₀ C.surface z hz) := by
  refine Subset.antisymm ?_ ((hp.isPathConnected_pieceSet w₀ _).isConnected.isPreconnected
    |>.subset_connectedComponentIn ⟨hz, rfl⟩ fun y hy => hy.1)
  exact C.subset_pieceSet_of_isPreconnected hp w₀ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn hz, hz, rfl⟩

/-- **A lifted side crosses a lifted surface in one point at most**, when the surface meets each
lifted cusp in at most one arc and each arc that meets sides meets two of them once each. -/
theorem subsingleton_inter_pieceSet {K D : Set M} (hDK : D ⊆ K)
    (honce : ∀ u v : W, IsPreconnected
      (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v))
    (hspan : ∀ w ∈ p ⁻¹' (C.surface ∩ K),
      Disjoint (connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w) (p ⁻¹' D) ∨
        ∃ a b, connectedComponentIn (p ⁻¹' (C.surface ∩ K)) w ∩ p ⁻¹' D = {a, b} ∧
          connectedComponentIn (p ⁻¹' D) a ≠ connectedComponentIn (p ⁻¹' D) b)
    (u : W) (e : Piece (p w₀) C.surface) :
    (connectedComponentIn (p ⁻¹' D) u ∩ hp.pieceSet w₀ e).Subsingleton := by
  rintro z ⟨hzU, hz, hze⟩ z' ⟨hz'U, hz', hz'e⟩
  have hzD := connectedComponentIn_subset _ _ hzU
  have hz'D := connectedComponentIn_subset _ _ hz'U
  -- both points are on one arc
  have harc : z' ∈ connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z := by
    have hsub : connectedComponentIn (p ⁻¹' C.surface) z ∩ connectedComponentIn (p ⁻¹' K) z ⊆
        connectedComponentIn (p ⁻¹' (C.surface ∩ K)) z :=
      (honce z z).subset_connectedComponentIn
        ⟨mem_connectedComponentIn (F := p ⁻¹' C.surface) hz,
          mem_connectedComponentIn (F := p ⁻¹' K) (hDK hzD)⟩
        fun y hy => ⟨connectedComponentIn_subset (p ⁻¹' C.surface) z hy.1,
          connectedComponentIn_subset (p ⁻¹' K) z hy.2⟩
    refine hsub ⟨?_, ?_⟩
    · rw [C.connectedComponentIn_preimage_surface hp w₀ hz, hze]
      exact ⟨hz', hz'e⟩
    · refine connectedComponentIn_mono z (preimage_mono hDK) ?_
      rwa [← connectedComponentIn_eq hzU]
  rcases hspan z ⟨hz, hDK hzD⟩ with h | ⟨a, b, hab, hne⟩
  · exact absurd hzD (h.notMem_of_mem_left (mem_connectedComponentIn (F := p ⁻¹' (C.surface ∩ K))
      ⟨hz, hDK hzD⟩))
  have hmem : ∀ y ∈ ({a, b} : Set W), y ∈ connectedComponentIn (p ⁻¹' D) u →
      connectedComponentIn (p ⁻¹' D) y = connectedComponentIn (p ⁻¹' D) u :=
    fun y _ hy => (connectedComponentIn_eq hy).symm
  have h1 : z ∈ ({a, b} : Set W) := hab.le ⟨mem_connectedComponentIn ⟨hz, hDK hzD⟩, hzD⟩
  have h2 : z' ∈ ({a, b} : Set W) := hab.le ⟨harc, hz'D⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    first | rfl | exact absurd ((hmem _ (by simp) (by assumption)).trans
      (hmem _ (by simp) (by assumption)).symm) hne

end Canon.TwoSidedCut

end
