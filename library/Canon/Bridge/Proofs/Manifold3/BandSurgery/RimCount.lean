/-
The parity of the number of rim circles under surgery along a band.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Euler
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Compression

/-!
# The rim circles after surgery along a band

A surface in an oriented manifold is orientable, so its Euler characteristic has the parity of
its number of rim circles. Surgery along a band lowers the first by one: it cannot keep the
second.

## Main results

* `Canon.nonempty_connectedComponents_equiv_of_swap`
* `Canon.SurgeryBand.isEmpty_rimComponents_equiv`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The map to the components of a union that puts a connected closed part to one point. -/
private theorem exists_swapMap {W : Type*} [TopologicalSpace W] {Q R C : Set W} (hQ : IsClosed Q)
    (hR : IsClosed R) (hQR : Disjoint Q R) {c₀ : W} (hc₀ : c₀ ∈ C) :
    ∃ φ : C(↥(Q ∪ R), ConnectedComponents ↥(Q ∪ C)),
      (∀ x : ↥(Q ∪ R), (hx : (x : W) ∈ Q) → φ x = ConnectedComponents.mk ⟨x, .inl hx⟩) ∧
      ∀ x : ↥(Q ∪ R), (x : W) ∈ R → φ x = ConnectedComponents.mk ⟨c₀, .inr hc₀⟩ := by
  classical
  let φ : ↥(Q ∪ R) → ConnectedComponents ↥(Q ∪ C) := fun x =>
    if hx : (x : W) ∈ Q then ConnectedComponents.mk ⟨x, .inl hx⟩
    else ConnectedComponents.mk ⟨c₀, .inr hc₀⟩
  have hφQ : ∀ x : ↥(Q ∪ R), (hx : (x : W) ∈ Q) → φ x = ConnectedComponents.mk ⟨x, .inl hx⟩ :=
    fun x hx => dif_pos hx
  have hφR : ∀ x : ↥(Q ∪ R), (x : W) ∈ R → φ x = ConnectedComponents.mk ⟨c₀, .inr hc₀⟩ :=
    fun x hx => dif_neg (disjoint_right.1 hQR hx)
  refine ⟨⟨φ, ?_⟩, hφQ, hφR⟩
  rw [← continuousOn_univ, show (univ : Set ↥(Q ∪ R)) = Subtype.val ⁻¹' Q ∪ Subtype.val ⁻¹' R from
    (eq_univ_of_forall fun x => x.2).symm]
  refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hφR)
    (hQ.preimage continuous_subtype_val) (hR.preimage continuous_subtype_val)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (ConnectedComponents.continuous_coe.comp
    (show Continuous fun x : (Subtype.val ⁻¹' Q : Set ↥(Q ∪ R)) =>
      (⟨x.1.1, .inl x.2⟩ : ↥(Q ∪ C)) by fun_prop)).congr fun x => (hφQ x.1 x.2).symm

/-- Changing one connected closed part for another keeps the set of components. -/
theorem nonempty_connectedComponents_equiv_of_swap {W : Type*} [TopologicalSpace W]
    {Q R C : Set W} (hQ : IsClosed Q) (hR : IsClosed R) (hC : IsClosed C) (hQR : Disjoint Q R)
    (hQC : Disjoint Q C) (hRc : IsConnected R) (hCc : IsConnected C) :
    Nonempty (ConnectedComponents ↥(Q ∪ R) ≃ ConnectedComponents ↥(Q ∪ C)) := by
  obtain ⟨r₀, hr₀⟩ := hRc.nonempty
  obtain ⟨c₀, hc₀⟩ := hCc.nonempty
  obtain ⟨φ, hφQ, hφR⟩ := exists_swapMap hQ hR hQR hc₀
  obtain ⟨ψ, hψQ, hψC⟩ := exists_swapMap hQ hC hQC hr₀
  let Φ := φ.continuous.connectedComponentsLift
  let Ψ := ψ.continuous.connectedComponentsLift
  have hmk : ∀ {A : Set W} {B : Set W}, IsPreconnected B → ∀ (x y : ↥(A ∪ B)),
      (x : W) ∈ B → (y : W) ∈ B → ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro A B hB x y hx hy
    refine ConnectedComponents.coe_eq_coe'.2 ?_
    have hpre : IsPreconnected (Subtype.val ⁻¹' B : Set ↥(A ∪ B)) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 subset_union_right])
    exact hpre.subset_connectedComponent hy hx
  refine ⟨⟨Φ, Ψ, fun q => ?_, fun q => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    show Ψ (φ x) = _
    rcases x.2 with hx | hx
    · rw [hφQ x hx]
      exact hψQ _ hx
    · rw [hφR x hx]
      refine (hψC _ hc₀).trans ?_
      exact hmk hRc.isPreconnected _ _ hr₀ hx
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    show Φ (ψ x) = _
    rcases x.2 with hx | hx
    · rw [hψQ x hx]
      exact hφQ _ hx
    · rw [hψC x hx]
      refine (hφR _ hr₀).trans ?_
      exact hmk hCc.isPreconnected _ _ hc₀ hx

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A connected surface with rim has a number of rim circles of the parity of its Euler
characteristic. -/
theorem IsSmoothTwoSidedSurface.exists_rimComponents_equiv (o : Manifold.Orientation (𝓡∂ 3) M)
    (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (hb : (S ∩ manifoldBoundary 3 M).Nonempty) :
    ∃ g b : ℕ, HasEulerChar S (surfaceEulerChar g b) ∧
      Nonempty (ConnectedComponents (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) ≃ Fin b) := by
  obtain ⟨g₁, n₁, htype⟩ := hS.exists_isOfType o hc
  have := htype.compactSpace
  have := htype.connectedSpace
  obtain ⟨x, hx, hxb⟩ := hb
  obtain ⟨g, b, ht, -, -⟩ := htype.isOrientableManifold_other.exists_isSurfaceOfType (⟨x, hx⟩ : S)
  obtain ⟨σ⟩ := ht.boundaryComponents
  have hb' : 0 < b :=
    Fin.pos (σ (ConnectedComponents.mk ⟨⟨x, hx⟩, (hS.mem_boundary_iff _).2 hxb⟩))
  let φ : manifoldBoundary 2 S ≃ₜ (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) :=
    { toFun := fun w => ⟨⟨w.1.1, (hS.mem_boundary_iff _).1 w.2⟩, w.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, (hS.mem_boundary_iff _).2 p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨g, b, ht.hasEulerChar hb', ⟨Equiv.trans ?_ σ⟩⟩
  exact
    { toFun := φ.symm.continuous.connectedComponentsMap
      invFun := φ.continuous.connectedComponentsMap
      left_inv := fun q => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
        exact congrArg ConnectedComponents.mk (φ.apply_symm_apply y)
      right_inv := fun q => by
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
        exact congrArg ConnectedComponents.mk (φ.symm_apply_apply y) }

/-- Surgery along a band changes the number of rim circles. -/
theorem SurgeryBand.isEmpty_rimComponents_equiv (B : SurgeryBand S)
    (o : Manifold.Orientation (𝓡∂ 3) M) (hS : IsSmoothTwoSidedSurface S) (hc : IsConnected S)
    (hb : (S ∩ manifoldBoundary 3 M).Nonempty)
    (hb' : (B.surface ∩ manifoldBoundary 3 M).Nonempty) :
    IsEmpty (ConnectedComponents (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) ≃
      ConnectedComponents (Subtype.val ⁻¹' B.surface : Set (manifoldBoundary 3 M))) := by
  refine ⟨fun E => ?_⟩
  obtain ⟨g, b, hχ, ⟨e⟩⟩ := hS.exists_rimComponents_equiv o hc hb
  obtain ⟨g', b', hχ', ⟨e'⟩⟩ := (B.isSmoothTwoSidedSurface_surface hS.1).exists_rimComponents_equiv
    o (B.isConnected_surface hS.1 hc) hb'
  obtain rfl : b = b' := Fin.equiv_iff_eq.1 ⟨(e.symm.trans E).trans e'⟩
  have := hχ'.unique (B.hasEulerChar_surface hχ)
  simp only [surfaceEulerChar] at this
  omega

end Canon

end
