/-
The components of a surface that is changed near a node.
-/
import Canon.Lemmas.BareCurves.CurveValue

/-!
# Components under a change of the surface

Near a node the domain of a curve changes: a band joins two points of the boundary, or a hole opens.
The components that are not met by the change and have no boundary stay the same, and all others
have boundary afterwards.

## Main definitions and results

* `BareCurves.IsChange`: a change of the surface in a part `N`.
* `BareCurves.closedPart N`, `BareCurves.closedComponents N`: the components without boundary that
  do not meet `N`.
* `BareCurves.IsChange.compl_openPart`, `BareCurves.IsChange.openPart_eq`: the components after the
  change.
* `BareCurves.IsChange.finprod_eq`: products over the components without boundary.
-/

open Filter Manifold Set Topology

noncomputable section

namespace BareCurves

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']

/-- The map `φ` makes the surface `S'` of the surface `S` **by a change in the part `N`**: it is
defined off the part `D`, and what is left of `N` goes to components with boundary. -/
structure IsChange (D N : Set S) (φ : S → S') : Prop where
  isOpen_removed : IsOpen D
  isOpen : IsOpen N
  closure_subset : closure D ⊆ N
  continuousOn : ContinuousOn φ Dᶜ
  surjOn : SurjOn φ Dᶜ univ
  mem_openPart : ∀ p ∈ N \ D, φ p ∈ openPart S'
  mem_boundary_iff : ∀ p ∉ N, φ p ∈ (𝓡∂ 2).boundary S' ↔ p ∈ (𝓡∂ 2).boundary S
  eq_of_eq : ∀ p ∉ N, ∀ q ∉ D, φ p = φ q → p = q

/-- The union of the components without boundary that do not meet `N`. -/
def closedPart (N : Set S) : Set S :=
  {p | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S ∪ N)}

/-- The components without boundary that do not meet `N`. -/
def closedComponents (N : Set S) : Set (ConnectedComponents S) :=
  {c | Quotient.out c ∈ closedPart N}

/-- The components in the closed part. -/
theorem connectedComponent_subset_closedPart {N : Set S} {p : S} (hp : p ∈ closedPart N) :
    connectedComponent p ⊆ closedPart N := fun q hq => by
  rw [closedPart, mem_ofPred, ← connectedComponent_eq hq]
  exact hp

/-- The other components. -/
theorem connectedComponent_subset_compl_closedPart {N : Set S} {p : S} (hp : p ∉ closedPart N) :
    connectedComponent p ⊆ (closedPart N)ᶜ := fun q hq h => hp <| by
  rw [closedPart, mem_ofPred, ← connectedComponent_eq hq] at h
  exact h

/-- The closed part is open and closed. -/
theorem isClopen_closedPart (N : Set S) : IsClopen (closedPart N) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_),
    isOpen_iff_mem_nhds.2 fun p hp => ?_⟩
  · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (connectedComponent_subset_compl_closedPart hp)
  · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      (connectedComponent_subset_closedPart hp)

/-- The closed part does not meet the boundary. -/
theorem disjoint_closedPart (N : Set S) :
    Disjoint (closedPart N) ((𝓡∂ 2).boundary S ∪ N) :=
  disjoint_left.2 fun _ hp h => disjoint_left.1 hp mem_connectedComponent h

/-- The closed part has no boundary. -/
theorem notMem_openPart {N : Set S} {p : S} (hp : p ∈ closedPart N) : p ∉ openPart S :=
  fun ⟨_, hq, hq'⟩ => disjoint_left.1 hp hq (.inl hq')

/-- An oriented diffeomorphism changes nothing. -/
theorem IsOrientedDiffeo.isChange [BorderedRiemannSurface S] [BorderedRiemannSurface S']
    {e : S → S'} (he : IsOrientedDiffeo e) : IsChange ∅ ∅ e := by
  obtain ⟨⟨Φ, rfl⟩, -⟩ := he
  exact ⟨isOpen_empty, isOpen_empty, by simp, Φ.continuous.continuousOn,
    fun y _ => ⟨Φ.symm y, by simp, by simp⟩, by simp,
    fun p _ => Set.ext_iff.1 (Φ.preimage_boundary (by simp)) p, fun p _ q _ h => Φ.injective h⟩

namespace IsChange

variable {D N : Set S} {φ : S → S'} (h : IsChange D N φ)

include h

/-- The surface is removed in `N` only. -/
theorem subset : D ⊆ N := subset_closure.trans h.closure_subset

variable [CompactSpace S] [T2Space S']

/-- The image of an open and closed part that does not meet `N` is open and closed. -/
theorem isClopen_image {K : Set S} (hK : IsClopen K) (hKN : Disjoint K N) : IsClopen (φ '' K) := by
  have hKD : K ⊆ Dᶜ := fun p hp hp' => disjoint_left.1 hKN hp (h.subset hp')
  refine ⟨(hK.isClosed.isCompact.image_of_continuousOn (h.continuousOn.mono hKD)).isClosed, ?_⟩
  have h1 : (φ '' K)ᶜ = φ '' (Dᶜ \ K) := by
    ext y
    constructor
    · intro hy
      obtain ⟨p, hp, rfl⟩ := h.surjOn (mem_univ y)
      exact ⟨p, ⟨hp, fun hpK => hy ⟨p, hpK, rfl⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hpK⟩, rfl⟩ ⟨q, hq, hqp⟩
      exact hpK (h.eq_of_eq q (disjoint_left.1 hKN hq) p hp hqp ▸ hq)
  rw [← isClosed_compl_iff, h1]
  exact ((h.isOpen_removed.isClosed_compl.sdiff hK.isOpen).isCompact.image_of_continuousOn
    (h.continuousOn.mono sdiff_subset)).isClosed

/-- The components without boundary stay components. -/
theorem image_connectedComponent {p : S} (hp : p ∈ closedPart N) :
    φ '' connectedComponent p = connectedComponent (φ p) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have hN : Disjoint (connectedComponent p) N := hp.mono_right subset_union_right
  refine Subset.antisymm ?_ ((h.isClopen_image ⟨isClosed_connectedComponent,
    isOpen_connectedComponent⟩ hN).connectedComponent_subset ⟨p, mem_connectedComponent, rfl⟩)
  exact (isPreconnected_connectedComponent.image φ (h.continuousOn.mono fun q hq hq' =>
    disjoint_left.1 hN hq (h.subset hq'))).subset_connectedComponent
      ⟨p, mem_connectedComponent, rfl⟩

/-- The components without boundary get no boundary. -/
theorem notMem_openPart {p : S} (hp : p ∈ closedPart N) : φ p ∉ openPart S' := by
  rintro ⟨y, hy, hy'⟩
  rw [← h.image_connectedComponent hp] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  exact disjoint_left.1 hp hq (.inl ((h.mem_boundary_iff q fun hqN =>
    disjoint_left.1 hp hq (.inr hqN)).1 hy'))

/-- The components without boundary correspond. -/
theorem compl_openPart : (openPart S')ᶜ = φ '' closedPart N := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S'
  refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 fun p hp => h.notMem_openPart hp)
  set V : Set S := {p | p ∉ N ∧ φ p ∈ connectedComponent y} with hV
  have hVD : ∀ q ∉ D, φ q ∈ connectedComponent y → q ∈ V := fun q hq hqy =>
    ⟨fun hqN => hy <| by
      obtain ⟨z, hz, hz'⟩ := h.mem_openPart q ⟨hqN, hq⟩
      exact ⟨z, connectedComponent_eq hqy ▸ hz, hz'⟩, hqy⟩
  have hVc : IsClopen V := by
    constructor
    · exact (h.continuousOn.mono (compl_subset_compl.2 h.subset)).preimage_isClosed_of_isClosed
        h.isOpen.isClosed_compl isClosed_connectedComponent
    · refine isOpen_iff_mem_nhds.2 fun p hp => ?_
      have h1 : Dᶜ ∈ 𝓝 p := mem_of_superset
        (isClosed_closure.isOpen_compl.mem_nhds fun hpD => hp.1 (h.closure_subset hpD))
        (compl_subset_compl.2 subset_closure)
      filter_upwards [h1, (h.continuousOn.continuousAt h1).preimage_mem_nhds
        (isOpen_connectedComponent.mem_nhds hp.2)] with q hq hq' using hVD q hq hq'
  obtain ⟨p, hp, rfl⟩ := h.surjOn (mem_univ y)
  refine ⟨p, disjoint_left.2 fun q hq hq' => ?_, rfl⟩
  have hqV := hVc.connectedComponent_subset (hVD p hp mem_connectedComponent) hq
  rcases hq' with hq' | hq'
  · exact hy ⟨φ q, hqV.2, (h.mem_boundary_iff q hqV.1).2 hq'⟩
  · exact hqV.1 hq'

/-- The rest makes the components with boundary. -/
theorem openPart_eq : openPart S' = φ '' ((closedPart N)ᶜ \ D) := by
  rw [← compl_compl (openPart S'), h.compl_openPart]
  ext y
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ := h.surjOn (mem_univ y)
    exact ⟨p, ⟨fun hpN => hy ⟨p, hpN, rfl⟩, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpD⟩, rfl⟩ ⟨q, hq, hqp⟩
    exact hp (h.eq_of_eq q (fun hqN => disjoint_left.1 (disjoint_closedPart N) hq (.inr hqN)) p hpD
      hqp ▸ hq)

/-- A product over the components, in which the components with boundary do not count. -/
theorem finprod_eq {R : Type*} [CommMonoid R] {f : S' → R}
    (hf : ∀ y, ∀ z ∈ connectedComponent y, f z = f y) (hf1 : ∀ y ∈ openPart S', f y = 1) :
    ∏ᶠ c : ConnectedComponents S', f (Quotient.out c) =
      ∏ᶠ c ∈ closedComponents N, f (φ (Quotient.out c)) := by
  have hout {T : Type} [TopologicalSpace T] (c : ConnectedComponents T) :
      ConnectedComponents.mk (Quotient.out c) = c := Quotient.out_eq c
  have hmk (y : S') : Quotient.out (ConnectedComponents.mk y) ∈ connectedComponent y :=
    ConnectedComponents.coe_eq_coe'.1 (hout _)
  have h1 : ∏ᶠ c : ConnectedComponents S', f (Quotient.out c) =
      ∏ᶠ c ∈ {c : ConnectedComponents S' | Quotient.out c ∉ openPart S'}, f (Quotient.out c) := by
    rw [← finprod_mem_univ]
    refine finprod_mem_inter_mulSupport_eq _ _ _ (Set.ext fun c => ?_)
    exact ⟨fun hc => ⟨fun h => hc.2 (hf1 _ h), hc.2⟩, fun hc => ⟨trivial, hc.2⟩⟩
  rw [h1]
  refine (finprod_mem_eq_of_bijOn (fun c => ConnectedComponents.mk (φ (Quotient.out c)))
    ⟨fun c hc => ?_, fun c hc c' hc' hcc => ?_, fun c hc => ?_⟩
      fun c hc => (hf _ _ (hmk _)).symm).symm
  · rintro ⟨z, hz, hz'⟩
    exact h.notMem_openPart hc ⟨z, connectedComponent_eq (hmk _) ▸ hz, hz'⟩
  · have h2 := ConnectedComponents.coe_eq_coe'.1 hcc
    rw [← h.image_connectedComponent hc'] at h2
    obtain ⟨q, hq, hqc⟩ := h2
    have h3 := h.eq_of_eq q (fun hqN => disjoint_left.1 hc' hq (.inr hqN)) _ (fun hD =>
      disjoint_left.1 hc mem_connectedComponent (.inr (h.subset hD))) hqc
    exact (hout c).symm.trans ((ConnectedComponents.coe_eq_coe'.2 (h3 ▸ hq)).trans (hout c'))
  · obtain ⟨p, hp, hpc⟩ := h.compl_openPart.subset hc
    have h2 : Quotient.out (ConnectedComponents.mk p) ∈ connectedComponent p :=
      ConnectedComponents.coe_eq_coe'.1 (hout _)
    have h3 : φ (Quotient.out (ConnectedComponents.mk p)) ∈
        connectedComponent (Quotient.out c) := by
      rw [← hpc, ← h.image_connectedComponent hp]
      exact ⟨_, h2, rfl⟩
    exact ⟨ConnectedComponents.mk p, connectedComponent_subset_closedPart hp h2,
      (ConnectedComponents.coe_eq_coe'.2 h3).trans (hout c)⟩

end IsChange

end BareCurves
