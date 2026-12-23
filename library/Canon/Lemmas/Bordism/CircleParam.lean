import Canon.Bordism.Circle
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Parametrisations of the components of a closed oriented one-dimensional manifold

Every connected component of a closed oriented manifold `M` of dimension one is a circle.  A
parametrisation of the component `c` is an injective local diffeomorphism from the circle onto
`c` which preserves the orientations.  Parametrisations exist, and any two parametrisations of
one component differ by an orientation-preserving diffeomorphism of the circle, which has degree
one; so the degree of `u ∘ φ`, for a continuous map `u` from `M` to the circle, does not depend
on the parametrisation `φ` of the component.

## Main definitions and results

* `BordismB.ClosedOrientedManifold.IsParam M c φ`: the map `φ` parametrises the component `c`.
* `BordismB.ClosedOrientedManifold.exists_isParam`: every component has a parametrisation.
* `BordismB.ClosedOrientedManifold.IsParam.degree_eq`: the degree of a circle-valued map along a
  component does not depend on the parametrisation.
* `BordismB.ClosedOrientedManifold.isParam_circle`, `IsParam.inl`, `IsParam.inr`,
  `IsParam.comp_diffeomorph`: the identity of the circle, disjoint unions and transport along
  orientation-preserving diffeomorphisms.
-/

open scoped Manifold ContDiff

noncomputable section

/-- The connected component of the image of a point under the left inclusion into a disjoint
union is the image of the connected component of the point. -/
theorem connectedComponent_inl_eq_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) :
    connectedComponent (Sum.inl x : X ⊕ Y) = Sum.inl '' connectedComponent x := by
  apply Set.Subset.antisymm
  · have hsub : connectedComponent (Sum.inl x : X ⊕ Y) ⊆ Set.range Sum.inl :=
      isPreconnected_connectedComponent.subset_isClopen isClopen_range_inl
        ⟨Sum.inl x, mem_connectedComponent, Set.mem_range_self x⟩
    have hpre : IsPreconnected ((Sum.inl : X → X ⊕ Y) ⁻¹' connectedComponent (Sum.inl x)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inl_injective isOpenMap_inl hsub
    intro y hy
    obtain ⟨y', rfl⟩ := hsub hy
    exact ⟨y', hpre.subset_connectedComponent (x := x) mem_connectedComponent hy, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inl.continuousOn
      ).subset_connectedComponent ⟨x, mem_connectedComponent, rfl⟩

/-- The connected component of the image of a point under the right inclusion into a disjoint
union is the image of the connected component of the point. -/
theorem connectedComponent_inr_eq_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) :
    connectedComponent (Sum.inr y : X ⊕ Y) = Sum.inr '' connectedComponent y := by
  apply Set.Subset.antisymm
  · have hsub : connectedComponent (Sum.inr y : X ⊕ Y) ⊆ Set.range Sum.inr :=
      isPreconnected_connectedComponent.subset_isClopen isClopen_range_inr
        ⟨Sum.inr y, mem_connectedComponent, Set.mem_range_self y⟩
    have hpre : IsPreconnected ((Sum.inr : Y → X ⊕ Y) ⁻¹' connectedComponent (Sum.inr y)) :=
      isPreconnected_connectedComponent.preimage_of_isOpenMap Sum.inr_injective isOpenMap_inr hsub
    intro z hz
    obtain ⟨z', rfl⟩ := hsub hz
    exact ⟨z', hpre.subset_connectedComponent (x := y) mem_connectedComponent hz, rfl⟩
  · exact (isPreconnected_connectedComponent.image _ continuous_inr.continuousOn
      ).subset_connectedComponent ⟨y, mem_connectedComponent, rfl⟩

namespace BordismB

namespace ClosedOrientedManifold

/-- The map `φ` parametrises the component `c` of the closed oriented one-dimensional manifold
`M` by the circle: it is an injective local diffeomorphism from the circle onto the component
which preserves the orientations. -/
structure IsParam (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier)
    (φ : C(Circle, M.carrier)) : Prop where
  injective : Function.Injective φ
  range_eq : Set.range φ = ConnectedComponents.mk ⁻¹' {c}
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ
  preserves : circle.orientation.Preserves M.orientation φ

variable {M N : ClosedOrientedManifold 1}

/-- The component parametrised by `φ` is the component of any point of the image of `φ`. -/
theorem IsParam.eq_mk {c : ConnectedComponents M.carrier} {φ : C(Circle, M.carrier)}
    (h : IsParam M c φ) (z : Circle) : c = ConnectedComponents.mk (φ z) := by
  have hz : φ z ∈ ConnectedComponents.mk ⁻¹' {c} := h.range_eq ▸ Set.mem_range_self z
  exact hz.symm

/-- The image of a parametrisation is the connected component of any of its points. -/
theorem IsParam.range_eq_connectedComponent {c : ConnectedComponents M.carrier}
    {φ : C(Circle, M.carrier)} (h : IsParam M c φ) (z : Circle) :
    Set.range φ = connectedComponent (φ z) := by
  rw [h.range_eq, h.eq_mk z]
  exact connectedComponents_preimage_singleton

/-- A continuous map from the circle which is an injective orientation-preserving local
diffeomorphism onto the connected component of the image of `1` parametrises this component. -/
theorem isParam_of_range_eq_connectedComponent {φ : C(Circle, M.carrier)}
    (hinj : Function.Injective φ) (hrange : Set.range φ = connectedComponent (φ 1))
    (hloc : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ)
    (hpres : circle.orientation.Preserves M.orientation φ) :
    IsParam M (ConnectedComponents.mk (φ 1)) φ :=
  ⟨hinj, hrange.trans connectedComponents_preimage_singleton.symm, hloc, hpres⟩

/-- A parametrisation of the component `c` corestricts to an orientation-preserving
diffeomorphism from the circle onto the component, viewed as an open subset of the manifold with
the restricted orientation. -/
theorem IsParam.exists_diffeomorph_opens {c : ConnectedComponents M.carrier}
    {φ : C(Circle, M.carrier)} (h : IsParam M c φ) (U : TopologicalSpace.Opens M.carrier)
    (hU : (U : Set M.carrier) = ConnectedComponents.mk ⁻¹' {c}) :
    ∃ ψ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ U, (∀ z, (ψ z : M.carrier) = φ z) ∧
      circle.orientation.Preserves (M.orientation.restrictOpens U) ψ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : ∀ z, φ z ∈ U := by
    intro z
    have hz : φ z ∈ (U : Set M.carrier) := by
      rw [hU, ← h.range_eq]
      exact Set.mem_range_self z
    exact hz
  let g : circle.carrier → U := fun z => ⟨φ z, hmem z⟩
  have hginj : Function.Injective g := fun a b hab => h.injective (congrArg Subtype.val hab)
  have hgsurj : Function.Surjective g := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ Set.range φ := by
      rw [h.range_eq, ← hU]
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    exact ⟨z, rfl⟩
  have hgloc : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ g := fun z =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (Manifold.isLocalDiffeomorph_subtype_val U (g z)) (h.isLocalDiffeomorph z)
  have hgd : ∀ z, Function.Bijective (mfderiv (𝓡 1) (𝓡 1) g z) := fun z =>
    ((hgloc z).mfderivToContinuousLinearEquiv hn).bijective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ U, ⇑ψ = g :=
    Manifold.exists_diffeomorph_of_bijective_mfderiv hn hgloc.contMDiff ⟨hginj, hgsurj⟩ hgd
  refine ⟨ψ, fun z => by rw [hψ], ?_⟩
  rw [hψ]
  intro z
  exact Manifold.Orientation.PreservesAt.of_comp_left (f := g)
    (g := (Subtype.val : U → M.carrier))
    (M.orientation.restrictOpens_preserves U (g z)) (h.preserves z)
    ((contMDiff_subtype_val.mdifferentiable hn) (g z))
    ((hgloc.contMDiff.mdifferentiable hn) z)

/-- (T1a) every component has a parametrisation. -/
theorem exists_isParam (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier) :
    ∃ φ : C(Circle, M.carrier), IsParam M c φ := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hlc : LocallyConnectedSpace M.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) M.carrier
  let U : TopologicalSpace.Opens M.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hUc : IsClosed (U : Set M.carrier) := isClosed_connectedComponent
  have hconn : ConnectedSpace (M.restrictOpens U hUc).carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := x))
  have hcirc : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ U,
      circle.orientation.Preserves (M.orientation.restrictOpens U) ψ :=
    exists_diffeomorph_preserves_of_connectedSpace circle (M.restrictOpens U hUc)
  let φ : C(Circle, M.carrier) := ⟨fun z => (ψ z : M.carrier),
    continuous_subtype_val.comp ψ.continuous⟩
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => ψ.injective (Subtype.ext hab)
  · refine Eq.trans ?_ connectedComponents_preimage_singleton.symm
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (ψ z).2
    · intro hy
      exact ⟨ψ.symm ⟨y, hy⟩, congrArg Subtype.val (ψ.apply_symm_apply ⟨y, hy⟩)⟩
  · intro z
    exact IsLocalDiffeomorphAt.comp (𝓡 1) M.carrier (ψ.isLocalDiffeomorph z)
      (Manifold.isLocalDiffeomorph_subtype_val U (ψ z))
  · intro z
    have h1 : (M.orientation.restrictOpens U).PreservesAt M.orientation
        (Subtype.val : U → M.carrier) (ψ z) := M.orientation.restrictOpens_preserves U (ψ z)
    exact Manifold.Orientation.PreservesAt.comp (f := ψ) (x := z) h1 (hψ z)
      ((contMDiff_subtype_val.mdifferentiable hn) (ψ z)) ((ψ.contMDiff.mdifferentiable hn) z)

/-- (T1b) two parametrisations of the same component give the same degrees. -/
theorem IsParam.degree_eq {c : ConnectedComponents M.carrier} {φ φ' : C(Circle, M.carrier)}
    (h : IsParam M c φ) (h' : IsParam M c φ') (u : C(M.carrier, Circle)) :
    Circle.degree (u.comp φ) = Circle.degree (u.comp φ') := by
  let U : TopologicalSpace.Opens M.carrier := ⟨Set.range φ, h.isLocalDiffeomorph.isOpen_range⟩
  have hU : (U : Set M.carrier) = ConnectedComponents.mk ⁻¹' {c} := h.range_eq
  obtain ⟨ψ, hψ, hψo⟩ := h.exists_diffeomorph_opens U hU
  obtain ⟨ψ', hψ', hψo'⟩ := h'.exists_diffeomorph_opens U hU
  let θ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier := ψ.trans ψ'.symm
  have hθo : circle.orientation.Preserves circle.orientation θ :=
    Manifold.Orientation.Preserves.diffeomorph_trans hψo
      (Manifold.Orientation.Preserves.diffeomorph_symm hψo')
  have hθ : ∀ z, φ' (θ z) = φ z := by
    intro z
    rw [← hψ', ← hψ]
    exact congrArg Subtype.val (ψ'.apply_symm_apply (ψ z))
  obtain ⟨D, hD, hDe, hDk, -⟩ := Circle.exists_lift_of_preserves θ hθo
  let θc : C(Circle, Circle) := ⟨θ, θ.continuous⟩
  have hdeg : Circle.degree θc = 1 := by
    refine Circle.degree_eq_of_lift (F := D) hD.continuous hDe (t := 0) ?_
    have h1 := hDk 0 1
    simpa using h1
  have hcomp : u.comp φ = (u.comp φ').comp θc :=
    ContinuousMap.ext fun z => congrArg u (hθ z).symm
  rw [hcomp, Circle.degree_comp, hdeg, mul_one]

/-- (T1c) the identity parametrises the circle. -/
theorem isParam_circle :
    IsParam circle (ConnectedComponents.mk (1 : Circle)) (ContinuousMap.id Circle) := by
  refine isParam_of_range_eq_connectedComponent (M := circle) (φ := ContinuousMap.id Circle)
    Function.injective_id ?_ ?_ ?_
  · change Set.range (id : Circle → Circle) = connectedComponent (1 : Circle)
    rw [PreconnectedSpace.connectedComponent_eq_univ, Set.range_id]
  · exact (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
  · exact Surface.circleOrientation.preserves_diffeomorph_refl

/-- (T1d) a parametrisation of a component of `M` parametrises a component of `M ⊔ M'`. -/
theorem IsParam.inl {c : ConnectedComponents M.carrier} {φ : C(Circle, M.carrier)}
    (h : IsParam M c φ) (M' : ClosedOrientedManifold 1) :
    IsParam (M.sum M') (ConnectedComponents.mk (Sum.inl (φ 1)))
      ((⟨Sum.inl, continuous_inl⟩ : C(M.carrier, M.carrier ⊕ M'.carrier)).comp φ) := by
  refine isParam_of_range_eq_connectedComponent (M := M.sum M')
    (φ := (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, M.carrier ⊕ M'.carrier)).comp φ)
    (Sum.inl_injective.comp h.injective) ?_ ?_ ?_
  · change Set.range ((Sum.inl : M.carrier → M.carrier ⊕ M'.carrier) ∘ φ) =
      connectedComponent (Sum.inl (φ 1) : M.carrier ⊕ M'.carrier)
    rw [connectedComponent_inl_eq_image, Set.range_comp, h.range_eq_connectedComponent 1]
  · intro z
    exact isLocalDiffeomorphAt_inl_comp_iff.2 (h.isLocalDiffeomorph z)
  · exact (Manifold.Orientation.preserves_inl_comp_iff M.orientation M'.orientation
      circle.orientation φ).2 h.preserves

/-- (T1e) a parametrisation of a component of `M'` parametrises a component of `M ⊔ M'`. -/
theorem IsParam.inr {M' : ClosedOrientedManifold 1} {c : ConnectedComponents M'.carrier}
    {φ : C(Circle, M'.carrier)} (h : IsParam M' c φ) (M : ClosedOrientedManifold 1) :
    IsParam (M.sum M') (ConnectedComponents.mk (Sum.inr (φ 1)))
      ((⟨Sum.inr, continuous_inr⟩ : C(M'.carrier, M.carrier ⊕ M'.carrier)).comp φ) := by
  refine isParam_of_range_eq_connectedComponent (M := M.sum M')
    (φ := (⟨Sum.inr, continuous_inr⟩ : C(M'.carrier, M.carrier ⊕ M'.carrier)).comp φ)
    (Sum.inr_injective.comp h.injective) ?_ ?_ ?_
  · change Set.range ((Sum.inr : M'.carrier → M.carrier ⊕ M'.carrier) ∘ φ) =
      connectedComponent (Sum.inr (φ 1) : M.carrier ⊕ M'.carrier)
    rw [connectedComponent_inr_eq_image, Set.range_comp, h.range_eq_connectedComponent 1]
  · intro z
    exact isLocalDiffeomorphAt_inr_comp_iff.2 (h.isLocalDiffeomorph z)
  · exact (Manifold.Orientation.preserves_inr_comp_iff M.orientation M'.orientation
      circle.orientation φ).2 h.preserves

/-- (T1f) transport along an orientation-preserving diffeomorphism. -/
theorem IsParam.comp_diffeomorph {c : ConnectedComponents M.carrier} {φ : C(Circle, M.carrier)}
    (h : IsParam M c φ) (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    IsParam N (ConnectedComponents.mk (f (φ 1)))
      ((⟨f, f.continuous⟩ : C(M.carrier, N.carrier)).comp φ) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine isParam_of_range_eq_connectedComponent (M := N)
    (φ := (⟨f, f.continuous⟩ : C(M.carrier, N.carrier)).comp φ)
    (f.injective.comp h.injective) ?_ ?_ ?_
  · change Set.range (f ∘ φ) = connectedComponent (f (φ 1))
    rw [Set.range_comp, h.range_eq_connectedComponent 1]
    have hfib : ∀ y : N.carrier, IsConnected (f.toHomeomorph ⁻¹' {y}) := fun y => by
      rw [← Homeomorph.image_symm, Set.image_singleton]
      exact isConnected_singleton
    exact f.toHomeomorph.isQuotientMap.image_connectedComponent hfib (φ 1)
  · intro z
    exact IsLocalDiffeomorphAt.comp (𝓡 1) N.carrier (h.isLocalDiffeomorph z)
      (f.isLocalDiffeomorph (φ z))
  · intro z
    let φ₀ : circle.carrier → M.carrier := φ
    exact Manifold.Orientation.PreservesAt.comp (f := φ₀) (x := z) (hf (φ z)) (h.preserves z)
      ((f.contMDiff.mdifferentiable hn) (φ z))
      ((h.isLocalDiffeomorph.contMDiff.mdifferentiable hn) z)

end ClosedOrientedManifold

end BordismB
